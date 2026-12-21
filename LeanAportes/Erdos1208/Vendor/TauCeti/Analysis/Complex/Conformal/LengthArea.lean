/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.LengthArea` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/LengthArea.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, §2.2 (the length–area method and
  Wolff's lemma).
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX.
 -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Area
public import LeanAportes.Erdos1208.Vendor.TauCeti.MeasureTheory.Integral.Circle.LIntegral
public import LeanAportes.Erdos1208.Vendor.TauCeti.MeasureTheory.Integral.Lebesgue.MeasurableHull
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex MeasureTheory Metric Set Topology
open scoped ENNReal Real

variable {U s t : Set ℂ} {f : ℂ → ℂ} {ζ : ℂ}

/-- The **derivative-weighted angular integral** over a circle: the circle integral
`TauCeti.circleLIntegral` of the length density `‖deriv f‖` — the factor by which `f` stretches
lengths, whose *square* is the area distortion — with the part of the circle outside `s` discarded
by an indicator.

Nothing is assumed of `s`, so this is a lower integral of a possibly non-measurable integrand, and
the angles `s` selects need not form a single arc, or any arc at all; for such an `s` the quantity
carries no geometric meaning. What is proved of it here is
`TauCeti.ofReal_dist_le_circleImageLength`, which for `f` holomorphic bounds the chord across an
arc of angles lying in `s` by this quantity, and that is what justifies the name.

For `0 < ρ`, measurable `s` and holomorphic `f` the informal reading is the arc length of the
parametrised curve `f ∘ circleMap ζ ρ` restricted to the angles whose points lie in `s`, whose
speed at angle `θ` is `ρ * ‖deriv f (circleMap ζ ρ θ)‖`. For `ρ ≤ 0` the quantity is `0` by the
`ENNReal.ofReal ρ` convention of `TauCeti.circleLIntegral`, so no arc-length reading applies there.
Even for `0 < ρ` it is length along the *parametrisation*, so
points covered several times are counted with multiplicity, and it is a length of the image *set*
only when `f` is in addition injective on that part of the circle; neither reading is formalised
here. For a map with no complex derivative the reading fails outright, since `deriv` is then the
junk value `0`: for `f = conj` the quantity is `0` while the image circle still has length
`2 π ρ`. -/
noncomputable def circleImageLength (f : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) (ρ : ℝ) : ℝ≥0∞ :=
  circleLIntegral (s.indicator fun z => ‖deriv f z‖ₑ) ζ ρ

/-- The defining circle integral. The body of `TauCeti.circleImageLength` is not `@[expose]`d, so
this is the form in which downstream files — and the lemmas below — reach the definition; unfolding
it directly fails outside this module with `Expected a definition with an exposed body`. Through it
the whole API of `TauCeti.circleLIntegral` applies to the length density of `f`. -/
theorem circleImageLength_def (f : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) (ρ : ℝ) :
    circleImageLength f s ζ ρ = circleLIntegral (s.indicator fun z => ‖deriv f z‖ₑ) ζ ρ := by
  rw [circleImageLength]

/-- Enlarging the set can only increase the arc length measured inside it. -/
theorem circleImageLength_mono (f : ℂ → ℂ) (ζ : ℂ) (ρ : ℝ) (hst : s ⊆ t) :
    circleImageLength f s ζ ρ ≤ circleImageLength f t ζ ρ := by
  rw [circleImageLength_def, circleImageLength_def]
  refine circleLIntegral_mono_on ζ ρ (fun _ z _ => ?_)
  by_cases hz : z ∈ s
  · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (hst hz)]
  · simp [Set.indicator_of_notMem hz]

/-- **The angular integral may be taken over any period.** The interval `Ioo (-π) π` fixed in the
definition of `TauCeti.circleLIntegral` can be replaced by any `Ioc t (t + 2 * π)`, so nothing
about the quantity depends on the branch cut at `±π`; in particular an arc of the circle that
crosses the seam is handled by choosing `t` beyond its far endpoint. -/
theorem circleImageLength_eq_lintegral_Ioc (f : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) (ρ : ℝ) (t : ℝ) :
    circleImageLength f s ζ ρ =
      ENNReal.ofReal ρ *
        ∫⁻ θ in Ioc t (t + 2 * π), s.indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) := by
  rw [circleImageLength_def]
  exact circleLIntegral_eq_lintegral_Ioc _ ζ ρ t

/-- The length density of `f` cut off outside a measurable hull of `s` is measurable, so the
estimates of `TauCeti/MeasureTheory/Integral/Circle/LIntegral.lean` apply to it. -/
private theorem measurable_indicator_toMeasurable_enorm_deriv (f : ℂ → ℂ) (s : Set ℂ) :
    Measurable ((toMeasurable volume s).indicator fun z => ‖deriv f z‖ₑ) :=
  (measurable_deriv f).eNorm.indicator (measurableSet_toMeasurable volume s)

/-- **A finite Dirichlet integral makes the circles about any point short at arbitrarily small
radii.** If `∫⁻ z in s, ‖deriv f z‖ₑ ^ 2` is finite, then below every bound `R > 0` there is a
radius `ρ` at which `TauCeti.circleImageLength f s ζ ρ` is smaller than any prescribed `c ≠ 0`.

This is the limiting form `TauCeti.exists_circleLIntegral_lt_of_lintegral_sq_ne_top` of Wolff's
lemma at the length density of `f`: the annulus in which
`TauCeti.exists_circleImageLength_sq_lt` is applied is chosen there, logarithmically long enough
that its average is beaten, and shrunk against `R`. It is the statement the crosscut estimate of
`Conformal/ShortCrosscut.lean` runs on, the bound `R` being what confines the radius to a genuine
crosscut. -/
theorem exists_circleImageLength_lt_of_lintegral_ne_top (f : ℂ → ℂ) (ζ : ℂ)
    (hfin : (∫⁻ z in s, ‖deriv f z‖ₑ ^ 2) ≠ ⊤) {c : ℝ≥0∞} (hc : c ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ ρ ∈ Ioo 0 R, circleImageLength f s ζ ρ < c := by
  obtain ⟨ρ, hρ, h⟩ : ∃ ρ ∈ Ioo 0 R, circleImageLength f (toMeasurable volume s) ζ ρ < c := by
    simp only [circleImageLength_def]
    refine exists_circleLIntegral_lt_of_lintegral_sq_ne_top
      (measurable_indicator_toMeasurable_enorm_deriv f s) ?_ ζ hc hR
    rwa [lintegral_indicator_toMeasurable_pow volume (fun z => ‖deriv f z‖ₑ) s two_ne_zero]
  exact ⟨ρ, hρ, (circleImageLength_mono f ζ ρ (subset_toMeasurable volume s)).trans_lt h⟩

/-- **The chord bound along a `C¹` curve.** If `γ` is `C¹` on `Icc a b` and maps it into an open
set on which `f` is holomorphic, the images under `f` of the endpoints of `γ` are at distance at
most `∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ`, the length of the curve `f ∘ γ`. -/
theorem edist_comp_le_lintegral_Ioc (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ}
    {a b : ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hab : a ≤ b)
    (hmemU : ∀ t ∈ Icc a b, γ t ∈ U) :
    edist (f (γ a)) (f (γ b)) ≤ ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ := by
  -- Apply the fundamental theorem of calculus to `f ∘ γ`, which is `C¹` on `Icc a b` because `f`
  -- is analytic on `U`. The chain rule identifies the derivative of the composite at the interior
  -- parameters; the endpoints are null.
  have hcd : ContDiffOn ℝ 1 (fun t => f (γ t)) (Icc a b) := fun t ht =>
    ContDiffAt.comp_contDiffWithinAt t
      ((hf.analyticAt (hUo.mem_nhds (hmemU t ht))).contDiffAt.restrict_scalars ℝ) (hγ t ht)
  have hderiv : ∀ t ∈ Ioo a b,
      ‖deriv (fun t => f (γ t)) t‖ₑ = ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ := by
    intro t ht
    have hmem := hmemU t (Ioo_subset_Icc_self ht)
    have hγt : HasDerivAt γ (deriv γ t) t :=
      ((hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
    have h : HasDerivAt (fun t => f (γ t)) (deriv γ t • deriv f (γ t)) t :=
      ((hf _ hmem).differentiableAt (hUo.mem_nhds hmem)).hasDerivAt.scomp t hγt
    rw [h.deriv, smul_eq_mul, eNorm_mul]
  calc edist (f (γ a)) (f (γ b))
      = ‖f (γ b) - f (γ a)‖ₑ := by rw [edist_comm, eDist_eq_eNorm_sub]
    _ ≤ ∫⁻ t in Icc a b, ‖deriv (fun t => f (γ t)) t‖ₑ :=
        eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcd hab
    _ = ∫⁻ t in Ioo a b, ‖deriv (fun t => f (γ t)) t‖ₑ := by rw [restrict_Ioo_eq_restrict_Icc]
    _ = ∫⁻ t in Ioo a b, ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ :=
        setLIntegral_congr_fun measurableSet_Ioo hderiv
    _ = ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ := by rw [restrict_Ioo_eq_restrict_Ioc]

/-- **The chord bound over a sub-arc.** For `f` holomorphic on an open `U` containing the piece of
the circle of radius `ρ` about `ζ` cut out by the angles `Icc a b`, the distance between the images
of the two endpoints of that arc is at most `|ρ|` times the angular integral of `‖deriv f‖` over it.

This is the fundamental theorem of calculus along the arc, and it is the primitive form of the
chord bound: the right-hand side is the length of the image of *this* arc, with no reference to
any set `s`, no restriction on the angular width and none on the sign of the radius — a negative
`ρ` traces the same circle in the other sense, and `ρ = 0` makes both sides `0`. Enlarging the arc
to a whole period and inserting the indicator of `s` gives
`TauCeti.ofReal_dist_le_circleImageLength`, which is the form the length–area estimates chain with
and which does need `0 < ρ`, since `TauCeti.circleImageLength` vanishes at a nonpositive radius;
the form here is what a *local* estimate near one end of the arc needs, since there the arc is
shrunk rather than the radius.

It is `TauCeti.edist_comp_le_lintegral_Ioc` for the curve `circleMap ζ ρ`, whose velocity
`circleMap 0 ρ θ * I` has norm `|ρ|`. -/
theorem ofReal_dist_le_mul_lintegral_Ioc (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) (ζ : ℂ)
    {ρ : ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmemU : ∀ θ ∈ Icc a b, circleMap ζ ρ θ ∈ U) :
    ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b))) ≤
      ENNReal.ofReal |ρ| * ∫⁻ θ in Ioc a b, ‖deriv f (circleMap ζ ρ θ)‖ₑ := by
  have hspeed (θ : ℝ) : ‖deriv (circleMap ζ ρ) θ‖ₑ = ENNReal.ofReal |ρ| := by
    simp [(hasDerivAt_circleMap ζ ρ θ).deriv, ← ofReal_norm, norm_circleMap_zero]
  rw [← edist_dist, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simpa only [hspeed] using
    edist_comp_le_lintegral_Ioc hUo hf (contDiff_circleMap ζ ρ).contDiffOn hab hmemU

/-- **The chord bound.** If the piece of the circle of radius `ρ` cut out by the closed arc of
angles `Icc a b` lies both in `s` and in an open set `U` on which `f` is holomorphic, then the
distance between the images of its endpoints is at most `TauCeti.circleImageLength f s ζ ρ`.

Both hypotheses are arc-local: `s` is constrained only along the arc, so the rest of it — the rest
of the circle included — may lie outside the domain of holomorphy, and `U` need only be a
neighbourhood of the arc rather than of `s`. That is what chains with
`TauCeti.exists_circleImageLength_sq_lt`, whose conclusion is a bound on
`TauCeti.circleImageLength f s ζ ρ` for a `s` chosen for the area estimate rather than for this
arc; when `s ⊆ U` the containment along the arc is immediate from membership in `s`.

The arc is unrestricted: it may start anywhere, cross the branch cut at `±π` fixed in the
definition, and even wind several times around the circle, since by
`TauCeti.circleImageLength_eq_lintegral_Ioc` the period of integration can be moved to
`Ioc a (a + 2 * π)`, and an endpoint can be moved back by whole periods.

This is what makes `TauCeti.circleImageLength` a length rather than an abstract integral, and it is
the form in which Wolff's lemma is used: a short image arc has small chords. Turning that into a
crosscut of small diameter at a boundary point is `Conformal/ShortCrosscut.lean`. -/
theorem ofReal_dist_le_circleImageLength (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) (ζ : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ θ ∈ Icc a b, circleMap ζ ρ θ ∈ s)
    (hmemU : ∀ θ ∈ Icc a b, circleMap ζ ρ θ ∈ U) :
    ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b))) ≤
      circleImageLength f s ζ ρ := by
  -- Replace `b` by the point `b' = toIcoMod _ a b` of `[a, a + 2 * π)` on the same circle point,
  -- below `b`.
  obtain ⟨b', hab', hb'b, hb', hcm⟩ : ∃ b', a ≤ b' ∧ b' ≤ b ∧ b' ≤ a + 2 * π ∧
      circleMap ζ ρ b' = circleMap ζ ρ b := by
    have h2π := Real.two_pi_pos
    have hdiv : 0 ≤ toIcoDiv h2π a b := by
      rw [toIcoDiv_eq_floor]
      exact Int.floor_nonneg.2 (div_nonneg (sub_nonneg.2 hab) h2π.le)
    refine ⟨toIcoMod h2π a b, left_le_toIcoMod h2π a b, ?_, (toIcoMod_lt_right h2π a b).le, ?_⟩
    · rw [← self_sub_toIcoDiv_zsmul h2π a b]
      exact sub_le_self _ (zsmul_nonneg h2π.le hdiv)
    · rw [← self_sub_toIcoDiv_zsmul h2π a b]
      exact (periodic_circleMap ζ ρ).sub_zsmul_eq _
  have hmem' : ∀ θ ∈ Icc a b', circleMap ζ ρ θ ∈ s := fun θ hθ =>
    hmem θ (Icc_subset_Icc_right hb'b hθ)
  have hmemU' : ∀ θ ∈ Icc a b', circleMap ζ ρ θ ∈ U := fun θ hθ =>
    hmemU θ (Icc_subset_Icc_right hb'b hθ)
  rw [← hcm]
  calc ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b')))
      ≤ ENNReal.ofReal |ρ| * ∫⁻ θ in Ioc a b', ‖deriv f (circleMap ζ ρ θ)‖ₑ :=
        ofReal_dist_le_mul_lintegral_Ioc hUo hf ζ hab' hmemU'
    _ = ENNReal.ofReal ρ * ∫⁻ θ in Ioc a b', ‖deriv f (circleMap ζ ρ θ)‖ₑ := by
        rw [abs_of_pos hρ]
    _ = ENNReal.ofReal ρ *
          ∫⁻ θ in Ioc a b', s.indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        rw [Set.indicator_of_mem (hmem' θ (Set.Ioc_subset_Icc_self hθ))]
    _ ≤ ENNReal.ofReal ρ *
          ∫⁻ θ in Ioc a (a + 2 * π), s.indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) :=
        by gcongr
    _ = circleImageLength f s ζ ρ := (circleImageLength_eq_lintegral_Ioc f s ζ ρ a).symm

end TauCeti
