/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Crosscut.EndpointLimit` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Crosscut/EndpointLimit.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, §2.2 (crosscuts and the length–area
  method).
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Crosscut.Image
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.LengthArea
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints
import LeanAportes.Erdos1208.Vendor.TauCeti.MeasureTheory.Integral.DominatedIncrement
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Circle.Metric

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

variable {U : Set ℂ} {f : ℂ → ℂ} {c ζ : ℂ} {r ρ : ℝ}

/-- The chord bound `TauCeti.ofReal_dist_le_mul_lintegral_Ioc` for two angles of an open arc on
which `f` is holomorphic: the closed interval they span stays inside the open one. -/
private lemma ofReal_dist_le_mul_lintegral_Ioc_of_mem_Ioo (hUo : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (ζ : ℂ) {ρ : ℝ} {a b θ₁ θ₂ : ℝ}
    (hmemU : ∀ θ ∈ Ioo a b, circleMap ζ ρ θ ∈ U) (h₁ : θ₁ ∈ Ioo a b) (h₂ : θ₂ ∈ Ioo a b)
    (hle : θ₁ ≤ θ₂) :
    ENNReal.ofReal (dist (f (circleMap ζ ρ θ₁)) (f (circleMap ζ ρ θ₂))) ≤
      ENNReal.ofReal |ρ| * ∫⁻ θ in Ioc θ₁ θ₂, ‖deriv f (circleMap ζ ρ θ)‖ₑ :=
  ofReal_dist_le_mul_lintegral_Ioc hUo hf ζ hle fun _ hθ =>
    hmemU _ ⟨h₁.1.trans_le hθ.1, hθ.2.trans_lt h₂.2⟩

/-- The chord bound in the form the increment estimates of
`TauCeti/MeasureTheory/Integral/DominatedIncrement.lean` consume: along an arc of angles on which
`f` is holomorphic, the increments of `f ∘ circleMap ζ ρ` are dominated by the *angular length
density* `θ ↦ |ρ| * ‖deriv f (circleMap ζ ρ θ)‖ₑ`, whose integral over a sub-arc is the length of
the image of that sub-arc. Moving the constant `|ρ|` inside the integral is all that separates the
two forms. -/
private lemma edist_le_setLIntegral_enorm_deriv_circleMap (hUo : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (ζ : ℂ) {ρ : ℝ} {a b : ℝ}
    (hmemU : ∀ θ ∈ Ioo a b, circleMap ζ ρ θ ∈ U) :
    ∀ θ₁ ∈ Ioo a b, ∀ θ₂ ∈ Ioo a b, θ₁ ≤ θ₂ →
      edist (f (circleMap ζ ρ θ₁)) (f (circleMap ζ ρ θ₂)) ≤
        ∫⁻ θ in Ioc θ₁ θ₂, ENNReal.ofReal |ρ| * ‖deriv f (circleMap ζ ρ θ)‖ₑ := by
  intro θ₁ h₁ θ₂ h₂ hle
  rw [edist_dist, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ofReal_dist_le_mul_lintegral_Ioc_of_mem_Ioo hUo hf ζ hmemU h₁ h₂ hle

/-- An arc of finite image length carries a finite integral of the angular length density: the two
differ by the finite factor `|ρ|`. -/
private lemma setLIntegral_enorm_deriv_circleMap_ne_top {ρ : ℝ} {a b : ℝ}
    (hfin : ∫⁻ θ in Ioo a b, ‖deriv f (circleMap ζ ρ θ)‖ₑ ≠ ⊤) :
    (∫⁻ θ in Ioo a b, ENNReal.ofReal |ρ| * ‖deriv f (circleMap ζ ρ θ)‖ₑ) ≠ ⊤ := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

/-- **A modulus of continuity along an arc of finite image length.** If `f` is holomorphic on an
open set containing the piece of the circle of radius `ρ` about `ζ` cut out by the angles `Ioo a b`,
and the angular integral of `‖deriv f‖` over that arc is finite, then for every tolerance `ε > 0`
there is an angular gap `η > 0` within which the images of two angles of the arc stay `ε` apart.

The gap is uniform over the arc, and in particular does not shrink as an end of the arc is
approached: that is the whole content. A short sub-arc carries little length, and by the chord
bound `TauCeti.ofReal_dist_le_mul_lintegral_Ioc` the length a sub-arc carries bounds the distance
between the images of its two ends; that is the domination hypothesis of
`Set.OrdConnected.uniformContinuousOn_of_edist_le_setLIntegral`, which draws the modulus from the
absolute continuity of the integral and knows nothing of circles.

Uniform continuity in the angle is *not* uniform continuity of `f` on the arc as a subset of the
plane, but on an arc of angular width below a full turn the two agree, which is what
`TauCeti.subsingleton_clusterSetOn_circleMap_image_Ioo` exploits.

Nothing is assumed of the sign of the radius: a negative `ρ` traces the same circle in the other
sense, and at `ρ = 0` the circle is the single point `ζ`, where there is nothing to estimate. -/
theorem exists_pos_forall_dist_le_of_lintegral_ne_top (hUo : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (ζ : ℂ) {ρ : ℝ} {a b : ℝ}
    (hmemU : ∀ θ ∈ Ioo a b, circleMap ζ ρ θ ∈ U)
    (hfin : ∫⁻ θ in Ioo a b, ‖deriv f (circleMap ζ ρ θ)‖ₑ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ θ₁ ∈ Ioo a b, ∀ θ₂ ∈ Ioo a b, |θ₁ - θ₂| ≤ η →
      dist (f (circleMap ζ ρ θ₁)) (f (circleMap ζ ρ θ₂)) ≤ ε := by
  have huc : UniformContinuousOn (fun θ => f (circleMap ζ ρ θ)) (Ioo a b) :=
    ordConnected_Ioo.uniformContinuousOn_of_edist_le_setLIntegral
      (edist_le_setLIntegral_enorm_deriv_circleMap hUo hf ζ hmemU)
      (setLIntegral_enorm_deriv_circleMap_ne_top hfin)
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff_le.1 huc ε hε
  exact ⟨η, hη, fun θ₁ h₁ θ₂ h₂ habs => hmod θ₁ h₁ θ₂ h₂ (by rwa [Real.dist_eq])⟩

/-- **An arc of finite image length has bounded image.** The chord bound applied to the whole
arc rather than to a sub-arc: by `Set.OrdConnected.isBounded_image_of_edist_le_setLIntegral`
any two of its points have images at distance at most `|ρ| * ∫⁻ θ in Ioo a b, ‖deriv f
(circleMap ζ ρ θ)‖ₑ`, a finite number.

This is what makes a subsingleton cluster set along the arc an honest limit, the compactness input
of `TauCeti.exists_tendsto_of_clusterSetOn_subsingleton`. -/
theorem isBounded_image_circleMap_image_Ioo_of_lintegral_ne_top (hUo : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (ζ : ℂ) {ρ : ℝ} {a b : ℝ}
    (hmemU : ∀ θ ∈ Ioo a b, circleMap ζ ρ θ ∈ U)
    (hfin : ∫⁻ θ in Ioo a b, ‖deriv f (circleMap ζ ρ θ)‖ₑ ≠ ⊤) :
    IsBounded (f '' (circleMap ζ ρ '' Ioo a b)) := by
  rw [image_image]
  exact ordConnected_Ioo.isBounded_image_of_edist_le_setLIntegral
    (edist_le_setLIntegral_enorm_deriv_circleMap hUo hf ζ hmemU)
    (setLIntegral_enorm_deriv_circleMap_ne_top hfin)

/-- The case of an angle `θ₀` of the closed arc `Icc a b` of
`TauCeti.subsingleton_clusterSetOn_circleMap_image_Ioo`. -/
private theorem subsingleton_clusterSetOn_circleMap_image_Ioo_of_mem_Icc (hUo : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (ζ : ℂ) {ρ : ℝ} {a b θ₀ : ℝ}
    (hab2π : b - a < 2 * π) (hθ₀ : θ₀ ∈ Icc a b)
    (hmemU : ∀ θ ∈ Ioo a b, circleMap ζ ρ θ ∈ U)
    (hfin : ∫⁻ θ in Ioo a b, ‖deriv f (circleMap ζ ρ θ)‖ₑ ≠ ⊤) :
    (clusterSetOn f (circleMap ζ ρ '' Ioo a b) (circleMap ζ ρ θ₀)).Subsingleton := by
  -- a degenerate arc is empty, so is its cluster set
  rcases (hθ₀.1.trans hθ₀.2).eq_or_lt with rfl | hab
  · intro x hx
    simp at hx
  -- at radius `0` the arc is the single point `ζ`, so the criterion needs no angular control
  rcases eq_or_ne ρ 0 with rfl | hρ
  · refine subsingleton_clusterSetOn_of_forall_exists fun ε hε => ⟨1, one_pos, ?_⟩
    rintro _ ⟨⟨θ₁, -, rfl⟩, -⟩ _ ⟨⟨θ₂, -, rfl⟩, -⟩
    simp [hε.le]
  have hρpos : 0 < |ρ| := abs_pos.mpr hρ
  refine subsingleton_clusterSetOn_of_forall_exists fun ε hε => ?_
  obtain ⟨η, hη, hmod⟩ :=
    exists_pos_forall_dist_le_of_lintegral_ne_top hUo hf ζ hmemU hfin hε
  -- the angular gap actually used: below half the modulus, and below the width of the arc
  set m : ℝ := min (η / 2) (b - a)
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hmw : m ≤ b - a := min_le_right _ _
  -- the arc not wrapping around the circle puts both half-angles in `(0, π)`
  have hsinm : 0 < Real.sin (m / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsinw : 0 < Real.sin ((b - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨2 * |ρ| * min (Real.sin (m / 2)) (Real.sin ((b - a) / 2)),
    mul_pos (by linarith) (lt_min hsinm hsinw), ?_⟩
  rintro x hx y hy
  obtain ⟨θx, hθx, rfl, hdx⟩ :=
    exists_mem_Ioo_circleMap_eq_and_abs_sub_lt_of_mem_ball_circleMap_image_Ioo ζ ρ hab2π hθ₀ hm0 hx
  obtain ⟨θy, hθy, rfl, hdy⟩ :=
    exists_mem_Ioo_circleMap_eq_and_abs_sub_lt_of_mem_ball_circleMap_image_Ioo ζ ρ hab2π hθ₀ hm0 hy
  refine hmod θx hθx θy hθy ?_
  have htri : |θx - θy| ≤ |θx - θ₀| + |θ₀ - θy| := abs_sub_le _ _ _
  have hsymm : |θ₀ - θy| = |θy - θ₀| := abs_sub_comm _ _
  have hmη : m ≤ η / 2 := min_le_left _ _
  linarith

/-- Every angle of the *closed* arc names a point of the closure of the open one: the closure of
`Ioo a b` is `Icc a b`, and `circleMap ζ ρ` is continuous. -/
private lemma circleMap_mem_closure_image_Ioo (ζ : ℂ) (ρ : ℝ) {a b θ₀ : ℝ} (hab : a < b)
    (hθ₀ : θ₀ ∈ Icc a b) : circleMap ζ ρ θ₀ ∈ closure (circleMap ζ ρ '' Ioo a b) :=
  mem_closure_image (continuous_circleMap ζ ρ).continuousAt (by rwa [closure_Ioo hab.ne])

/-- **An arc of finite image length has a limit at each point of its closure.** For every angle
`θ₀`, `f` converges along the image of the arc `Ioo a b` at `circleMap ζ ρ θ₀`: at a point outside
the closure of the arc the filter `𝓝[circleMap ζ ρ '' Ioo a b]` is `⊥` and every `v` is a limit, and
a point of the closure is the image of an angle of `[a, b]`.

When `a < b` and `circleMap ζ ρ θ₀` lies in the closure of the image of the arc, this is a
genuine limit. The cluster set along the arc is a subsingleton by
`TauCeti.subsingleton_clusterSetOn_circleMap_image_Ioo`, and it is nonempty because the image of
the arc is bounded,
`TauCeti.isBounded_image_circleMap_image_Ioo_of_lintegral_ne_top` — so the map is confined along
the arc to a compact set, which is the hypothesis of
`TauCeti.exists_tendsto_of_clusterSetOn_subsingleton`. The two endpoints `θ₀ = a` and `θ₀ = b` are
the case with content: there the arc is a curve with an honest end. When `a < b` but
`circleMap ζ ρ θ₀` lies outside that closure, the filter is `⊥` and the convergence is vacuous.

When `a = b` the arc is empty, the filter `𝓝[∅] (circleMap ζ ρ θ₀)` is `⊥`, and the convergence
is vacuous: every `v` is a limit. -/
theorem exists_tendsto_nhdsWithin_circleMap_image_Ioo (hUo : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (ζ : ℂ) {ρ : ℝ} {a b θ₀ : ℝ}
    (hab2π : b - a < 2 * π)
    (hmemU : ∀ θ ∈ Ioo a b, circleMap ζ ρ θ ∈ U)
    (hfin : ∫⁻ θ in Ioo a b, ‖deriv f (circleMap ζ ρ θ)‖ₑ ≠ ⊤) :
    ∃ v, Tendsto f (𝓝[circleMap ζ ρ '' Ioo a b] (circleMap ζ ρ θ₀)) (𝓝 v) := by
  by_cases hab : a < b
  · by_cases hx : circleMap ζ ρ θ₀ ∈ closure (circleMap ζ ρ '' Ioo a b)
    · -- a point of the closure is the image of an angle of the closed arc
      obtain ⟨θ, hθ, hθx⟩ : circleMap ζ ρ θ₀ ∈ circleMap ζ ρ '' Icc a b :=
        (isCompact_Icc.image (continuous_circleMap ζ ρ)).isClosed.closure_subset_iff.mpr
          (image_mono Ioo_subset_Icc_self) hx
      rw [← hθx]
      exact
        exists_tendsto_of_clusterSetOn_subsingleton
          (isBounded_image_circleMap_image_Ioo_of_lintegral_ne_top hUo hf ζ hmemU
            hfin).isCompact_closure
          (fun _ hw => subset_closure (mem_image_of_mem f hw))
          (circleMap_mem_closure_image_Ioo ζ ρ hab hθ)
          (subsingleton_clusterSetOn_circleMap_image_Ioo_of_mem_Icc hUo hf ζ hab2π hθ hmemU hfin)
    · -- outside the closure of the arc the filter is trivial
      rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hx
      exact ⟨0, hx ▸ tendsto_bot⟩
  · simp [Ioo_eq_empty_of_le (le_of_not_gt hab)]

/-- The open arc of angles of a genuine circular crosscut lies in the disc: by
`TauCeti.ball_inter_sphere_eq_circleMap_image_Ioo` it parametrises the crosscut itself. -/
private lemma circleMap_mem_ball_of_mem_Ioo (hζ : dist ζ c = r) (hρ : 0 < ρ) (hρr : ρ < 2 * r)
    {θ : ℝ} (hθ : θ ∈ Ioo ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
      ((c - ζ).arg + Real.arccos (ρ / (2 * r)))) :
    circleMap ζ ρ θ ∈ ball c r := by
  have hmem : circleMap ζ ρ θ ∈ ball c r ∩ sphere ζ ρ := by
    rw [ball_inter_sphere_eq_circleMap_image_Ioo hζ hρ hρr]
    exact ⟨θ, hθ, rfl⟩
  exact hmem.1

/-- The angular integral of the length density over the arc of a genuine circular crosscut is
finite as soon as `TauCeti.circleImageLength f (ball c r) ζ ρ` is: the crosscut lies in `ball c r`,
so the indicator in the definition of the latter is inert along it, and the crosscut spans less
than a full period. -/
private lemma lintegral_enorm_deriv_circleMap_ne_top (hζ : dist ζ c = r) (hρ : 0 < ρ)
    (hρr : ρ < 2 * r) (hfin : circleImageLength f (ball c r) ζ ρ ≠ ⊤) :
    ∫⁻ θ in Ioo ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
      ((c - ζ).arg + Real.arccos (ρ / (2 * r))), ‖deriv f (circleMap ζ ρ θ)‖ₑ ≠ ⊤ := by
  have hφπ2 := arccos_div_two_mul_lt_pi_div_two hρ (show (0 : ℝ) < r by linarith)
  have hmem : ∀ θ ∈ Ioo ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
      ((c - ζ).arg + Real.arccos (ρ / (2 * r))), circleMap ζ ρ θ ∈ ball c r :=
    fun _ hθ => circleMap_mem_ball_of_mem_Ioo hζ hρ hρr hθ
  have hle : ∫⁻ θ in Ioo ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
        ((c - ζ).arg + Real.arccos (ρ / (2 * r))), ‖deriv f (circleMap ζ ρ θ)‖ₑ ≤
      ∫⁻ θ in Ioc ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
        ((c - ζ).arg - Real.arccos (ρ / (2 * r)) + 2 * π),
          (ball c r).indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) := by
    calc ∫⁻ θ in Ioo ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
          ((c - ζ).arg + Real.arccos (ρ / (2 * r))), ‖deriv f (circleMap ζ ρ θ)‖ₑ
        = ∫⁻ θ in Ioo ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
            ((c - ζ).arg + Real.arccos (ρ / (2 * r))),
              (ball c r).indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
          rw [Set.indicator_of_mem (hmem θ hθ)]
      _ ≤ _ := by
          refine lintegral_mono_set (fun θ hθ => ?_)
          exact ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  intro htop
  have hbig : ∫⁻ θ in Ioc ((c - ζ).arg - Real.arccos (ρ / (2 * r)))
      ((c - ζ).arg - Real.arccos (ρ / (2 * r)) + 2 * π),
        (ball c r).indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) = ⊤ :=
    top_unique (by rw [← htop]; exact hle)
  refine hfin ?_
  rw [circleImageLength_eq_lintegral_Ioc f (ball c r) ζ ρ
    ((c - ζ).arg - Real.arccos (ρ / (2 * r))), hbig,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hρ).ne']

/-- **A circular crosscut of finite image length has a limit at each point.** This is
`TauCeti.exists_tendsto_nhdsWithin_circleMap_image_Ioo` at the arc description of
`Conformal/Crosscut/Endpoints.lean`. For an empty crosscut, or at a point outside the closure of the
crosscut, the filter `𝓝[ball c r ∩ sphere ζ ρ] e` is `⊥` and the convergence is vacuous: every `v`
is a limit.

At the two endpoints of a nonempty crosscut, where `e ∈ sphere c r ∩ sphere ζ ρ` and `0 < ρ`,
this is the statement that the image crosscut is a curve with two honest ends. -/
theorem exists_tendsto_nhdsWithin_ball_inter_sphere (hζ : dist ζ c = r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (hfin : circleImageLength f (ball c r) ζ ρ ≠ ⊤) {e : ℂ} :
    ∃ v, Tendsto f (𝓝[ball c r ∩ sphere ζ ρ] e) (𝓝 v) := by
  -- for an empty crosscut the filter is trivial, otherwise the radius is in the genuine range
  rcases (ball c r ∩ sphere ζ ρ).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h, nhdsWithin_empty]
    exact ⟨0, tendsto_bot⟩
  obtain ⟨hρ, hρr⟩ := pos_and_lt_two_mul_of_mem_ball_inter_sphere hζ hz
  -- outside the closed crosscut the filter is trivial
  by_cases he : e ∈ closedBall c r ∩ sphere ζ ρ
  swap
  · have hcl : e ∉ closure (ball c r ∩ sphere ζ ρ) := fun h => he
      (closure_minimal (inter_subset_inter ball_subset_closedBall subset_rfl)
        (isClosed_closedBall.inter isClosed_sphere) h)
    rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hcl
    exact ⟨0, hcl ▸ tendsto_bot⟩
  have hr : 0 < r := by linarith
  have hφ0 := arccos_div_two_mul_pos hr hρr
  have hφπ2 := arccos_div_two_mul_lt_pi_div_two hρ hr
  obtain ⟨θ₀, _, rfl⟩ := (closedBall_inter_sphere_eq_circleMap_image_Icc hζ hρ hρr).le he
  rw [ball_inter_sphere_eq_circleMap_image_Ioo hζ hρ hρr]
  exact exists_tendsto_nhdsWithin_circleMap_image_Ioo isOpen_ball hf ζ
    (by linarith [Real.pi_pos]) (fun _ hθ => circleMap_mem_ball_of_mem_Ioo hζ hρ hρr hθ)
    (lintegral_enorm_deriv_circleMap_ne_top hζ hρ hρr hfin)

end TauCeti
