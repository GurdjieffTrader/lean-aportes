/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.ContinuousLog.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/ContinuousLog/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* K. Borsuk, *Über Schnitte der euklidischen Räume*, Math. Ann. **106** (1932).
* S. Janiszewski, *Sur les coupures du plan faites par les continus*, Prace Mat.-Fiz. **26** (1913).
* R. B. Burckel, *An Introduction to Classical Complex Analysis I*, §4 (logarithms and separation).
* J. R. Munkres, *Topology*, §61–63 (the separation theorems of the plane).
 -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Normed.Module.FilledHull
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.DiscreteSubset

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set

open scoped Real

variable {X : Type*} [TopologicalSpace X] {g g' : X → ℂ} {S T : Set X}

/-- `HasContinuousLogOn g S` asserts that the complex-valued function `g` admits a **continuous
logarithm** on the set `S`: some `h`, continuous on `S`, satisfies `exp (h x) = g x` for every
`x ∈ S`.

On a simply connected open set this holds for every zero-free continuous `g`, by Mathlib's
`Complex.exists_continuousOn_eqOn_exp_comp`; on a general set — a compact subset of `ℂ`, say — it
is a genuine restriction, and it is that restriction which detects separation of the plane. -/
def HasContinuousLogOn (g : X → ℂ) (S : Set X) : Prop :=
  ∃ h : X → ℂ, ContinuousOn h S ∧ EqOn (fun x => Complex.exp (h x)) g S

/-- The defining property of `TauCeti.HasContinuousLogOn`, with the equality spelled out
pointwise. -/
theorem hasContinuousLogOn_iff :
    HasContinuousLogOn g S ↔
      ∃ h : X → ℂ, ContinuousOn h S ∧ ∀ x ∈ S, Complex.exp (h x) = g x :=
  ⟨fun ⟨h, hc, he⟩ => ⟨h, hc, fun _ hx => he hx⟩, fun ⟨h, hc, he⟩ => ⟨h, hc, fun _ hx => he _ hx⟩⟩

/-- A function with a continuous logarithm has no zero, the exponential having none. -/
theorem HasContinuousLogOn.ne_zero (h : HasContinuousLogOn g S) {x : X} (hx : x ∈ S) : g x ≠ 0 := by
  obtain ⟨u, -, hu⟩ := h
  rw [← hu hx]
  exact Complex.exp_ne_zero _

/-- Continuous logarithms restrict to subsets. -/
theorem HasContinuousLogOn.mono (h : HasContinuousLogOn g S) (hTS : T ⊆ S) :
    HasContinuousLogOn g T :=
  let ⟨u, hc, hu⟩ := h
  ⟨u, hc.mono hTS, hu.mono hTS⟩

/-- Having a continuous logarithm depends only on the values on the set. -/
theorem HasContinuousLogOn.congr (h : HasContinuousLogOn g S) (hg : EqOn g g' S) :
    HasContinuousLogOn g' S :=
  let ⟨u, hc, hu⟩ := h
  ⟨u, hc, hu.trans hg⟩

/-- A nonzero constant has a continuous logarithm, namely the constant principal logarithm. -/
theorem hasContinuousLogOn_const {c : ℂ} (hc : c ≠ 0) : HasContinuousLogOn (fun _ : X => c) S :=
  ⟨fun _ => Complex.log c, continuousOn_const, fun _ _ => Complex.exp_log hc⟩

/-- **Logarithms add under multiplication.** -/
theorem HasContinuousLogOn.mul (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g' S) :
    HasContinuousLogOn (fun x => g x * g' x) S := by
  obtain ⟨u, hc, hu⟩ := h
  obtain ⟨u', hc', hu'⟩ := h'
  exact ⟨fun x => u x + u' x, hc.add hc', fun x hx => by
    simp only [Complex.exp_add, hu hx, hu' hx]⟩

/-- **Logarithms negate under inversion.** -/
theorem HasContinuousLogOn.inv (h : HasContinuousLogOn g S) :
    HasContinuousLogOn (fun x => (g x)⁻¹) S := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨fun x => -u x, hc.neg, fun x hx => by simp only [Complex.exp_neg, hu hx]⟩

/-- **A function landing in the slit plane has the principal logarithm.** This is the only source
of logarithms that does not come from another logarithm, and everything below is built on it. -/
theorem hasContinuousLogOn_of_mapsTo_slitPlane (hg : ContinuousOn g S)
    (hS : ∀ x ∈ S, g x ∈ Complex.slitPlane) : HasContinuousLogOn g S :=
  ⟨fun x => Complex.log (g x), hg.clog hS, fun _ hx =>
    Complex.exp_log (Complex.slitPlane_ne_zero (hS _ hx))⟩

/-- **A preconnected set of logarithms of `1` is a single point.** Every such logarithm is an
integer multiple of `2 * π * I`, and two distinct multiples are at distance at least `2 * π`, so
`Complex.exp ⁻¹' {1}` is a discrete subset of `ℂ`; a preconnected set inside it is therefore a
single point, by `IsPreconnected.constant_of_mapsTo` applied to the identity. -/
theorem eq_of_isPreconnected_of_forall_exp_eq_one {P : Set ℂ} (hP : IsPreconnected P)
    (h : ∀ w ∈ P, Complex.exp w = 1) {w₁ w₂ : ℂ} (h₁ : w₁ ∈ P) (h₂ : w₂ ∈ P) : w₁ = w₂ := by
  -- the fibre of `1` is discrete: two of its points differ by an integer multiple of `2 * π * I`,
  -- so the ball of radius `π` about one of them meets it only there
  have hdisc : IsDiscrete (Complex.exp ⁻¹' {1}) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy => ⟨ball y π, isOpen_ball, ?_⟩
    have hy1 : Complex.exp y = 1 := Set.mem_singleton_iff.mp hy
    refine subset_antisymm (fun z hz => ?_) ?_
    · have hz1 : Complex.exp z = 1 := hz.2
      have hsub : Complex.exp (z - y) = 1 := by rw [Complex.exp_sub, hz1, hy1, div_one]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hsub
      have hlt : ‖z - y‖ < π := by
        rw [← dist_eq_norm]
        exact mem_ball.mp hz.1
      have him : |(z - y).im| ≤ ‖z - y‖ := Complex.abs_im_le_norm _
      have hval : (z - y).im = 2 * π * n := by
        rw [hn]
        simp [mul_comm]
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
        rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at him
        nlinarith [Real.pi_pos]
      have hzy : z - y = 0 := by rw [hn, hn0]; simp
      simpa [sub_eq_zero] using hzy
    · rintro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨mem_ball_self Real.pi_pos, hy⟩
  exact hP.constant_of_mapsTo hdisc continuousOn_id (fun w hw => h w hw) h₁ h₂

/-- Two logarithms of `g` on `S` and on `T` with preconnected overlap combine into one function that
is a logarithm of `g` on `S ∪ T` and is continuous on each of the two pieces. Two logarithms of `g`
differ, on the overlap, by a logarithm of `1`; that difference is constant there by
`TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one`, so shifting one logarithm by the constant
makes the two agree on `S ∩ T`. -/
private theorem HasContinuousLogOn.exists_continuousOn_continuousOn
    (hST : IsPreconnected (S ∩ T)) (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g T) :
    ∃ L : X → ℂ, ContinuousOn L S ∧ ContinuousOn L T ∧
      ∀ x ∈ S ∪ T, Complex.exp (L x) = g x := by
  classical
  obtain ⟨u, hu, hue⟩ := h
  obtain ⟨v, hv, hve⟩ := h'
  -- on the overlap the two logarithms differ by a logarithm of `1`
  have hdiff : ∀ x ∈ S ∩ T, Complex.exp (u x - v x) = 1 := by
    rintro x ⟨hxS, hxT⟩
    have h₁ : Complex.exp (u x) = g x := hue hxS
    have h₂ : Complex.exp (v x) = g x := hve hxT
    rw [Complex.exp_sub, h₁, h₂, div_self]
    rw [← h₂]
    exact Complex.exp_ne_zero _
  -- and that difference is a single constant
  obtain ⟨c, hc, hc1⟩ :
      ∃ c : ℂ, (∀ x ∈ S ∩ T, u x - v x = c) ∧ Complex.exp c = 1 := by
    rcases (S ∩ T).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => absurd hx (by simp [hempty]), Complex.exp_zero⟩
    refine ⟨u x₀ - v x₀, fun x hx => ?_, hdiff x₀ hx₀⟩
    refine eq_of_isPreconnected_of_forall_exp_eq_one
      (hST.image _ ((hu.mono inter_subset_left).sub (hv.mono inter_subset_right)))
      ?_ (mem_image_of_mem _ hx) (mem_image_of_mem _ hx₀)
    rintro w ⟨y, hy, rfl⟩
    exact hdiff y hy
  refine ⟨S.piecewise u fun x => v x + c, ?_, ?_, fun x hx => ?_⟩
  · exact hu.congr fun x hx => S.piecewise_eq_of_mem _ _ hx
  · have hvc : ContinuousOn (fun x => v x + c) T := hv.add continuousOn_const
    refine hvc.congr fun x hx => ?_
    by_cases hxS : x ∈ S
    · rw [S.piecewise_eq_of_mem _ _ hxS]
      have := hc x ⟨hxS, hx⟩
      linear_combination this
    · exact S.piecewise_eq_of_notMem _ _ hxS
  · rcases hx with hx | hx
    · rw [S.piecewise_eq_of_mem _ _ hx]
      exact hue hx
    · by_cases hxS : x ∈ S
      · rw [S.piecewise_eq_of_mem _ _ hxS]
        exact hue hxS
      · rw [S.piecewise_eq_of_notMem _ _ hxS, Complex.exp_add, hc1, mul_one]
        exact hve hx

/-- **Continuous logarithms glue along a preconnected overlap.** Two logarithms of `g` differ, on
the overlap, by a logarithm of `1`; that difference is constant there by
`TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one`, so shifting one logarithm by the constant
makes the two agree on `S ∩ T` and define a single function, continuous on the union because both
pieces are closed.

The overlap is only asked to be preconnected, so the disjoint case is allowed: there the two
logarithms are glued unchanged. The same holds for two open pieces,
`TauCeti.HasContinuousLogOn.union_of_isOpen`. -/
theorem HasContinuousLogOn.union (hS : IsClosed S) (hT : IsClosed T)
    (hST : IsPreconnected (S ∩ T)) (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g T) :
    HasContinuousLogOn g (S ∪ T) := by
  obtain ⟨L, hLS, hLT, hL⟩ := h.exists_continuousOn_continuousOn hST h'
  exact hasContinuousLogOn_iff.mpr ⟨L, hLS.union_of_isClosed hLT hS hT, hL⟩

variable {K : Set ℂ} {a b w w' : ℂ}

/-- **The Borsuk map of two points nearer each other than the set has a logarithm there.** If every
`z ∈ K` is further from `w'` than `w` is, then `(z - w) / (z - w') = 1 + (w' - w) / (z - w')` lies
within distance `1` of `1`, hence in the slit plane, where the principal logarithm is available. -/
theorem hasContinuousLogOn_sub_div_sub_of_norm_lt (h : ∀ z ∈ K, ‖w - w'‖ < ‖z - w'‖) :
    HasContinuousLogOn (fun z => (z - w) / (z - w')) K := by
  have hne : ∀ z ∈ K, z - w' ≠ 0 := by
    intro z hz h0
    have := h z hz
    rw [h0, norm_zero] at this
    exact absurd this (not_lt.mpr (norm_nonneg _))
  refine hasContinuousLogOn_of_mapsTo_slitPlane
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) hne)
    fun z hz => ?_
  have hz' : z - w' ≠ 0 := hne z hz
  have hpos : 0 < ‖z - w'‖ := norm_pos_iff.mpr hz'
  have hrw : (z - w) / (z - w') = 1 + (w' - w) / (z - w') := by
    field_simp
    ring
  rw [hrw]
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_div, div_lt_one hpos, norm_sub_rev]
  exact h z hz

/-- **The Borsuk-map criterion, sufficient direction.** If `b` lies in the connected component of
`a` in the complement of a closed set `K`, then the Borsuk map `z ↦ (z - a) / (z - b)` has a
continuous logarithm on `K`.

Contrapositively: if a closed set `K` carries no continuous logarithm of the Borsuk map of `a` and
`b`, then `b ∉ connectedComponentIn Kᶜ a`; for `a`, `b` outside `K` that says the two points lie in
different components of `Kᶜ`, and otherwise one of them lies in `K` itself. -/
theorem hasContinuousLogOn_sub_div_sub (hK : IsClosed K) (hb : b ∈ connectedComponentIn Kᶜ a) :
    HasContinuousLogOn (fun z => (z - a) / (z - b)) K := by
  have ha : a ∈ Kᶜ := connectedComponentIn_nonempty_iff.mp ⟨b, hb⟩
  -- displacing the second point preserves the existence of a logarithm
  have step (w w' : ℂ) (hlt : ∀ z ∈ K, ‖w - w'‖ < ‖z - w'‖)
      (hlog : HasContinuousLogOn (fun z => (z - a) / (z - w)) K) :
      HasContinuousLogOn (fun z => (z - a) / (z - w')) K := by
    refine (hlog.mul (hasContinuousLogOn_sub_div_sub_of_norm_lt hlt)).congr fun z hz => ?_
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ (hlt _ hz))
    have hzw' : z - w' ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hlt z hz))
    field_simp
  -- the existence of a logarithm is locally constant in the second point, on the component
  refine (isPreconnected_connectedComponentIn.induction₂'
    (fun w w' => HasContinuousLogOn (fun z => (z - a) / (z - w)) K ↔
      HasContinuousLogOn (fun z => (z - a) / (z - w')) K) (fun w hw => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) (mem_connectedComponentIn ha) hb).mp
    ((hasContinuousLogOn_const one_ne_zero).congr fun z hz => ?_)
  · -- displacing `w` by less than half its distance to `K` works in both directions
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.isOpen_iff.mp hK.isOpen_compl w (connectedComponentIn_subset _ _ hw)
    have hfar (z) (hz : z ∈ K) : ε ≤ ‖z - w‖ :=
      le_of_not_gt fun h => hsub (by rwa [Metric.mem_ball, dist_eq_norm]) hz
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w (half_pos hε))] with w' hw'
    rw [Metric.mem_ball, dist_eq_norm] at hw'
    have h1 (z) (hz : z ∈ K) : ‖w - w'‖ < ‖z - w'‖ := by
      linarith [hfar z hz, norm_sub_le_norm_sub_add_norm_sub z w' w, norm_sub_rev w w']
    have h2 (z) (hz : z ∈ K) : ‖w' - w‖ < ‖z - w‖ := by linarith [hfar z hz]
    exact ⟨⟨step w w' h1, step w' w h2⟩, step w' w h2, step w w' h1⟩
  · have : z - a ≠ 0 := sub_ne_zero.mpr fun hzeq => ha (hzeq ▸ hz)
    simp [div_self this]

end TauCeti

end
