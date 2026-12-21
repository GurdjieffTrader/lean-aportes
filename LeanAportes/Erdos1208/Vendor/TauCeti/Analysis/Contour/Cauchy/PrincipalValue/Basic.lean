/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Cauchy/PrincipalValue/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
 -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Compact
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Curve.Distance

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open Filter Topology

namespace TauCeti.Contour

/-- The **Cauchy principal value at `z₀`** of the contour integral `∮_γ f` exists with value `L`:
the truncated integrand along `γ` over `[a, b]`, excluding the symmetric `ε`-ball about `z₀`, is
eventually `IntervalIntegrable`, and its integral tends to `L` as `ε → 0⁺`. The integrability clause
prevents the `Tendsto` clause from being met vacuously through the convention that a Bochner
integral of a non-integrable function is `0`. Primary API predicate (raw `γ : ℝ → ℂ`, `[a, b]`). -/
def HasCauchyPVAt (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) (z₀ : ℂ) (L : ℂ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) MeasureTheory.volume a b) ∧
    Tendsto (fun ε ↦ ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0)
      (𝓝[>] 0) (𝓝 L)

/-- The **Cauchy principal value at `z₀`** of `∮_γ f`, excluding the symmetric `ε`-ball about `z₀`.
`limUnder`-based; returns junk when the limit does not exist, so use `HasCauchyPVAt` for the
predicate and `HasCauchyPVAt.cauchyPVAt_eq` to read the value off it. -/
def cauchyPVAt (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0

/-- The Cauchy principal value at `z₀` exists: shorthand for `∃ L, HasCauchyPVAt γ a b f z₀ L`. -/
def CauchyPVExistsAt (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ L : ℂ, HasCauchyPVAt γ a b f z₀ L

/-- Constructor for `HasCauchyPVAt` from its two clauses — eventual integrability of the excised
integrand and convergence of the excised integrals — without unfolding the definition. -/
theorem HasCauchyPVAt.intro {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {L : ℂ}
    (hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) MeasureTheory.volume a b)
    (htendsto : Tendsto
      (fun ε ↦ ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) (𝓝[>] 0) (𝓝 L)) :
    HasCauchyPVAt γ a b f z₀ L :=
  ⟨hint, htendsto⟩

/-- Where the curve keeps distance `≥ m > 0` from `z₀`, every small enough truncation leaves the
integrand untouched, so the excised integrals are eventually the plain integral. -/
private theorem integral_excise_eventuallyEq {γ : ℝ → ℂ} {z₀ : ℂ} {f : ℂ → ℂ} {a b m : ℝ}
    (hm_pos : 0 < m) (h_far : ∀ t ∈ Set.uIcc a b, m ≤ ‖γ t - z₀‖) :
    (fun ε : ℝ => ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0)
      =ᶠ[𝓝[>] (0 : ℝ)] fun _ => ∫ t in a..b, f (γ t) * deriv γ t := by
  filter_upwards [Ioo_mem_nhdsGT hm_pos] with ε hε
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [ite_eq_left (lt_of_lt_of_le hε.2 (h_far t ht))]

/-- **Away from the pole the principal value is the ordinary integral.** On an interval where the
curve keeps distance `≥ m > 0` from `z₀`, every small enough truncation leaves the integrand
untouched, so the principal value at `z₀` is the plain integral. Continuity of the curve is not
needed — the distance bound and the eventual integrability carry both clauses. The endpoints
are not assumed ordered; the bound is stated on `uIcc a b`. -/
theorem HasCauchyPVAt.of_dist_lower_bound {γ : ℝ → ℂ} {z₀ : ℂ} {f : ℂ → ℂ}
    {a b m : ℝ} (hm_pos : 0 < m) (h_far : ∀ t ∈ Set.uIcc a b, m ≤ ‖γ t - z₀‖)
    (h_int_tr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) MeasureTheory.volume a b) :
    HasCauchyPVAt γ a b f z₀ (∫ t in a..b, f (γ t) * deriv γ t) :=
  HasCauchyPVAt.intro h_int_tr
    (Tendsto.congr' (integral_excise_eventuallyEq hm_pos h_far).symm tendsto_const_nhds)

/-- The convergence clause of `HasCauchyPVAt`: the excised integrals tend to the value. -/
theorem HasCauchyPVAt.tendsto {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {L : ℂ}
    (h : HasCauchyPVAt γ a b f z₀ L) :
    Tendsto (fun ε ↦ ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0)
      (𝓝[>] 0) (𝓝 L) :=
  h.2

/-- The integrability clause of `HasCauchyPVAt`: the excised integrand is eventually integrable. -/
theorem HasCauchyPVAt.eventually_intervalIntegrable {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    {L : ℂ} (h : HasCauchyPVAt γ a b f z₀ L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) MeasureTheory.volume a b :=
  h.1

/-- If `HasCauchyPVAt γ a b f z₀ L`, then `cauchyPVAt γ a b f z₀ = L`: the value function reads off
the limit whenever it exists. -/
theorem HasCauchyPVAt.cauchyPVAt_eq {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {L : ℂ}
    (h : HasCauchyPVAt γ a b f z₀ L) : cauchyPVAt γ a b f z₀ = L :=
  h.2.limUnder_eq

/-- If the principal value exists, it holds at the canonical value `cauchyPVAt`. This recovers a
`HasCauchyPVAt` statement from mere existence, as the winding-number value definition needs. -/
theorem CauchyPVExistsAt.hasCauchyPVAt_cauchyPVAt {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h : CauchyPVExistsAt γ a b f z₀) :
    HasCauchyPVAt γ a b f z₀ (cauchyPVAt γ a b f z₀) := by
  obtain ⟨_, hL⟩ := h
  rwa [hL.cauchyPVAt_eq]

/-- Value form of `HasCauchyPVAt.congr_along_curve`: the raw `cauchyPVAt` value only depends on
the integrand along `γ` on the open interval between `a` and `b`. -/
theorem cauchyPVAt_congr_along_curve {γ : ℝ → ℂ} {a b : ℝ} {f g : ℂ → ℂ} {z₀ : ℂ}
    (h_eq : ∀ t ∈ Set.uIoo a b, f (γ t) = g (γ t)) :
    cauchyPVAt γ a b f z₀ = cauchyPVAt γ a b g z₀ := by
  unfold cauchyPVAt
  congr 1
  ext ε
  refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
  simp only [h_eq t ht]

/-- Two curves agreeing on the open interval between `a` and `b` have equal `ε`-truncated
integrands there: an open set is a neighbourhood of each of its points, so the derivatives agree
there too (`Set.EqOn.deriv`). -/
private theorem truncated_integrand_eqOn_uIoo {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h_eq : Set.EqOn γ₁ γ₂ (Set.uIoo a b)) (ε : ℝ) :
    Set.EqOn (fun t => if ‖γ₁ t - z₀‖ > ε then f (γ₁ t) * deriv γ₁ t else 0)
      (fun t => if ‖γ₂ t - z₀‖ > ε then f (γ₂ t) * deriv γ₂ t else 0) (Set.uIoo a b) :=
  fun _ ht => by simp only [h_eq ht, h_eq.deriv isOpen_Ioo ht]

/-- Value form of `HasCauchyPVAt.congr_curve`. -/
theorem cauchyPVAt_congr_curve {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h_eq : Set.EqOn γ₁ γ₂ (Set.uIoo a b)) :
    cauchyPVAt γ₁ a b f z₀ = cauchyPVAt γ₂ a b f z₀ := by
  unfold cauchyPVAt
  congr 1
  ext ε
  exact intervalIntegral.integral_congr_uIoo (truncated_integrand_eqOn_uIoo h_eq ε)

/-- **Avoidance.** If `γ` stays away from `z₀` throughout `[a, b]` and the ordinary contour
integrand is integrable there, the symmetric excision is eventually inert, so the principal value
exists and equals the ordinary contour integral. -/
theorem HasCauchyPVAt.of_avoidance {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h_cont : ContinuousOn γ (Set.uIcc a b)) (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ z₀)
    (hf_int : IntervalIntegrable (fun t => f (γ t) * deriv γ t) MeasureTheory.volume a b) :
    HasCauchyPVAt γ a b f z₀ (∫ t in a..b, f (γ t) * deriv γ t) := by
  obtain ⟨m, hm, hfar⟩ := exists_curve_dist_lower_bound h_cont h_avoid
  refine .of_dist_lower_bound hm hfar ?_
  filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
  refine (intervalIntegrable_congr fun t ht => ?_).mpr hf_int
  exact ite_eq_left (hε.2.trans_le (hfar t (Set.uIoc_subset_uIcc ht)))

/-- **Concatenation.** The principal values along adjacent subcurves `[a, b]` and `[b, c]` add to
the principal value along `[a, c]`. The integrability of the excised integrand across `[a, c]` and
the additivity of the integral both follow from the two given principal values, so no ordering or
separate integrability hypothesis is needed. -/
theorem HasCauchyPVAt.concat {γ : ℝ → ℂ} {a b c : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {L₁ L₂ : ℂ}
    (h_ab : HasCauchyPVAt γ a b f z₀ L₁) (h_bc : HasCauchyPVAt γ b c f z₀ L₂) :
    HasCauchyPVAt γ a c f z₀ (L₁ + L₂) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h_ab.1, h_bc.1] with ε hab_int hbc_int
    exact hab_int.trans hbc_int
  · refine Filter.Tendsto.congr' ?_ (h_ab.2.add h_bc.2)
    filter_upwards [h_ab.1, h_bc.1] with ε hab_int hbc_int
    exact intervalIntegral.integral_add_adjacent_intervals hab_int hbc_int

/-- Existence form of `HasCauchyPVAt.of_avoidance`. -/
theorem cauchyPVExistsAt_of_avoidance {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h_cont : ContinuousOn γ (Set.uIcc a b)) (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ z₀)
    (hf_int : IntervalIntegrable (fun t => f (γ t) * deriv γ t) MeasureTheory.volume a b) :
    CauchyPVExistsAt γ a b f z₀ :=
  ⟨_, HasCauchyPVAt.of_avoidance h_cont h_avoid hf_int⟩

/-- Value form of `HasCauchyPVAt.translate`: simultaneous translation preserves the single-point
Cauchy principal value. -/
theorem cauchyPVAt_translate {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} (c : ℂ) :
    cauchyPVAt (fun t => γ t + c) a b (fun z => f (z - c)) (z₀ + c)
      = cauchyPVAt γ a b f z₀ := by
  simp [cauchyPVAt]

/-- Pointwise identity behind the scaling lemmas: multiplying the curve and excision point by a
nonzero `c` and rescaling the integrand by `z ↦ c⁻¹ * f (c⁻¹ * z)` turns the scaled truncated
integrand at radius `ε` into the original truncated integrand at radius `ε / ‖c‖`. The rescaling
factor `c⁻¹` cancels the derivative factor `c`, and the excision radius rescales by `‖c‖`. Shared by
`HasCauchyPVAt.const_mul_curve` and `cauchyPVAt_const_mul_curve`. -/
private theorem truncated_const_mul_curve_eq {γ : ℝ → ℂ} {f : ℂ → ℂ} {z₀ c : ℂ} (hc : c ≠ 0)
    (ε t : ℝ) : (if ‖c * γ t - c * z₀‖ > ε then
        (fun z => c⁻¹ * f (c⁻¹ * z)) (c * γ t) * deriv (fun t => c * γ t) t else 0)
      = if ‖γ t - z₀‖ > ε / ‖c‖ then f (γ t) * deriv γ t else 0 := by
  have hiff : ‖c * γ t - c * z₀‖ > ε ↔ ‖γ t - z₀‖ > ε / ‖c‖ := by
    rw [← mul_sub, norm_mul, gt_iff_lt, gt_iff_lt, div_lt_iff₀' (norm_pos_iff.mpr hc)]
  simp only [hiff, deriv_const_mul_field', inv_mul_cancel_left₀ hc]
  split_ifs <;> field_simp

/-- Value form of `HasCauchyPVAt.const_mul_curve`: simultaneous nonzero scaling of the curve and the
excision point preserves the raw single-point Cauchy principal *value*, with no existence
hypothesis. Scaling only reindexes the excision radius by the order-isomorphism `ε ↦ ε / ‖c‖`, which
fixes the filter `𝓝[>] 0`, so the underlying `limUnder` is unchanged even when it does not
converge. -/
theorem cauchyPVAt_const_mul_curve {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ c : ℂ} (hc : c ≠ 0) :
    cauchyPVAt (fun t => c * γ t) a b (fun z => c⁻¹ * f (c⁻¹ * z)) (c * z₀)
      = cauchyPVAt γ a b f z₀ := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hmap : map (fun ε : ℝ => ε / ‖c‖) (𝓝[>] 0) = 𝓝[>] 0 := by
    simpa [div_eq_inv_mul, Set.image_mul_left_Ioi (inv_pos.2 hpos)] using
      (Homeomorph.mulLeft₀ _ (inv_ne_zero hpos.ne')).isEmbedding.map_nhdsWithin_eq (Set.Ioi 0) 0
  unfold cauchyPVAt limUnder
  conv_rhs => rw [← hmap, map_map]
  congr 3 with ε
  exact intervalIntegral.integral_congr fun t _ => truncated_const_mul_curve_eq hc ε t

/-- Reversing the interval orientation negates a single-point Cauchy principal value. -/
theorem HasCauchyPVAt.symm {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ L : ℂ}
    (h : HasCauchyPVAt γ a b f z₀ L) :
    HasCauchyPVAt γ b a f z₀ (-L) := by
  refine HasCauchyPVAt.intro ?_ ?_
  · filter_upwards [h.eventually_intervalIntegrable] with ε hε
    exact hε.symm
  · refine Filter.Tendsto.congr (fun ε => ?_) h.tendsto.neg
    exact (intervalIntegral.integral_symm (f :=
      fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) a b).symm

end TauCeti.Contour

end
