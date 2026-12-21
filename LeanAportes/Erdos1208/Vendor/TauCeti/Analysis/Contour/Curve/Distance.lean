/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Curve.Distance` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Curve/Distance.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Set

namespace TauCeti.Contour

variable {E : Type*}

section Normed

variable [NormedAddCommGroup E]

/-- **Uniform positive distance from an avoided point to a curve.** If `γ` is continuous on the
interval with endpoints `a`, `b` and avoids `w` there, then there is `ρ > 0` with `ρ ≤ ‖γ t - w‖`
for every `t ∈ Set.uIcc a b` (one may take `ρ = Metric.infDist w (γ '' Set.uIcc a b)`). Stated on
the oriented interval `Set.uIcc a b`, matching the winding-number API. -/
theorem exists_curve_dist_lower_bound {γ : ℝ → E} {w : E} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (h_avoid : ∀ t ∈ uIcc a b, γ t ≠ w) :
    ∃ ρ > 0, ∀ t ∈ uIcc a b, ρ ≤ ‖γ t - w‖ := by
  have h_image_compact : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hγ
  have h_image_nonempty : (γ '' uIcc a b).Nonempty := ⟨γ a, mem_image_of_mem _ left_mem_uIcc⟩
  have h_w_not_mem : w ∉ γ '' uIcc a b := fun ⟨t, ht, heq⟩ ↦ h_avoid t ht heq
  refine ⟨Metric.infDist w (γ '' uIcc a b),
    (h_image_compact.isClosed.notMem_iff_infDist_pos h_image_nonempty).mp h_w_not_mem,
    fun t ht ↦ ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact Metric.infDist_le_dist_of_mem (mem_image_of_mem γ ht)

/-- **Uniform distance to the curve on a neighbourhood of an avoided point.** If `γ` is continuous
on the interval with endpoints `a`, `b` and avoids `w₀` there, then there is a radius `ε > 0` such
that every `w` within `ε` of `w₀` stays at distance at least `ε` from the whole curve: for all
`t ∈ Set.uIcc a b`, `ε ≤ ‖γ t - w‖`. Stated on the oriented interval `Set.uIcc a b`. -/
theorem exists_ball_dist_curve_lower_bound {γ : ℝ → E} {w₀ : E} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (h_avoid : ∀ t ∈ uIcc a b, γ t ≠ w₀) :
    ∃ ε > 0, ∀ w ∈ Metric.ball w₀ ε, ∀ t ∈ uIcc a b, ε ≤ ‖γ t - w‖ := by
  obtain ⟨ρ, hρ_pos, h_dist_lb⟩ := exists_curve_dist_lower_bound hγ h_avoid
  refine ⟨ρ / 2, half_pos hρ_pos, fun w hw t ht ↦ ?_⟩
  have h := h_dist_lb t ht
  rw [Metric.mem_ball] at hw
  rw [← dist_eq_norm] at h ⊢
  linarith [dist_triangle (γ t) w w₀]

end Normed

/-- **An open set containing a curve contains a point off the curve.** If `γ` is continuous on the
interval with endpoints `a`, `b` and maps it into an open set `Ω` of a preconnected, noncompact
Hausdorff space, then some `w₀ ∈ Ω` is not on the curve. In the complex plane this supplies the
base point off the curve that Dixon's proof of the homology Cauchy theorem requires. -/
theorem exists_mem_off_curve [TopologicalSpace E] [T2Space E] [PreconnectedSpace E]
    [NoncompactSpace E] {γ : ℝ → E} {Ω : Set E} {a b : ℝ} (hΩ : IsOpen Ω)
    (hγ : ContinuousOn γ (uIcc a b)) (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) :
    ∃ w₀ ∈ Ω, ∀ t ∈ uIcc a b, γ t ≠ w₀ := by
  by_contra! hcon
  have hcompact : IsCompact Ω := by
    rw [← (image_subset_iff.mpr hγΩ).antisymm hcon]
    exact isCompact_uIcc.image_of_continuousOn hγ
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hcompact.isClosed, hΩ⟩ ⟨γ a, hγΩ a left_mem_uIcc⟩
  exact noncompact_univ E (huniv ▸ hcompact)

end TauCeti.Contour
