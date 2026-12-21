/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Normed.Operator.Surjective` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Normed/Operator/Surjective.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function

namespace TauCeti

section ContractingPerturbation

variable {M F : Type*} [NormedAddCommGroup M] [CompleteSpace M] [FunLike F M M]
  [AddMonoidHomClass F M M]

/-- On a complete normed group, an additive endomorphism `v` with `‖x - v x‖ ≤ c * ‖x‖` for some
`c < 1` is surjective: `v s = y` for the fixed point `s` of the contraction `x ↦ x - v x + y`.
This applies in particular to linear and continuous linear endomorphisms over any ring. -/
theorem surjective_of_norm_sub_apply_le {v : F} {c : ℝ} (hc : c < 1)
    (h : ∀ x, ‖x - v x‖ ≤ c * ‖x‖) : Surjective v := by
  intro y
  have hf : ContractingWith (Real.toNNReal c) (fun x ↦ x - v x + y) :=
    ⟨Real.toNNReal_lt_one.mpr hc, LipschitzWith.of_dist_le' fun x z ↦ by
      simpa [dist_eq_norm, map_sub, sub_sub_sub_comm] using h (x - z)⟩
  have hs : _ - _ + y = _ := hf.fixedPoint_isFixedPt
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj] at hs
  exact ⟨_, hs.symm⟩

end ContractingPerturbation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Surjectivity onto a finite-dimensional space is an open condition on continuous linear
maps. -/
theorem isOpen_setOf_surjective : IsOpen {A : E →L[𝕜] F | Surjective A} := by
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  rw [Metric.isOpen_iff]
  rintro A (hA : Surjective A)
  obtain ⟨R, hAR⟩ := A.exists_rightInverse_of_surjective (A.range_eq_top_of_surjective hA)
  have hAR (y : F) : A (R y) = y := by simpa using DFunLike.congr_fun hAR y
  refine ⟨(‖R‖ + 1)⁻¹, by positivity, fun B hB ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hB
  have hlt : ‖B - A‖ * ‖R‖ < 1 := calc
    ‖B - A‖ * ‖R‖ ≤ ‖B - A‖ * (‖R‖ + 1) := by gcongr; linarith
    _ < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) := by gcongr
    _ = 1 := inv_mul_cancel₀ (by positivity)
  -- Since `A ∘ R = id`, the endomorphism `B ∘ R` of `F` is within `‖B - A‖ * ‖R‖ < 1` of the
  -- identity, hence onto.
  have hBR : Surjective (B.comp R) := surjective_of_norm_sub_apply_le hlt fun y ↦ calc
    ‖y - B.comp R y‖ = ‖(B - A) (R y)‖ := by
      rw [norm_sub_rev, ContinuousLinearMap.comp_apply, sub_apply, hAR]
    _ ≤ ‖B - A‖ * (‖R‖ * ‖y‖) := (B - A).le_opNorm_of_le (R.le_opNorm y)
    _ = ‖B - A‖ * ‖R‖ * ‖y‖ := (mul_assoc _ _ _).symm
  rw [ContinuousLinearMap.coe_comp] at hBR
  exact hBR.of_comp

end TauCeti

namespace LinearMap

variable {R D Y : Type*} [Semiring R] [AddCommGroup D] [Module R D]
  [NormedAddCommGroup Y] [Module R Y] [CompleteSpace Y]

end LinearMap

namespace ContinuousLinearMap

open Set

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end ContinuousLinearMap
