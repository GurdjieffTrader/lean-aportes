/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Normed.Operator.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Normed/Operator/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.LinearAlgebra.Pi

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open scoped Topology
open Filter

namespace LinearMap

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜₂] [AddCommGroup E]
  [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

end LinearMap

namespace AddMonoidHomClass

variable {G X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [FunLike G X Y]
  [AddMonoidHomClass G X Y]

end AddMonoidHomClass

namespace ContinuousLinearMap

/-- The extended operator norm is continuous for the operator topology. This instance also
fixes the standard extended norm when forming integrability statements for iterated operators. -/
noncomputable instance instContinuousENorm {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] : ContinuousENorm (E →SL[σ] F) :=
  (@SeminormedAddGroup.toESeminormedAddMonoid (E →SL[σ] F) inferInstance).toContinuousENorm

section Semilinear

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

end Semilinear

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

end Inverse

section Young

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [SeminormedAddCommGroup Z]
  [NormedSpace 𝕜 Z]

end Young

section SmulRight

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]

end SmulRight

section Net

variable {𝕜 V F : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

end Net

section MetricQuotient

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

end MetricQuotient

end ContinuousLinearMap

end

namespace ContinuousLinearMap

end ContinuousLinearMap

public section

/-- A nonzero functional on a finite real product is nonzero on some coordinate vector. -/
theorem ContinuousLinearMap.exists_apply_single_ne_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    (α : (ι → ℝ) →L[ℝ] ℝ) (hα : α ≠ 0) : ∃ i : ι, α (Pi.single i (1 : ℝ)) ≠ 0 := by
  let := Fintype.ofFinite ι
  by_contra h
  push Not at h
  refine hα (ContinuousLinearMap.ext fun v => ?_)
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp [map_sum, h]

/-- A coordinate bound for a functional on a finite real product bounds its value on every
vector, using the cardinality of the index set and the product norm. -/
theorem ContinuousLinearMap.abs_apply_le_card_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) {M : ℝ}
    (h : ∀ j, |L (Pi.single j (1 : ℝ))| ≤ M) :
    |L v| ≤ Fintype.card ι * ‖v‖ * M := by
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
    funext m
    simp [Finset.sum_apply, Pi.single_apply]
  calc |L v| = |∑ j : ι, v j * L (Pi.single j (1 : ℝ))| := by
        conv_lhs => rw [hv]
        simp [map_sum, smul_eq_mul]
    _ ≤ ∑ j : ι, |v j * L (Pi.single j (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, ‖v‖ * M := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (h j)
          (abs_nonneg _) (norm_nonneg _)
    _ = Fintype.card ι * ‖v‖ * M := by simp [Finset.sum_const, mul_assoc]

/-- Replacing one coordinate by a linear functional is injective when its coefficient at
that coordinate is nonzero. -/
theorem ContinuousLinearMap.pi_update_injective {ι : Type*} [DecidableEq ι]
    (α : (ι → ℝ) →L[ℝ] ℝ) (i : ι) (hα : α (Pi.single i (1 : ℝ)) ≠ 0) :
    Function.Injective (ContinuousLinearMap.pi fun m : ι ↦
      if m = i then α else ContinuousLinearMap.proj m) := by
  intro v₁ v₂ hv
  rw [← sub_eq_zero]
  set v : ι → ℝ := v₁ - v₂ with hvdef
  have h0 : (ContinuousLinearMap.pi fun m : ι =>
      if m = i then α else ContinuousLinearMap.proj m) v = 0 := by
    rw [hvdef, map_sub, hv, sub_self]
  have hoff : ∀ m, m ≠ i → v m = 0 := by
    intro m hm
    have := congrFun h0 m
    simpa [ContinuousLinearMap.pi_apply, hm] using this
  have hsingle : v = v i • Pi.single i (1 : ℝ) := by
    funext m
    rcases eq_or_ne m i with rfl | hm
    · simp
    · simp [hoff m hm, hm]
  have hαv : α v = 0 := by
    have := congrFun h0 i
    simpa [ContinuousLinearMap.pi_apply] using this
  rw [hsingle, map_smul, smul_eq_mul] at hαv
  have hvi : v i = 0 := by
    rcases mul_eq_zero.mp hαv with h | h
    · exact h
    · exact absurd h hα
  rw [hsingle, hvi, zero_smul]

/-- Replacing one coordinate by a functional with a nonzero coefficient at that coordinate
is a continuous linear equivalence. -/
theorem ContinuousLinearMap.exists_pi_update_equiv {ι : Type*} [Finite ι] [DecidableEq ι]
    (α : (ι → ℝ) →L[ℝ] ℝ) (i : ι) (hα : α (Pi.single i (1 : ℝ)) ≠ 0) :
    ∃ e : (ι → ℝ) ≃L[ℝ] (ι → ℝ),
      (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) =
        ContinuousLinearMap.pi fun m : ι ↦ if m = i then α else ContinuousLinearMap.proj m := by
  refine ⟨(LinearEquiv.ofInjectiveEndo _ (α.pi_update_injective i hα)).toContinuousLinearEquiv, ?_⟩
  ext v m
  rfl

namespace TauCeti

section

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

end

section

open Filter Topology

variable {𝕜 α E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace α] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {Φ : α → E →L[𝕜] E} {σ : α → E} {a : α}

end

section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

end

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

end ContinuousLinearMap

end
