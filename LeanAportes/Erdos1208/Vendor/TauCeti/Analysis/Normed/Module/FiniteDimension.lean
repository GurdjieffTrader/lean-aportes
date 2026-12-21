/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Normed.Module.FiniteDimension` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Normed/Module/FiniteDimension.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In a one-dimensional real normed space, vectors of equal norm agree up to sign. -/
theorem eq_or_eq_neg_of_norm_eq_of_finrank_eq_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Module.finrank ℝ V = 1) {x y : V} (hn : ‖x‖ = ‖y‖) :
    x = y ∨ x = -y := by
  by_cases hy : y = 0
  · left
    simpa [hy] using hn
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h hy x
  have hc : |c| = 1 := by
    simpa [norm_smul, Real.norm_eq_abs, norm_ne_zero_iff.mpr hy] using hn
  rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp hc with hc | hc <;>
    simp [hc]

/-- A real normed space whose unit sphere is finite is finite-dimensional: the sphere spans the
space, since every nonzero vector is a multiple of a unit vector. -/
theorem finiteDimensional_of_finite_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Finite (Metric.sphere (0 : V) 1)) : FiniteDimensional ℝ V := by
  have hspan : Submodule.span ℝ (Metric.sphere (0 : V) 1) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [norm_smul, hx]))
  exact Module.finite_def.2 (hspan ▸ Submodule.fg_span (Set.toFinite _))

section Star

open scoped ComplexConjugate

variable {𝕜 E X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [StarRing 𝕜]
  [ContinuousStar 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace X]

end Star

end TauCeti

namespace Module.Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {Y : Type*} [TopologicalSpace Y] {ι : Type*} [Finite ι] {B : Y → Basis ι 𝕜 F}

end Module.Basis

namespace ContinuousLinearEquiv

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [DecidableEq ι]

end ContinuousLinearEquiv

namespace LinearMap

variable {K V : Type*} [DivisionRing K] [NormedAddCommGroup V] [Module K V] [FiniteDimensional K V]

end LinearMap

end
