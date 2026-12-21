/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.LinearAlgebra.Exact` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/LinearAlgebra/Exact.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Function.Exact

section ProdMapId

variable {R U V W Z : Type*} [Semiring R] [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
  [AddCommMonoid Z] [Module R U] [Module R V] [Module R W] [Module R Z]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W}

end ProdMapId

section Semiring

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

end Semiring

section TwoTermComplex

open LinearMap

variable {R : Type*} [Ring R] {K₀ K₁ C₀ C₁ : Type*} [AddCommGroup K₀] [Module R K₀]
  [AddCommGroup K₁] [Module R K₁] [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
  {α₀ : K₀ →ₗ[R] C₀} {δ : K₀ →ₗ[R] K₁} {d : C₀ →ₗ[R] C₁} {α₁ : K₁ →ₗ[R] C₁}

end TwoTermComplex

/-- In a short exact sequence `0 ⟶ M ⟶ N ⟶ P ⟶ 0` of vector spaces with `N` finite-dimensional,
`dim N = dim M + dim P`. -/
theorem finrank_eq_add {k M N P : Type*} [DivisionRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] [FiniteDimensional k N]
    {f : M →ₗ[k] N} {g : N →ₗ[k] P} (h : Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g) :
    Module.finrank k N = Module.finrank k M + Module.finrank k P := by
  rw [← g.finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 hg, finrank_top,
    h.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf, add_comm]

end Function.Exact

namespace Submodule

open LinearMap

end Submodule

namespace TauCeti

section ShortExact

open LinearMap

variable {R : Type*} [Ring R] {M₁ M M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
  {P₁ P₂ Q₂ : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  [AddCommGroup Q₂] [Module R Q₂]

end ShortExact

section AugmentedExact

open Module

variable {k : Type*} [DivisionRing k] {X : ℕ → Type*} {M : Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [AddCommGroup M] [Module k M]

end AugmentedExact

section LongExact

open Module

variable {k : Type*} [DivisionRing k] {A B C : ℕ → Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
  [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
  {f : ∀ n, A n →ₗ[k] B n} {g : ∀ n, B n →ₗ[k] C n} {δ : ∀ n, C (n + 1) →ₗ[k] A n}

end LongExact

end TauCeti

namespace LinearMap

section Ring

variable {R : Type*} [Ring R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

section KerCokerComp

variable (f : M →ₗ[R] N) (g : N →ₗ[R] P)

end KerCokerComp

end Ring

section DivisionRing

open Module

section ExactChain

variable {k : Type*} [DivisionRing k] {A B C D E : Type*}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]

end ExactChain

end DivisionRing

end LinearMap
