/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Module.Projective.Semilinear` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Module/Projective/Semilinear.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Module.Projective

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Module

variable {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  {P : Type*} [AddCommMonoid P] [Module R P]
  {M N : Type*} [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]

/-- **The lifting property of a projective module, for semilinear maps.** If `P` is a projective
`R`-module and `F : M →ₗ[S] N` is surjective, then every `σ`-semilinear map `g : P → N` factors
as `F ∘ h` for a `σ`-semilinear map `h : P → M`. -/
theorem projective_lifting_property_semilinear [Module.Projective R P] (F : M →ₗ[S] N)
    (hF : Function.Surjective F) (g : P →ₛₗ[σ] N) : ∃ h : P →ₛₗ[σ] M, F.comp h = g := by
  -- Restrict the scalars of `M` and `N` along `σ`, so that `F` and `g` become `R`-linear.
  let : Module R M := Module.compHom M σ
  let : Module R N := Module.compHom N σ
  obtain ⟨h, hh⟩ := projective_lifting_property
    ({ F.toAddMonoidHom with map_smul' := fun r m ↦ F.map_smul (σ r) m } : M →ₗ[R] N)
    ({ g.toAddMonoidHom with map_smul' := g.map_smulₛₗ } : P →ₗ[R] N) hF
  exact ⟨{ h.toAddMonoidHom with map_smul' := h.map_smul },
    LinearMap.ext fun p ↦ LinearMap.congr_fun hh p⟩

end Module
