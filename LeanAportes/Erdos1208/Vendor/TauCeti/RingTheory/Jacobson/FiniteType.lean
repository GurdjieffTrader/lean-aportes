/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Jacobson.FiniteType` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Jacobson/FiniteType.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.RingTheory.Jacobson.Ring

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Ideal

/-- Let `A → B` be a homomorphism of algebras over a Jacobson ring `R`, with `B` finitely generated
over `R`. Then every maximal ideal of `B` contracts to a maximal ideal of `A`. -/
theorem isMaximal_under_of_finiteType (R : Type*) {A B : Type*} [CommRing R]
    [IsJacobsonRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [Algebra.FiniteType R B] (q : Ideal B) [q.IsMaximal] :
    (q.under A).IsMaximal := by
  -- The field `B ⧸ q` is finite over `R` by Zariski's lemma, hence integral over `A`; so its zero
  -- ideal contracts to a maximal ideal of `A`, which is `q ∩ A`.
  let := Ideal.Quotient.field q
  have : Module.Finite R (B ⧸ q) := finite_of_finite_type_of_isJacobsonRing R (B ⧸ q)
  have : Module.Finite A (B ⧸ q) := .of_restrictScalars_finite R A (B ⧸ q)
  have hker : (⊥ : Ideal (B ⧸ q)).under A = q.under A := by
    ext a
    simp [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
  exact hker ▸ Ideal.IsMaximal.under A ⊥

end Ideal
