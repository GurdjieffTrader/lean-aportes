/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Category.ModuleCat.AB` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Category/ModuleCat/AB.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Category.ModuleCat.AB

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open CategoryTheory Limits

universe w w' v u

namespace TauCeti

/-- Filtered colimits of modules indexed by small categories are exact, with no restriction on
the universe of the coefficient ring. -/
instance moduleCat_ab5OfSize (R : Type u) [Ring R] [UnivLE.{w, v}] [UnivLE.{w', v}] :
    AB5OfSize.{w, w'} (ModuleCat.{v} R) where
  ofShape J _ _ := by
    have : AB5OfSize.{w, w'} AddCommGrpCat.{v} :=
      AB5OfSize_of_univLE.{w, w', v, v, v, v + 1} _
    exact HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

/-- Coproducts of modules are exact, with no restriction on the universe of the coefficient
ring. -/
instance moduleCat_ab4OfSize (R : Type u) [Ring R] : AB4OfSize.{v} (ModuleCat.{v} R) := by
  have : HasFiniteBiproducts (ModuleCat.{v} R) := Abelian.hasFiniteBiproducts
  exact AB4.of_AB5 _

/-- Products of modules indexed by a small type are exact, with no restriction on the universe
of the coefficient ring. -/
instance moduleCat_hasExactLimitsOfShape_discrete (R : Type u) [Ring R]
    (ι : Type w) [Small.{v} ι] [HasLimitsOfShape (Discrete ι) (ModuleCat.{v} R)] :
    HasExactLimitsOfShape (Discrete ι) (ModuleCat.{v} R) := by
  have : HasExactLimitsOfShape (Discrete ι) AddCommGrpCat.{v} :=
    HasExactLimitsOfShape.of_domain_equivalence _ (Discrete.equivalence (equivShrink.{v} ι)).symm
  have : PreservesLimitsOfShape (Discrete ι) (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
    preservesLimitsOfShape_of_equiv
      (Discrete.equivalence (equivShrink.{v} ι)).symm _
  have : PreservesFiniteColimits (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : ReflectsFiniteColimits (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
    { reflects := fun _ _ _ ↦ inferInstance }
  exact HasExactLimitsOfShape.domain_of_functor (C := ModuleCat.{v} R)
    (D := AddCommGrpCat.{v}) (Discrete ι) (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

end TauCeti
