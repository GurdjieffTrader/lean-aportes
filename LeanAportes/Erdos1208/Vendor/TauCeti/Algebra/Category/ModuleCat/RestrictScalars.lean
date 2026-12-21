/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Category.ModuleCat.RestrictScalars` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Category/ModuleCat/RestrictScalars.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open CategoryTheory

universe v u u₁ u₂

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S]

namespace RingHom

end RingHom

namespace RingEquiv

end RingEquiv

namespace Function.Exact

end Function.Exact

namespace ModuleCat

section SemilinearMap

variable {R₀ : Type*} {S₁ : Type*} {S₂ : Type*} [Ring R₀] [Ring S₁] [Ring S₂]
  (f₁ : R₀ →+* S₁) (f₂ : R₀ →+* S₂) {σ : S₁ →+* S₂}
  {M₁ : ModuleCat.{v} S₁} {M₂ : ModuleCat.{u} S₂}
  (g : M₁ →ₛₗ[σ] M₂) (hσ : ∀ r, σ (f₁ r) = f₂ r)

end SemilinearMap

/-- Restriction of scalars preserves colimits of any shape that exist in `AddCommGrpCat.{v}`,
with no constraint between the ring universes and the module universe `v`. -/
instance preservesColimitsOfShape_restrictScalars
    {J : Type*} [Category* J] [Limits.HasColimitsOfShape J AddCommGrpCat.{v}] (f : R →+* S) :
    Limits.PreservesColimitsOfShape J (restrictScalars.{v} f) :=
  ⟨fun {_} ↦ inferInstance⟩

section Algebra

variable {R : Type u₁} {S : Type u₂} [CommRing R] [Ring S] [Algebra R S]

/-- For an `S`-module `M` whose `R`-module structure factors through `algebraMap R S`,
restricting the scalars of `M` along `algebraMap R S` gives back `M` as an `R`-module. -/
noncomputable def restrictScalarsAlgebraMapIso (M : Type v) [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] :
    (restrictScalars.{v} (algebraMap R S)).obj (of S M) ≅ of R M where
  -- Both carriers are `M` by definition, so each map is the identity function. The `show`s fix
  -- which carrier an element is viewed in: as an element of `M` it has the `S`-module structure
  -- needed by `algebraMap_smul`, while as an element of the restricted module it only has the
  -- restricted `R`-action. Without them, instance synthesis and `rw` see the wrong carrier.
  hom := ConcreteCategory.ofHom
    { toFun := fun m ↦ (show M from m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        rw [restrictScalars.smul_def]
        exact algebraMap_smul S r (show M from m) }
  inv := ConcreteCategory.ofHom
    { toFun := fun m ↦ (show (restrictScalars.{v} (algebraMap R S)).obj (of S M) from m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        rw [RingHom.id_apply, restrictScalars.smul_def]
        exact (algebraMap_smul S r m).symm }

end Algebra

section OpOp

variable (A : Type u) [Ring A]

end OpOp

end ModuleCat
