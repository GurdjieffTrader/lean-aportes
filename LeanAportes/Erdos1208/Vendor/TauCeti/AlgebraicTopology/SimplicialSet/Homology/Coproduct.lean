/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/SimplicialSet/Homology/Coproduct.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open CategoryTheory Limits

open scoped Simplicial

universe w v u v' u'

namespace TauCeti

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

variable {J : Type u'} [Category.{v'} J] [HasColimitsOfShape J (Type w)]

/-- The simplicial chain complex functor `X ↦ X.chainComplex R` preserves colimits of every shape
`J` that the category of `w`-small types has colimits of. -/
instance : PreservesColimitsOfShape J ((SSet.chainComplexFunctor.{w} C).obj R) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦
    -- Degree `n` of `X.chainComplex R` is evaluation at `⦋n⦌` followed by `sigmaConst.obj R`,
    -- by definition of `alternatingFaceMapComplex` (`alternatingFaceMapComplex_obj_X` and
    -- `alternatingFaceMapComplex_map_f` are `rfl`); both factors preserve colimits.
    inferInstanceAs (PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (Opposite.op ⦋n⦌) ⋙ sigmaConst.obj R))

end TauCeti

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {X Y : SSet.{w}} (f : X ⟶ Y) (R : C)

/-- The chain map induced by a monomorphism of simplicial sets is a monomorphism in each degree:
it is the coproduct map induced by an injective map of simplices. -/
instance mono_chainComplexMap_f [Mono f] (n : ℕ) : Mono ((chainComplexMap f R).f n) :=
  inferInstanceAs (Mono ((sigmaConst.obj R).map (f.app (Opposite.op ⦋n⦌))))

/-- The chain map induced by a monomorphism of simplicial sets is a monomorphism. -/
instance mono_chainComplexMap [Mono f] : Mono (chainComplexMap f R) :=
  HomologicalComplex.mono_of_mono_f _ inferInstance

end SSet
