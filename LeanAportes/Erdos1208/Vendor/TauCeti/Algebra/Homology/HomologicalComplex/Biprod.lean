/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Homology.HomologicalComplex.Biprod` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Homology/HomologicalComplex/Biprod.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open CategoryTheory Limits

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [CategoryWithHomology C] {c : ComplexShape ι} (A B : HomologicalComplex C c)

/-- Homology commutes with the binary biproduct `A ⊞ B`. -/
noncomputable abbrev homologyBiprodIso (i : ι) :
    (A ⊞ B).homology i ≅ A.homology i ⊞ B.homology i :=
  (homologyFunctor C c i).mapBiprod A B

section

variable {A B} {X Z : HomologicalComplex C c} {f₁ : X ⟶ A} {f₂ : X ⟶ B} {g₁ : A ⟶ Z}
  {g₂ : B ⟶ Z}

/-- Under `Hᵢ(A ⊞ B) ≅ Hᵢ(A) ⊞ Hᵢ(B)`, the map induced by `biprod.lift f₁ f₂` becomes the lift of
the maps induced by `f₁` and `f₂`. -/
lemma homologyMap_biprod_lift_comp_homologyBiprodIso_hom (i : ι) :
    homologyMap (biprod.lift f₁ f₂) i ≫ (homologyBiprodIso A B i).hom =
      biprod.lift (homologyMap f₁ i) (homologyMap f₂ i) :=
  biprod.map_lift_mapBiprod (homologyFunctor C c i) _ _ _ _

/-- Under `Hᵢ(A ⊞ B) ≅ Hᵢ(A) ⊞ Hᵢ(B)`, the map induced by `biprod.desc g₁ g₂` becomes the
descent of the maps induced by `g₁` and `g₂`. -/
@[reassoc]
lemma homologyBiprodIso_hom_comp_biprod_desc_homologyMap (i : ι) :
    (homologyBiprodIso A B i).hom ≫
        biprod.desc (homologyMap g₁ i) (homologyMap g₂ i) =
      homologyMap (biprod.desc g₁ g₂) i :=
  biprod.mapBiprod_hom_desc (homologyFunctor C c i) _ _ _ _

/-- Under `Hᵢ(A ⊞ B) ≅ Hᵢ(A) ⊞ Hᵢ(B)`, the map induced by `biprod.map g₁ g₂` becomes the biproduct
of the maps induced by `g₁` and `g₂`. -/
@[reassoc]
lemma homologyMap_biprod_map_comp_homologyBiprodIso_hom {A' B' : HomologicalComplex C c}
    (g₁ : A ⟶ A') (g₂ : B ⟶ B') (i : ι) :
    homologyMap (biprod.map g₁ g₂) i ≫ (homologyBiprodIso A' B' i).hom =
      (homologyBiprodIso A B i).hom ≫ biprod.map (homologyMap g₁ i) (homologyMap g₂ i) := by
  -- Write both biproduct isomorphisms and `biprod.map` through `biprod.lift`.
  have hA : (homologyBiprodIso A B i).hom =
      biprod.lift (homologyMap biprod.fst i) (homologyMap biprod.snd i) := by
    rw [← homologyMap_biprod_lift_comp_homologyBiprodIso_hom,
      show biprod.lift biprod.fst biprod.snd = 𝟙 (A ⊞ B) by apply biprod.hom_ext <;> simp,
      homologyMap_id, Category.id_comp]
  have hmap : biprod.map g₁ g₂ = biprod.lift (biprod.fst ≫ g₁) (biprod.snd ≫ g₂) := by
    apply biprod.hom_ext <;> simp
  rw [hmap, homologyMap_biprod_lift_comp_homologyBiprodIso_hom, hA]
  apply biprod.hom_ext <;> simp [homologyMap_comp]

/-- A biproduct of quasi-isomorphisms is a quasi-isomorphism. -/
instance quasiIso_biprod_map {A' B' : HomologicalComplex C c} (g₁ : A ⟶ A') (g₂ : B ⟶ B')
    [QuasiIso g₁] [QuasiIso g₂] : QuasiIso (biprod.map g₁ g₂) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ← isIso_comp_right_iff _ (homologyBiprodIso A' B' i).hom,
    homologyMap_biprod_map_comp_homologyBiprodIso_hom]
  have : IsIso (biprod.map (homologyMap g₁ i) (homologyMap g₂ i)) :=
    (biprod.mapIso (asIso (homologyMap g₁ i)) (asIso (homologyMap g₂ i))).isIso_hom
  infer_instance

end

section FiniteCoproduct

variable {C ι J : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]
  {c : ComplexShape ι} [Finite J] {K L : J → HomologicalComplex C c}

end FiniteCoproduct

end HomologicalComplex
