/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Homology.HomologySequenceBiprod` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Homology/HomologySequenceBiprod.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Homology.HomologicalComplex.Biprod

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {X A B Z : HomologicalComplex C c} {f₁ : X ⟶ A} {f₂ : X ⟶ B} {g₁ : A ⟶ Z} {g₂ : B ⟶ Z}
  {w : biprod.lift f₁ f₂ ≫ biprod.desc g₁ g₂ = 0} (hS : (ShortComplex.mk _ _ w).ShortExact)

include hS

/-- The connecting morphism of a short exact sequence `X ⟶ A ⊞ B ⟶ Z` followed by the map
`Hⱼ(X) ⟶ Hⱼ(A) ⊞ Hⱼ(B)` is zero. -/
@[reassoc (attr := simp)]
lemma δ_comp_biprod_lift_homologyMap (i j : ι) (hij : c.Rel i j) :
    hS.δ i j hij ≫
      biprod.lift (HomologicalComplex.homologyMap f₁ j) (HomologicalComplex.homologyMap f₂ j) =
        0 := by
  rw [← homologyMap_biprod_lift_comp_homologyBiprodIso_hom, δ_comp_assoc, zero_comp]

/-- The map `Hᵢ(A) ⊞ Hᵢ(B) ⟶ Hᵢ(Z)` induced by a short exact sequence `X ⟶ A ⊞ B ⟶ Z` followed
by its connecting morphism is zero. -/
@[reassoc (attr := simp)]
lemma biprod_desc_homologyMap_comp_δ (i j : ι) (hij : c.Rel i j) :
    biprod.desc (HomologicalComplex.homologyMap g₁ i) (HomologicalComplex.homologyMap g₂ i) ≫
      hS.δ i j hij = 0 := by
  rw [← cancel_epi (homologyBiprodIso A B i).hom, comp_zero,
    homologyBiprodIso_hom_comp_biprod_desc_homologyMap_assoc]
  exact hS.comp_δ i j hij

/-- Exactness at `Hⱼ(X)` of the homology sequence of a short exact sequence `X ⟶ A ⊞ B ⟶ Z`. -/
lemma biprod_homology_exact₁ (i j : ι) (hij : c.Rel i j) :
    (ShortComplex.mk _ _ (hS.δ_comp_biprod_lift_homologyMap i j hij)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (hS.homology_exact₁ i j hij)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (homologyBiprodIso A B j) ?_ ?_
  · simp
  · exact (Category.id_comp _).trans (homologyMap_biprod_lift_comp_homologyBiprodIso_hom j).symm

/-- Exactness at `Hᵢ(Z)` of the homology sequence of a short exact sequence `X ⟶ A ⊞ B ⟶ Z`. -/
lemma biprod_homology_exact₃ (i j : ι) (hij : c.Rel i j) :
    (ShortComplex.mk _ _ (hS.biprod_desc_homologyMap_comp_δ i j hij)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (hS.homology_exact₃ i j hij)
  refine ShortComplex.isoMk (homologyBiprodIso A B i) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (homologyBiprodIso_hom_comp_biprod_desc_homologyMap i).trans (Category.comp_id _).symm
  · simp

end CategoryTheory.ShortComplex.ShortExact
