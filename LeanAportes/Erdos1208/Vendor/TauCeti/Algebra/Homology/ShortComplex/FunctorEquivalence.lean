/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Homology.ShortComplex.FunctorEquivalence` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Homology/ShortComplex/FunctorEquivalence.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace CategoryTheory.ShortComplex

variable {C J : Type*} [Category* C] [Limits.HasZeroMorphisms C] [Category* J]

/-- Evaluating the short complex of diagrams attached to `F : J ⥤ ShortComplex C` at `j` gives
back `F.obj j`. This is the component at `j` of the counit of `ShortComplex.functorEquivalence`,
stated with the evaluated short complex as its source so that later composites are well typed. -/
def diagramEvaluationIso (F : J ⥤ ShortComplex C) (j : J) :
    ((functorEquivalence J C).inverse.obj F).map ((evaluation J C).obj j) ≅ F.obj j :=
  ((functorEquivalence J C).counitIso.app F).app j

/-- The first component of the inverse morphism of `ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_inv_τ₁ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).inv.τ₁ = 𝟙 (F.obj j).X₁ := by rfl

/-- The second component of the inverse morphism of `ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_inv_τ₂ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).inv.τ₂ = 𝟙 (F.obj j).X₂ := by rfl

/-- The third component of the inverse morphism of `ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_inv_τ₃ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).inv.τ₃ = 𝟙 (F.obj j).X₃ := by rfl

/-- Naturality of the forward morphism of `ShortComplex.diagramEvaluationIso`. -/
@[reassoc]
theorem diagramEvaluationIso_hom_naturality (F : J ⥤ ShortComplex C) {X Y : J} (f : X ⟶ Y) :
    ((functorEquivalence J C).inverse.obj F).mapNatTrans ((evaluation J C).map f) ≫
        (diagramEvaluationIso F Y).hom =
      (diagramEvaluationIso F X).hom ≫ F.map f :=
  ((functorEquivalence J C).counitIso.app F).hom.naturality f

/-- Naturality of the inverse morphism of `ShortComplex.diagramEvaluationIso`. -/
@[reassoc]
theorem diagramEvaluationIso_inv_naturality (F : J ⥤ ShortComplex C) {X Y : J} (f : X ⟶ Y) :
    F.map f ≫ (diagramEvaluationIso F Y).inv =
      (diagramEvaluationIso F X).inv ≫
        ((functorEquivalence J C).inverse.obj F).mapNatTrans ((evaluation J C).map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, diagramEvaluationIso_hom_naturality, Iso.inv_hom_id_assoc]

end CategoryTheory.ShortComplex
