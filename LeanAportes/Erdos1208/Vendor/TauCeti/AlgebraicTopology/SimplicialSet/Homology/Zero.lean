/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/SimplicialSet/Homology/Zero.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] {X Y : SSet.{w}} (R : C)

/-- The class in zeroth homology of a vertex, with coefficients in `R`. -/
def ιHomology₀ (x : X _⦋0⦌) : R ⟶ X.homology R 0 :=
  (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
    (X.chainComplex R).homologyπ 0

/-- A vertex, viewed as a degree-zero chain, has as homology class the vertex class. -/
@[reassoc]
lemma ιChainComplex_cycles₀Iso_inv_homologyπ (x : X _⦋0⦌) :
    X.ιChainComplex x ≫ (X.chainComplex R).cycles₀Iso.inv ≫ (X.chainComplex R).homologyπ 0 =
      ιHomology₀ R x := by
  rw [ιHomology₀, ← Category.assoc]
  congr 1
  apply (cancel_mono ((X.chainComplex R).iCycles 0)).1
  simp

/-- Vertex classes generate zeroth homology. -/
@[ext]
lemma homology₀_hom_ext {T : C} {f g : X.homology R 0 ⟶ T}
    (h : ∀ x, ιHomology₀ R x ≫ f = ιHomology₀ R x ≫ g) : f = g := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).1
  apply (cancel_epi ((X.chainComplex R).cycles₀Iso.inv)).1
  apply chainComplex_hom_ext
  intro x
  simpa only [Category.assoc, ιChainComplex_cycles₀Iso_inv_homologyπ_assoc] using h x

/-- The homology map of a simplicial map sends a vertex class to the class of its image. -/
@[reassoc (attr := simp)]
lemma ιHomology₀_homologyMap (f : X ⟶ Y) (x : X _⦋0⦌) :
    ιHomology₀ R x ≫ SSet.homologyMap f R 0 = ιHomology₀ R (f.app _ x) := by
  simp [ιHomology₀]

/-- The augmentation sends each vertex class to the identity of the coefficient object. -/
@[reassoc (attr := simp)]
lemma ιHomology₀_homology₀ε (x : X _⦋0⦌) :
    ιHomology₀ R x ≫ X.homology₀ε R = 𝟙 R := by
  simp [ιHomology₀]

/-- The augmentation of zeroth homology commutes with maps of simplicial sets. -/
@[reassoc (attr := simp)]
lemma homologyMap_homology₀ε (f : X ⟶ Y) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  ext
  simp

end SSet
