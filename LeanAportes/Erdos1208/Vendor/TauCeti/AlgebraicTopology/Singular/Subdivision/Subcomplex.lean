/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Singular.Subdivision.Subcomplex` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Singular/Subdivision/Subcomplex.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* A. Hatcher, *Algebraic Topology*, Section 2.1, proof of Proposition 2.21, steps (2) and (4).
 -/
module

public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.Subdivision.Homotopy
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Homology.Homotopy

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open CategoryTheory Limits Convexity Simplicial AlgebraicTopology Opposite

universe w v u

namespace SSet.Subcomplex

variable {X : TopCat.{w}}

/-- A subcomplex of the singular simplicial set of a space is *affinely stable* when the composite
of any of its simplices `σ : Δᵐ → X` with an affine map `Δᵏ → Δᵐ` of standard simplices, given by
its vertices `v`, is again a simplex of the subcomplex. -/
class IsAffineStable (S : (TopCat.toSSet.obj X).Subcomplex) : Prop where
  /-- Precomposing a simplex of the subcomplex with an affine map gives a simplex of the
  subcomplex. -/
  comp_affineMapMk_mem {m k : ℕ} {σ : TopCat.toSSet.obj X _⦋m⦌} (hσ : σ ∈ S.obj (op ⦋m⦌))
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ σ).comp (StdSimplex.continuousAffineMapMk v)) ∈
      S.obj (op ⦋k⦌)

/-- The intersection of two affinely stable subcomplexes is affinely stable. -/
instance (S T : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable] [T.IsAffineStable] :
    (S ⊓ T).IsAffineStable where
  comp_affineMapMk_mem hσ v :=
    ⟨IsAffineStable.comp_affineMapMk_mem hσ.1 v, IsAffineStable.comp_affineMapMk_mem hσ.2 v⟩

end SSet.Subcomplex

namespace TauCeti

open AffineChain SSet.Subcomplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} (S : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable]

namespace AffineChain

/-- Push an affine chain of `Δᵐ` forward along a simplex `σ` of an affinely stable subcomplex `S`,
with values in the chains of `S`: a vertex tuple `v` is sent to the summand of the simplex
`σ ∘ StdSimplex.continuousAffineMapMk v` of `S`. -/
def subcomplexChain {m : ℕ} (σ : (S : SSet) _⦋m⦌) (k : ℕ) :
    ((Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) →ₗ[ℤ]
      (R ⟶ ((S : SSet).chainComplex R).X k) :=
  Finsupp.linearCombination ℤ fun v ↦ (S : SSet).ιChainComplex
    ⟨(X.toSSetObjEquiv _).symm
      ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk v)),
      IsAffineStable.comp_affineMapMk_mem σ.property v⟩

@[simp]
lemma subcomplexChain_single {m k : ℕ} (σ : (S : SSet) _⦋m⦌)
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) (a : ℤ) :
    subcomplexChain R S σ k (Finsupp.single v a) = a • (S : SSet).ιChainComplex
      ⟨(X.toSSetObjEquiv _).symm
        ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk v)),
        IsAffineStable.comp_affineMapMk_mem σ.property v⟩ := by
  simp [subcomplexChain]

/-- Pushing forward inside an affinely stable subcomplex agrees with the ordinary push-forward
after inclusion into singular chains. -/
@[reassoc (attr := simp)]
lemma subcomplexChain_ι {m k : ℕ} (σ : (S : SSet) _⦋m⦌)
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) :
    subcomplexChain R S σ k c ≫ (SSet.chainComplexMap S.ι R).f k =
      singularChain R (X.toSSetObjEquiv _ σ.val) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Preadditive.add_comp, hc, hd]
  | single v a => simp [SSet.ι_chainComplexMap_f]

end AffineChain

/-- Barycentric subdivision restricted to the chains of an affinely stable subcomplex, in
degree `n`. -/
def subcomplexSubdivisionX (n : ℕ) :
    ((S : SSet).chainComplex R).X n ⟶ ((S : SSet).chainComplex R).X n :=
  Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n)
    fun σ ↦ subcomplexChain R S σ n (subdivision _ n (simplex n))

@[reassoc (attr := simp)]
lemma ιChainComplex_subcomplexSubdivisionX {n : ℕ} (σ : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex σ ≫ subcomplexSubdivisionX R S n =
      subcomplexChain R S σ n (subdivision _ n (simplex n)) :=
  Cofan.IsColimit.fac _ _ σ

/-- Inclusion intertwines the restricted and ordinary subdivision operators. -/
@[reassoc (attr := simp)]
lemma subcomplexSubdivisionX_ι (n : ℕ) :
    subcomplexSubdivisionX R S n ≫ (SSet.chainComplexMap S.ι R).f n =
      (SSet.chainComplexMap S.ι R).f n ≫ singularSubdivisionX R X n := by
  ext σ
  simp [singularChain_subdivision_simplex, SSet.ι_chainComplexMap_f_assoc]

/-- The prism operator of barycentric subdivision restricted to the chains of an affinely stable
subcomplex. -/
def subcomplexPrismX (n : ℕ) :
    ((S : SSet).chainComplex R).X n ⟶ ((S : SSet).chainComplex R).X (n + 1) :=
  Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n)
    fun σ ↦ subcomplexChain R S σ (n + 1) (prismModel n)

@[reassoc (attr := simp)]
lemma ιChainComplex_subcomplexPrismX {n : ℕ} (σ : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex σ ≫ subcomplexPrismX R S n =
      subcomplexChain R S σ (n + 1) (prismModel n) :=
  Cofan.IsColimit.fac _ _ σ

/-- Inclusion intertwines the restricted and ordinary prism operators. -/
@[reassoc (attr := simp)]
lemma subcomplexPrismX_ι (n : ℕ) :
    subcomplexPrismX R S n ≫ (SSet.chainComplexMap S.ι R).f (n + 1) =
      (SSet.chainComplexMap S.ι R).f n ≫ singularPrismX R X n := by
  ext σ
  simp [SSet.ι_chainComplexMap_f_assoc]

variable {Y : TopCat.{w}} (T : (TopCat.toSSet.obj Y).Subcomplex) [T.IsAffineStable]
  (f : X ⟶ Y) (g : (S : SSet) ⟶ (T : SSet)) (hg : g ≫ T.ι = S.ι ≫ TopCat.toSSet.map f)
include hg

end TauCeti
