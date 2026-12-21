/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Singular/Subdivision/Small/Chains.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* A. Hatcher, *Algebraic Topology*, Section 2.1, proof of Proposition 2.21, step (4).
 -/
module

public import Mathlib.CategoryTheory.Endomorphism
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.Subdivision.Subcomplex
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.Subspace

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open CategoryTheory Limits Convexity Simplicial AlgebraicTopology Finsupp

universe w v u

namespace TopCat

variable (X : TopCat.{w}) {ι : Type*}

/-- The subcomplex of the singular simplicial set consisting of the simplices whose image is
contained in one member of the family `U`. No covering or openness hypothesis is needed for the
definition. -/
def smallSingularSubcomplex (U : ι → Set X) : (toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i}
  map f σ := by
    rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨StdSimplex.map f.unop z,
      (toSSetObjEquiv_naturality_apply f.unop σ z).symm⟩

@[simp]
lemma mem_smallSingularSubcomplex_iff (U : ι → Set X) {n : SimplexCategoryᵒᵖ}
    (σ : (toSSet.obj X).obj n) :
    σ ∈ (X.smallSingularSubcomplex U).obj n ↔
      ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i :=
  Iff.rfl

/-- Every affine subsimplex of a small singular simplex lies in a member of the same family. -/
lemma exists_range_comp_affineMapMk_subset_of_mem_smallSingularSubcomplex
    (U : ι → Set X) {m k : ℕ} {σ : (toSSet.obj X) _⦋m⦌}
    (hσ : σ ∈ (X.smallSingularSubcomplex U).obj _)
    (a : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    ∃ i, Set.range ((X.toSSetObjEquiv _ σ).comp (StdSimplex.continuousAffineMapMk a)) ⊆ U i := by
  obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X U σ).1 hσ
  refine ⟨i, ?_⟩
  rw [ContinuousMap.coe_comp]
  exact (Set.range_comp_subset_range _ _).trans hi

/-- The small singular subcomplex is affinely stable, so barycentric subdivision and its prism
operator restrict to chains subordinate to a family of subsets. -/
instance (U : ι → Set X) : (X.smallSingularSubcomplex U).IsAffineStable where
  comp_affineMapMk_mem hσ v := by
    rw [mem_smallSingularSubcomplex_iff, Equiv.apply_symm_apply]
    exact X.exists_range_comp_affineMapMk_subset_of_mem_smallSingularSubcomplex U hσ v

variable {X} {κ : Type*} {Y : TopCat.{w}} (U : ι → Set X) (V : κ → Set Y)

/-- A map carrying each member of one family into a member of another restricts to a map of the
corresponding small singular subcomplexes. -/
def smallSingularSubcomplexMap (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    (X.smallSingularSubcomplex U : SSet) ⟶ (Y.smallSingularSubcomplex V : SSet) :=
  SSet.Subcomplex.lift
    ((X.smallSingularSubcomplex U).ι ≫ toSSet.map f) (by
      rintro n _ ⟨σ, rfl⟩
      rw [mem_smallSingularSubcomplex_iff]
      obtain ⟨i, hi⟩ := σ.property
      refine ⟨r i, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hf i (hi ⟨z, rfl⟩))

@[reassoc (attr := simp)]
lemma smallSingularSubcomplexMap_ι (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    X.smallSingularSubcomplexMap U V f r hf ≫ (Y.smallSingularSubcomplex V).ι =
      (X.smallSingularSubcomplex U).ι ≫ toSSet.map f :=
  SSet.Subcomplex.lift_ι _ _

/-- The singular simplicial set of a subset `S` contained in a member `U i` of the family maps into
the small singular subcomplex of the family: every singular simplex of `S` is small. -/
def toSmallSingularSubcomplex {S : Set X} {i : ι} (h : S ⊆ U i) :
    toSSet.obj (of S) ⟶ (X.smallSingularSubcomplex U : SSet) :=
  SSet.Subcomplex.lift (toSSet.map (ofHom (ContinuousMap.subtypeVal S))) (by
    rintro n _ ⟨σ, rfl⟩
    rw [mem_smallSingularSubcomplex_iff, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      ContinuousMap.coe_comp, Set.range_comp]
    exact ⟨i, (Set.image_subset_range _ _).trans fun _ ⟨x, hx⟩ ↦ hx ▸ h x.2⟩)

@[reassoc (attr := simp)]
lemma toSmallSingularSubcomplex_ι {S : Set X} {i : ι} (h : S ⊆ U i) :
    toSmallSingularSubcomplex U h ≫ (X.smallSingularSubcomplex U).ι =
      toSSet.map (ofHom (ContinuousMap.subtypeVal S)) :=
  SSet.Subcomplex.lift_ι _ _

variable {μ : Type*} {Z : TopCat.{w}} (W : μ → Set Z)

end TopCat

namespace TopCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {R M : C} {X : TopCat.{w}}

end TopCat

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)

namespace AffineChain

/-- Pushing forward an affine chain supported on simplices subordinate to `U` factors through
the chain complex of the small singular subcomplex. -/
theorem exists_singularChain_small_factor {m k : ℕ}
    (σ : C(StdSimplex ℝ (Fin (m + 1)), X))
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ)
    (hc : ∀ v ∈ c.support, ∃ i,
      Set.range (σ.comp (StdSimplex.continuousAffineMapMk v)) ⊆ U i) :
    ∃ f : R ⟶ ((X.smallSingularSubcomplex U : SSet).chainComplex R).X k,
      f ≫ (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f k =
        singularChain R σ k c := by
  classical
  have hsing : singularChain R σ k c =
      ∑ v : {v // v ∈ c.support}, c v • (TopCat.toSSet.obj X).ιChainComplex
        ((X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.continuousAffineMapMk v))) := by
    calc
      _ = singularChain R σ k (c.sum fun v a ↦ single v a) := by rw [c.sum_single]
      _ = c.sum fun v a ↦ a • (TopCat.toSSet.obj X).ιChainComplex
          ((X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.continuousAffineMapMk v))) := by
        rw [map_finsuppSum]
        simp only [singularChain_single]
      _ = _ := by
        rw [Finsupp.sum, ← Finset.sum_attach, Finset.attach_eq_univ]
  let smallSimplex (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) (hv : v ∈ c.support) :
      (X.smallSingularSubcomplex U : SSet) _⦋k⦌ :=
    ⟨(X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.continuousAffineMapMk v)), by
      rw [TopCat.mem_smallSingularSubcomplex_iff]
      exact hc v hv⟩
  let f : R ⟶ ((X.smallSingularSubcomplex U : SSet).chainComplex R).X k :=
    ∑ v : {v // v ∈ c.support}, c v •
      (X.smallSingularSubcomplex U : SSet).ιChainComplex (smallSimplex v v.property)
  refine ⟨f, ?_⟩
  rw [hsing]
  simp only [f, Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ι_chainComplexMap_f]
  rfl

end AffineChain

open AffineChain

/-- For an open cover, a sufficiently fine iterated barycentric subdivision of every singular
simplex factors through the inclusion of the complex of chains subordinate to the cover. -/
theorem exists_iterate_singularSubdivision_factor_small (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) {k : ℕ} (σ : TopCat.toSSet.obj X _⦋k⦌) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ f : R ⟶ ((X.smallSingularSubcomplex U : SSet).chainComplex R).X k,
        f ≫ (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f k =
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            ((CategoryTheory.End.of (singularSubdivisionChainMap R X)) ^ n).asHom.f k := by
  obtain ⟨n₀, hn₀⟩ := ContinuousMap.exists_forall_mem_support_subdivision_iterate_range_subset
    (X.toSSetObjEquiv _ σ) hU hcov k
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_singularChain_small_factor R U (X.toSSetObjEquiv _ σ)
    ((subdivision _ k)^[n] (simplex k)) (hn₀ n hn (simplex k))
  refine ⟨f, hf.trans ?_⟩
  rw [singularChain_subdivision_iterate, singularChain_simplex]

end TauCeti
