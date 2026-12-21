/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Singular/MayerVietoris/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* A. Hatcher, *Algebraic Topology*, Section 2.2, the Mayer–Vietoris sequences.
 -/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.Subspace
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
public import LeanAportes.Erdos1208.Vendor.TauCeti.Data.Set.Lattice
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Category.TopCat.Subspace
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Sets.FinTwo

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open CategoryTheory Limits Topology

universe w v u

namespace TopCat

variable {X : TopCat.{w}}

variable (U V : Set X)

/-- For subsets `U` and `V` of `X`, the singular simplices of `X` lying in `U ∩ V`, in `U`, in `V`,
and in `U` or in `V` form a bicartesian square of subcomplexes. -/
theorem bicartSq_range_toSSet_subtypeVal :
    SSet.Subcomplex.BicartSq
      (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∩ V)))))
      (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal U))))
      (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal V))))
      (X.smallSingularSubcomplex ![U, V]) where
  sup_eq := by
    ext n σ
    simp only [Subfunctor.max_obj, Set.mem_union, mem_range_toSSet_subtypeVal_iff,
      mem_smallSingularSubcomplex_iff, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  inf_eq := by
    ext n σ
    simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_range_toSSet_subtypeVal_iff]
    exact Set.subset_inter_iff.symm

/-- **The singular simplicial sets of an intersection form a pushout square.** For subsets `U` and
`V` of `X`, the singular simplicial sets of `U ∩ V`, `U` and `V` form a pushout square with the
subcomplex of singular simplices of `X` whose image lies in `U` or in `V`. -/
theorem isPushout_toSSet_inter_smallSingularSubcomplex :
    IsPushout (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))))
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))))
      (toSmallSingularSubcomplex ![U, V] (Matrix.cons_val_zero U ![V]).superset)
      (toSmallSingularSubcomplex ![U, V]
        ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset) := by
  let fI := toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∩ V)))
  let fU := toSSet.map (ofHom (ContinuousMap.subtypeVal U))
  let fV := toSSet.map (ofHom (ContinuousMap.subtypeVal V))
  let A := SSet.Subcomplex.range fI
  let B := SSet.Subcomplex.range fU
  let C := SSet.Subcomplex.range fV
  let D := X.smallSingularSubcomplex ![U, V]
  have sq : SSet.Subcomplex.BicartSq A B C D := bicartSq_range_toSSet_subtypeVal U V
  have hi : Mono fI := Functor.map_mono _ _
  have hu : Mono fU := Functor.map_mono _ _
  have hv : Mono fV := Functor.map_mono _ _
  refine sq.isPushout.of_iso'
    (asIso (SSet.Subcomplex.toRange fI))
    (asIso (SSet.Subcomplex.toRange fU))
    (asIso (SSet.Subcomplex.toRange fV)) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono B.ι]
    -- `toRange` followed by the range inclusion is the original singular map.
    change fI = toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))) ≫ fU
    rw [← Functor.map_comp]
    rfl
  · rw [← cancel_mono C.ι]
    -- `toRange` followed by the range inclusion is the original singular map.
    change fI = toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))) ≫ fV
    rw [← Functor.map_comp]
    rfl
  · rw [← cancel_mono D.ι]
    -- The range isomorphism reduces this side to the inclusion into `X.toSSet`.
    change fU = toSmallSingularSubcomplex ![U, V]
      (Matrix.cons_val_zero U ![V]).superset ≫ D.ι
    exact (toSmallSingularSubcomplex_ι _ _).symm
  · rw [← cancel_mono D.ι]
    -- The range isomorphism reduces this side to the inclusion into `X.toSSet`.
    change fV = toSmallSingularSubcomplex ![U, V]
      ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset ≫ D.ι
    exact (toSmallSingularSubcomplex_ι _ _).symm

/-- Restricting `f` to a set `A` lying in a member of the family `S` and then passing to the small
singular subcomplex of `T` agrees with passing to the small singular subcomplex of `S` first and
then mapping by `f`. -/
@[reassoc]
lemma toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap {Y : TopCat.{w}} {ι κ : Type*}
    (S : ι → Set X) (T : κ → Set Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (S i) (T (r i))) {A : Set X} {B : Set Y} {i : ι} {j : κ}
    (hA : A ⊆ S i) (hB : B ⊆ T j) (hAB : Set.MapsTo f A B) :
    toSmallSingularSubcomplex S hA ≫ X.smallSingularSubcomplexMap S T f r hf =
      toSSet.map (ofHom ⟨hAB.restrict, f.hom.continuous.restrict hAB⟩) ≫
        toSmallSingularSubcomplex T hB := by
  rw [← cancel_mono (Y.smallSingularSubcomplex T).ι, Category.assoc, Category.assoc,
    smallSingularSubcomplexMap_ι, toSmallSingularSubcomplex_ι_assoc, toSmallSingularSubcomplex_ι,
    ← Functor.map_comp, ← Functor.map_comp, ofHom_subtypeVal_comp f hAB]

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {U V} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- The Mayer–Vietoris connecting morphism `Hₙ(X) ⟶ Hₘ(U ∩ V)`, where `m + 1 = n`, for an open
cover of `X` by `U` and `V`. It is the connecting morphism of the Mayer–Vietoris sequence of the
singular simplicial sets of `U ∩ V`, `U` and `V`, precomposed with the inverse of the small-chain
isomorphism. -/
def mayerVietorisδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (toSSet.obj X).homology R n ⟶ (toSSet.obj (of ↥(U ∩ V))).homology R m :=
  (TauCeti.smallSingularHomologyIso R ![U, V] (hU.vecCons hV)
    ((U.iUnion_vecCons_pair V).trans hUV) n).inv ≫
    SSet.mayerVietorisδ R (isPushout_toSSet_inter_smallSingularSubcomplex U V) n m h

/-- The Mayer–Vietoris connecting morphism of the open cover restricts, on the homology of the
singular simplices lying in `U` or in `V`, to that of the pushout square of singular simplicial
sets. Since that homology maps isomorphically onto `Hₙ(X)`, this characterizes it. -/
@[reassoc (attr := simp)]
lemma homologyMap_ι_comp_mayerVietorisδ (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R n ≫ mayerVietorisδ R hU hV hUV n m h =
      SSet.mayerVietorisδ R (isPushout_toSSet_inter_smallSingularSubcomplex U V) n m h := by
  rw [mayerVietorisδ, SSet.homologyMap, ← TauCeti.smallSingularHomologyIso_hom R ![U, V]
    (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV),
    Iso.hom_inv_id_assoc]

private lemma mayerVietorisFromBiprod_comp_homologyMap_ι (n : ℕ) :
    SSet.mayerVietorisFromBiprod R
        (toSmallSingularSubcomplex ![U, V] (Matrix.cons_val_zero U ![V]).superset)
        (toSmallSingularSubcomplex ![U, V]
          ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset) n ≫
      SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R n =
    SSet.mayerVietorisFromBiprod R (toSSet.map (ofHom (ContinuousMap.subtypeVal U)))
      (toSSet.map (ofHom (ContinuousMap.subtypeVal V))) n := by
  ext <;> simp [← SSet.homologyMap_comp]

@[reassoc (attr := simp)]
lemma mayerVietorisδ_toBiprod (n m : ℕ) (h : m + 1 = n := by lia) :
    mayerVietorisδ R hU hV hUV n m h ≫
      SSet.mayerVietorisToBiprod R
        (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))))
        (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U))))) m = 0 := by
  simp [mayerVietorisδ]

@[reassoc (attr := simp)]
lemma mayerVietorisFromBiprod_δ (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.mayerVietorisFromBiprod R (toSSet.map (ofHom (ContinuousMap.subtypeVal U)))
        (toSSet.map (ofHom (ContinuousMap.subtypeVal V))) n ≫
      mayerVietorisδ R hU hV hUV n m h = 0 := by
  rw [← mayerVietorisFromBiprod_comp_homologyMap_ι, Category.assoc,
    homologyMap_ι_comp_mayerVietorisδ R hU hV hUV n m h, SSet.mayerVietorisFromBiprod_δ R _ n m h]

/-- **Exactness of the Mayer–Vietoris sequence at `Hₘ(U ∩ V)`.** -/
lemma mayerVietoris_exact₁ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (mayerVietorisδ_toBiprod R hU hV hUV n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₁ R (isPushout_toSSet_inter_smallSingularSubcomplex U V) n m h)
  refine ShortComplex.isoMk
    (TauCeti.smallSingularHomologyIso R _ (hU.vecCons hV)
      ((U.iUnion_vecCons_pair V).trans hUV) n)
    (Iso.refl _) (Iso.refl _) ?_ (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
  dsimp only
  rw [Iso.refl_hom, Category.comp_id, TauCeti.smallSingularHomologyIso_hom,
    homologyMap_ι_comp_mayerVietorisδ R hU hV hUV n m h]

/-- **Exactness of the Mayer–Vietoris sequence at `Hₙ(X)`.** -/
lemma mayerVietoris_exact₃ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (mayerVietorisFromBiprod_δ R hU hV hUV n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₃ R (isPushout_toSSet_inter_smallSingularSubcomplex U V) n m h)
  refine ShortComplex.isoMk (Iso.refl _)
    (TauCeti.smallSingularHomologyIso R _ (hU.vecCons hV)
      ((U.iUnion_vecCons_pair V).trans hUV) n)
    (Iso.refl _) ?_ ?_
  · dsimp only
    rw [TauCeti.smallSingularHomologyIso_hom, Iso.refl_hom, Category.id_comp,
      mayerVietorisFromBiprod_comp_homologyMap_ι]
  · dsimp only
    rw [Iso.refl_hom, Category.comp_id, TauCeti.smallSingularHomologyIso_hom,
    homologyMap_ι_comp_mayerVietorisδ R hU hV hUV n m h]

variable {Y : TopCat.{w}} {U' V' : Set Y} (hU' : IsOpen U') (hV' : IsOpen V')
  (hUV' : U' ∪ V' = Set.univ) (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')

/-- **Naturality of the Mayer–Vietoris connecting morphism.** A map `f : X ⟶ Y` carrying `U` into
`U'` and `V` into `V'` commutes with the connecting morphisms, where `U ∩ V ⟶ U' ∩ V'` is the
restriction of `f`. -/
@[reassoc]
lemma mayerVietorisδ_naturality (n m : ℕ) (h : m + 1 = n := by lia) :
    mayerVietorisδ R hU hV hUV n m h ≫
        SSet.homologyMap (toSSet.map (ofHom ⟨(hfU.inter_inter hfV).restrict,
          f.hom.continuous.restrict (hfU.inter_inter hfV)⟩)) R m =
      SSet.homologyMap (toSSet.map f) R n ≫ mayerVietorisδ R hU' hV' hUV' n m h := by
  have hf : ∀ i, Set.MapsTo f (![U, V] i) (![U', V'] (id i)) := by
    simp [Fin.forall_fin_two, hfU, hfV]
  have hsmall := TauCeti.smallSingularHomologyIso_naturality R ![U, V]
    (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) ![U', V'] f id hf
    (hU'.vecCons hV') ((U'.iUnion_vecCons_pair V').trans hUV') n
  have hnat := SSet.mayerVietorisδ_naturality R
    (toSSet.map (ofHom ⟨(hfU.inter_inter hfV).restrict,
      f.hom.continuous.restrict (hfU.inter_inter hfV)⟩))
    (toSSet.map (ofHom ⟨hfU.restrict, f.hom.continuous.restrict hfU⟩))
    (toSSet.map (ofHom ⟨hfV.restrict, f.hom.continuous.restrict hfV⟩))
    (X.smallSingularSubcomplexMap ![U, V] ![U', V'] f id hf)
    (isPushout_toSSet_inter_smallSingularSubcomplex U V)
    (isPushout_toSSet_inter_smallSingularSubcomplex U' V') ?_ ?_ ?_ ?_ n m h
  · rw [mayerVietorisδ, mayerVietorisδ, Category.assoc, hnat, ← Category.assoc,
      ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, ← Category.assoc, hsmall, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  -- The four squares of singular simplicial sets commute because the underlying squares of
  -- continuous maps do.
  · rw [← Functor.map_comp, ← Functor.map_comp, ofHom_inclusion_comp]
  · rw [← Functor.map_comp, ← Functor.map_comp, ofHom_inclusion_comp]
  · exact toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap _ _ f id hf _ _ hfU
  · exact toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap _ _ f id hf _ _ hfV

end TopCat
