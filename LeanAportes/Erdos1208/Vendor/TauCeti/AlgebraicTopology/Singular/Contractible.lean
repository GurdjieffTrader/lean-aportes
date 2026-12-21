/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Singular.Contractible` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Singular/Contractible.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.Singular.Reduced
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Topology.Category.TopPair
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.SSetPair
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Category.TopCat.Subspace
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.LinearAlgebra.Dimension.Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

section Contractible

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- **The positive-degree singular homology of a contractible space vanishes.**  The identity of
a contractible space is homotopic to a map factoring through a point, whose positive-degree
homology vanishes. -/
theorem isZero_singularHomologyFunctor_of_contractibleSpace (X : TopCat.{w})
    [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor C n).obj R).obj X) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let pt : TopCat.{w} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt x)
  have hpt : IsZero (((singularHomologyFunctor C n).obj R).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R pt hn
  have hid : ((singularHomologyFunctor C n).obj R).map (p ≫ s) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    -- The underlying continuous maps of `p ≫ s` and `𝟙 X` are `ContinuousMap.const X x` and
    -- `ContinuousMap.id X` by definition, so `H.symm` is a homotopy between them.
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := p ≫ s) (g := 𝟙 X)
      H.symm R n
  rw [IsZero.iff_id_eq_zero, ← hid, CategoryTheory.Functor.map_comp, hpt.eq_of_src
    (((singularHomologyFunctor C n).obj R).map s) 0, comp_zero]

/-- **A map between contractible spaces induces an isomorphism on singular homology.** In degree
zero it intertwines the augmentations, which are isomorphisms; in positive degrees both groups
vanish. -/
instance isIso_singularHomologyFunctor_map_of_contractibleSpace {X Y : TopCat.{w}}
    [ContractibleSpace X] [ContractibleSpace Y] (f : X ⟶ Y) (n : ℕ) :
    IsIso (((singularHomologyFunctor C n).obj R).map f) := by
  rcases n with _ | n
  · exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε R f)
  · exact (isZero_singularHomologyFunctor_of_contractibleSpace R X n.succ_ne_zero).isIso
      (isZero_singularHomologyFunctor_of_contractibleSpace R Y n.succ_ne_zero) _

variable [HasKernels C]

/-- **The reduced singular homology of a contractible space vanishes in every degree.** -/
theorem isZero_reducedSingularHomologyFunctor_of_contractibleSpace (X : TopCat.{w})
    [ContractibleSpace X] (n : ℕ) :
    IsZero ((reducedSingularHomologyFunctor R n).obj X) := by
  cases n with
  | zero => exact isZero_reducedSingularHomologyFunctor_zero R X
  | succ n =>
    exact (isZero_singularHomologyFunctor_of_contractibleSpace R X n.succ_ne_zero).of_iso
      ((reducedSingularHomologySuccIso R n).app X)

end Contractible

end TauCeti

namespace TopPair

open TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (P : TopPair.{w}) (R : A)

end TopPair

namespace TauCeti

variable {X : Type w} [TopologicalSpace X]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)

-- Not `@[simp]`: the source of the quotient map is the homology of the singular simplicial set,
-- which agrees with `((singularHomologyFunctor C (n + 1)).obj R).obj (TopCat.of X)` only up to
-- unfolding, so rewriting with this lemma inside composites leaves ill-typed motives.

end TauCeti

namespace ModuleCat

open TauCeti

section Free

variable {k : Type w} [Ring k] (M : ModuleCat.{w} k) (X : TopCat.{w}) [ContractibleSpace X]

/-- The reduced singular homology of a contractible space is trivial. -/
instance subsingleton_reducedSingularHomology_of_contractibleSpace (q : ℕ) :
    Subsingleton ((reducedSingularHomologyFunctor M q).obj X) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M X q)

/-- The positive-degree singular homology of a contractible space is trivial. -/
instance subsingleton_singularHomology_of_contractibleSpace (q : ℕ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{w} k) (q + 1)).obj M).obj X) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_singularHomologyFunctor_of_contractibleSpace M X q.succ_ne_zero)

/-- The singular homology of a contractible space with coefficients in a free module is free. -/
instance free_singularHomology_of_contractibleSpace [Module.Free k M] (q : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj X) :=
  free_singularHomology_of_free_reducedSingularHomology M q

/-- The singular homology of a contractible space with coefficients in a finitely generated module
is finitely generated. -/
instance finite_singularHomology_of_contractibleSpace [Module.Finite k M] (q : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj X) :=
  finite_singularHomology_of_finite_reducedSingularHomology M q

end Free

end ModuleCat
