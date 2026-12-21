/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/SimplicialSet/Homology/Relative/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import LeanAportes.Erdos1208.Vendor.TauCeti.CategoryTheory.Limits.Shapes.Products

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe w

namespace SSetPair

variable {C : Type*} [Category* C] [HasCoproducts.{w} C] [Preadditive C]

/-- The morphism of chain complex sequences `C(X) ⟶ C(Y) ⟶ C(Y, X)` induced by a morphism of
pairs of simplicial sets. -/
noncomputable def chainComplexShortComplexMap {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    P.chainComplexShortComplex R ⟶ P'.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap f.left R
  τ₂ := SSet.chainComplexMap f.right R
  τ₃ := chainComplexMap f R
  comm₁₂ := ((chainComplexFunctorLeftToRight C).app R).naturality f
  comm₂₃ := ((chainComplexFunctorπ C).app R).naturality f

/-- In each degree, the map from the chains of the subobject of a pair of simplicial sets to the
chains of the ambient simplicial set is a split monomorphism. -/
-- The term has type `IsSplitMono (Sigma.map' (P.hom.app (op ⦋n⦌)) fun _ ↦ 𝟙 R)`, so it uses the
-- definitional unfolding of `(sigmaConst.obj R).map` through which the degree-`n` component of
-- `SSet.chainComplexMap` reindexes a coproduct of copies of `R`.
instance (R : C) (P : SSetPair.{w}) (n : ℕ) : IsSplitMono ((SSet.chainComplexMap P.hom R).f n) :=
  TauCeti.isSplitMono_sigmaMap' (fun _ ↦ R) (P.hom.app (op ⦋n⦌))
    ((mono_iff_injective _).1 inferInstance)

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A]

/-- The degree-`n` part `0 ⟶ Cₙ(X; R) ⟶ Cₙ(Y; R) ⟶ Cₙ(Y, X; R) ⟶ 0` of the short exact sequence
of chain complexes of a pair `X ⟶ Y` of simplicial sets is split: it is exact since the relative
chains are the cokernel of the ambient chains, and its first map is a split monomorphism. -/
noncomputable def chainComplexXSplitting (R : A) (P : SSetPair.{w}) (n : ℕ) :
    (ShortComplex.mk _ _ (P.chainComplex_condition_f R n)).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _
    (ShortComplex.exact_of_g_is_cokernel _ (P.isColimitCokernelCoforkChainComplexX R n))
    (retraction ((SSet.chainComplexMap P.hom R).f n)) (IsSplitMono.id _) inferInstance

/-- The relative chains `Cₙ(Y, X; R)` of a pair `X ⟶ Y` of simplicial sets are a retract of the
ambient chains `Cₙ(Y; R)`: the degree-`n` sequence `0 ⟶ Cₙ(X) ⟶ Cₙ(Y) ⟶ Cₙ(Y, X) ⟶ 0` is split
(`SSetPair.chainComplexXSplitting`), so the quotient map to the relative chains has a section. -/
noncomputable def chainComplexXRetract (R : A) (P : SSetPair.{w}) (n : ℕ) :
    Retract ((P.chainComplex R).X n) ((P.right.chainComplex R).X n) :=
  ⟨(chainComplexXSplitting R P n).s, (P.chainComplexπ R).f n, (chainComplexXSplitting R P n).s_g⟩

/-- The relative chains `Cₙ(Y, X; R)` of a pair of simplicial sets are projective whenever the
ambient chains `Cₙ(Y; R)` are, for instance for chains with coefficients in a projective module. -/
instance projective_chainComplex_X (R : A) (P : SSetPair.{w}) (n : ℕ)
    [Projective ((P.right.chainComplex R).X n)] : Projective ((P.chainComplex R).X n) :=
  (chainComplexXRetract R P n).projective

/-- The connecting morphism of the long exact sequence of a pair of simplicial sets is natural:
for a morphism of pairs `f : P ⟶ P'`, the square formed by the connecting morphisms
`Hₙ(P) ⟶ Hₘ(P.left)` and `Hₙ(P') ⟶ Hₘ(P'.left)` and the maps induced by `f` commutes. -/
@[reassoc]
lemma homologyδ_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') (R : A) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    P.homologyδ R n m h ≫ SSet.homologyMap f.left R m =
      SSetPair.homologyMap f R n ≫ P'.homologyδ R n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (chainComplexShortComplexMap f R)
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R) n m
    (by simpa)

/-- The connecting morphism `Hₙ(Y, X) ⟶ Hₘ(X)` of the long exact sequence of a pair of simplicial
sets `X ⟶ Y`, for `m + 1 = n`, as a natural transformation from relative homology to the homology
of the subobject. -/
noncomputable def homologyδNatTrans (R : A) (n m : ℕ) (h : m + 1 = n := by lia) :
    SSetPair.homologyFunctor.{w} R n ⟶
      (SSetPair.forget ⋙ Arrow.leftFunc) ⋙ SSet.homologyFunctor R m where
  app P := P.homologyδ R n m h
  naturality _ _ f := (homologyδ_naturality f R n m h).symm

variable {D : Type*} [Category* D] [HasCoproducts.{w} D] [Preadditive D]
  [CategoryWithHomology D]

end SSetPair
