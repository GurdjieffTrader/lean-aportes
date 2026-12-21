/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Smooth.KrullDimension` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Smooth/KrullDimension.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* H. Matsumura, *Commutative Ring Theory*, Theorem 15.1, for the dimension formula along flat
  local homomorphisms that underlies the preservation of heights.
 -/
module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Fiber
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.FiniteType
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Jacobson.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

variable (k : Type*) {S : Type*} [Field k] [CommRing S] [Algebra k S] (n : ℕ)
  [Algebra.IsStandardSmoothOfRelativeDimension n k S]

include k

/-- Every maximal ideal of a standard smooth algebra of relative dimension `n` over a field has
height `n`. -/
theorem height_eq_of_isStandardSmoothOfRelativeDimension (q : Ideal S) [q.IsMaximal] :
    q.height = n := by
  -- `S` is étale over `P = k[X₁, …, Xₙ]`.
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n k S
  let P := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : Algebra.Etale P S := hg
  have : IsScalarTower k P S := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : Algebra.IsStandardSmooth k S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  -- Heights are preserved along `P → S`, and `q` contracts to a maximal ideal of `P`.
  have := q.isMaximal_under_of_finiteType k (A := P)
  rw [Ideal.height_eq_height_under_of_quasiFinite (R := P) q,
    MvPolynomial.height_eq_natCard_of_isMaximal (q.under P), Nat.card_fin]

/-- A nonzero standard smooth algebra of relative dimension `n` over a field has Krull dimension
`n`. -/
theorem ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension [Nontrivial S] :
    ringKrullDim S = n := by
  refine le_antisymm ((ringKrullDim_le_iff_height_le _).mpr fun p hp ↦ ?_) ?_
  · obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal hp.ne_top
    have := height_eq_of_isStandardSmoothOfRelativeDimension k n m
    exact_mod_cast this ▸ Ideal.height_mono hpm
  · obtain ⟨m, hm⟩ := Ideal.exists_maximal S
    have := height_eq_of_isStandardSmoothOfRelativeDimension k n m
    exact_mod_cast this ▸ Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top

end TauCeti
