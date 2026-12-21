/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Order.Ring.Ordering.Semireal` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Order/Ring/Ordering/Semireal.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 3](https://www.math.uni-konstanz.de/algebra/WS0910/Notes03.pdf),
Corollary 3.4.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Order.Ring.Ordering.Extension
public import Mathlib.Algebra.Ring.Semireal.Defs

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

/-- The sums of squares form a proper preordering in a formally real commutative ring. -/
theorem Subsemiring.IsPreordering.sumSq {K : Type*} [CommRing K] [IsSemireal K] :
    (Subsemiring.sumSq K).IsPreordering where
  mem_of_isSquare hx := by simpa using hx.isSumSq
  neg_one_notMem := by simpa using IsSemireal.not_isSumSq_neg_one K

/-- A formally real field admits a compatible linear order. -/
theorem IsSemireal.exists_linearOrder {K : Type*} [Field K] [IsSemireal K] :
    ∃ o : LinearOrder K, letI := o
      IsStrictOrderedRing K := by
  obtain ⟨o, ho, _⟩ := (Subsemiring.IsPreordering.sumSq (K := K)).exists_linearOrder
  exact ⟨o, ho⟩
