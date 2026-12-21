/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Polynomial.Sturm.Signs` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Polynomial/Sturm/Signs.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.RealClosed.Sign
public import Mathlib.Data.List.SignVariations

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti.Sturm

open List

section Signs

variable {R : Type*} [Zero R] [LinearOrder R]

end Signs

section Polynomials

section Basic

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The zero-skipping variations of a polynomial list at a point. -/
noncomputable def signVariationsAt (cs : List (Polynomial R)) (x : R) : ℕ :=
  List.signVariations (cs.map (Polynomial.eval x))

/-- Variations are computed on the list of evaluations. -/
theorem signVariationsAt_def (cs : List (Polynomial R)) (x : R) :
    signVariationsAt cs x = List.signVariations (cs.map (Polynomial.eval x)) := (rfl)

@[simp, grind =]
theorem signVariationsAt_nil (x : R) : signVariationsAt [] x = 0 := by simp [signVariationsAt_def]

@[simp, grind =]
theorem signVariationsAt_singleton (p : Polynomial R) (x : R) : signVariationsAt [p] x = 0 := by
  simp [signVariationsAt_def]

end Basic

section Neg

variable {R : Type*} [Ring R] [LinearOrder R] [AddLeftStrictMono R]

end Neg

section OrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

end OrderedCommRing

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

-- Induct along the list: a zero second entry collapses between opposite signs;
-- otherwise the first entries match and the induction continues on the tail.

end OrderedRing

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

end Polynomials

end TauCeti.Sturm
