/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Polynomial.Thom.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Polynomial/Thom/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Propositions 2.27 and 2.28 (Thom's lemma and root encodings).
 -/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.Polynomial.FieldDivision
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Degree.Operations
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Polynomial SignType Set

namespace Polynomial

section Basic

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The sign of the `k`th formal derivative at `x`, including order zero. -/
noncomputable def derivativeSign (p : R[X]) (x : R) (k : ℕ) : SignType :=
  sign ((derivative^[k] p).eval x)

/-- Derivative signs are signs of evaluations of iterated formal derivatives. -/
theorem derivativeSign_def (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p x k = sign ((derivative^[k] p).eval x) := (rfl)

/-- Taking one derivative advances the derivative-sign index by one. -/
@[simp, grind =]
theorem derivativeSign_derivative (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p.derivative x k = derivativeSign p x (k + 1) := by
  simp only [derivativeSign_def, Function.iterate_succ_apply]

section Map

variable {S : Type*} [Semiring S] [LinearOrder S]

end Map

end Basic

section Neg

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

end Neg

section Scale

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

end Scale

section Affine

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

end Affine

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

end Polynomial
