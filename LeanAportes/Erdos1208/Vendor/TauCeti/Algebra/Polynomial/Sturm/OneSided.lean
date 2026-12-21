/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Polynomial.Sturm.OneSided` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Polynomial/Sturm/OneSided.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, §2.2.2 (Tarski's theorem) and Chapter 10.
 -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Eval.OneSided
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Sturm.Signs
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import LeanAportes.Erdos1208.Vendor.TauCeti.Data.Finset.Jumps

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti.Sturm

open Polynomial Set SignType

section Basic

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- The sign variations of a polynomial list immediately to the right of `a`: the variations
of the right-hand signs `Polynomial.derivSignRight` of its entries at `a`. -/
noncomputable def signVariationsRight (cs : List R[X]) (a : R) : ℕ :=
  List.signVariations (cs.map (·.derivSignRight a))

/-- The sign variations of a polynomial list immediately to the left of `a`: the variations
of the left-hand signs `Polynomial.derivSignLeft` of its entries at `a`. -/
noncomputable def signVariationsLeft (cs : List R[X]) (a : R) : ℕ :=
  List.signVariations (cs.map (·.derivSignLeft a))

theorem signVariationsRight_def (cs : List R[X]) (a : R) :
    signVariationsRight cs a = List.signVariations (cs.map (·.derivSignRight a)) := (rfl)

theorem signVariationsLeft_def (cs : List R[X]) (a : R) :
    signVariationsLeft cs a = List.signVariations (cs.map (·.derivSignLeft a)) := (rfl)

@[simp, grind =]
theorem signVariationsRight_nil (a : R) : signVariationsRight ([] : List R[X]) a = 0 := by
  simp [signVariationsRight_def]

@[simp, grind =]
theorem signVariationsLeft_nil (a : R) : signVariationsLeft ([] : List R[X]) a = 0 := by
  simp [signVariationsLeft_def]

/-- Evaluation at a point where every entry has its right-hand sign at `a` realizes the
right-hand variations at `a`. -/
theorem signVariationsAt_eq_right {cs : List R[X]} {a x : R}
    (h : ∀ p ∈ cs, sign (p.eval x) = p.derivSignRight a) :
    signVariationsAt cs x = signVariationsRight cs a := by
  rw [signVariationsAt_def, signVariationsRight_def,
    ← List.signVariations_map_sign (cs.map (eval x)), List.map_map]
  exact congrArg _ (List.map_congr_left h)

/-- Evaluation at a point where every entry has its left-hand sign at `a` realizes the
left-hand variations at `a`. -/
theorem signVariationsAt_eq_left {cs : List R[X]} {a x : R}
    (h : ∀ p ∈ cs, sign (p.eval x) = p.derivSignLeft a) :
    signVariationsAt cs x = signVariationsLeft cs a := by
  rw [signVariationsAt_def, signVariationsLeft_def,
    ← List.signVariations_map_sign (cs.map (eval x)), List.map_map]
  exact congrArg _ (List.map_congr_left h)

/-- If no entry vanishes at `a`, the right-hand variations are the variations at `a`. -/
theorem signVariationsRight_eq_signVariationsAt {cs : List R[X]} {a : R}
    (h : ∀ p ∈ cs, p.eval a ≠ 0) : signVariationsRight cs a = signVariationsAt cs a :=
  (signVariationsAt_eq_right fun p hp => (derivSignRight_eq_sign_eval p (h p hp)).symm).symm

/-- If no entry vanishes at `a`, the left-hand variations are the variations at `a`. -/
theorem signVariationsLeft_eq_signVariationsAt {cs : List R[X]} {a : R}
    (h : ∀ p ∈ cs, p.eval a ≠ 0) : signVariationsLeft cs a = signVariationsAt cs a :=
  (signVariationsAt_eq_left fun p hp => (derivSignLeft_eq_sign_eval p (h p hp)).symm).symm

end Basic

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

end OrderedRing

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable [IsRealClosed R]

section Chain

variable {p f : R[X]} {cs : List R[X]}

end Chain

section SturmSeq

variable {a b : R}

end SturmSeq

end TauCeti.Sturm
