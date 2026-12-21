/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Polynomial.RealClosed.Sign` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Polynomial/RealClosed/Sign.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
*Algorithms in Real Algebraic Geometry*, second edition, Chapter 2.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.FieldTheory.RealClosure.IVT
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Eval.OneSided
public import Mathlib.Basic.Sign.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Data.Finset.Jumps

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- A polynomial has a constant sign on a root-free interval. -/
theorem sign_eval_const (p : R[X]) {a b : R} (hab : a ≤ b)
    (hz : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  rcases mul_pos_iff.mp (p.eval_mul_pos_of_no_roots hab hz) with h | h
  · rw [sign_pos h.1, sign_pos h.2]
  · rw [sign_neg h.1, sign_neg h.2]

/-- Up to its next root to the right of `r`, a polynomial has its right-hand sign at `r`. -/
theorem sign_eval_eq_derivSignRight (p : R[X]) {r b : R} (hrb : r < b)
    (hz : ∀ x ∈ Set.Ioc r b, p.eval x ≠ 0) :
    SignType.sign (p.eval b) = p.derivSignRight r := by
  obtain ⟨-, u, -, hu, -, hR⟩ := p.exists_derivSignLeft_derivSignRight r
  obtain ⟨y, hry, hy⟩ := exists_between (lt_min hu hrb)
  rw [← hR y ⟨hry, hy.trans_le (min_le_left _ _)⟩]
  exact (p.sign_eval_const (hy.trans_le (min_le_right _ _)).le
    fun x hx => hz x ⟨hry.trans_le hx.1, hx.2⟩).symm

/-- Up to its next root to the left of `r`, a polynomial has its left-hand sign at `r`. -/
theorem sign_eval_eq_derivSignLeft (p : R[X]) {a r : R} (har : a < r)
    (hz : ∀ x ∈ Set.Ico a r, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = p.derivSignLeft r := by
  obtain ⟨l, -, hl, -, hL, -⟩ := p.exists_derivSignLeft_derivSignRight r
  obtain ⟨x, hx, hxr⟩ := exists_between (max_lt hl har)
  rw [← hL x ⟨(le_max_left _ _).trans_lt hx, hxr⟩]
  exact p.sign_eval_const ((le_max_right _ _).trans_lt hx).le
    fun y hy => hz y ⟨hy.1, hy.2.trans_lt hxr⟩

/-- If a polynomial has no zeros in `[a, b]` except possibly at an interior point `r`, its
endpoint signs are its one-sided signs at `r`. Multiple roots and nonroots are allowed. -/
theorem signs_at_isolated_point (p : R[X]) {a r b : R} (har : a < r) (hrb : r < b)
    (hz : ∀ x ∈ Set.Icc a b, x ≠ r → p.eval x ≠ 0) :
    SignType.sign (p.eval a) = p.derivSignLeft r ∧
      SignType.sign (p.eval b) = p.derivSignRight r :=
  ⟨p.sign_eval_eq_derivSignLeft har fun x hx => hz x ⟨hx.1, hx.2.le.trans hrb.le⟩ hx.2.ne,
    p.sign_eval_eq_derivSignRight hrb fun x hx => hz x ⟨har.le.trans hx.1.le, hx.2⟩ hx.1.ne'⟩

/-- Between two nonroots, the change of sign of a polynomial is the sum of the jumps of its
one-sided signs at the roots in between. Multiple roots are allowed. -/
theorem sign_eval_sub_sign_eval_eq_sum (p : R[X]) {a b : R} (hab : a < b) (ha : p.eval a ≠ 0)
    (hb : p.eval b ≠ 0) :
    (SignType.sign (p.eval b) : ℤ) - SignType.sign (p.eval a) =
      ∑ x ∈ p.roots.toFinset.filter (fun x => a < x ∧ x < b),
        ((p.derivSignRight x : ℤ) - p.derivSignLeft x) := by
  classical
  have hp : p ≠ 0 := fun h => ha (by simp [h])
  have hS (x : R) : x ∈ p.roots.toFinset ↔ p.eval x = 0 := by simp [mem_roots hp]
  -- Telescope the negated sign over the roots: it is constant on root-free intervals, and at an
  -- isolated root it changes by the jump of the one-sided signs.
  have h := Finset.sum_jumps p.roots.toFinset (fun x => -(SignType.sign (p.eval x) : ℤ))
    (fun x => (p.derivSignRight x : ℤ) - p.derivSignLeft x)
    (fun c d _ _ hcd hn => by
      rw [p.sign_eval_const hcd.le fun x hx hx0 => hn x ((hS x).2 hx0) hx])
    (fun c r d _ _ hcr hrd _ hn => by
      obtain ⟨hc, hd⟩ := p.signs_at_isolated_point hcr hrd fun x hx hxr hx0 =>
        hxr (hn x ((hS x).2 hx0) hx)
      rw [hc, hd]
      ring)
    hab (by simpa [hS] using ha) (by simpa [hS] using hb)
  rw [← h]
  ring

end Polynomial
