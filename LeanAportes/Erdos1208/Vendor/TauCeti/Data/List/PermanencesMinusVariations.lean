/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Data.List.PermanencesMinusVariations` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Data/List/PermanencesMinusVariations.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*,
second edition, Chapter 4 (permanences minus variations of signed subresultants).
 -/
module

public import Mathlib.Data.List.SignVariations
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

private def gapWeight (k : ℕ) : ℤ :=
  if Even k then (-1) ^ (Nat.choose k 2) else 0

private def pmvAux (a : SignType) (k : ℕ) : List SignType → ℤ
  | [] => 0
  | b :: l => if b = 0 then pmvAux a (k + 1) l
    else gapWeight k * (a : ℤ) * (b : ℤ) + pmvAux b 0 l

private theorem pmvAux_zero (k : ℕ) (l : List SignType) :
    pmvAux 0 k l = pmvAux 0 0 l := by
  induction l generalizing k with
  | nil => rfl
  | cons b l ih => by_cases hb : b = 0 <;> simp [pmvAux, hb, ih]

private theorem pmvAux_replicate_append (a : SignType) (k n : ℕ) (l : List SignType) :
    pmvAux a k (List.replicate n 0 ++ l) = pmvAux a (k + n) l := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, pmvAux, ih, Nat.add_right_comm k 1 n, ← add_assoc]

private theorem pmvAux_replicate (a : SignType) (k n : ℕ) :
    pmvAux a k (List.replicate n 0) = 0 := by
  simpa [pmvAux] using pmvAux_replicate_append a k n []

/-- Sum over consecutive nonzero entries, retaining the parity and length of
each intervening zero gap. Leading and trailing zeros contribute nothing. -/
def _root_.List.permanencesMinusVariations {R : Type*} [Zero R] [LinearOrder R]
    (l : List R) : ℤ := pmvAux 0 0 (l.map SignType.sign)

variable {R S : Type*} [Zero R] [LinearOrder R] [Zero S] [LinearOrder S]

@[simp] theorem _root_.List.permanencesMinusVariations_zero_cons (l : List R) :
    (0 :: l).permanencesMinusVariations = l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux, pmvAux_zero]

@[simp] theorem _root_.List.permanencesMinusVariations_singleton (a : R) :
    [a].permanencesMinusVariations = 0 := by
  simp [List.permanencesMinusVariations, pmvAux]

/-- A prefix of zeros is ignored. -/
@[simp] theorem _root_.List.permanencesMinusVariations_replicate_zero_append
    (n : ℕ) (l : List R) :
    (List.replicate n 0 ++ l).permanencesMinusVariations =
      l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux_replicate_append, pmvAux_zero]

private theorem pmvAux_append_replicate (a : SignType) (k n : ℕ) (l : List SignType) :
    pmvAux a k (l ++ List.replicate n 0) = pmvAux a k l := by
  induction l generalizing a k with
  | nil => simp [pmvAux, pmvAux_replicate]
  | cons b l ih => simp [pmvAux, ih]

/-- A suffix of zeros is ignored. -/
@[simp] theorem _root_.List.permanencesMinusVariations_append_replicate_zero
    (l : List R) (n : ℕ) :
    (l ++ List.replicate n 0).permanencesMinusVariations =
      l.permanencesMinusVariations := by
  simp [List.permanencesMinusVariations, pmvAux_append_replicate]

/-- A list with only its head possibly nonzero has no adjacent nonzero pair. -/
@[simp] theorem _root_.List.permanencesMinusVariations_cons_replicate_zero
    (a : R) (n : ℕ) : (a :: List.replicate n 0).permanencesMinusVariations = 0 := by
  simpa using List.permanencesMinusVariations_append_replicate_zero [a] n

/-- Recursion across a zero gap ending at a nonzero entry. This also specifies
the sign correction for even gaps and the cancellation for odd gaps. -/
theorem _root_.List.permanencesMinusVariations_cons_replicate_zero_append
    {a b : R} (hb : b ≠ 0) (k : ℕ) (l : List R) :
    (a :: (List.replicate k 0 ++ b :: l)).permanencesMinusVariations =
      (if Even k then (-1 : ℤ) ^ (Nat.choose k 2) *
        (SignType.sign a : ℤ) * (SignType.sign b : ℤ) else 0) +
      (b :: l).permanencesMinusVariations := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [List.permanencesMinusVariations, pmvAux, ha, hb,
      pmvAux_replicate_append, gapWeight]

/-- The statistic depends only on the ordered list of signs, including zeros. -/
theorem _root_.List.permanencesMinusVariations_congr {l : List R} {m : List S}
    (h : l.map SignType.sign = m.map SignType.sign) :
    l.permanencesMinusVariations = m.permanencesMinusVariations := by
  simp only [List.permanencesMinusVariations, h]

/-- Maps preserving the sign of every entry preserve permanences minus variations. -/
theorem _root_.List.permanencesMinusVariations_map {f : R → S} {l : List R}
    (hf : ∀ x ∈ l, SignType.sign (f x) = SignType.sign x) :
    (l.map f).permanencesMinusVariations = l.permanencesMinusVariations :=
  List.permanencesMinusVariations_congr (by rw [List.map_map]; exact List.map_congr_left hf)

@[simp] theorem _root_.List.permanencesMinusVariations_map_sign (l : List R) :
    (l.map SignType.sign).permanencesMinusVariations = l.permanencesMinusVariations :=
  List.permanencesMinusVariations_map fun x _ => by cases SignType.sign x <;> rfl

private theorem pmvAux_neg (a : SignType) (k : ℕ) (l : List SignType) :
    pmvAux (-a) k (l.map (- ·)) = pmvAux a k l := by
  induction l generalizing a k with
  | nil => rfl
  | cons b l ih => simp [pmvAux, ih]

/-- Reversing the sign of every entry preserves the products of consecutive
nonzero signs. -/
theorem _root_.List.permanencesMinusVariations_map_of_sign_eq_neg {f : R → S} {l : List R}
    (hf : ∀ x ∈ l, SignType.sign (f x) = -SignType.sign x) :
    (l.map f).permanencesMinusVariations = l.permanencesMinusVariations := by
  have h : (l.map f).map SignType.sign = (l.map SignType.sign).map (- ·) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left hf
  simp only [List.permanencesMinusVariations, h]
  simpa using pmvAux_neg 0 0 (l.map SignType.sign)

/-- Multiplying every entry by a nonzero constant preserves permanences minus
variations. -/
@[simp] theorem _root_.List.permanencesMinusVariations_map_mul_left {K : Type*} [Ring K]
    [LinearOrder K] [IsStrictOrderedRing K] {c : K} (hc : c ≠ 0) (l : List K) :
    (l.map (c * ·)).permanencesMinusVariations = l.permanencesMinusVariations := by
  rcases hc.lt_or_gt with hc | hc
  · exact List.permanencesMinusVariations_map_of_sign_eq_neg
      fun x _ => by simp [sign_mul, sign_neg hc]
  · exact List.permanencesMinusVariations_map fun x _ => by simp [sign_mul, sign_pos hc]

/-- Rescaling the tail after a zero gap by a nonzero constant `c` and replacing the head `h` by `h'`
does not change permanences minus variations, provided the first entry of the tail is nonzero and,
when the gap has even length, `h` and `c` have together the sign of `h'`. -/
theorem _root_.List.permanencesMinusVariations_cons_replicate_zero_append_map_mul_left
    {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] {h h' c a : K}
    (hc : c ≠ 0) (ha : a ≠ 0) (k : ℕ) (l : List K)
    (hsign : Even k → (SignType.sign h : ℤ) * SignType.sign c = SignType.sign h') :
    (h :: (List.replicate k 0 ++ (a :: l).map (c * ·))).permanencesMinusVariations =
      (h' :: (List.replicate k 0 ++ a :: l)).permanencesMinusVariations := by
  rw [List.map_cons, List.permanencesMinusVariations_cons_replicate_zero_append (mul_ne_zero hc ha),
    ← List.map_cons, List.permanencesMinusVariations_map_mul_left hc,
    List.permanencesMinusVariations_cons_replicate_zero_append ha]
  congr 1
  split_ifs with hk
  · simp only [sign_mul, SignType.coe_mul]
    linear_combination ((-1) ^ k.choose 2 * (SignType.sign a : ℤ)) * hsign hk
  · rfl

end TauCeti
