/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Polynomial.QuadraticDiscriminant` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Polynomial/QuadraticDiscriminant.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.Perfect
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Polynomial

end Polynomial

namespace TauCeti

open _root_.Polynomial

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A quadratic with negative discriminant is positive at every argument exactly when its
leading coefficient is positive. -/
theorem quadratic_pos_iff_of_discrim_neg {a b c : R} (hd : discrim a b c < 0) (x : R) :
    0 < (C a * X ^ 2 + C b * X + C c).eval x ↔ 0 < a := by
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have ha0 : a ≠ 0 := by
    intro ha
    subst a
    simp only [discrim, zero_mul, mul_zero, sub_zero] at hd
    nlinarith [sq_nonneg b]
  have hsq : ∀ s : R, discrim a b c ≠ s ^ 2 := by
    intro s hs
    exact (not_le.mpr hd) (by rw [hs]; exact sq_nonneg s)
  have hne : a * x ^ 2 + b * x + c ≠ 0 := by
    simpa only [sq] using quadratic_ne_zero_of_discrim_ne_sq hsq x
  constructor
  · intro hx
    rcases lt_or_gt_of_ne ha0 with ha | ha
    · have hnonneg := nonneg_of_discrim_le_zero (a := -a) (b := -b) (c := -c)
        (by simpa only [neg_pos] using ha)
        (by simpa only [discrim_neg] using hd.le) x 1
      simp only [one_pow, mul_one] at hnonneg
      nlinarith
    · exact ha
  · intro ha
    have hnonneg := nonneg_of_discrim_le_zero ha hd.le x 1
    simp only [one_pow, mul_one] at hnonneg
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- With negative discriminant, a quadratic is negative everywhere exactly when its
leading coefficient is negative. -/
theorem quadratic_neg_iff_of_discrim_neg {a b c : R} (hd : discrim a b c < 0) (x : R) :
    (C a * X ^ 2 + C b * X + C c).eval x < 0 ↔ a < 0 := by
  have h := quadratic_pos_iff_of_discrim_neg (a := -a) (b := -b) (c := -c)
    (by simpa only [discrim_neg] using hd) x
  have heq : (C (-a) * X ^ 2 + C (-b) * X + C (-c)).eval x =
      -(C a * X ^ 2 + C b * X + C c).eval x := by
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  simpa only [heq, neg_pos] using h

end TauCeti

end
