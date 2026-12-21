/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/PseudoHyperbolic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* The Riemann mapping theorem development of leanprover-community/mathlib4#33505, and the parts
  of it already in Mathlib: `Mathlib/Analysis/Complex/RiemannMapping.lean` and
  `Mathlib/Analysis/Complex/BranchLogRoot.lean`.
 -/
module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex Metric Set
open scoped ComplexConjugate

/-- The pseudo-hyperbolic expression on `ℂ`, written as a total real-valued function.

On the open unit disc this is the pseudo-hyperbolic expression.  Outside the disc the same
formula is still meaningful as a total expression in Lean, with division by zero evaluating
to zero as usual. -/
noncomputable def pseudoHyperbolicExpr (z w : ℂ) : ℝ :=
  ‖(z - w) / (1 - (starRingEnd ℂ) w * z)‖

/-- The defining formula for the pseudo-hyperbolic expression. -/
-- `by rfl`, not a term-mode `rfl`: this theorem is exported, so a term proof would require
-- `pseudoHyperbolicExpr` to be `@[expose]`d for importing modules to unfold it.
lemma pseudoHyperbolicExpr_def (z w : ℂ) :
    pseudoHyperbolicExpr z w = ‖(z - w) / (1 - (starRingEnd ℂ) w * z)‖ :=
  by rfl

/-- The pseudo-hyperbolic expression as a quotient of two real norms, the form in which it is
compared with the Euclidean distance `‖z - w‖`. -/
lemma pseudoHyperbolicExpr_eq_norm_div_norm (z w : ℂ) :
    pseudoHyperbolicExpr z w = ‖z - w‖ / ‖1 - (starRingEnd ℂ) w * z‖ := by
  rw [pseudoHyperbolicExpr_def, norm_div]

/-- The denominator in the pseudo-hyperbolic expression is nonzero when `z` lies in the closed
unit disc and `w` in the open unit disc. -/
lemma one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    1 - (starRingEnd ℂ) w * z ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (x := (starRingEnd ℂ) w * z)
    (by
      rw [norm_mul, norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hw)).ne_zero

/-- For bundled unit-disc points, the denominator in the pseudo-hyperbolic expression is
nonzero. -/
lemma one_sub_conj_mul_ne_zero_unitDisc (z w : Complex.UnitDisc) :
    1 - (starRingEnd ℂ) (w : ℂ) * (z : ℂ) ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one z.norm_lt_one.le w.norm_lt_one

/-- On the open unit disc, the hyperbolic defect `1 - ‖z‖ ^ 2` is positive. -/
lemma one_sub_sq_norm_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 :=
  sub_pos.2 (pow_lt_one₀ (norm_nonneg z) hz two_ne_zero)

/-- When `z` lies in the closed unit disc and `w` in the open unit disc, the denominator in the
pseudo-hyperbolic expression has positive norm. This is a positivity side condition used when
manipulating inequalities involving this denominator. -/
lemma norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    0 < ‖1 - (starRingEnd ℂ) w * z‖ :=
  norm_pos_iff.mpr (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz hw)

/-- **Poincaré defect identity (norm form).** The difference of the squared norms of the Moebius
denominator and numerator factors is the product of the two hyperbolic defects:
`‖1 - conj w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)`. -/
lemma norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z w : ℂ) :
    ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

/-- For two points of norm less than one, the numerator norm is smaller than the denominator
norm in the pseudo-hyperbolic expression. -/
lemma norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖z - w‖ < ‖1 - (starRingEnd ℂ) w * z‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have := norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w
  have := mul_pos (one_sub_sq_norm_pos_of_norm_lt_one hz) (one_sub_sq_norm_pos_of_norm_lt_one hw)
  linarith

/-- The pseudo-hyperbolic expression of two points of norm less than one is strictly less
than one. -/
lemma pseudoHyperbolicExpr_lt_one_of_norm_lt_one {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pseudoHyperbolicExpr z w < 1 := by
  rw [pseudoHyperbolicExpr_eq_norm_div_norm,
    div_lt_one (norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw)]
  exact norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hz hw

/-- The pseudo-hyperbolic expression of two bundled unit-disc points is strictly less
than one. -/
lemma pseudoHyperbolicExpr_lt_one_unitDisc (z w : Complex.UnitDisc) :
    pseudoHyperbolicExpr (z : ℂ) (w : ℂ) < 1 :=
  pseudoHyperbolicExpr_lt_one_of_norm_lt_one z.norm_lt_one w.norm_lt_one

end TauCeti
