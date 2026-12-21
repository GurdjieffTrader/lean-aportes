/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.FieldTheory.RealClosure.Complexification` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/FieldTheory/RealClosure/Complexification.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Order.Ring.Square
public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Ring.Semireal
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.FieldTheory.IsRealClosed.Real
import LeanAportes.Erdos1208.Vendor.TauCeti.FieldTheory.RealClosure.Sqrt
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Order.Ring.Ordering.Semireal

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace QuadraticAlgebra

open TauCeti.RealClosure

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable [IsRealClosed R]

private noncomputable def complex_sqrt_magnitude
    (a b : R) : R :=
  nonnegSqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))

private theorem complex_sqrt_magnitude_ge_abs
    (a b : R) :
    |a| ≤ complex_sqrt_magnitude a b := by
  have hm0 : 0 ≤ complex_sqrt_magnitude a b :=
    nonnegSqrt_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have hm : (complex_sqrt_magnitude a b) ^ 2 = a ^ 2 + b ^ 2 :=
    sq_nonnegSqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
  apply (sq_le_sq₀ (abs_nonneg a) hm0).mp
  rw [sq_abs, hm]
  nlinarith [sq_nonneg b]

private theorem complex_sqrt_radicands_nonneg
    (a b : R) :
    0 ≤ (complex_sqrt_magnitude a b + a) / 2 ∧
      0 ≤ (complex_sqrt_magnitude a b - a) / 2 := by
  have h' := complex_sqrt_magnitude_ge_abs a b
  constructor <;> apply div_nonneg (by linarith [neg_abs_le a, le_abs_self a]) (by norm_num)

private noncomputable def complex_sqrt_real_part
    (a b : R) : R :=
  nonnegSqrt (complex_sqrt_radicands_nonneg a b).1

private noncomputable def complex_sqrt_imag_part
    (a b : R) : R :=
  nonnegSqrt (complex_sqrt_radicands_nonneg a b).2

/-- The square root in `R[i]` whose real part is nonnegative and whose imaginary part is
nonnegative when the input's imaginary part is nonnegative, and nonpositive otherwise. -/
noncomputable def _root_.QuadraticAlgebra.sqrt
    (z : QuadraticAlgebra R (-1) 0) : QuadraticAlgebra R (-1) 0 := by
  exact ⟨complex_sqrt_real_part z.re z.im,
    if 0 ≤ z.im then complex_sqrt_imag_part z.re z.im
    else -complex_sqrt_imag_part z.re z.im⟩

/-- The coordinates of the chosen square root satisfy the equations obtained by squaring. -/
theorem _root_.QuadraticAlgebra.sqrt_coordinates
    (z : QuadraticAlgebra R (-1) 0) :
    z.sqrt.re ^ 2 - z.sqrt.im ^ 2 = z.re ∧ 2 * z.sqrt.re * z.sqrt.im = z.im := by
  let a := z.re
  let b := z.im
  let m := complex_sqrt_magnitude a b
  let s := complex_sqrt_real_part a b
  let q := complex_sqrt_imag_part a b
  have hm : m ^ 2 = a ^ 2 + b ^ 2 :=
    sq_nonnegSqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have hs0 : 0 ≤ s := nonnegSqrt_nonneg (complex_sqrt_radicands_nonneg a b).1
  have hs : s ^ 2 = (m + a) / 2 :=
    sq_nonnegSqrt (complex_sqrt_radicands_nonneg a b).1
  have hq0 : 0 ≤ q := nonnegSqrt_nonneg (complex_sqrt_radicands_nonneg a b).2
  have hq : q ^ 2 = (m - a) / 2 :=
    sq_nonnegSqrt (complex_sqrt_radicands_nonneg a b).2
  have hreal : s ^ 2 - q ^ 2 = a := by
    rw [hs, hq]
    ring
  have hprod_sq : (2 * s * q) ^ 2 = |b| ^ 2 := by
    calc
      (2 * s * q) ^ 2 = 4 * s ^ 2 * q ^ 2 := by ring
      _ = 4 * ((m + a) / 2) * ((m - a) / 2) := by rw [hs, hq]
      _ = b ^ 2 := by nlinarith [hm]
      _ = |b| ^ 2 := by rw [sq_abs]
  have hprod_nonneg : 0 ≤ 2 * s * q := mul_nonneg (mul_nonneg (by norm_num) hs0) hq0
  have hprod : 2 * s * q = |b| :=
    (sq_eq_sq₀ hprod_nonneg (abs_nonneg b)).mp hprod_sq
  have himag : 2 * s * (if 0 ≤ b then q else -q) = b := by
    by_cases hb : 0 ≤ b
    · simpa [hb, abs_of_nonneg hb] using hprod
    · have hbneg : b < 0 := lt_of_not_ge hb
      rw [ite_eq_right hb]
      calc
        2 * s * -q = -(2 * s * q) := by ring
        _ = -|b| := by rw [hprod]
        _ = b := by simp [abs_of_neg hbneg]
  have ha_def : a = z.re := rfl
  have hb_def : b = z.im := rfl
  have hs_def : s = complex_sqrt_real_part a b := rfl
  have hq_def : q = complex_sqrt_imag_part a b := rfl
  simp only [QuadraticAlgebra.sqrt, ← ha_def, ← hb_def, ← hs_def, ← hq_def]
  constructor
  · by_cases hb : 0 ≤ b <;> simp [hb, hreal]
  · exact himag

/-- The chosen square root squares to its input. -/
@[simp]
theorem _root_.QuadraticAlgebra.sq_sqrt
    (z : QuadraticAlgebra R (-1) 0) : z.sqrt ^ 2 = z := by
  rw [pow_two]
  obtain ⟨hre, him⟩ := QuadraticAlgebra.sqrt_coordinates z
  have hmul : z = z.sqrt * z.sqrt := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul]
      linear_combination -hre
    · simp only [QuadraticAlgebra.im_mul]
      linear_combination -him
  exact hmul.symm

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Every element of `R[i]` is a square when `R` is real closed, without choosing an order. -/
theorem isSquare (z : QuadraticAlgebra R (-1) 0) : IsSquare z := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  let := o
  have := ho
  use z.sqrt
  simpa [pow_two] using (QuadraticAlgebra.sq_sqrt z).symm

end QuadraticAlgebra
