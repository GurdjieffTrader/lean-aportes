/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Coordinates` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Coordinates.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import LeanAportes.Erdos1208.Vendor.TauCeti.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Complex

/-- The point `h` units off the line `s ↦ v * s` in the direction `v * I` is at distance
`‖v‖ * |h|` from the line point. -/
@[simp]
theorem dist_mul_add_mul_I (v : ℂ) (s h : ℝ) : dist (v * (s + h * I)) (v * s) = ‖v‖ * |h| := by
  rw [dist_eq_norm]
  have : v * (s + h * I) - v * s = v * (h * I) := by ring
  rw [this, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The point `h` units off the line `s ↦ v * s` in the direction `-(v * I)` is at distance
`‖v‖ * |h|` from the line point. -/
@[simp]
theorem dist_mul_sub_mul_I (v : ℂ) (s h : ℝ) : dist (v * (s - h * I)) (v * s) = ‖v‖ * |h| := by
  have := dist_mul_add_mul_I v s (-h)
  rwa [ofReal_neg, neg_mul, ← sub_eq_add_neg, abs_neg] at this

end Complex

namespace TauCeti

section LineThrough

open Complex

variable {v : ℂ} {s : ℝ}

/-- The imaginary part of the coordinate, in the frame of `v`, of the point `v * (s + h * I)`
relative to the line point `v * s` is `h`. -/
@[simp]
theorem mul_add_mul_I_sub_mul_div_im (hv : v ≠ 0) (h : ℝ) :
    ((v * (s + h * I) - v * s) / v).im = h := by
  have : (v * (s + h * I) - v * s) / v = h * I := by
    field_simp
    ring
  rw [this]
  simp only [mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero]

/-- The imaginary part of the coordinate, in the frame of `v`, of the point `v * (s - h * I)`
relative to the line point `v * s` is `-h`. -/
@[simp]
theorem mul_sub_mul_I_sub_mul_div_im (hv : v ≠ 0) (h : ℝ) :
    ((v * (s - h * I) - v * s) / v).im = -h := by
  have := mul_add_mul_I_sub_mul_div_im (v := v) (s := s) hv (-h)
  rwa [ofReal_neg, neg_mul, ← sub_eq_add_neg] at this

end LineThrough

end TauCeti

namespace ContinuousLinearMap

end ContinuousLinearMap
