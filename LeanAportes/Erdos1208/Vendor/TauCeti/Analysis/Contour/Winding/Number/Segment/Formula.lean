/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Winding.Number.Segment.Formula` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Winding/Number/Segment/Formula.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* L. Ahlfors, *Complex Analysis*, Chapter 4, §2.1.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Number.Affine
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.LogDerivFTC
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Complex Filter MeasureTheory Metric Set

open scoped Topology

namespace TauCeti.Contour

variable {v z₀ q : ℂ} {a b s : ℝ}

private theorem windingNumber_eq_integral_inv_sub (hv : v ≠ 0)
    (hne : ∀ t ∈ uIcc a b, (t : ℂ) - q ≠ 0) :
    windingNumber (fun t : ℝ ↦ v * (t : ℂ) + z₀) a b (v * q + z₀)
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, ((t : ℂ) - q)⁻¹ := by
  rw [windingNumber_affine (γ := fun t : ℝ ↦ (t : ℂ)) (c := v) (d := z₀) (z₀ := q) hv]
  have h_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ)) (uIcc a b) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ)).continuousOn
  have h_avoid : ∀ t ∈ uIcc a b, (t : ℂ) ≠ q := fun t ht h ↦ hne t ht (by rw [h, sub_self])
  have h_integrand : ∀ t : ℝ,
      ((t : ℂ) - q)⁻¹ * deriv (fun t : ℝ ↦ (t : ℂ)) t = ((t : ℂ) - q)⁻¹ := by
    intro t
    have : deriv (fun t : ℝ ↦ (t : ℂ)) t = 1 := ofRealCLM.hasDerivAt.deriv
    rw [this, mul_one]
  have h_intble : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) - q)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ hne t ht
  have h_int : IntervalIntegrable
      (fun t : ℝ ↦ ((t : ℂ) - q)⁻¹ * deriv (fun t : ℝ ↦ (t : ℂ)) t)
      volume a b :=
    h_intble.congr fun t _ ↦ (h_integrand t).symm
  rw [windingNumber_eq_integral_of_avoidance h_cont h_avoid h_int]
  congr 1
  exact intervalIntegral.integral_congr (fun t _ ↦ h_integrand t)

/-- **The winding number of a straight segment about a point beside it** is the increment of the
principal logarithm, valid whenever `(t : ℂ) - q` lies in the slit plane throughout `[a, b]`.
This covers both the nonreal case (`q.im ≠ 0`) and real points below the segment
(`q.re < min a b`). -/
theorem windingNumber_segment (hv : v ≠ 0)
    (hslit : ∀ t ∈ uIcc a b, (t : ℂ) - q ∈ slitPlane) :
    windingNumber (fun t : ℝ ↦ v * (t : ℂ) + z₀) a b (v * q + z₀)
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (log ((b : ℂ) - q) - log ((a : ℂ) - q)) := by
  have hne : ∀ t ∈ uIcc a b, (t : ℂ) - q ≠ 0 := fun t ht ↦ slitPlane_ne_zero (hslit t ht)
  rw [windingNumber_eq_integral_inv_sub hv hne]
  congr 1
  have h_intble : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) - q)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ hne t ht
  have h_div : (fun t : ℝ ↦ ((t : ℂ) - q)⁻¹) = fun t : ℝ ↦ 1 / ((t : ℂ) - q) := by
    ext t
    rw [one_div]
  rw [h_div]
  exact integral_deriv_div_eq_log_sub_log countable_empty
    (by fun_prop) (fun t _ ↦ (ofRealCLM.hasDerivAt.sub_const q))
    (fun t ht ↦ hslit t ht) (h_intble.congr fun t _ ↦ by rw [one_div])

/-- **The winding number of a straight segment about a nonreal point.** Specialization of
`windingNumber_segment` when `q.im ≠ 0`, which guarantees the slit-plane condition. -/
theorem windingNumber_segment_of_im_ne_zero (hv : v ≠ 0) (hq : q.im ≠ 0) :
    windingNumber (fun t : ℝ ↦ v * (t : ℂ) + z₀) a b (v * q + z₀)
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (log ((b : ℂ) - q) - log ((a : ℂ) - q)) :=
  windingNumber_segment hv (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inr (by simpa using hq)))

end TauCeti.Contour
