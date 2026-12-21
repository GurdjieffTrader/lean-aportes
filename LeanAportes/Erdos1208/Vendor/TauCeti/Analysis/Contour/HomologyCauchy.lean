/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.HomologyCauchy` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/HomologyCauchy.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Dixon.Def
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Analysis.Calculus.FDeriv.Mul
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Cauchy.IntegralFormula
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Curve.Distance
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Dixon.FunctionDiff
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Dixon.Liouville

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Complex MeasureTheory Set

open scoped Real Interval

namespace TauCeti.Contour

/-- **Homology Cauchy theorem with a supplied off-curve point.** Let `γ` be a closed curve in an
open set `U`, continuous on `uIcc a b`, differentiable off a countable set, with
interval-integrable derivative, and null-homologous in `U`. If `f` is holomorphic on `U` and `w₀`
is a point not lying on the curve, then
`∫ t in a..b, deriv γ t • f (γ t) = 0`. The integrand-level form of the homology Cauchy theorem;
`homologyCauchyTheorem` below supplies the off-curve point and discharges the regularity from
`IsPiecewiseC1On`. -/
theorem homologyCauchyTheorem_of_point_off_curve {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} {P : Set ℝ} {w₀ : ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hγ_cont : ContinuousOn γ (uIcc a b)) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b) (hclosed : γ a = γ b)
    (hP : P.Countable) (hγ_diff : ∀ t ∈ Ioo (min a b) (max a b) \ P, DifferentiableAt ℝ γ t)
    (h_null : IsNullHomologous γ a b U) (hw₀off : ∀ t ∈ uIcc a b, γ t ≠ w₀) :
    ∫ t in a..b, deriv γ t • f (γ t) = 0 := by
  have hg : DifferentiableOn ℂ (fun z ↦ (z - w₀) * f z) U := by
    fun_prop
  have h_int_mul : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b :=
    hderiv_int.continuousOn_mul (hf.continuousOn.comp hγ_cont hγU)
  have h_int : IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume a b := by
    rw [intervalIntegrable_iff] at h_int_mul ⊢
    exact h_int_mul.congr_fun (fun t _ ↦ by rw [smul_eq_mul, mul_comm]) measurableSet_uIoc
  have h_zero := dixonFunction_eq_zero hU hg hγ_cont hγU hderiv_int hclosed hP hγ_diff h_null w₀
  by_cases hw₀U : w₀ ∈ U
  · exact intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero hγ_cont w₀ hw₀U hw₀off
      h_zero h_int (intervalIntegrable_inv_sub_mul_deriv hγ_cont hw₀off hderiv_int)
  · rw [dixonFunction_eq_dixonH2 hw₀U, dixonH2_def] at h_zero
    rw [← h_zero]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hw₀off t ht)), smul_eq_mul, mul_comm]

/-- **The homology Cauchy theorem.** Let `γ` be a closed piecewise-`C¹` curve on `[[a, b]]`,
null-homologous in an open set `Ω` containing it, and let `f` be holomorphic on `Ω`. Then the
contour integral of `f` along `γ` vanishes: `∫ t in a..b, deriv γ t • f (γ t) = 0`.

Dixon's argument: the piecewise-`C¹` regularity supplies continuity, differentiability off the
finitely many breakpoints, and interval-integrability of `deriv γ` (the `IsPiecewiseC1On` API);
the compact curve image cannot exhaust the open `Ω`, giving a base point `w₀ ∈ Ω` off the curve
(`exists_mem_off_curve`); and `homologyCauchyTheorem_of_point_off_curve` — vanishing of the glued
Dixon function by Liouville, then the Cauchy integral formula at `w₀` — concludes. -/
theorem homologyCauchyTheorem {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (γ : ℝ → ℂ) (a b : ℝ)
    (hγ_pc1 : IsPiecewiseC1On γ a b) (hγ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b)
    (hf : DifferentiableOn ℂ f Ω) (hnull : IsNullHomologous γ a b Ω) :
    ∫ t in a..b, deriv γ t • f (γ t) = 0 := by
  obtain ⟨P, hP, hγ_diff⟩ := hγ_pc1.exists_countable_differentiableAt
  -- Mathlib keeps path-connectedness of real vector spaces out of instance search.
  have : PathConnectedSpace ℂ := IsTopologicalAddGroup.pathConnectedSpace
  obtain ⟨w₀, -, hw₀off⟩ := exists_mem_off_curve hΩ hγ_pc1.continuousOn hγ
  exact homologyCauchyTheorem_of_point_off_curve hΩ hf hγ_pc1.continuousOn hγ
    hγ_pc1.intervalIntegrable_deriv hclosed hP hγ_diff hnull hw₀off

end TauCeti.Contour

end
