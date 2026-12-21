/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Dixon.Liouville` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Dixon/Liouville.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Dixon.Def
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Dixon.FunctionDiff
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Dixon.H2.Bound
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Winding.Vanishing
import Mathlib.Analysis.Complex.Liouville

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Complex MeasureTheory Set Filter

open scoped Real Interval Topology

namespace TauCeti.Contour

variable {f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {P : Set ℝ}

/-- **The Dixon function eventually agrees with `dixonH2` along `cocompact ℂ`.** For a closed curve
`γ` continuous on `uIcc a b`, differentiable off a countable set, with interval-integrable
derivative and image in `U`, every `w` far from the origin lies off the curve with winding number
`0` (`windingNumber_eventually_zero_cocompact`). There `dixonFunction = dixonH2`: off `U` by
definition, and on `U` because the vanishing winding number collapses the `h₁`/`h₂` identity. -/
private theorem dixonFunction_eventually_eq_dixonH2 (hf : ContinuousOn f U)
    (hγ_cont : ContinuousOn γ (uIcc a b)) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b) (hclosed : γ a = γ b)
    (hP : P.Countable) (hγ_diff : ∀ t ∈ Ioo (min a b) (max a b) \ P, DifferentiableAt ℝ γ t) :
    dixonFunction f U γ a b =ᶠ[cocompact ℂ] dixonH2 f γ a b := by
  filter_upwards [windingNumber_eventually_zero_cocompact hclosed hP hγ_cont hγ_diff hderiv_int]
    with w ⟨hoff, hwn⟩
  exact dixonFunction_eq_dixonH2_of_windingNumber_zero hγ_cont hderiv_int
    (cauchy_integrand_intervalIntegrable hf hγ_cont hγU hderiv_int hoff) hoff hwn

/-- **The Dixon function tends to `0` along `cocompact ℂ`.** It eventually agrees with `dixonH2`,
which tends to `0` by the `L¹` decay bound: the image of the compact interval `uIcc a b` is bounded
(`IsCompact.exists_bound_of_continuousOn`), and the weight `f (γ ·) * deriv γ` is
interval-integrable (continuous `f ∘ γ` times the interval-integrable derivative). -/
private theorem dixonFunction_tendsto_zero (hf : ContinuousOn f U)
    (hγ_cont : ContinuousOn γ (uIcc a b)) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b) (hclosed : γ a = γ b)
    (hP : P.Countable) (hγ_diff : ∀ t ∈ Ioo (min a b) (max a b) \ P, DifferentiableAt ℝ γ t) :
    Tendsto (dixonFunction f U γ a b) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hγ_cont
  have hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b :=
    hderiv_int.continuousOn_mul (hf.comp hγ_cont hγU)
  exact (dixonH2_tendsto_zero_of_integrable (fun t ht ↦ hR t (uIoc_subset_uIcc ht)) hg).congr'
    (dixonFunction_eventually_eq_dixonH2 hf hγ_cont hγU hderiv_int hclosed hP hγ_diff).symm

/-- **The Dixon function is identically zero (Liouville).** For a closed curve `γ`, null-homologous
in an open set `U` (continuous on `uIcc a b`, differentiable off a countable set, with
interval-integrable derivative and image in `U`) and `f` differentiable on `U`, the entire function
`dixonFunction f U γ a b` tends to `0` at infinity, so Liouville's theorem forces it to vanish at
every point. -/
theorem dixonFunction_eq_zero (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hγ_cont : ContinuousOn γ (uIcc a b)) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b) (hclosed : γ a = γ b)
    (hP : P.Countable) (hγ_diff : ∀ t ∈ Ioo (min a b) (max a b) \ P, DifferentiableAt ℝ γ t)
    (h_null : IsNullHomologous γ a b U) (w : ℂ) : dixonFunction f U γ a b w = 0 := by
  have h_entire :=
    differentiable_dixonFunction hU hf hγ_cont hγU hderiv_int hP hγ_diff h_null
  exact h_entire.apply_eq_of_tendsto_cocompact w
    (dixonFunction_tendsto_zero hf.continuousOn hγ_cont hγU hderiv_int hclosed hP hγ_diff)

end TauCeti.Contour
