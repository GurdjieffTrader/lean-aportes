/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Dixon.H2.Bound` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Dixon/H2/Bound.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Dixon.Def
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Curve.IntegralBound

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Complex MeasureTheory Set Filter

open scoped Real Interval Topology

namespace TauCeti.Contour

variable {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}

/-- **A `C / (‖w‖ - R)` bound forces decay along `cocompact`.** If `‖F w‖ ≤ C / (‖w‖ - R)` for every
`w` with `R < ‖w‖`, then `F` tends to `0` along `cocompact ℂ`: outside a large closed ball the bound
drops below any `ε > 0`. Shared scaffolding for the uniform and `L¹` decay lemmas below. -/
private theorem tendsto_zero_cocompact_of_norm_le_div {F : ℂ → ℂ} {R C : ℝ}
    (hbound : ∀ w : ℂ, R < ‖w‖ → ‖F w‖ ≤ C / (‖w‖ - R)) :
    Tendsto F (cocompact ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_zero_right]
  filter_upwards [(isCompact_closedBall (0 : ℂ)
      (max R (R + C / ε))).compl_mem_cocompact] with w hw
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
  have hRw : R < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
  have hpos : 0 < ‖w‖ - R := by linarith
  calc ‖F w‖ ≤ C / (‖w‖ - R) := hbound w hRw
    _ < ε := by
        rw [div_lt_iff₀ hpos]
        have h2 : C / ε < ‖w‖ - R := by
          linarith [lt_of_le_of_lt (le_max_right _ _) hw]
        rw [div_lt_iff₀ hε] at h2
        linarith [mul_comm ε (‖w‖ - R)]

/-- **`L¹` norm bound for `dixonH2`.** When `‖w‖ > R`, `R` bounds `‖γ‖` on `Ι a b`, and the weight
`f (γ ·) * deriv γ` is interval-integrable, `dixonH2` is bounded by that weight's `L¹` norm divided
by `‖w‖ - R`. Unlike `dixonH2_norm_le` this needs no uniform bound on the integrand, so it applies
to raw curves whose derivative is only interval-integrable: rewrite the integrand as
`(γ t - w)⁻¹ • (f (γ t) * deriv γ t)` and apply `norm_integral_inv_sub_smul_le`. Only the bound on
the half-open interval `Ι a b` is needed. -/
theorem dixonH2_norm_le_of_integrable {R : ℝ} (hR : ∀ t ∈ Ι a b, ‖γ t‖ ≤ R)
    (hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b) {w : ℂ} (hw : R < ‖w‖) :
    ‖dixonH2 f γ a b w‖ ≤ (∫ t in Ι a b, ‖f (γ t) * deriv γ t‖) / (‖w‖ - R) := by
  have hcongr : (∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t)
      = ∫ t in a..b, (γ t - w)⁻¹ • (f (γ t) * deriv γ t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul]; ring
  rw [dixonH2_def, hcongr]
  exact norm_integral_inv_sub_smul_le hg hR hw

/-- **`dixonH2 f γ a b` tends to `0` along `cocompact ℂ` (`L¹` form).** The `L¹` norm bound
`dixonH2_norm_le_of_integrable` is already of the form `C / (‖w‖ - R)`, so
`tendsto_zero_cocompact_of_norm_le_div` applies; the interval-integrable weight replaces the uniform
bound of `dixonH2_tendsto_zero`. -/
theorem dixonH2_tendsto_zero_of_integrable {R : ℝ} (hR : ∀ t ∈ Ι a b, ‖γ t‖ ≤ R)
    (hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b) :
    Tendsto (dixonH2 f γ a b) (cocompact ℂ) (nhds 0) :=
  tendsto_zero_cocompact_of_norm_le_div fun _ hw ↦ dixonH2_norm_le_of_integrable hR hg hw

end TauCeti.Contour
