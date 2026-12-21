/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Curve.Integrability` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Curve/Integrability.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

namespace TauCeti.Contour

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {γ : ℝ → ℂ} {f : ℂ → E} {a b : ℝ}

/-- Along a piecewise-`C¹` curve, the product of the curve velocity with a function continuous on
the curve image is interval-integrable. This is the vector-valued contour integrand
`t ↦ deriv γ t • f (γ t)`. -/
theorem _root_.TauCeti.IsPiecewiseC1On.intervalIntegrable_deriv_smul_comp
    (hγ : IsPiecewiseC1On γ a b) (hf : ContinuousOn f (γ '' uIcc a b)) :
    IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume a b :=
  hγ.intervalIntegrable_deriv.smul_continuousOn
    (hf.comp hγ.continuousOn (mapsTo_image γ (uIcc a b)))

/-- Ambient-set form of `IsPiecewiseC1On.intervalIntegrable_deriv_smul_comp`: it suffices for `f`
to be continuous on a set `s` containing the curve image. -/
theorem _root_.TauCeti.IsPiecewiseC1On.intervalIntegrable_deriv_smul_comp_of_mapsTo {s : Set ℂ}
    (hγ : IsPiecewiseC1On γ a b) (hf : ContinuousOn f s) (hγs : MapsTo γ (uIcc a b) s) :
    IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume a b :=
  hγ.intervalIntegrable_deriv_smul_comp (hf.mono (image_subset_iff.mpr hγs))

end TauCeti.Contour

end
