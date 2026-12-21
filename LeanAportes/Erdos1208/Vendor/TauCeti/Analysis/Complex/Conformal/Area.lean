/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Area` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Area.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, §2.2 (the length–area method).
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX.
* P. L. Duren, *Univalent Functions*, Ch. 2 (the area theorem).
 -/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Operator.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Complex.Determinant

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Bornology Complex MeasureTheory Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set ℂ} {f : ℂ → ℂ}

/-- At each point of a set `s` at which `f` is complex differentiable, the `ℝ`-linear derivative of
`f` relative to `s` is multiplication by `deriv f z`. This is the family of derivatives the
change-of-variables formula is applied to. -/
private theorem hasFDerivWithinAt_smulRight_deriv (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∀ z ∈ s, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) s z :=
  fun z hz => ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- The pointwise area distortion, in the form the change-of-variables formula produces it for
Bochner integrals. -/
private theorem abs_det_restrictScalars_smulRight_one (c : ℂ) :
    |((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det| = ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det_restrictScalars_smulRight_one, abs_of_nonneg (by positivity)]

/-- The pointwise area distortion, in the form the change-of-variables formula produces it for
Lebesgue integrals. -/
private theorem ofReal_abs_det_eq (c : ℂ) :
    ENNReal.ofReal
        |((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det| = ‖c‖ₑ ^ 2 := by
  rw [abs_det_restrictScalars_smulRight_one, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **The area formula.** If `f` is complex differentiable at every point of a null measurable set
`s` and injective on `s`, then the area of `f '' s` is the integral over `s` of the area distortion
`‖deriv f z‖ ^ 2`.

Injectivity is essential: without it the map covers part of its image more than once and only the
inequality `TauCeti.volume_image_le_lintegral_enorm_deriv_sq` survives. -/
theorem volume_image_eq_lintegral_enorm_deriv_sq (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hs : NullMeasurableSet s volume) (hinj : InjOn f s) :
    volume (f '' s) = ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image₀ volume hs
    (hasFDerivWithinAt_smulRight_deriv hf) hinj]
  exact lintegral_congr fun z => ofReal_abs_det_eq (deriv f z)

/-- **A holomorphic injection whose image has finite area has a finite Dirichlet integral.** This is
the finiteness that the length–area method spends: the whole of `∫⁻ z in s, ‖deriv f z‖ₑ ^ 2` is
available to bound the lengths of the images of the circular arcs approaching a boundary point, so
all but finitely much of it must be spread thinly. -/
theorem lintegral_enorm_deriv_sq_ne_top (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hs : NullMeasurableSet s volume) (hinj : InjOn f s) (hfin : volume (f '' s) ≠ ⊤) :
    ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 ≠ ⊤ := by
  rwa [← volume_image_eq_lintegral_enorm_deriv_sq hf hs hinj]

/-- The bounded-image form of `TauCeti.lintegral_enorm_deriv_sq_ne_top`: a holomorphic injection
with bounded image has a finite Dirichlet integral. -/
theorem lintegral_enorm_deriv_sq_ne_top_of_isBounded (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hs : NullMeasurableSet s volume) (hinj : InjOn f s) (hb : IsBounded (f '' s)) :
    ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 ≠ ⊤ :=
  lintegral_enorm_deriv_sq_ne_top hf hs hinj hb.measure_lt_top.ne

end TauCeti
