/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.MeasureTheory.Integral.Lebesgue.MeasurableHull` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/MeasureTheory/Integral/Lebesgue/MeasurableHull.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]

/-- **A positive power of a function cut off outside a measurable hull.** For an s-finite measure
`μ`, an extended nonnegative function `g` and a positive exponent `n`, the lower integral of
`((toMeasurable μ s).indicator g) ^ n` over `μ` is the lower integral of `g ^ n` over `s`: the
indicator commutes with the power since `0 ^ n = 0`, and the hull has the same restricted measure
as `s`. No measurability of `s` or `g` is needed. -/
theorem lintegral_indicator_toMeasurable_pow (g : α → ℝ≥0∞) (s : Set α) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ z, (toMeasurable μ s).indicator g z ^ n ∂μ = ∫⁻ z in s, g z ^ n ∂μ := by
  rw [← Measure.restrict_toMeasurable_of_sfinite s,
    ← lintegral_indicator (measurableSet_toMeasurable μ s)]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ toMeasurable μ s <;> simp [hz, hn]

end MeasureTheory
