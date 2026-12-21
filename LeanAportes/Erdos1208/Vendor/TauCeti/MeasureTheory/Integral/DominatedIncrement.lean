/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.MeasureTheory.Integral.DominatedIncrement` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/MeasureTheory/Integral/DominatedIncrement.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Set.OrdConnected

open MeasureTheory Set
open scoped ENNReal

section WeakEMetric

variable {α X : Type*} [LinearOrder α] [MeasurableSpace α] {μ : Measure α}
  [TopologicalSpace X] [WeakPseudoEMetricSpace X] {g : α → X} {φ : α → ℝ≥0∞} {s : Set α}

/-- A map whose increments are dominated by `φ` on an order-connected set has image diameter
at most the total integral of `φ`. This holds for any measure on a linear order and a weak
pseudo-emetric target; neither measurability of `φ` nor finiteness of the integral is required. -/
theorem ediam_image_le_of_edist_le_setLIntegral (hs : s.OrdConnected)
    (hdom : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (g x) (g y) ≤ ∫⁻ t in Ioc x y, φ t ∂μ) :
    Metric.ediam (g '' s) ≤ ∫⁻ t in s, φ t ∂μ := by
  refine Metric.ediam_image_le_iff.2 fun x hx y hy => ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm]
    exact this y hy x hx (le_of_not_ge hxy)
  exact (hdom x hx y hy hxy).trans (lintegral_mono_set (Ioc_subset_Icc_self.trans (hs.out hx hy)))

end WeakEMetric

section EMetric

variable {X : Type*} [PseudoEMetricSpace X] {g : ℝ → X} {φ : ℝ → ℝ≥0∞} {s : Set ℝ}

/-- **A map whose increments are dominated by a density of finite integral is uniformly
continuous.** For an order-connected `s ⊆ ℝ` and a map `g` with
`edist (g x) (g y) ≤ ∫⁻ t in Ioc x y, φ t` for every increasing pair in `s`, finiteness of
`∫⁻ t in s, φ t` makes `g` uniformly continuous on `s`.

The modulus is uniform over `s`; in particular it does not degrade as an endpoint of `s` is
approached. Finiteness of the total integral cannot be weakened to local integrability, which gives
continuity but no uniform modulus, nor to bounded variation, which gives neither: a monotone jump
function has bounded variation and is not uniformly continuous. -/
theorem uniformContinuousOn_of_edist_le_setLIntegral (hs : s.OrdConnected)
    (hdom : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (g x) (g y) ≤ ∫⁻ t in Ioc x y, φ t)
    (hfin : (∫⁻ t in s, φ t) ≠ ⊤) :
    UniformContinuousOn g s := by
  rw [EMetric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict s) (f := φ) hfin hε.ne'
  refine ⟨δ, hδ, fun {x} hx {y} hy hgap => ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm] at hgap ⊢
    exact this hy hx hgap (le_of_not_ge hxy)
  have hmeas : (volume.restrict s) (Ioc x y) < δ := by
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    simpa [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy)] using hgap
  have hlt := hδlt (Ioc x y) hmeas
  rw [Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans (hs.out hx hy))] at hlt
  exact (hdom x hx y hy hxy).trans_lt hlt

end EMetric

section Metric

variable {α X : Type*} [LinearOrder α] [MeasurableSpace α] {μ : Measure α}
  [PseudoMetricSpace X] {g : α → X} {φ : α → ℝ≥0∞} {s : Set α}

/-- **A map whose increments are dominated by a density of finite integral has bounded image.**
The finiteness form of `Set.OrdConnected.ediam_image_le_of_edist_le_setLIntegral`, for a
pseudo-metric target. -/
theorem isBounded_image_of_edist_le_setLIntegral (hs : s.OrdConnected)
    (hdom : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (g x) (g y) ≤ ∫⁻ t in Ioc x y, φ t ∂μ)
    (hfin : (∫⁻ t in s, φ t ∂μ) ≠ ⊤) :
    Bornology.IsBounded (g '' s) :=
  Metric.isBounded_iff_ediam_ne_top.2
    (ne_top_of_le_ne_top hfin (ediam_image_le_of_edist_le_setLIntegral hs hdom))

end Metric

end Set.OrdConnected
