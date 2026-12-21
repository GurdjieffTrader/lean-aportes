/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.MeasureTheory.Measure.Haar.NormedSpace` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/MeasureTheory/Measure/Haar/NormedSpace.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import LeanAportes.Erdos1208.Vendor.TauCeti.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Norm.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open MeasureTheory MeasureTheory.Measure Metric Module

namespace MeasureTheory.Measure

end MeasureTheory.Measure

namespace ContinuousLinearMap

end ContinuousLinearMap

namespace ContinuousAffineMap

end ContinuousAffineMap

namespace MeasureTheory.Measure

section Fubini

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [IsAddHaarMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- Fubini for a measurable set in a split space: if `F ≃L[ℝ] H × G` and almost every slice
`{y | (t, y) ∈ e S}` of the image of a measurable set `S` is null for an additive Haar measure
`μG` of `G` (for almost every `t` for an additive Haar measure `μH` of `H`), then `S` is null
for any additive Haar measure of `F`. -/
theorem addHaar_eq_zero_of_prod_mk_preimage_image_eq_zero (μH : Measure H) [IsAddHaarMeasure μH]
    (μG : Measure G) [IsAddHaarMeasure μG] (e : F ≃L[ℝ] H × G) {S : Set F}
    (hS : MeasurableSet S) (h : ∀ᵐ t ∂μH, μG (Prod.mk t ⁻¹' (e '' S)) = 0) :
    ν S = 0 := by
  have hprod : (μH.prod μG) (e '' S) = 0 :=
    measure_prod_null_of_ae_null (e.toHomeomorph.measurableEmbedding.measurableSet_image.2 hS) h
  have := (e.toContinuousAddEquiv.quasiMeasurePreserving_addHaar ν (μH.prod μG)).preimage_null hprod
  rwa [ContinuousLinearEquiv.toContinuousAddEquiv_coe,
    Set.preimage_image_eq _ e.injective] at this

end Fubini

end MeasureTheory.Measure

namespace TauCeti

section Rescale

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

end Rescale

end TauCeti

end
