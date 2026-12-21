/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Cauchy.Goursat` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Cauchy/Goursat.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.NormalForm

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Filter Metric Complex

namespace TauCeti.Contour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Cauchy–Goursat for a pole-free meromorphic function.** If `A` is meromorphic on the closed
disc `closedBall c R` (`R ≥ 0`) and has non-negative meromorphic order at every point of the disc,
then `∮ z in C(c, R), A z = 0`. -/
lemma circleIntegral_eq_zero_of_meromorphicOrderAt_nonneg {A : ℂ → E} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hA : MeromorphicOn A (closedBall c R))
    (hord : ∀ z ∈ closedBall c R, 0 ≤ meromorphicOrderAt A z) :
    circleIntegral A c R = 0 := by
  rcases hR.eq_or_lt with rfl | hR
  · exact circleIntegral.integral_radius_zero A c
  -- The normal form `B` of `A` is analytic on the whole disc, so `∮ B = 0` by Cauchy–Goursat.
  set B := toMeromorphicNFOn A (closedBall c R)
  have hB : AnalyticOnNhd ℂ B (closedBall c R) := fun z hz ↦
    (meromorphicNFOn_toMeromorphicNFOn A _ hz).meromorphicOrderAt_nonneg_iff_analyticAt.1 <| by
      rw [meromorphicOrderAt_toMeromorphicNFOn hA hz]
      exact hord z hz
  rw [← circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
    hB.continuousOn fun z hz ↦ (hB z (ball_subset_closedBall hz.1)).differentiableAt]
  -- `A` and `B` agree off a discrete subset of the circle, hence for almost every angle. (Mathlib's
  -- `circleIntegral.circleIntegral_congr_codiscreteWithin` covers only `ℂ`-valued functions.)
  have hAB : A =ᶠ[codiscreteWithin (sphere c |R|)] B := by
    rw [abs_of_pos hR]
    exact (toMeromorphicNFOn_eqOn_codiscrete hA).filter_mono
      (codiscreteWithin_mono sphere_subset_closedBall)
  refine intervalIntegral.integral_congr_ae_restrict <|
    ae_restrict_le_codiscreteWithin measurableSet_uIoc ?_
  filter_upwards [codiscreteWithin_mono (Set.subset_univ _)
    (circleMap_preimage_codiscrete hR.ne' hAB)] with θ hθ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hθ
  rw [hθ]

end TauCeti.Contour
