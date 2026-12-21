/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Analytic.ZeroCount` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Analytic/ZeroCount.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Mathlib PR #33505](https://github.com/leanprover-community/mathlib4/pull/33505), the preceding
  human-curated Riemann-mapping development and its local analytic prerequisites.
 -/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Metric

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {f : 𝕜 → E} {c : 𝕜} {R : ℝ}

/-- A function meromorphic on a closed disc has only finitely many points of nonzero order of
vanishing in the open disc. -/
theorem MeromorphicOn.finite_ball_inter_support_analyticOrderNatAt [ProperSpace 𝕜]
    (hf : MeromorphicOn f (closedBall c R)) :
    (ball c R ∩ Function.support (analyticOrderNatAt f)).Finite := by
  -- the points in question lie in the support of `MeromorphicOn.divisor`, which is finite
  refine hf.divisor_ball_support_finite.subset fun z ⟨hzb, hz⟩ => ?_
  have hA : AnalyticAt 𝕜 f z := by
    by_contra h
    exact hz (analyticOrderNatAt_of_not_analyticAt h)
  rw [Function.mem_support, (hf.mono_set ball_subset_closedBall).divisor_apply hzb,
    hA.meromorphicOrderAt_eq]
  cases h : analyticOrderAt f z <;> simp_all [analyticOrderNatAt]

/-- The order of vanishing at a single point of the open disc is at most the total zero count of a
function meromorphic on the closed disc. At a pole or a point of infinite order the left side reads
`0`, so the bound holds trivially there. -/
theorem MeromorphicOn.analyticOrderNatAt_le_finsum_ball [ProperSpace 𝕜]
    (hf : MeromorphicOn f (closedBall c R)) {z₀ : 𝕜} (hz₀ : z₀ ∈ ball c R) :
    analyticOrderNatAt f z₀ ≤ ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z := by
  refine (single_le_finsum z₀
    (hf.finite_ball_inter_support_analyticOrderNatAt.subset fun z hz => ?_)
    fun _ => Nat.zero_le _).trans_eq' (by simp [hz₀])
  classical
  rw [Function.mem_support, finsum_eq_if] at hz
  split_ifs at hz with hzb
  exacts [⟨hzb, hz⟩, absurd rfl hz]

/-- A function without zeros on a set `s` has zero count `0` there. -/
theorem TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero {s : Set 𝕜}
    (hne : ∀ z ∈ s, f z ≠ 0) : (∑ᶠ z ∈ s, analyticOrderNatAt f z) = 0 :=
  finsum_mem_of_eqOn_zero fun z hz => by
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr (hne z hz))]

namespace AnalyticOnNhd

variable {g : 𝕜 → E}

variable [ProperSpace 𝕜]

end AnalyticOnNhd

end NontriviallyNormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {c : 𝕜} {R : ℝ}

/-- **The zero count detects zeros.** For `f` analytic on `closedBall c R` and nonvanishing at
*some* point of that closed disc, the count `∑ᶠ z ∈ ball c R, analyticOrderNatAt f z` vanishes
precisely when `f` has no zero in the open disc.

The nonvanishing hypothesis cannot be dropped: `analyticOrderNatAt` sends a point of infinite order
to `0`, so the identically zero function has count `0` while vanishing everywhere. -/
theorem AnalyticOnNhd.finsum_analyticOrderNatAt_ball_eq_zero_iff
    (hf : AnalyticOnNhd 𝕜 f (closedBall c R)) (hne : ∃ z ∈ closedBall c R, f z ≠ 0) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z) = 0 ↔ ∀ z ∈ ball c R, f z ≠ 0 := by
  refine ⟨fun hsum z₀ hz₀ h0 => ?_, TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero⟩
  obtain ⟨w, hw, hwne⟩ := hne
  have htop : analyticOrderAt f z₀ ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected hw
      (ball_subset_closedBall hz₀) (by simp [(hf w hw).analyticOrderAt_eq_zero.2 hwne])
  have hle := hf.meromorphicOn.analyticOrderNatAt_le_finsum_ball hz₀
  rw [hsum] at hle
  simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop,
    (hf z₀ (ball_subset_closedBall hz₀)).analyticOrderAt_eq_zero, h0] at hle

namespace AnalyticOnNhd

variable {g : 𝕜 → E}

end AnalyticOnNhd

end RCLike
