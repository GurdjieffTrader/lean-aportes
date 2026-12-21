/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Analytic.Order` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Analytic/Order.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Mathlib PR #39083](https://github.com/leanprover-community/mathlib4/pull/39083)
  (Chris Birkbeck) — the upstream draft from which this file ports the eventual-equality,
  product, power-map and derivative lemmas onto the current Mathlib pin.
 -/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {z₀ : 𝕜}

/-- **A function with no zero off the centre does not vanish identically there.** If `f` is
nonzero at every point of an open ball of positive radius other than its centre `z₀`, then `f`
has finite analytic order at `z₀`.

Nothing is assumed about `f z₀`, which may or may not be zero, nor about analyticity of `f`. -/
theorem analyticOrderAt_ne_top_of_forall_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hzf : ∀ z ∈ Metric.ball z₀ ρ, z ≠ z₀ → f z ≠ 0) : analyticOrderAt f z₀ ≠ ⊤ := fun h ↦
  have hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 :=
    eventually_nhdsWithin_iff.mpr <| mem_of_superset (Metric.ball_mem_nhds z₀ hρ) fun z hz ↦
      hzf z hz
  (hne.and (nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp h))).exists.elim fun _ h ↦ h.1 h.2

end TauCeti

end
