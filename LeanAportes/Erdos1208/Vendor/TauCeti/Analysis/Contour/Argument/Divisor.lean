/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Contour.Argument.Divisor` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Contour/Argument/Divisor.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
 -/
module

public import Mathlib.Analysis.Meromorphic.Divisor
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Contour.Argument.Principle

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Metric

namespace TauCeti.Contour

/-- **The argument principle, against the divisor.** For `f` meromorphic on the closed disc
`C(c, R)` with no zero or pole on the bounding circle, the contour integral of the logarithmic
derivative is `2πi` times the sum of `MeromorphicOn.divisor` over the open disc.

This is `TauCeti.Contour.argumentPrinciple` with the finite set and the order function supplied by
Mathlib's divisor API rather than by the caller. -/
theorem argumentPrinciple_divisor {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : MeromorphicOn f (closedBall c R))
    (hsphere : ∀ z ∈ sphere c R, meromorphicOrderAt f z = 0) :
    circleIntegral (logDeriv f) c R
      = 2 * (Real.pi : ℂ) * Complex.I *
        (∑ᶠ z, ((MeromorphicOn.divisor f (ball c R) z : ℤ) : ℂ)) := by
  have hfb : MeromorphicOn f (ball c R) := hf.mono_set ball_subset_closedBall
  set S := (MeromorphicOn.divisor_ball_support_finite hf).toFinset
  rw [finsum_eq_finsetSum_of_support_subset _ (s := S) fun z hz => by simpa [S] using hz]
  have hxs : c + (R : ℂ) ∈ sphere c R := by simp [abs_of_nonneg hR]
  have htop : ∀ z ∈ closedBall c R, meromorphicOrderAt f z ≠ ⊤ := fun z hz =>
    hf.meromorphicOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
      (sphere_subset_closedBall hxs) hz (by simp [hsphere _ hxs])
  refine argumentPrinciple hR S _ hf (fun z hz => ?_) (fun z hz hord => ?_) fun z hz => ?_
  · exact (MeromorphicOn.divisor f (ball c R)).supportWithinDomain (by simpa [S] using hz)
  · have hzball : z ∈ ball c R := by
      rw [← closedBall_sdiff_sphere]; exact ⟨hz, fun h => hord (hsphere z h)⟩
    simpa [S, hfb, hzball, WithTop.untop₀_eq_zero, htop z hz] using hord
  · have hzball := (MeromorphicOn.divisor f (ball c R)).supportWithinDomain (by simpa [S] using hz)
    rw [MeromorphicOn.divisor_apply hfb hzball,
      WithTop.coe_untop₀_of_ne_top (htop z (ball_subset_closedBall hzball))]

end TauCeti.Contour
