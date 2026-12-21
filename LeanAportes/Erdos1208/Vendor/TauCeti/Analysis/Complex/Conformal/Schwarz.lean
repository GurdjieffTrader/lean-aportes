/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Complex.Conformal.Schwarz` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Complex/Conformal/Schwarz.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* L. Ahlfors, *Complex Analysis*, Ch. 6 §1.2.
 -/
module

public import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Complex Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [StrictConvexSpace ℝ E]

/-- **Strict Schwarz lemma.** A holomorphic map of `ball c R₁` into `closedBall (g c) R₂` that is
**not** injective has `‖deriv g c‖ < R₂ / R₁`.

Both radii must be positive: for `R₂ = 0` the map is constant, so it is not injective and the
strict bound fails. -/
theorem norm_deriv_lt_div_of_not_injOn {g : ℂ → E} {c : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hgd : DifferentiableOn ℂ g (ball c R₁))
    (hgm : MapsTo g (ball c R₁) (closedBall (g c) R₂)) (hgi : ¬ InjOn g (ball c R₁)) :
    ‖deriv g c‖ < R₂ / R₁ := by
  refine (norm_deriv_le_div_of_mapsTo_ball hgd hgm hR₁).lt_of_ne fun heq ↦ hgi ?_
  -- In the equality case Schwarz forces `g z = g c + (z - c) • dslope g c c` on the ball; the
  -- slope has norm `R₂ / R₁ > 0`, so it is nonzero and this affine map is injective.
  have hds : ‖dslope g c c‖ = R₂ / R₁ := by rwa [dslope_same]
  have haff := affine_of_mapsTo_ball_of_norm_dslope_eq_div hgd hgm (mem_ball_self hR₁) hds
  have hd₀ : dslope g c c ≠ 0 := norm_pos_iff.mp (hds ▸ div_pos hR₂ hR₁)
  intro z hz w hw hzw
  rw [haff hz, haff hw, add_right_inj] at hzw
  exact sub_left_inj.mp (smul_left_injective ℂ hd₀ hzw)

/-- **Strict Schwarz lemma, equal radii.** A holomorphic map of `ball c R` into
`closedBall (g c) R` that is **not** injective has `‖deriv g c‖ < 1`. -/
theorem norm_deriv_lt_one_of_not_injOn {g : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hgd : DifferentiableOn ℂ g (ball c R)) (hgm : MapsTo g (ball c R) (closedBall (g c) R))
    (hgi : ¬ InjOn g (ball c R)) : ‖deriv g c‖ < 1 :=
  (norm_deriv_lt_div_of_not_injOn hR hR hgd hgm hgi).trans_eq (div_self hR.ne')

end TauCeti
