/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Analysis.Normed.Module.Ball.Cut` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Analysis/Normed/Module/Ball/Cut.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.MetricSpace.Cut
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {x y : X} {r ρ : ℝ}

/-- **A point of a circular cut pins the radius.** If `ζ` lies on the sphere `sphere x r` and some
point `z` lies in `ball x r ∩ sphere ζ ρ`, then `0 < ρ` and `ρ < 2 * r`: the sphere about a
boundary point of a ball meets the ball only in that range of radii. This is the converse of
`TauCeti.nonempty_ball_inter_sphere`, and it needs only the triangle inequality. -/
theorem pos_and_lt_two_mul_of_mem_ball_inter_sphere {ζ z : X} (hζ : dist ζ x = r)
    (hz : z ∈ ball x r ∩ sphere ζ ρ) : 0 < ρ ∧ ρ < 2 * r := by
  have h1 : dist z x < r := mem_ball.mp hz.1
  have h2 : dist z ζ = ρ := mem_sphere.mp hz.2
  refine ⟨lt_of_le_of_ne (h2 ▸ dist_nonneg) fun h0 => ?_, ?_⟩
  · have := dist_triangle ζ z x
    rw [dist_comm ζ z, h2, ← h0, hζ] at this
    linarith
  · calc ρ = dist z ζ := h2.symm
      _ ≤ dist z x + dist x ζ := dist_triangle _ _ _
      _ < 2 * r := by rw [dist_comm x ζ, hζ]; linarith

end PseudoMetric

section Normed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {c ζ z : E} {r ρ : ℝ}

/-- **Two balls whose radii together exceed the distance between their centres meet.** This is the
converse of Mathlib's `Metric.dist_lt_add_of_nonempty_ball_inter_ball`, and it is where the linear
structure enters, through Mathlib's `exists_dist_lt_lt`: the witness is the point of the segment
joining the two centres that divides it in the ratio of the two radii, at distance
`r * dist c ζ / (r + ρ) < r` from `c` and `ρ * dist c ζ / (r + ρ) < ρ` from `ζ`.

Both radii must be positive, or the corresponding ball is empty while the hypothesis can still
hold. -/
theorem nonempty_ball_inter_ball (hr : 0 < r) (hρ : 0 < ρ) (h : dist c ζ < r + ρ) :
    (ball c r ∩ ball ζ ρ).Nonempty := by
  obtain ⟨w, hcw, hwζ⟩ := exists_dist_lt_lt hr hρ (by rwa [add_comm] at h)
  exact ⟨w, mem_ball'.2 hcw, mem_ball.2 hwζ⟩

/-- **A sphere about a boundary point of a ball meets that ball** as soon as its radius is positive
and below the diameter of the ball. Together with
`TauCeti.nonempty_ball_inter_ball` this says that a circular crosscut of a ball at a boundary point
is a genuine, nonempty cut.

The witness is the point `ζ + (ρ / r) • (c - ζ)` reached by walking from the cut centre `ζ` towards
the centre `c` of the ball for a distance `ρ`. It sits on `sphere ζ ρ` because `‖c - ζ‖ = r`, and at
distance `|r - ρ|` from `c`, which is below `r` exactly when `0 < ρ < 2 * r`; positivity of `r` is
not a separate hypothesis, being forced by those two bounds. -/
theorem nonempty_ball_inter_sphere (hζ : dist ζ c = r) (hρ : 0 < ρ) (hρ' : ρ < 2 * r) :
    (ball c r ∩ sphere ζ ρ).Nonempty := by
  have hr : 0 < r := by linarith
  have hnorm : ‖ζ - c‖ = r := by rw [← dist_eq_norm, hζ]
  have hpos : 0 < ρ / r := by positivity
  have hlt : ρ / r < 2 := (div_lt_iff₀ hr).mpr (by linarith)
  refine ⟨ζ + (ρ / r) • (c - ζ), ?_, ?_⟩
  · have hsub : ζ + (ρ / r) • (c - ζ) - c = (1 - ρ / r) • (ζ - c) := by module
    rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hnorm]
    calc |1 - ρ / r| * r < 1 * r := by
          refine mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hr
      _ = r := one_mul r
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hpos, ← dist_eq_norm, dist_comm, hζ, div_mul_cancel₀ _ hr.ne']

/-- **The near side of a cut ball is connected**, being an intersection of two balls, hence convex.
Its nonemptiness is `TauCeti.nonempty_ball_inter_ball`, and that is the only role the overlap
condition `dist c ζ < r + ρ` plays. -/
theorem isConnected_ball_inter_ball (hr : 0 < r) (hρ : 0 < ρ) (h : dist c ζ < r + ρ) :
    IsConnected (ball c r ∩ ball ζ ρ) :=
  ((convex_ball c r).inter (convex_ball ζ ρ)).isConnected (nonempty_ball_inter_ball hr hρ h)

end Normed

end TauCeti
