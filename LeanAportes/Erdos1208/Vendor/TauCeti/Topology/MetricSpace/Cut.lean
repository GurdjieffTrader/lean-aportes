/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.MetricSpace.Cut` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/MetricSpace/Cut.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set

variable {X : Type*} [PseudoMetricSpace X] {x : X} {ρ : ℝ}

/-- The near side of a circular cut misses the cut itself, the ball and the sphere being
disjoint. -/
theorem disjoint_inter_ball_inter_sphere {s : Set X} :
    Disjoint (s ∩ ball x ρ) (s ∩ sphere x ρ) :=
  sphere_disjoint_ball.symm.mono inter_subset_right inter_subset_right

/-- The far side of a circular cut misses the cut itself, the sphere lying in the closed ball. -/
theorem disjoint_sdiff_closedBall_inter_sphere {s : Set X} :
    Disjoint (s \ closedBall x ρ) (s ∩ sphere x ρ) :=
  disjoint_sdiff_left.mono_right (inter_subset_right.trans sphere_subset_closedBall)

variable {Y : Type*} [MetricSpace Y] {f : X → Y} {s : Set X}

/-- **The far side of a shrinking circular cut keeps a fixed width.** Suppose the image under `f`
of the far side at radius `0`, `s \ closedBall x 0`, has at least two points, and the image of `s`
is bounded. Then there are `d > 0` and `ρ₀ > 0` such that

> `d ≤ diam (f '' (s \ closedBall x ρ))` for every `ρ ≤ ρ₀`.

In a metric space `s \ closedBall x 0 = s \ {x}`, so when `x ∉ s` the first hypothesis just asks
that `f '' s` have two points. No hypothesis relates `f` to the metric of `X`. -/
theorem exists_pos_forall_le_diam_image_sdiff_closedBall
    (hfs : (f '' (s \ closedBall x 0)).Nontrivial) (hb : Bornology.IsBounded (f '' s)) :
    ∃ d > 0, ∃ ρ₀ > 0, ∀ ρ ≤ ρ₀, d ≤ diam (f '' (s \ closedBall x ρ)) := by
  obtain ⟨_, ⟨z₁, ⟨hz₁, h₁⟩, rfl⟩, _, ⟨z₂, ⟨hz₂, h₂⟩, rfl⟩, hne⟩ := hfs
  rw [mem_closedBall, not_le] at h₁ h₂
  refine ⟨dist (f z₁) (f z₂), dist_pos.mpr hne, min (dist z₁ x) (dist z₂ x) / 2,
    half_pos (lt_min h₁ h₂), fun ρ hρ => ?_⟩
  have hmem {z} (hz : z ∈ s) (hzd : min (dist z₁ x) (dist z₂ x) ≤ dist z x) :
      f z ∈ f '' (s \ closedBall x ρ) :=
    mem_image_of_mem f ⟨hz, by rw [mem_closedBall, not_le]; linarith [lt_min h₁ h₂]⟩
  exact dist_le_diam_of_mem (hb.subset (image_mono sdiff_subset))
    (hmem hz₁ (min_le_left _ _)) (hmem hz₂ (min_le_right _ _))

end TauCeti
