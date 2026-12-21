/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.UniformlyLocallyConnected` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/UniformlyLocallyConnected.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* R. L. Moore, *Foundations of Point Set Theory*, Ch. IV (uniform local connectedness, "property
  S").
* J. G. Hocking and G. S. Young, *Topology*, Ch. 3.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2 (the use in Carathéodory's
  continuity theorem).
 -/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Connected.LocallyConnected
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.LocallyConnected

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Metric Set Topology

variable {X : Type*} [PseudoMetricSpace X] {s : Set X}

/-- A set `s` is **uniformly locally connected** if for every `ε > 0` there is a `δ > 0` such that
any two points of `s` at distance less than `δ` are joined by a connected subset of `s` of diameter
at most `ε`.

The smallness of the joining set is spelled out as a pairwise distance bound rather than as
`Metric.diam C ≤ ε`, because `Metric.diam` is `0` on an unbounded set, which would let an unbounded
`C` satisfy the condition vacuously. The lemma
`TauCeti.IsUniformlyLocallyConnected.exists_isConnected_diam_le` recovers the diameter phrasing,
boundedness of the joining set being one of its consequences. -/
def IsUniformlyLocallyConnected (s : Set X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ a ∈ s, ∀ b ∈ s, dist a b < δ →
    ∃ C ⊆ s, IsConnected C ∧ a ∈ C ∧ b ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ ε

/-- `TauCeti.IsUniformlyLocallyConnected` restated as an `Iff`, so that it can be established and
consumed in its native pairwise-distance form without unfolding the definition — which downstream
modules cannot do, the definition being public but not exposed. -/
theorem isUniformlyLocallyConnected_def :
    IsUniformlyLocallyConnected s ↔ ∀ ε > 0, ∃ δ > 0, ∀ a ∈ s, ∀ b ∈ s, dist a b < δ →
      ∃ C ⊆ s, IsConnected C ∧ a ∈ C ∧ b ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ ε := Iff.rfl

/-- The elimination form of `TauCeti.IsUniformlyLocallyConnected`: each `ε > 0` comes with a `δ > 0`
serving every pair of points of `s` at distance less than `δ` at once. -/
theorem IsUniformlyLocallyConnected.exists_isConnected (h : IsUniformlyLocallyConnected s) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ s, ∀ b ∈ s, dist a b < δ →
      ∃ C ⊆ s, IsConnected C ∧ a ∈ C ∧ b ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ ε :=
  isUniformlyLocallyConnected_def.mp h ε hε

/-- The diameter phrasing of `TauCeti.IsUniformlyLocallyConnected`: the joining set is bounded and
has diameter at most `ε`. -/
theorem IsUniformlyLocallyConnected.exists_isConnected_diam_le (h : IsUniformlyLocallyConnected s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ s, ∀ b ∈ s, dist a b < δ →
      ∃ C ⊆ s, IsConnected C ∧ a ∈ C ∧ b ∈ C ∧ Bornology.IsBounded C ∧ diam C ≤ ε := by
  obtain ⟨δ, hδ, hjoin⟩ := h.exists_isConnected hε
  refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
  obtain ⟨C, hCs, hCconn, hCa, hCb, hCsmall⟩ := hjoin a ha b hb hab
  exact ⟨C, hCs, hCconn, hCa, hCb, isBounded_iff.mpr ⟨ε, hCsmall⟩,
    diam_le_of_forall_dist_le hε.le hCsmall⟩

/-- **A compact locally connected set is uniformly locally connected.**

Given `ε > 0`, local connectedness supplies for each point a connected open neighbourhood inside
the ball of radius `ε / 2` about it — the connected component of that ball, open precisely because
the subspace is locally connected. These cover the compact set, and a Lebesgue number `δ` for the
cover does the rest: two points at distance less than `δ` lie in a common ball of radius `δ`, hence
in a common member of the cover, whose points are pairwise within `ε` of one another. -/
protected theorem _root_.IsCompact.isUniformlyLocallyConnected [LocallyConnectedSpace s]
    (hs : IsCompact s) : IsUniformlyLocallyConnected s := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  rw [isUniformlyLocallyConnected_def]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  -- The cover of the subspace by the connected components of the small balls.
  have hcopen : ∀ x : s, IsOpen (connectedComponentIn (ball x (ε / 2)) x) := fun _ =>
    isOpen_ball.connectedComponentIn
  have hcmem : ∀ x : s, x ∈ connectedComponentIn (ball x (ε / 2)) x := fun _ =>
    mem_connectedComponentIn (mem_ball_self hε2)
  obtain ⟨δ, hδ, hlb⟩ :=
    lebesgue_number_lemma_of_metric (c := fun x : s => connectedComponentIn (ball x (ε / 2)) x)
      isCompact_univ hcopen fun x _ => mem_iUnion.mpr ⟨x, hcmem x⟩
  refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
  -- The Lebesgue number applied at `a`: a single member of the cover contains both `a` and `b`.
  obtain ⟨x, hx⟩ := hlb ⟨a, ha⟩ (mem_univ _)
  have hamem : (⟨a, ha⟩ : s) ∈ connectedComponentIn (ball x (ε / 2)) x := hx (mem_ball_self hδ)
  have hbmem : (⟨b, hb⟩ : s) ∈ connectedComponentIn (ball x (ε / 2)) x :=
    hx (mem_ball.mpr (by rw [Subtype.dist_eq, dist_comm]; exact hab))
  -- Its points lie within `ε / 2` of `x`, hence within `ε` of one another.
  have hball : ∀ w ∈ (connectedComponentIn (ball x (ε / 2)) x : Set s), dist w x < ε / 2 :=
    fun w hw => mem_ball.mp (connectedComponentIn_subset _ _ hw)
  -- Transport the component down to `X` along the inclusion, an inducing map.
  refine ⟨Subtype.val '' connectedComponentIn (ball x (ε / 2)) x, Subtype.coe_image_subset _ _,
    ⟨⟨_, mem_image_of_mem _ hamem⟩, IsInducing.subtypeVal.isPreconnected_image.mpr
      isPreconnected_connectedComponentIn⟩, mem_image_of_mem _ hamem,
    mem_image_of_mem _ hbmem, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hu' : dist (u : X) (x : X) < ε / 2 := hball u hu
  have hv' : dist (v : X) (x : X) < ε / 2 := hball v hv
  linarith [dist_triangle_right (u : X) (v : X) (x : X)]

end TauCeti
