/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Compactification.OnePoint.FilledHull` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Compactification/OnePoint/FilledHull.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.FilledHull
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ConnectedComponents

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Bornology Set Topology
open scoped OnePoint

variable {E : Type*} [MetricSpace E] [ProperSpace E] [LocallyConnectedSpace E]

/-- In the one-point compactification, the closure of a bounded component of the complement
of a closed set `K` adds only points of `K`. -/
theorem closure_image_coe_connectedComponentIn_subset {K : Set E} (hK : IsClosed K)
    {x : E} (hx : x ∈ filledHull K) :
    closure (((↑) : E → OnePoint E) '' connectedComponentIn Kᶜ x) ⊆
      (↑) '' (connectedComponentIn Kᶜ x ∪ K) := by
  have hD : IsCompact (closure (connectedComponentIn Kᶜ x)) :=
    (mem_filledHull_iff.mp hx).isCompact_closure
  refine (closure_minimal (image_mono subset_closure)
    (hD.image OnePoint.continuous_coe).isClosed).trans (image_mono fun y hy => ?_)
  by_contra hyD
  rw [mem_union, not_or] at hyD
  exact frontier_connectedComponentIn_subset_compl hK.isOpen_compl x
    ⟨hy, by rw [hK.isOpen_compl.connectedComponentIn.interior_eq]; exact hyD.1⟩ hyD.2

/-- A point of the one-point compactification outside the image of a bounded complementary
component of a closed set `K` cannot be joined to it by a path avoiding the image of `K`. -/
theorem not_joinedIn_compl_image_coe {K : Set E} (hK : IsClosed K) {x : E}
    (hx : x ∈ filledHull K \ K) {w : OnePoint E}
    (hw : w ∉ ((↑) : E → OnePoint E) '' connectedComponentIn Kᶜ x) :
    ¬ JoinedIn (((↑) : E → OnePoint E) '' K)ᶜ (x : OnePoint E) w := by
  intro h
  have hU : IsOpen (((↑) : E → OnePoint E) '' connectedComponentIn Kᶜ x) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ hK.isOpen_compl.connectedComponentIn
  have hsub := (isConnected_range h.somePath.continuous).isPreconnected
    |>.subset_of_closure_inter_subset hU
      ⟨x, ⟨0, by simp⟩, mem_image_of_mem _ (mem_connectedComponentIn hx.2)⟩ ?_
  · exact hw (hsub ⟨1, by simp⟩)
  · rintro _ ⟨hcl, t, rfl⟩
    obtain ⟨y, hy | hy, hyt⟩ := closure_image_coe_connectedComponentIn_subset hK hx.1 hcl
    · exact ⟨y, hy, hyt⟩
    · exact absurd ⟨y, hy, hyt⟩ (h.somePath_mem t)

end TauCeti
