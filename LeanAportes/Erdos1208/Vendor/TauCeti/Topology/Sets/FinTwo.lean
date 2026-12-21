/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Sets.FinTwo` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Sets/FinTwo.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Defs.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

variable {X : Type*} [TopologicalSpace X] {U V : Set X}

/-- Two open sets form a family `![U, V]` of open sets. -/
theorem IsOpen.vecCons (hU : IsOpen U) (hV : IsOpen V) : ∀ i, IsOpen (![U, V] i) := by
  simp [Fin.forall_fin_two, hU, hV]
