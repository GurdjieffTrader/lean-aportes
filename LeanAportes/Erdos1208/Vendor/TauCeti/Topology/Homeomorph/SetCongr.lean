/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Homeomorph.SetCongr` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Homeomorph/SetCongr.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

/-- `Homeomorph.setCongr` retypes a point without moving it. This is the homeomorphism counterpart
of Mathlib's `Set.equivOfEq_apply`, which does not match through the homeomorphism constructor. -/
@[simp]
theorem setCongr_apply {s t : Set X} (h : s = t) (x : s) :
    setCongr h x = ⟨x, h ▸ x.2⟩ :=
  rfl

/-- The inverse of `Homeomorph.setCongr` retypes a point without moving it. This is the
homeomorphism counterpart of Mathlib's `Set.equivOfEq_symm_apply`. -/
@[simp]
theorem setCongr_symm_apply {s t : Set X} (h : s = t) (x : t) :
    (setCongr h).symm x = ⟨x, h.symm ▸ x.2⟩ :=
  rfl

end Homeomorph
