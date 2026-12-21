/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Homotopy.Contractible` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Homotopy/Contractible.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Homotopy.Contractible

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

universe u v

namespace ULift

variable {X : Type u} [TopologicalSpace X]

/-- The lift of a contractible space to a higher universe is contractible. -/
instance contractibleSpace [ContractibleSpace X] : ContractibleSpace (ULift.{v} X) :=
  Homeomorph.ulift.contractibleSpace

end ULift

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

end ContinuousMap
