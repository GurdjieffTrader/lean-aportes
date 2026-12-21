/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.LinearAlgebra.AffineSpace.Centroid` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/LinearAlgebra/AffineSpace/Centroid.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.LinearAlgebra.AffineSpace.Centroid

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Finset

variable (k : Type*) {V P ι : Type*} [DivisionRing k] [CharZero k] [AddCommGroup V] [Module k V]
  [AddTorsor V P] {s : Finset ι} {p : ι → P}

/-- The vector from any point to the centroid of a nonempty family is the average of the vectors
from that point to the members of the family. -/
theorem centroid_vsub_eq_smul_sum_vsub (hs : s.Nonempty) (q : P) :
    s.centroid k p -ᵥ q = (#s : k)⁻¹ • ∑ i ∈ s, (p i -ᵥ q) := by
  rw [s.centroid_vsub_const k hs, centroid_def,
    affineCombination_eq_linear_combination (hw := s.sum_centroidWeights_eq_one_of_nonempty k hs)]
  simp [smul_sum]

end Finset
