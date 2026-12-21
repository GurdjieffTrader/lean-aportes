/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Data.Set.Lattice` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Data/Set/Lattice.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Lattice.Bounded

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set

/-- The union of the binary family `![U, V]` is `U ∪ V`. -/
@[simp]
theorem Set.iUnion_vecCons_pair {X : Type*} (U V : Set X) : ⋃ i, ![U, V] i = U ∪ V := by
  simp only [Matrix.vecCons, Set.iUnion_cons, Set.iUnion_of_empty, Set.union_empty]

namespace TauCeti

/-- The set of points where a family of functions `g i` satisfies a condition `Φ` on its tuple of
values is the union, over the tuples `ε` satisfying `Φ`, of the sets where `g i = ε i` for all
`i`. -/
theorem setOf_apply_eq_biUnion_iInter {α β ι : Type*} (g : ι → α → β) (Φ : (ι → β) → Prop) :
    {x | Φ fun i => g i x} = ⋃ ε ∈ {ε | Φ ε}, ⋂ i, {x | g i x = ε i} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨ε, hε, h⟩ => (funext h).symm ▸ hε⟩

end TauCeti
