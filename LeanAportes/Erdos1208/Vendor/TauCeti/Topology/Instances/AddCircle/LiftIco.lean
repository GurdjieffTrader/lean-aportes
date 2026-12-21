/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Instances.AddCircle.LiftIco` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Instances/AddCircle/LiftIco.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Instances.AddCircle.Defs

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Set

namespace AddCircle

variable {𝕜 B : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜]
  {p a : 𝕜} [hp : Fact (0 < p)] {f : 𝕜 → B}

/-- If `f a = f (a + p)`, the lift of `f` to `AddCircle p` agrees with `f` on the closed interval
`[a, a + p]`. -/
theorem liftIco_coe_apply_of_mem_Icc (hf : f a = f (a + p)) {x : 𝕜} (hx : x ∈ Icc a (a + p)) :
    liftIco p a f x = f x := by
  rcases hx.2.lt_or_eq with h | rfl
  · exact liftIco_coe_apply ⟨hx.1, h⟩
  · rw [← liftIoc_eq_liftIco hf]
    exact liftIoc_coe_apply ⟨lt_add_of_pos_right a hp.out, le_rfl⟩

/-- The lift of `f` to `AddCircle p` is injective exactly when `f` is injective on the
fundamental interval `[a, a + p)`. -/
@[simp] theorem injective_liftIco_iff : Injective (liftIco p a f) ↔ InjOn f (Ico a (a + p)) := by
  exact ((equivIco p a).injective_comp _).trans Set.injOn_iff_injective.symm

end AddCircle
