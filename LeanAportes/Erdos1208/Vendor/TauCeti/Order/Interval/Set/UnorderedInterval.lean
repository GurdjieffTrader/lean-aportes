/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Order.Interval.Set.UnorderedInterval` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Order/Interval/Set/UnorderedInterval.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Order.Interval.Set.UnorderedInterval

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Set

variable {α : Type*} [LinearOrder α] {a b x : α}

/-- Reflecting the argument of a function about the midpoint of `uIcc a b` carries `uIcc b a`
to the set that `uIcc a b` was mapped into. -/
theorem MapsTo.comp_const_sub_uIcc {α β : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {a b : α} {f : α → β} {s : Set β} (h : MapsTo f (uIcc a b) s) :
    MapsTo (fun t ↦ f (a + b - t)) (uIcc b a) s := fun t ht ↦ h (by
  have : t ∈ (fun x ↦ a + b - x) ⁻¹' uIcc a b := by
    simpa only [preimage_const_sub_uIcc, add_sub_cancel_left, add_sub_cancel_right] using ht
  exact this)

end Set
