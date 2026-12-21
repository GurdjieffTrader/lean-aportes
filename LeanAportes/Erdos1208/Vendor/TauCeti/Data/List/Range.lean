/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Data.List.Range` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Data/List/Range.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Data.List.Range
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace List

/-- The list `[f k, …, f 0]` begins with `f k`. -/
theorem map_reverse_range_succ {α : Type*} (f : ℕ → α) (k : ℕ) :
    (range (k + 1)).reverse.map f = f k :: (range k).reverse.map f := by
  simp [range_succ]

/-- Mapping a function along the reversed range `[b - 1, …, 0]`, where it is constantly `c` on
`[a, b)`, gives `b - a` copies of `c` followed by the map along `[a - 1, …, 0]`. -/
theorem map_reverse_range_eq_replicate_append {α : Type*} (f : ℕ → α) (c : α)
    {a b : ℕ} (hab : a ≤ b) (h : ∀ j, a ≤ j → j < b → f j = c) :
    (range b).reverse.map f = replicate (b - a) c ++ (range a).reverse.map f := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [map_reverse_range_succ, h b hab (by omega), ih fun j h1 h2 => h j h1 (by omega),
      Nat.sub_add_comm hab, replicate_succ, cons_append]

end List
