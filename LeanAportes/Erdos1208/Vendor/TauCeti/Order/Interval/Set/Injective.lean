/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Order.Interval.Set.Injective` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Order/Interval/Set/Injective.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Set

namespace TauCeti

/-- **A function on a closed interval repeats only at the endpoints when the interior avoids both
endpoint values.** If `γ` maps the open interval `Ioo a b` into `S`, neither endpoint value lies in
`S`, and `γ` is injective on the open interval, then two points of `Icc a b` with a common value
are equal or are the two endpoints.

Purely a statement about function values, with no topology anywhere: a `Path` specializes through
its coercion, with `a = 0` and `b = 1` in `unitInterval`. It is stated for a bare function, with no
hypothesis on how it was built, because a consumer typically receives its path from an existential
and knows only a parametrisation formula for it, from which it establishes the membership and
injectivity hypotheses. -/
theorem eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo {X α : Type*} [PartialOrder α]
    {a b x y : α} {γ : α → X} {S : Set X}
    (ha : γ a ∉ S) (hb : γ b ∉ S) (hmem : ∀ t ∈ Ioo a b, γ t ∈ S) (hinj : InjOn γ (Ioo a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : γ x = γ y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  grind [eq_endpoints_or_mem_Ioo_of_mem_Icc, InjOn]

end TauCeti
