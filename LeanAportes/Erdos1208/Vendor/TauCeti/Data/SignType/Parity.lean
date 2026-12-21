/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Data.SignType.Parity` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Data/SignType/Parity.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Sign.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace SignType

/-- Comparing the signs `s * (-1) ^ m` and `t * (-1) ^ n` instead of `s` and `t` changes the
sign-change indicator by `s * t` when `m + n` is odd and leaves it unchanged otherwise. If `s` or
`t` is zero, both sides are `0`. -/
theorem ite_mul_neg_one_pow_sub_ite (s t : SignType) (m n : ℕ) :
    ((if s * (-1) ^ m = t * (-1) ^ n then 0 else 1 : ℤ) - if s = t then 0 else 1) =
      if Odd (m + n) then (s : ℤ) * t else 0 := by
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn <;>
    cases s <;> cases t <;>
    simp [hm.neg_one_pow, hn.neg_one_pow, hm, hn, Nat.odd_add, Nat.not_odd_iff_even.mpr]

end SignType
