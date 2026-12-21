/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Data.SignType.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Data/SignType/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

/-- If `u ≠ 0` and `a + b` is odd, the signs of `u * lc ^ a` and `u * lc ^ b` multiply to the sign
of `lc`. -/
theorem sign_mul_pow_mul_sign_mul_pow_of_ne_zero {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] {u : K} (hu : u ≠ 0) (lc : K) {a b : ℕ} (hab : Odd (a + b)) :
    (SignType.sign (u * lc ^ a) : ℤ) * SignType.sign (u * lc ^ b) = SignType.sign lc := by
  have hsq : ∀ s : SignType, s ≠ 0 → s * s = 1 := by decide
  rw [← SignType.coe_mul, sign_mul, sign_mul, sign_pow, sign_pow,
    mul_mul_mul_comm, hsq _ (sign_ne_zero.2 hu), one_mul, ← pow_add, SignType.pow_odd _ hab]

end TauCeti
