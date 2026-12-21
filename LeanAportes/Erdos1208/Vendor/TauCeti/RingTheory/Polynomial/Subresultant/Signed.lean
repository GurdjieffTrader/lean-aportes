/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Polynomial.Subresultant.Signed` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Polynomial/Subresultant/Signed.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*,
  second edition, Chapter 4 (Sylvester–Habicht normalization).
* Q. Vermande, *Cylindrical Algebraic Decomposition in Coq/Rocq*, §3
  (`subresultantE` uses the signed normalization).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Subresultant.DegreeDrop.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Data.Nat.Choose.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Polynomial

variable {R S : Type*} [CommRing R]

/-- Signed principal subresultant coefficients at fixed bounds. Inside the
subresultant range they are signed Sylvester minors. Above that range the
coefficients at the two input bounds are retained, and all other entries vanish.
The equal-bound terminal entry is `1`, including for zero inputs. -/
noncomputable def signedPsc (p q : R[X]) (m n j : ℕ) : R :=
  if j ≤ min m n then (-1) ^ (m - j).choose 2 * psc p q m n j
  else if j = m then p.coeff m
  else if j = n then q.coeff n
  else 0

/-- Within the subresultant range only the left-bound gap determines the sign. -/
@[simp]
theorem signedPsc_of_le (p q : R[X]) {m n j : ℕ}
    (hj : j ≤ min m n) :
    signedPsc p q m n j = (-1) ^ (m - j).choose 2 * psc p q m n j := by
  simp [signedPsc, hj]

/-- Above the smaller bound only the two input-bound coefficients are retained. -/
@[simp]
theorem signedPsc_of_lt (p q : R[X]) {m n j : ℕ}
    (hj : min m n < j) :
    signedPsc p q m n j =
      if j = m then p.coeff m else if j = n then q.coeff n else 0 := by
  simp [signedPsc, hj.not_ge]

/-- Signed coefficients specialize at fixed bounds, even when degrees drop. -/
@[simp]
theorem signedPsc_map_map [CommRing S] (f : R →+* S)
    (p q : R[X]) (m n j : ℕ) :
    signedPsc (p.map f) (q.map f) m n j = f (signedPsc p q m n j) := by
  simp [signedPsc, apply_ite f]

/-- The smaller left bound has no sign correction; a larger left bound retains
the left input coefficient itself. -/
@[simp]
theorem signedPsc_left_bound (p q : R[X]) (m n : ℕ) :
    signedPsc p q m n m =
      if m ≤ n then p.coeff m ^ (n - m) else p.coeff m := by
  by_cases hmn : m ≤ n <;> simp [signedPsc, hmn]

/-- Scaling the right input scales its signed minor by the number of its columns. -/
theorem signedPsc_C_mul_right (p q : R[X]) (r : R) {m n j : ℕ}
    (hj : j ≤ min m n) :
    signedPsc p (C r * q) m n j = r ^ (m - j) * signedPsc p q m n j := by
  simp only [signedPsc_of_le _ _ hj, psc_C_mul_right]
  ring

/-- A zero right input makes a signed minor vanish when its column block is
nonempty (`j < m`). This excludes the empty-determinant terminal case. -/
@[simp] theorem signedPsc_zero_right (p : R[X]) {m n j : ℕ}
    (hjm : j < m) : signedPsc p 0 m n j = 0 := by
  by_cases hj : j ≤ min m n
  · have h := signedPsc_C_mul_right p (0 : R[X]) 0 hj
    simpa [zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hjm))] using h
  · simp [signedPsc_of_lt p 0 (not_le.mp hj), hjm.ne]

end Polynomial
