/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Polynomial.Degree.Operations` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Polynomial/Degree/Operations.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [Semiring R]

/-- The product of a polynomial of degree below `a` with one of degree at most `n` has degree
below `a + n`; the zero polynomial is allowed on either side. -/
theorem _root_.Polynomial.degree_mul_lt_of_degree_lt_of_natDegree_le {A q : R[X]} {a n : ℕ}
    (hA : A.degree < a) (hq : q.natDegree ≤ n) :
    (A * q).degree < ((a + n : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · calc (A * q).degree ≤ A.degree + q.degree := degree_mul_le A q
      _ < (a : WithBot ℕ) + n :=
        WithBot.add_lt_add_of_lt_of_le (degree_ne_bot.mpr hq0) hA (degree_le_of_natDegree_le hq)
      _ = ((a + n : ℕ) : WithBot ℕ) := by push_cast; rfl

/-- A relation with multipliers of degrees below `m - j` and `n - j` has degree below
`(m - j) + (n - j) + j`, provided the input degrees are bounded by `m` and `n`. Either input or
multiplier may be zero. -/
theorem degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le {p q A B : R[X]} {m n j : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (hA : A.degree < (m - j : ℕ)) (hB : B.degree < (n - j : ℕ)) :
    (A * q + B * p).degree < (((m - j) + (n - j) + j : ℕ) : WithBot ℕ) := by
  apply (degree_add_le _ _).trans_lt
  apply max_lt
  · exact (degree_mul_lt_of_degree_lt_of_natDegree_le hA hn).trans_le
      (WithBot.coe_le_coe.mpr (by omega : m - j + n ≤ (m - j) + (n - j) + j))
  · exact (degree_mul_lt_of_degree_lt_of_natDegree_le hB hm).trans_le
      (WithBot.coe_le_coe.mpr (by omega : n - j + m ≤ (m - j) + (n - j) + j))

/-- A relation `A * q + B * p = 0` is forced by the vanishing of a window of coefficients. Let `d`
be the degree of a common divisor `g` of `p` and `q`, and let `A`, `B` have degrees below `m - d`
and `n - d`. If the `(m - d) + (n - d)` coefficients of `A * q + B * p` in degrees
`d, …, (m - d) + (n - d) + d - 1` vanish, the combination has degree below `d`, so the divisor `g`
forces it to vanish; if `g = 0`, then `p = q = 0` directly. -/
theorem _root_.Polynomial.mul_add_mul_eq_zero_of_coeff_window {S : Type*} [CommSemiring S]
    [NoZeroDivisors S] {p q A B g : S[X]} {m n : ℕ}
    (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) (hgp : g ∣ p) (hgq : g ∣ q)
    (hAdeg : A.degree < (m - g.natDegree : ℕ)) (hBdeg : B.degree < (n - g.natDegree : ℕ))
    (hwin : ∀ i : Fin ((m - g.natDegree) + (n - g.natDegree)),
      (A * q + B * p).coeff (i + g.natDegree) = 0) :
    A * q + B * p = 0 := by
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [zero_dvd_iff] at hgp hgq
    simp [hgp, hgq]
  set d := g.natDegree
  have hsumdeg : (A * q + B * p).degree < ((m - d) + (n - d) + d : ℕ) :=
    degree_mul_add_mul_lt_of_degree_lt_of_natDegree_le hm hn hAdeg hBdeg
  have hdeg : (A * q + B * p).degree < d := by
    rw [degree_lt_iff_coeff_zero]
    intro e he
    by_cases hlt : e < (m - d) + (n - d) + d
    · have := hwin ⟨e - d, by omega⟩
      rwa [Nat.sub_add_cancel he] at this
    · apply coeff_eq_zero_of_degree_lt
      exact hsumdeg.trans_le (WithBot.coe_le_coe.mpr
        (by omega : (m - d) + (n - d) + d ≤ e))
  exact eq_zero_of_dvd_of_degree_lt
    (dvd_add (dvd_mul_of_dvd_right hgq _) (dvd_mul_of_dvd_right hgp _))
    (by rw [degree_eq_natDegree hg0]; exact hdeg)

end TauCeti
