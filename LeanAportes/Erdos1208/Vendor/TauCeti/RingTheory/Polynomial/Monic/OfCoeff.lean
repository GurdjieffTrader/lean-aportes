/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Polynomial.Monic.OfCoeff` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Polynomial/Monic/OfCoeff.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.BigOperators

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Polynomial

namespace Polynomial

section OfCoeff

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The monic polynomial of degree `n` whose `n` lower coefficients are `c`, that is, the
specialization of Mathlib's `Polynomial.freeMonic` at the coefficient tuple `c`. It is the inverse
of the coefficient-reading half of `Sym.coeffEquiv`, and is the natural object to state
analytic dependence on the coefficients against: `Sym.coeffEquiv_symm_apply` describes the
inverse chart as its root multiset. -/
noncomputable def monicOfCoeff (c : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, monomial (i : ℕ) (c i)

/-- The lower part of `TauCeti.Polynomial.monicOfCoeff` has degree less than `n`, which is where its
monicity and its degree come from. -/
private theorem degree_sum_monomial_lt (c : Fin n → R) :
    degree (∑ i : Fin n, monomial (i : ℕ) (c i)) < n := by
  simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt c

/-- The prescribed coefficients are read back off: this is the defining property of
`TauCeti.Polynomial.monicOfCoeff`. -/
@[simp]
theorem coeff_monicOfCoeff (c : Fin n → R) (i : Fin n) : (monicOfCoeff c).coeff (i : ℕ) = c i := by
  have hne : (i : ℕ) ≠ n := i.2.ne
  simp [monicOfCoeff, coeff_X_pow, Finsupp.single_apply, hne, Fin.val_eq_val]

/-- The coefficient of `X ^ n` in `TauCeti.Polynomial.monicOfCoeff c` is its leading coefficient
`1`. -/
@[simp]
theorem coeff_monicOfCoeff_self (c : Fin n → R) : (monicOfCoeff c).coeff n = 1 := by
  simp [monicOfCoeff, coeff_monomial, fun i : Fin n ↦ i.2.ne]

variable [Nontrivial R]

/-- The polynomial attached to a tuple of `n` coefficients has degree exactly `n`, the degree of its
leading term `X ^ n`. -/
@[simp]
theorem natDegree_monicOfCoeff (c : Fin n → R) : (monicOfCoeff c).natDegree = n := by
  have hlt : degree (∑ i : Fin n, monomial (i : ℕ) (c i)) < degree (X ^ n : R[X]) := by
    rw [degree_X_pow]
    exact degree_sum_monomial_lt c
  rw [monicOfCoeff, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

omit [Nontrivial R] in
/-- Every monic polynomial of degree `n` is the monic polynomial attached to its own lower
coefficients: together with `TauCeti.Polynomial.coeff_monicOfCoeff` this identifies the monic
polynomials of degree `n` with the coefficient tuples. -/
theorem monicOfCoeff_coeff {p : R[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    monicOfCoeff (fun i : Fin n => p.coeff (i : ℕ)) = p := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  ext k
  rcases lt_trichotomy k n with hk | hk | hk
  · exact coeff_monicOfCoeff _ ⟨k, hk⟩
  · rw [hk, coeff_monicOfCoeff_self, ← hdeg, hp.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_monicOfCoeff]),
      coeff_eq_zero_of_natDegree_lt (by rwa [hdeg])]

end OfCoeff

end Polynomial

end TauCeti
