/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.MvPolynomial.Dehomogenization` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/MvPolynomial/Dehomogenization.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* W. Fulton, *Algebraic Curves*, Chapter 5, Section 1.
 -/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open MvPolynomial

variable {n : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The substitution setting coordinate `i` to one and keeping the other coordinates,
indexed in increasing order by `i.succAbove`. -/
noncomputable def dehomogenize (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (i.insertNth 1 X)

/-- Variables are substituted by inserting one at the chosen coordinate. -/
@[simp]
theorem dehomogenize_X (i j : Fin (n + 1)) :
    dehomogenize (R := R) i (X j) =
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin n) R) i 1 X j := by
  simp [dehomogenize]

/-- Substituting after adjoining the omitted variable recovers the original polynomial.
In particular, every affine polynomial is the dehomogenization of a polynomial. -/
@[simp]
theorem dehomogenize_rename_succAbove (i : Fin (n + 1)) (p : MvPolynomial (Fin n) R) :
    dehomogenize i (rename i.succAbove p) = p := by
  rw [dehomogenize, aeval_rename, Fin.insertNth_comp_succAbove, aeval_X_left_apply]

/-- Evaluation in an affine chart at a point of an `R`-algebra is evaluation of the homogeneous
coordinates with the chosen coordinate equal to one. -/
@[simp]
theorem aeval_dehomogenize {S : Type*} [CommSemiring S] [Algebra R S] (i : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) R) (a : Fin n → S) :
    aeval a (dehomogenize i p) = aeval (i.insertNth 1 a) p := by
  have h : (aeval a).comp (dehomogenize (R := R) i) = aeval (i.insertNth 1 a) := by
    ext j
    refine Fin.succAboveCases i ?_ (fun l ↦ ?_) j <;> simp
  exact AlgHom.congr_fun h p

/-- **Homogenization**: every polynomial `p` in `n` variables of total degree at most `N` is the
equation in the `i`-th standard affine chart of a homogeneous polynomial of degree `N` in `n + 1`
variables, obtained by padding each homogeneous component of `p` with a power of `X_i`. -/
theorem exists_isHomogeneous_dehomogenize_eq (i : Fin (n + 1)) {p : MvPolynomial (Fin n) R}
    {N : ℕ} (hp : p.totalDegree ≤ N) :
    ∃ q : MvPolynomial (Fin (n + 1)) R, q.IsHomogeneous N ∧ dehomogenize i q = p := by
  set p' := rename i.succAbove p
  have hp' : p'.totalDegree ≤ N := (totalDegree_rename_le _ _).trans hp
  refine ⟨∑ j ∈ Finset.range (N + 1), homogeneousComponent j p' * X i ^ (N - j),
    IsHomogeneous.sum _ _ _ fun j hj ↦ ?_, ?_⟩
  · have := (homogeneousComponent_isHomogeneous j p').mul (isHomogeneous_X_pow i (N - j))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at this
  · simp only [map_sum, map_mul, map_pow, dehomogenize_X, Fin.insertNth_apply_same, one_pow,
      mul_one]
    rw [← map_sum, ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hp')),
      sum_homogeneousComponent, dehomogenize_rename_succAbove]
    intro j _ hj
    exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hj)

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

end CommRing

section Semifield

variable {k : Type*} [Semifield k]

end Semifield

section Field

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

end Field

end TauCeti
