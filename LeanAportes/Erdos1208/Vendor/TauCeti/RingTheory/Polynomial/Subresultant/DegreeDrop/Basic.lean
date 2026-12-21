/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.Polynomial.Subresultant.DegreeDrop.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/Polynomial/Subresultant/DegreeDrop/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Chapter 4 (specialization of subresultants).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Subresultant.Polynomial
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Reductum
import LeanAportes.Erdos1208.Vendor.TauCeti.LinearAlgebra.Matrix.CornerMinor

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Polynomial

variable {R : Type*}

private theorem lastRow_of_degree_drop [Semiring R] {p q : R[X]} {m n j k : ℕ}
    (hn : q.natDegree ≤ n) (hjm : j < m) (hjn : j ≤ n)
    (i l : Fin ((m - j) + (n + 1 - j))) (hi : i.val = (m - j) + (n - j)) :
    subresultantCoeffMatrix p q m (n + 1) j k i l =
      if l.val = (m - j) + (n - j) then p.coeff m else 0 := by
  have hi0 : i.val ≠ 0 := by omega
  induction l using Fin.addCases with
  | left l =>
    have hdeg : q.natDegree < i.val + j - l.val := by omega
    have hne : l.val ≠ (m - j) + (n - j) := by omega
    simp [hi0, coeff_eq_zero_of_natDegree_lt hdeg, hne]
  | right l =>
    by_cases h : l.val = n - j
    · simp [hi0, h]
      split_ifs
      · congr 1
        omega
      · omega
    · have hne : ¬ i.val + j ≤ l.val + m := by omega
      simp [hi0, hne]
      omega

variable [CommRing R]

/-- Lowering an oversized right bound by one scales every coefficient minor by the coefficient
at the left bound. The smaller right terminal index is included, but `j < m` is essential. -/
theorem _root_.Polynomial.subresultantCoeff_succ_right {p q : R[X]} {m n j : ℕ}
    (hn : q.natDegree ≤ n) (hjm : j < m) (hjn : j ≤ n)
    (k : ℕ) :
    subresultantCoeff p q m (n + 1) j k =
      p.coeff m * subresultantCoeff p q m n j k := by
  classical
  let d := (m - j) + (n - j)
  have hd : (m - j) + (n + 1 - j) = d + 1 := by dsimp [d]; omega
  let e := finCongr hd
  let M := (subresultantCoeffMatrix p q m (n + 1) j k).reindex e e
  have hlast (l : Fin (d + 1)) :
      M (Fin.last d) l = if l = Fin.last d then p.coeff m else 0 := by
    simpa only [M, Matrix.reindex_apply, Matrix.submatrix_apply, e, finCongr_apply,
      finCongr_symm, Fin.val_cast, Fin.val_last, Fin.ext_iff] using
      lastRow_of_degree_drop hn hjm hjn (e.symm (Fin.last d)) (e.symm l) rfl
  -- Removing the last row and column preserves the replaced first row.
  have hminor : M.submatrix Fin.castSucc Fin.castSucc =
      subresultantCoeffMatrix p q m n j k := by
    ext i l
    simp only [Matrix.submatrix_apply, M, Matrix.reindex_apply, Matrix.submatrix_apply]
    induction l using Fin.addCases with
    | left l =>
      have hl : e.symm (Fin.castSucc (Fin.castAdd (n - j) l)) =
          Fin.castAdd (n + 1 - j) l := by ext; rfl
      rw [hl]
      have hv : (e.symm i.castSucc : ℕ) = i := rfl
      simp only [subresultantCoeffMatrix_castAdd, hv]
      generalize (if (i : ℕ) = 0 then k else (i : ℕ) + j) = D
      split_ifs <;> first
        | rfl
        | (exfalso; omega)
        | exact coeff_eq_zero_of_natDegree_lt (by omega)
    | right l =>
      have hle : n - j ≤ n + 1 - j := by omega
      have hl : e.symm (Fin.castSucc (Fin.natAdd (m - j) l)) =
          Fin.natAdd (m - j) (Fin.castLE hle l) := by ext; rfl
      rw [hl]
      have hv : (e.symm i.castSucc : ℕ) = i := rfl
      simp only [subresultantCoeffMatrix_natAdd, hv]
      rfl
  have hdet : subresultantCoeff p q m (n + 1) j k = M.det := by
    simp only [M, Matrix.det_reindex_self, subresultantCoeff_def]
  rw [hdet, Matrix.det_eq_mul_det_submatrix_castSucc_of_row M (by
    intro l hl
    simp [hlast, hl]), hlast, hminor]
  simp [subresultantCoeff_def]

/-- Lowering an oversized right bound scales every coefficient minor by the corresponding
power of the coefficient at the left bound, including the smaller right terminal index. -/
theorem _root_.Polynomial.subresultantCoeff_eq_coeff_pow_mul_of_right_degree_drop
    {p q : R[X]} {m n N j : ℕ} (hn : q.natDegree ≤ n)
    (hN : n ≤ N) (hjm : j < m) (hjn : j ≤ n) (k : ℕ) :
    subresultantCoeff p q m N j k =
      p.coeff m ^ (N - n) * subresultantCoeff p q m n j k := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [subresultantCoeff_succ_right (hn.trans hN) hjm (hjn.trans hN), ih]
    have hgap : N + 1 - n = (N - n) + 1 := by omega
    rw [hgap, pow_succ]
    ring

/-- Lowering an oversized left bound scales coefficient minors by the right coefficient
power and the column-block sign. The smaller left terminal index is included. -/
theorem _root_.Polynomial.subresultantCoeff_eq_sign_mul_coeff_pow_mul_of_left_degree_drop
    {p q : R[X]} {m M n j : ℕ} (hm : p.natDegree ≤ m)
    (hM : m ≤ M) (hjm : j ≤ m) (hjn : j < n) (k : ℕ) :
    subresultantCoeff p q M n j k = (-1) ^ ((M - m) * (n - j)) *
      q.coeff n ^ (M - m) * subresultantCoeff p q m n j k := by
  have hgap : M - j = (M - m) + (m - j) := by omega
  calc
    subresultantCoeff p q M n j k = (-1) ^ ((M - j) * (n - j)) *
        (q.coeff n ^ (M - m) * subresultantCoeff q p n m j k) := by
      rw [subresultantCoeff_comm p q M n j k,
        subresultantCoeff_eq_coeff_pow_mul_of_right_degree_drop hm hM hjn hjm]
    _ = _ := by
      rw [subresultantCoeff_comm p q m n j k, hgap, add_mul, pow_add]
      ring

/-- Dropping the left bound also contributes the sign of moving its removed columns
past the right block. The lower left bound need only dominate the degree. -/
theorem _root_.Polynomial.psc_eq_sign_mul_coeff_pow_mul_of_left_degree_drop {p q : R[X]}
    {m M n j : ℕ} (hm : p.natDegree ≤ m)
    (hM : m ≤ M) (hjm : j ≤ m) (hjn : j ≤ n) :
    psc p q M n j =
      (-1) ^ ((M - m) * (n - j)) * q.coeff n ^ (M - m) * psc p q m n j := by
  by_cases hjn' : j < n
  · simpa only [subresultantCoeff_self] using
      subresultantCoeff_eq_sign_mul_coeff_pow_mul_of_left_degree_drop hm hM hjm hjn' j
  · have hjeq : j = n := by omega
    subst j
    simp only [psc_right_bound, Nat.sub_self, mul_zero, pow_zero, one_mul, ← pow_add]
    congr 1
    omega

end TauCeti
