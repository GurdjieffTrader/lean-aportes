/-
Copyright 2026 Gonzalo Olivares Velázquez.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-! # Tang's bound on the coefficients of a polynomial divisible by `(X - 1)ⁿ`

A nonzero `p ∈ ℤ[X]` divisible by `(X - 1)ⁿ` satisfies `∑ |cₖ| ≥ 2n`. The moments `∑ cₖ kʲ` vanish
for `j < n`. The positive and negative coefficients give two multisets of the same size `m` with the
same power sums up to order `n - 1`, and Newton's identities show that they coincide if `m < n`.

* Q. Tang, *An improved lower bound for Erdős–Szekeres products*, arXiv:2509.14182 (2025),
  Theorem 3.2 and the remark after it.
-/

open Polynomial Finset

namespace LeanAportes.ErdosSzekeresLower

/-- Two families of `m` rationals with the same power sums of orders `1, …, m` are the same multiset
(Newton's identities). -/
theorem pte_eq {m : ℕ} (x y : Fin m → ℚ)
    (h : ∀ j, 1 ≤ j → j ≤ m → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    (univ.val.map x : Multiset ℚ) = univ.val.map y := by
  have hps : ∀ (z : Fin m → ℚ) j, MvPolynomial.aeval z (MvPolynomial.psum (Fin m) ℚ j) =
      ∑ i, z i ^ j := by
    intro z j; simp [MvPolynomial.psum]
  have key : ∀ (z : Fin m → ℚ) (k : ℕ),
      (k : ℚ) * MvPolynomial.aeval z (MvPolynomial.esymm (Fin m) ℚ k) = (-1) ^ (k + 1) *
        ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 *
          MvPolynomial.aeval z (MvPolynomial.esymm (Fin m) ℚ a.1) *
          MvPolynomial.aeval z (MvPolynomial.psum (Fin m) ℚ a.2) := by
    intro z k
    have := congrArg (MvPolynomial.aeval z) (MvPolynomial.mul_esymm_eq_sum (Fin m) ℚ k)
    simpa only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] using this
  have he : ∀ k, MvPolynomial.aeval x (MvPolynomial.esymm (Fin m) ℚ k) =
      MvPolynomial.aeval y (MvPolynomial.esymm (Fin m) ℚ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [MvPolynomial.esymm_zero]
      by_cases hkm : k ≤ m
      · have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
        apply mul_left_cancel₀ hk0
        rw [key x, key y]
        congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_filter] at ha
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 ha.1
        rw [ih a.1 ha.2, hps, hps, h a.2 (by omega) (by omega)]
      · push Not at hkm
        rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
          Multiset.esymm_of_card_lt (by simpa using hkm),
          Multiset.esymm_of_card_lt (by simpa using hkm)]
  set s : Multiset ℚ := univ.val.map x
  set t : Multiset ℚ := univ.val.map y
  have hc : Multiset.card s = Multiset.card t := by simp [s, t]
  have hst : ∀ k, s.esymm k = t.esymm k := by
    intro k
    have := he k
    rwa [MvPolynomial.aeval_esymm_eq_multiset_esymm,
      MvPolynomial.aeval_esymm_eq_multiset_esymm] at this
  have hp : (s.map fun a => X - C a).prod = (t.map fun a => X - C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc]
    simp_rw [hst]
  rw [← roots_multiset_prod_X_sub_C s, hp, roots_multiset_prod_X_sub_C]

/-- Every multiset of size `m` is enumerated by `Fin m`. -/
theorem exists_fin (s : Multiset ℚ) : ∀ m, Multiset.card s = m →
    ∃ x : Fin m → ℚ, (univ.val.map x : Multiset ℚ) = s := by
  induction s using Multiset.induction_on with
  | empty =>
    intro m hm
    simp only [Multiset.card_zero] at hm
    subst hm
    exact ⟨Fin.elim0, by simp⟩
  | cons a s ih =>
    intro m hm
    rw [Multiset.card_cons] at hm
    obtain ⟨x, hx⟩ := ih _ rfl
    subst hm
    refine ⟨Fin.cons a x, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1
    rw [← Fin.univ_val_map]
    exact hx

/-- The same for multisets: equal sizes `m` and equal power sums of orders `1, …, m`. -/
theorem pte_multiset (s t : Multiset ℚ) (hc : Multiset.card s = Multiset.card t)
    (h : ∀ j, 1 ≤ j → j ≤ Multiset.card s → (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) :
    s = t := by
  obtain ⟨x, hx⟩ := exists_fin s _ rfl
  obtain ⟨y, hy⟩ := exists_fin t _ hc.symm
  rw [← hx, ← hy]
  refine pte_eq x y fun j h1 h2 => ?_
  have := h j h1 h2
  rw [← hx, ← hy, Multiset.map_map, Multiset.map_map] at this
  exact this

/-- The operator `θ = X · d/dX`. -/
noncomputable def theta (f : ℤ[X]) : ℤ[X] := X * derivative f

theorem coeff_theta_iter (p : ℤ[X]) (j k : ℕ) :
    (theta^[j] p).coeff k = (k : ℤ) ^ j * p.coeff k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', theta]
    rcases k with _ | k
    · simp
    · rw [coeff_X_mul, coeff_derivative, ih]
      push_cast
      ring

theorem dvd_theta_iter (p : ℤ[X]) (n : ℕ) (h : (X - C 1) ^ n ∣ p) (j : ℕ) :
    (X - C 1) ^ (n - j) ∣ theta^[j] p := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', theta, show n - (j + 1) = n - j - 1 by omega]
    exact (pow_sub_one_dvd_derivative_of_pow_dvd ih).mul_left _

/-- The moments `∑ cₖ kʲ` vanish for `j < n`. -/
theorem moment_eq_zero (p : ℤ[X]) (n : ℕ) (h : (X - C 1) ^ n ∣ p) (j : ℕ) (hj : j < n) :
    ∑ i ∈ range (p.natDegree + 1), (i : ℤ) ^ j * p.coeff i = 0 := by
  have hdeg : (theta^[j] p).natDegree < p.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_)
    rw [coeff_theta_iter, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  have hroot : (theta^[j] p).IsRoot 1 := by
    rw [← dvd_iff_isRoot]
    exact (dvd_pow_self _ (by omega)).trans (dvd_theta_iter p n h j)
  have := hroot.eq_zero
  rw [eval_eq_sum_range' hdeg] at this
  simpa [coeff_theta_iter] using this

/-- The multiset that contains `k` exactly `e k` times, for `k ∈ s`. -/
def rep (s : Finset ℕ) (e : ℕ → ℕ) : Multiset ℕ := ∑ k ∈ s, Multiset.replicate (e k) k

theorem rep_map_sum (s : Finset ℕ) (e : ℕ → ℕ) (g : ℕ → ℚ) :
    ((rep s e).map g).sum = ∑ k ∈ s, (e k : ℚ) * g k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rep]
  | insert a s ha ih =>
    rw [rep, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ← rep, ih,
      Finset.sum_insert ha, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

theorem card_rep (s : Finset ℕ) (e : ℕ → ℕ) : Multiset.card (rep s e) = ∑ k ∈ s, e k := by
  simp [rep]

theorem count_rep (s : Finset ℕ) (e : ℕ → ℕ) (i : ℕ) (hi : i ∈ s) :
    (rep s e).count i = e i := by
  classical
  rw [rep, Multiset.count_sum', Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Multiset.count_replicate]; intro h; exact absurd h hb
  · intro h; exact absurd hi h

/-- **Tang, the remark after Theorem 3.2**: a nonzero integer polynomial divisible by `(X - 1)ⁿ` has
coefficients whose absolute values add up to at least `2n`. As the coefficients are integers, the sum of
their squares is then at least `2n`, which is Theorem 3.2. -/
theorem two_mul_le_sum_natAbs (p : ℤ[X]) (hp : p ≠ 0) (n : ℕ) (h : (X - C 1) ^ n ∣ p) :
    2 * n ≤ ∑ i ∈ range (p.natDegree + 1), (p.coeff i).natAbs := by
  set R := range (p.natDegree + 1)
  set ep : ℕ → ℕ := fun i => (p.coeff i).toNat
  set en : ℕ → ℕ := fun i => (-p.coeff i).toNat
  set A := (rep R ep).map (Nat.cast : ℕ → ℚ)
  set N := (rep R en).map (Nat.cast : ℕ → ℚ)
  have hpow : ∀ j, (A.map (· ^ j)).sum - (N.map (· ^ j)).sum =
      ∑ i ∈ R, ((i : ℚ) ^ j * (p.coeff i : ℚ)) := by
    intro j
    simp only [A, N, Multiset.map_map, Function.comp_def]
    rw [rep_map_sum, rep_map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((ep i : ℤ) : ℚ) - ((en i : ℤ) : ℚ) = (p.coeff i : ℚ) := by
      rw [← Int.cast_sub]; congr 1; exact Int.toNat_sub_toNat_neg _
    push_cast at this
    rw [← this]; ring
  have hmom : ∀ j < n, (A.map (· ^ j)).sum = (N.map (· ^ j)).sum := by
    intro j hj
    rw [← sub_eq_zero, hpow]
    have := moment_eq_zero p n h j hj
    exact_mod_cast this
  have hcardA : Multiset.card A = ∑ i ∈ R, ep i := by simp [A, card_rep]
  have hcardN : Multiset.card N = ∑ i ∈ R, en i := by simp [N, card_rep]
  have habs : ∑ i ∈ R, (p.coeff i).natAbs = Multiset.card A + Multiset.card N := by
    rw [hcardA, hcardN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ep, en]
    exact (Int.toNat_add_toNat_neg_eq_natAbs _).symm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hc : Multiset.card A = Multiset.card N := by
    have := hmom 0 hn
    simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  rw [habs, ← hc]
  by_contra hlt
  push Not at hlt
  have hAN : A = N := pte_multiset A N hc fun j h1 h2 => hmom j (by omega)
  apply hp
  ext i
  rw [coeff_zero]
  by_cases hi : i ∈ R
  · have hinj : Function.Injective (Nat.cast : ℕ → ℚ) := Nat.cast_injective
    have hrep : rep R ep = rep R en := Multiset.map_injective hinj hAN
    have h1 := count_rep R ep i hi
    have h2 := count_rep R en i hi
    rw [hrep, h2] at h1
    have := Int.toNat_sub_toNat_neg (p.coeff i)
    simp only [ep, en] at h1
    rw [← h1] at this
    simpa using this.symm
  · simp only [R, Finset.mem_range, not_lt] at hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)

end LeanAportes.ErdosSzekeresLower

end
