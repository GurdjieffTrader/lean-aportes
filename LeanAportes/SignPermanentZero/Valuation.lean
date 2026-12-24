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

/-! If `n + 1` is a power of 2, no sign matrix of order `n` has zero permanent. -/
open Finset Equiv

namespace LeanAportes.SignPermanentZero

/-- Below `2 ^ k` the binary digit sum is at most `k`, and only `2 ^ k - 1` reaches `k`. -/
theorem digitsum_le (k : ℕ) : ∀ m, m < 2 ^ k →
    (Nat.digits 2 m).sum ≤ k ∧ ((Nat.digits 2 m).sum = k → m = 2 ^ k - 1) := by
  induction k with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this; simp
  | succ k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · rw [Nat.digits_def' (by norm_num) hm0, List.sum_cons]
      have hq : m / 2 < 2 ^ k := by rw [pow_succ] at hm; omega
      obtain ⟨h1, h2⟩ := ih (m / 2) hq
      refine ⟨by omega, fun h => ?_⟩
      have := h2 (by omega)
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega

theorem digitsum_two_pow_sub_one (k : ℕ) : (Nat.digits 2 (2 ^ k - 1)).sum = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h0 : 0 < 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
    rw [Nat.digits_def' (by norm_num) h0, List.sum_cons]
    have e1 : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    have e2 : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [pow_succ]; omega
    rw [e1, e2, ih]; omega

/-- Legendre's formula: the 2-adic valuation of `m!` is `m` minus the binary digit sum of `m`. -/
theorem mult_fact (m : ℕ) : multiplicity 2 m.factorial = m - (Nat.digits 2 m).sum := by
  have := Nat.Prime.sub_one_mul_multiplicity_factorial (n := m) Nat.prime_two
  simpa using this

theorem not_dvd_fact (k : ℕ) : ¬ 2 ^ (2 ^ k - 1 - k + 1) ∣ (2 ^ k - 1).factorial := by
  rw [Nat.pow_dvd_iff_le_multiplicity (by norm_num) (Nat.factorial_ne_zero _), mult_fact,
    digitsum_two_pow_sub_one]
  omega

theorem dvd_two_pow_mul_fact (k j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ k - 1) :
    2 ^ (2 ^ k - 1 - k + 1) ∣ 2 ^ j * (2 ^ k - 1 - j).factorial := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨hs1, hs2⟩ := digitsum_le k (2 ^ k - 1 - j) (by omega)
  have hs : (Nat.digits 2 (2 ^ k - 1 - j)).sum ≤ k - 1 := by
    by_contra hc
    have := hs2 (by omega)
    omega
  by_cases hc : 2 ^ k - 1 - k + 1 ≤ j
  · exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hc) _
  · have e : 2 ^ (2 ^ k - 1 - k + 1) = 2 ^ j * 2 ^ (2 ^ k - 1 - k + 1 - j) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    refine Nat.mul_dvd_mul_left _ ?_
    rw [Nat.pow_dvd_iff_le_multiplicity (by norm_num) (Nat.factorial_ne_zero _), mult_fact]
    have : (Nat.digits 2 (2 ^ k - 1 - j)).sum ≤ 2 ^ k - 1 - j := Nat.digit_sum_le 2 _
    omega

/-- The subgroup fixing `t` pointwise has `(n - |t|)!` elements. -/
theorem card_fixing (n : ℕ) (t : Finset (Fin n)) :
    Nat.card (fixingSubgroup (Perm (Fin n)) (t : Set (Fin n))) =
      (n - t.card).factorial := by
  have h1 := MulAction.IsMultiplyPretransitive.index_of_fixingSubgroup_mul
    (Equiv.Perm.isMultiplyPretransitive (Fin n) (t : Set (Fin n)).ncard) rfl
  have h2 := (fixingSubgroup (Perm (Fin n)) (t : Set (Fin n))).index_mul_card
  rw [Nat.card_perm] at h2
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_coe_finset] at h1 h2
  have hi := (fixingSubgroup (Perm (Fin n)) (t : Set (Fin n))).index_pos
  exact Nat.eq_of_mul_eq_mul_left hi (h2.trans h1.symm)

/-- A sum over permutations of a function that depends only on the values on `t` is a multiple
of `(n - |t|)!`. -/
theorem fact_dvd_sum (n : ℕ) (t : Finset (Fin n)) (f : Perm (Fin n) → ℤ)
    (hf : ∀ σ τ : Perm (Fin n), (∀ i ∈ t, τ i = i) → f (σ * τ) = f σ) :
    ((n - t.card).factorial : ℤ) ∣ ∑ σ, f σ := by
  classical
  set H := fixingSubgroup (Perm (Fin n)) (t : Set (Fin n))
  have hmem : ∀ τ ∈ H, ∀ i ∈ t, τ i = i := fun τ hτ i hi =>
    (mem_fixingSubgroup_iff _).1 hτ i (by exact_mod_cast hi)
  rw [← Finset.sum_fiberwise (s := univ) (g := (QuotientGroup.mk : Perm (Fin n) → _ ⧸ H))]
  refine Finset.dvd_sum fun q _ => ?_
  have hconst : ∀ σ ∈ univ.filter (fun σ : Perm (Fin n) => (σ : _ ⧸ H) = q),
      f σ = f q.out := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have h : (q.out : _ ⧸ H) = (σ : _ ⧸ H) := by rw [hσ, QuotientGroup.out_eq']
    have hin := QuotientGroup.eq.1 h
    have : σ = q.out * (q.out⁻¹ * σ) := by group
    rw [this, hf _ _ (hmem _ hin)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  refine Dvd.dvd.mul_right ?_ _
  have hc : (univ.filter (fun σ : Perm (Fin n) => (σ : _ ⧸ H) = q)).card = Nat.card H := by
    have := QuotientGroup.card_preimage_mk H {q}
    rw [show Nat.card ({q} : Set (Perm (Fin n) ⧸ H)) = 1 from Nat.card_unique, mul_one] at this
    rw [← this, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext σ; simp
  rw [hc, card_fixing]

/-- **Kräuter and Seifter; Simion and Schmidt (1983).** If `n + 1` is a power of 2, no sign matrix
of order `n` has zero permanent. Each entry is written as `1 - 2 b` with `b ∈ {0, 1}`; the term of a
set `t` of columns in the expansion is a multiple of `2 ^ |t| (n - |t|)!`, and the binary digit sums
show that every term except `n!` is a multiple of `2 ^ (n - k + 1)`, which does not divide `n!`. -/
theorem per_ne_zero (n k : ℕ) (hn : n = 2 ^ k - 1) (b : Fin n → Fin n → ℤ) :
    (∑ σ : Perm (Fin n), ∏ i, (1 + (-2) * b (σ i) i)) ≠ 0 := by
  have expand : ∀ σ : Perm (Fin n), ∏ i, (1 + (-2) * b (σ i) i) =
      ∑ t ∈ (univ : Finset (Fin n)).powerset, (-2) ^ t.card * ∏ i ∈ t, b (σ i) i := by
    intro σ
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [expand]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  intro h
  have hdvd : (2 ^ (n - k + 1) : ℤ) ∣ ∑ t ∈ (univ.powerset).erase ∅,
      ∑ σ : Perm (Fin n), (-2) ^ t.card * ∏ i ∈ t, b (σ i) i := by
    refine Finset.dvd_sum fun t ht => ?_
    have htne : t ≠ ∅ := Finset.ne_of_mem_erase ht
    rw [← Finset.mul_sum]
    obtain ⟨c, hc⟩ := fact_dvd_sum n t (fun σ => ∏ i ∈ t, b (σ i) i) (by
      intro σ τ hτ
      refine Finset.prod_congr rfl fun i hi => ?_
      show b ((σ * τ) i) i = b (σ i) i
      rw [Perm.mul_apply, hτ i hi])
    rw [hc]
    have h1 : 1 ≤ t.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 htne)
    have h2 : t.card ≤ n := by simpa using Finset.card_le_univ t
    have hz : (2 ^ (n - k + 1) : ℤ) ∣ (2 : ℤ) ^ t.card * ((n - t.card).factorial : ℤ) := by
      have := dvd_two_pow_mul_fact k t.card h1 (by omega)
      rw [← hn] at this
      exact_mod_cast this
    have : (-2 : ℤ) ^ t.card * (((n - t.card).factorial : ℤ) * c) =
        (-1) ^ t.card * ((2 : ℤ) ^ t.card * ((n - t.card).factorial : ℤ)) * c := by
      rw [neg_pow]; ring
    rw [this]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hz _) _
  have hf : (2 ^ (n - k + 1) : ℤ) ∣ (n.factorial : ℤ) := by
    have : (n.factorial : ℤ) = -(∑ t ∈ (univ.powerset).erase ∅,
        ∑ σ : Perm (Fin n), (-2) ^ t.card * ∏ i ∈ t, b (σ i) i) := by linarith
    rw [this]; exact hdvd.neg_right
  have := not_dvd_fact k
  rw [← hn] at this
  exact this (by exact_mod_cast hf)

end LeanAportes.SignPermanentZero
