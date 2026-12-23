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

public import LeanAportes.ErdosHall.Sieve

@[expose] public section

/-! # Few integers have many prime factors in a given set

For a finite set `Ps` of primes with `P = ∑_{p ∈ Ps} 1/p`, Turán's second moment bound
`∑_{n ≤ N} (ω_Ps(n) - P)² ≤ N P + 2 P |Ps|` (`turan`) and the first moment
`∑_{n ≤ N} (Ω_Ps(n) - ω_Ps(n)) ≤ N` (`sum_bigOmega_sub_le`) give
`#{n ≤ N : Ω_Ps(n) > P + 2δ} ≤ (N P + 2 P |Ps|)/δ² + N/δ` (`card_exceptional_le`). -/

namespace LeanAportes.ErdosHall

open Finset Real

lemma omegaP_cast (Ps : Finset ℕ) (n : ℕ) :
    (omegaP Ps n : ℝ) = ∑ p ∈ Ps, if p ∣ n then (1 : ℝ) else 0 := by
  rw [omegaP, card_filter]; push_cast; rfl

lemma sum_ind_dvd (N d : ℕ) :
    ∑ n ∈ Ioc 0 N, (if d ∣ n then (1 : ℝ) else 0) = ((N / d : ℕ) : ℝ) := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div, sum_boole]

lemma div_sub_one_le (N p : ℕ) (hp : 0 < p) : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have : N < (N / p + 1) * p := by nlinarith [Nat.div_add_mod N p, Nat.mod_lt N hp]
  have : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * p := by exact_mod_cast this
  rw [sub_le_iff_le_add, div_le_iff₀ hpr]; linarith

lemma sum_omegaP_ge (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) :
    (N : ℝ) * ∑ p ∈ Ps, (p : ℝ)⁻¹ - Ps.card ≤ ∑ n ∈ Ioc 0 N, (omegaP Ps n : ℝ) := by
  simp_rw [omegaP_cast]
  rw [sum_comm]
  simp_rw [sum_ind_dvd]
  rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have := div_sub_one_le N p (hPs p hp).pos
  rw [div_eq_mul_inv] at this
  push_cast; linarith

lemma sum_omegaP_sq_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (omegaP Ps n : ℝ) ^ 2 ≤
      N * (∑ p ∈ Ps, (p : ℝ)⁻¹) ^ 2 + N * ∑ p ∈ Ps, (p : ℝ)⁻¹ := by
  classical
  have hpair : ∀ p ∈ Ps, ∀ q ∈ Ps,
      ∑ n ∈ Ioc 0 N, (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) ≤
        N * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) + if p = q then N * (p : ℝ)⁻¹ else 0 := by
    intro p hp q hq
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPs p hp).pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (hPs q hq).pos
    by_cases hpq : p = q
    · subst hpq
      have : ∀ n, (if p ∣ n then (1 : ℝ) else 0) * (if p ∣ n then (1 : ℝ) else 0) =
          if p ∣ n then 1 else 0 := by intro n; split_ifs <;> simp
      simp_rw [this, sum_ind_dvd]; simp only [↓reduceIte]
      have h1 : ((N / p : ℕ) : ℝ) ≤ N * (p : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]; exact Nat.cast_div_le
      have h2 : 0 ≤ (N : ℝ) * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) := by positivity
      linarith
    · have hcop : Nat.Coprime p q := (Nat.coprime_primes (hPs p hp) (hPs q hq)).2 hpq
      have : ∀ n, (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) =
          if p * q ∣ n then 1 else 0 := by
        intro n
        have hiff : (p ∣ n ∧ q ∣ n) ↔ p * q ∣ n :=
          ⟨fun h ↦ hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
            fun h ↦ ⟨(Dvd.intro q rfl).trans h, (Dvd.intro_left p rfl).trans h⟩⟩
        by_cases h : p * q ∣ n
        · have := hiff.2 h; simp [this.1, this.2, h]
        · have h' : ¬ (p ∣ n ∧ q ∣ n) := fun h' ↦ h (hiff.1 h')
          by_cases h1 : p ∣ n
          · have h2 : ¬ q ∣ n := fun h2 ↦ h' ⟨h1, h2⟩
            simp [h, h1, h2]
          · simp [h, h1]
      simp_rw [this, sum_ind_dvd]
      simp only [hpq, ↓reduceIte, add_zero]
      have : ((N / (p * q) : ℕ) : ℝ) ≤ N / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at this
      calc ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / (p * q) := this
        _ = _ := by field_simp
  calc ∑ n ∈ Ioc 0 N, (omegaP Ps n : ℝ) ^ 2
      = ∑ p ∈ Ps, ∑ q ∈ Ps, ∑ n ∈ Ioc 0 N,
          (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) := by
        simp_rw [omegaP_cast, sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [sum_comm]
    _ ≤ ∑ p ∈ Ps, ∑ q ∈ Ps, (N * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) + if p = q then N * (p : ℝ)⁻¹ else 0) :=
        sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ hpair p hp q hq
    _ = _ := by
        have : ∀ p ∈ Ps, ∑ q ∈ Ps, (N * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) + if p = q then N * (p : ℝ)⁻¹ else 0)
            = N * (p : ℝ)⁻¹ * ∑ q ∈ Ps, (q : ℝ)⁻¹ + N * (p : ℝ)⁻¹ := by
          intro p hp
          rw [sum_add_distrib, sum_ite_eq, mul_sum]
          simp only [hp, ↓reduceIte]
          congr 1; exact sum_congr rfl fun q _ ↦ by ring
        rw [sum_congr rfl this, sum_add_distrib, ← sum_mul, ← mul_sum, sq]; ring

/-- Turán's second moment bound. -/
lemma turan (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((omegaP Ps n : ℝ) - ∑ p ∈ Ps, (p : ℝ)⁻¹) ^ 2 ≤
      N * ∑ p ∈ Ps, (p : ℝ)⁻¹ + 2 * (∑ p ∈ Ps, (p : ℝ)⁻¹) * Ps.card := by
  set P := ∑ p ∈ Ps, (p : ℝ)⁻¹
  have hP : 0 ≤ P := sum_nonneg fun _ _ ↦ by positivity
  have h1 := sum_omegaP_ge Ps hPs N
  have h2 := sum_omegaP_sq_le Ps hPs N
  have e : ∑ n ∈ Ioc 0 N, ((omegaP Ps n : ℝ) - P) ^ 2 =
      ∑ n ∈ Ioc 0 N, (omegaP Ps n : ℝ) ^ 2 - 2 * P * ∑ n ∈ Ioc 0 N, (omegaP Ps n : ℝ) +
        N * P ^ 2 := by
    simp_rw [sub_sq]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Ioc, mul_sum, nsmul_eq_mul]
    simp only [Nat.sub_zero]
    congr 1
    congr 1
    refine sum_congr rfl fun n _ ↦ by ring
  rw [e]
  nlinarith

lemma card_omega_large_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    (((Ioc 0 N).filter (fun n ↦ ∑ p ∈ Ps, (p : ℝ)⁻¹ + δ ≤ omegaP Ps n)).card : ℝ) * δ ^ 2 ≤
      N * ∑ p ∈ Ps, (p : ℝ)⁻¹ + 2 * (∑ p ∈ Ps, (p : ℝ)⁻¹) * Ps.card := by
  set P := ∑ p ∈ Ps, (p : ℝ)⁻¹
  refine le_trans ?_ (turan Ps hPs N)
  calc (((Ioc 0 N).filter (fun n ↦ P + δ ≤ omegaP Ps n)).card : ℝ) * δ ^ 2
      = ∑ n ∈ (Ioc 0 N).filter (fun n ↦ P + δ ≤ omegaP Ps n), δ ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ (Ioc 0 N).filter (fun n ↦ P + δ ≤ omegaP Ps n), ((omegaP Ps n : ℝ) - P) ^ 2 := by
        refine sum_le_sum fun n hn ↦ ?_
        have := (mem_filter.1 hn).2
        exact pow_le_pow_left₀ hδ.le (by linarith) 2
    _ ≤ ∑ n ∈ Ioc 0 N, ((omegaP Ps n : ℝ) - P) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

lemma geom_Icc_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (M : ℕ) :
    ∑ k ∈ Icc 2 M, x ^ k ≤ x ^ 2 * (1 - x)⁻¹ := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_le h0 h1 _) (by positivity)

lemma factorization_sub_ind (p n N : ℕ) (hp : p.Prime) (hn : n ∈ Ioc 0 N) :
    (n.factorization p : ℝ) - (if p ∣ n then 1 else 0) =
      ∑ k ∈ Icc 2 N, if p ^ k ∣ n then (1 : ℝ) else 0 := by
  rw [mem_Ioc] at hn
  have hn0 : n ≠ 0 := hn.1.ne'
  have hfN : n.factorization p ≤ N := (Nat.factorization_lt p hn0).le.trans hn.2
  rw [sum_boole]
  have : (Icc 2 N).filter (fun k ↦ p ^ k ∣ n) = Icc 2 (n.factorization p) := by
    ext k
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hn0]
    omega
  rw [this, Nat.card_Icc]
  have hdvd : p ∣ n ↔ 1 ≤ n.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hn0, pow_one]
  by_cases h : p ∣ n
  · simp only [h, ↓reduceIte]
    have := hdvd.1 h
    rw [show n.factorization p + 1 - 2 = n.factorization p - 1 by omega, Nat.cast_sub this]
    simp
  · simp only [h, ↓reduceIte]
    have : n.factorization p = 0 := by
      by_contra h'; exact h (hdvd.2 (Nat.one_le_iff_ne_zero.2 h'))
    simp [this]

lemma omegaP_le_bigOmegaP (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    omegaP Ps n ≤ bigOmegaP Ps n := by
  rw [omegaP, card_filter, bigOmegaP]
  refine sum_le_sum fun p hp ↦ ?_
  split_ifs with h
  · rw [← (hPs p hp).pow_dvd_iff_le_factorization hn, pow_one]; exact h
  · exact Nat.zero_le _

/-- `∑_{n ≤ N} (Ω_Ps(n) - ω_Ps(n)) ≤ N`. -/
lemma sum_bigOmega_sub_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((bigOmegaP Ps n : ℝ) - omegaP Ps n) ≤ N := by
  have e : ∀ n ∈ Ioc 0 N, (bigOmegaP Ps n : ℝ) - omegaP Ps n =
      ∑ p ∈ Ps, ∑ k ∈ Icc 2 N, if p ^ k ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    rw [omegaP_cast, bigOmegaP, Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p hp ↦ factorization_sub_ind p n N (hPs p hp) hn
  rw [sum_congr rfl e, sum_comm]
  calc ∑ p ∈ Ps, ∑ n ∈ Ioc 0 N, ∑ k ∈ Icc 2 N, (if p ^ k ∣ n then (1 : ℝ) else 0)
      = ∑ p ∈ Ps, ∑ k ∈ Icc 2 N, ((N / p ^ k : ℕ) : ℝ) := by
        refine sum_congr rfl fun p _ ↦ ?_
        rw [sum_comm]; simp_rw [sum_ind_dvd]
    _ ≤ ∑ p ∈ Ps, (N : ℝ) * ((p : ℝ) * (p - 1))⁻¹ := by
        refine sum_le_sum fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPs p hp).two_le
        calc ∑ k ∈ Icc 2 N, ((N / p ^ k : ℕ) : ℝ) ≤ ∑ k ∈ Icc 2 N, (N : ℝ) * (p : ℝ)⁻¹ ^ k := by
              refine sum_le_sum fun k _ ↦ ?_
              have : ((N / p ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ k : ℕ) : ℝ) := Nat.cast_div_le
              push_cast at this
              rw [inv_pow, ← div_eq_mul_inv]; exact this
          _ = (N : ℝ) * ∑ k ∈ Icc 2 N, (p : ℝ)⁻¹ ^ k := by rw [mul_sum]
          _ ≤ (N : ℝ) * ((p : ℝ)⁻¹ ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹) := by
              gcongr
              exact geom_Icc_le (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) N
          _ = (N : ℝ) * ((p : ℝ) * (p - 1))⁻¹ := by
              congr 1
              have : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp
    _ = N * ∑ p ∈ Ps, ((p : ℝ) * (p - 1))⁻¹ := by rw [mul_sum]
    _ ≤ N * 1 := by
        gcongr
        refine le_trans ?_ (sum_inv_mul_pred_le (Ps.sup id))
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact Nat.mem_primesLE.2 ⟨le_sup (f := id) hp, hPs p hp⟩
        · intro p hp _
          have := (Nat.mem_primesLE.1 hp).2.two_le
          have : (2 : ℝ) ≤ p := by exact_mod_cast this
          have : 0 < (p : ℝ) * (p - 1) := by nlinarith
          positivity
    _ = N := mul_one _

lemma card_bigOmega_sub_large_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) (δ : ℝ) :
    (((Ioc 0 N).filter (fun n ↦ δ ≤ (bigOmegaP Ps n : ℝ) - omegaP Ps n)).card : ℝ) * δ ≤ N := by
  refine le_trans ?_ (sum_bigOmega_sub_le Ps hPs N)
  calc (((Ioc 0 N).filter (fun n ↦ δ ≤ (bigOmegaP Ps n : ℝ) - omegaP Ps n)).card : ℝ) * δ
      = ∑ n ∈ (Ioc 0 N).filter (fun n ↦ δ ≤ (bigOmegaP Ps n : ℝ) - omegaP Ps n), δ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ (Ioc 0 N).filter (fun n ↦ δ ≤ (bigOmegaP Ps n : ℝ) - omegaP Ps n),
          ((bigOmegaP Ps n : ℝ) - omegaP Ps n) := sum_le_sum fun n hn ↦ (mem_filter.1 hn).2
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ ↦ ?_
        have := omegaP_le_bigOmegaP Ps hPs (mem_Ioc.1 hn).1.ne'
        have : (omegaP Ps n : ℝ) ≤ bigOmegaP Ps n := by exact_mod_cast this
        linarith

/-- The exceptional set: integers with more than `P + 2δ` prime factors in `Ps`. -/
lemma card_exceptional_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    (((Ioc 0 N).filter (fun n ↦ ∑ p ∈ Ps, (p : ℝ)⁻¹ + 2 * δ < bigOmegaP Ps n)).card : ℝ) ≤
      (N * ∑ p ∈ Ps, (p : ℝ)⁻¹ + 2 * (∑ p ∈ Ps, (p : ℝ)⁻¹) * Ps.card) / δ ^ 2 + N / δ := by
  set P := ∑ p ∈ Ps, (p : ℝ)⁻¹
  have hsub : (Ioc 0 N).filter (fun n ↦ P + 2 * δ < bigOmegaP Ps n) ⊆
      (Ioc 0 N).filter (fun n ↦ P + δ ≤ omegaP Ps n) ∪
        (Ioc 0 N).filter (fun n ↦ δ ≤ (bigOmegaP Ps n : ℝ) - omegaP Ps n) := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_filter, mem_filter]
    by_contra h
    push Not at h
    have h1 := h.1 hn.1
    have h2 := h.2 hn.1
    linarith [hn.2]
  have h1 := card_omega_large_le Ps hPs N hδ
  have h2 := card_bigOmega_sub_large_le Ps hPs N δ
  have hc := card_le_card hsub
  have hcu := card_union_le ((Ioc 0 N).filter (fun n ↦ P + δ ≤ omegaP Ps n))
    ((Ioc 0 N).filter (fun n ↦ δ ≤ (bigOmegaP Ps n : ℝ) - omegaP Ps n))
  have : (((Ioc 0 N).filter (fun n ↦ P + 2 * δ < bigOmegaP Ps n)).card : ℝ) ≤
      ((Ioc 0 N).filter (fun n ↦ P + δ ≤ omegaP Ps n)).card +
        ((Ioc 0 N).filter (fun n ↦ δ ≤ (bigOmegaP Ps n : ℝ) - omegaP Ps n)).card := by
    exact_mod_cast hc.trans hcu
  refine this.trans (add_le_add ?_ ?_)
  · rw [le_div_iff₀ (by positivity)]; exact h1
  · rw [le_div_iff₀ hδ]; exact h2

end LeanAportes.ErdosHall
