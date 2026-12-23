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

public import LeanAportes.ErdosHall.Turan

@[expose] public section

/-! # Counting integers with two close divisors, one scale at a time

Fix a finite set `Ps` of primes, `P = ∑_{p ∈ Ps} 1/p`, an interval `(T₁, T₂]` and `η > 0`. An integer
`n ≤ N` with `Ω_Ps(n) ≤ K` that is a multiple of `a b` with `T₁ < a ≤ T₂` and `a < b ≤ a + ηa`
is counted with the weight `3^(K - Ω_Ps(a) - Ω_Ps(b) - Ω_Ps(m))`, `n = a b m`
(`card_bad_le_triple`). The weighted sum is at most `8 W² η N ∑_{a ≤ T₂} 3^(-Ω_Ps(a))/a` with
`W = 2 e^(-2P/3)` (`triple_le`): the sieve of `Sieve.lean` is applied to `b` and then to `m` when
`N/(ab) ≥ T₁`, and to `b` and then to `a` when `m < T₁`. The last sum is an Euler product
(`sum_wt_div_le`). The multiples of `a b` with `a ≤ T` are counted directly (`card_small_le`). -/

namespace LeanAportes.ErdosHall

open Finset Real

/-- The weight `3^(-Ω_Ps(n))`. -/
noncomputable def wt (Ps : Finset ℕ) (n : ℕ) : ℝ := (1 / 3 : ℝ) ^ bigOmegaP Ps n

lemma wt_nonneg (Ps : Finset ℕ) (n : ℕ) : 0 ≤ wt Ps n := by unfold wt; positivity

lemma wt_le_one (Ps : Finset ℕ) (n : ℕ) : wt Ps n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma wt_mul (Ps : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    wt Ps (a * b) = wt Ps a * wt Ps b := by
  simp only [wt, bigOmegaP, Nat.factorization_mul ha hb, Finsupp.add_apply, sum_add_distrib,
    pow_add]

lemma wt_le_omega (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    wt Ps n ≤ (1 / 3 : ℝ) ^ omegaP Ps n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (omegaP_le_bigOmegaP Ps hPs hn)

/-- The density factor of the sieve. -/
noncomputable def sieveW (Ps : Finset ℕ) : ℝ := 2 * Real.exp (-(2 / 3) * ∑ p ∈ Ps, (p : ℝ)⁻¹)

/-- The error term of the sieve. -/
noncomputable def sieveE (Ps : Finset ℕ) (r : ℕ) : ℝ := ((Ps.card : ℝ) + 1) ^ (2 * r)

lemma sieveW_pos (Ps : Finset ℕ) : 0 < sieveW Ps := by unfold sieveW; positivity

lemma sieve_wt (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (r : ℕ)
    (hr : 2 * ∑ p ∈ Ps, (p : ℝ)⁻¹ ≤ r) {A B : ℕ} (hAB : A ≤ B) :
    ∑ b ∈ Ioc A B, wt Ps b ≤ sieveW Ps * ((B : ℝ) - A) + sieveE Ps r := by
  refine (sum_le_sum fun b hb ↦ wt_le_omega Ps hPs ?_).trans ?_
  · have := (mem_Ioc.1 hb).1; omega
  · have := sieve_le Ps hPs r A B hAB hr
    unfold sieveW sieveE; linarith

/-- The sieve on an interval long enough to absorb the error term. -/
lemma sieve_wt_long (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (r : ℕ)
    (hr : 2 * ∑ p ∈ Ps, (p : ℝ)⁻¹ ≤ r) {A B : ℕ} (hAB : A ≤ B)
    (hE : sieveE Ps r ≤ sieveW Ps * ((B : ℝ) - A)) :
    ∑ b ∈ Ioc A B, wt Ps b ≤ 2 * sieveW Ps * ((B : ℝ) - A) := by
  have := sieve_wt Ps hPs r hr hAB; linarith

/-- Sums over the multiples of `d`. -/
lemma sum_dvd_eq (N d : ℕ) (hd : 0 < d) (F : ℕ → ℝ) :
    ∑ n ∈ (Ioc 0 N).filter (d ∣ ·), F n = ∑ m ∈ Ioc 0 (N / d), F (d * m) := by
  have himg : (Ioc 0 N).filter (d ∣ ·) = (Ioc 0 (N / d)).image (d * ·) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨Nat.pos_of_mul_pos_left h1, ?_⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact h2
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd h1, ?_⟩, Dvd.intro m rfl⟩
      rw [Nat.le_div_iff_mul_le hd] at h2; rw [mul_comm]; exact h2
  rw [himg, sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hd h

lemma one_le_rpow_mul_wt {K : ℝ} (Ps : Finset ℕ) (n : ℕ) (h : (bigOmegaP Ps n : ℝ) ≤ K) :
    1 ≤ (3 : ℝ) ^ K * wt Ps n := by
  rw [wt, div_pow, one_pow, ← Real.rpow_natCast (3 : ℝ), mul_one_div,
    ← Real.rpow_sub (by norm_num)]
  exact Real.one_le_rpow (by norm_num) (by linarith)

/-- The integers that are multiples of `a b` for a pair in the given range. -/
def HasPair (T₁ T₂ : ℕ) (η : ℝ) (n : ℕ) : Prop :=
  ∃ a ∈ Ioc T₁ T₂, ∃ b ∈ Ioc a (a + ⌊η * a⌋₊), a * b ∣ n

noncomputable instance (T₁ T₂ : ℕ) (η : ℝ) : DecidablePred (HasPair T₁ T₂ η) := fun n ↦ by
  unfold HasPair; infer_instance

/-- Rankin's trick with the completely multiplicative weight `3^(-Ω)`. -/
lemma card_bad_le_triple (Ps : Finset ℕ) (N T₁ T₂ : ℕ) (η K : ℝ) :
    ((((Ioc 0 N).filter (fun n ↦ HasPair T₁ T₂ η n ∧ (bigOmegaP Ps n : ℝ) ≤ K)).card : ℕ) : ℝ) ≤
      (3 : ℝ) ^ K * ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
        ∑ m ∈ Ioc 0 (N / (a * b)), wt Ps a * wt Ps b * wt Ps m := by
  classical
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ K := by positivity
  set S := (Ioc 0 N).filter (fun n ↦ HasPair T₁ T₂ η n ∧ (bigOmegaP Ps n : ℝ) ≤ K)
  -- the number of pairs below `n`
  let cnt : ℕ → ℝ := fun n ↦ ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
    if a * b ∣ n then (1 : ℝ) else 0
  have hcnt0 : ∀ n, 0 ≤ cnt n := fun n ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ by
    split_ifs <;> norm_num
  have hcnt1 : ∀ n, HasPair T₁ T₂ η n → 1 ≤ cnt n := by
    rintro n ⟨a, ha, b, hb, hab⟩
    have h1 : (1 : ℝ) ≤ ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), if a * b ∣ n then (1 : ℝ) else 0 := by
      have := single_le_sum (f := fun b ↦ if a * b ∣ n then (1 : ℝ) else 0)
        (fun b _ ↦ by split_ifs <;> norm_num) hb
      simpa [hab] using this
    have := single_le_sum (f := fun a : ℕ ↦ ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
      if a * b ∣ n then (1 : ℝ) else 0)
      (fun a _ ↦ sum_nonneg fun b _ ↦ by split_ifs <;> norm_num) ha
    exact h1.trans this
  calc ((S.card : ℕ) : ℝ) = ∑ n ∈ S, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ n ∈ S, (3 : ℝ) ^ K * wt Ps n * cnt n := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [mem_filter] at hn
        have h1 := one_le_rpow_mul_wt Ps n hn.2.2
        have h2 := hcnt1 n hn.2.1
        nlinarith
    _ ≤ ∑ n ∈ Ioc 0 N, (3 : ℝ) ^ K * wt Ps n * cnt n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦
          mul_nonneg (mul_nonneg h3 (wt_nonneg _ _)) (hcnt0 n)
    _ = (3 : ℝ) ^ K * ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
          ∑ n ∈ (Ioc 0 N).filter (a * b ∣ ·), wt Ps n := by
        simp only [cnt, mul_sum, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ ?_
        refine sum_congr rfl fun n _ ↦ ?_
        split_ifs <;> ring
    _ = (3 : ℝ) ^ K * ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
        ∑ m ∈ Ioc 0 (N / (a * b)), wt Ps a * wt Ps b * wt Ps m := by
        congr 1
        refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
        have ha0 : 0 < a := by have := (mem_Ioc.1 ha).1; omega
        have hb0 : 0 < b := by have := (mem_Ioc.1 hb).1; omega
        rw [sum_dvd_eq N (a * b) (Nat.mul_pos ha0 hb0)]
        refine sum_congr rfl fun m hm ↦ ?_
        have hm0 : m ≠ 0 := by have := (mem_Ioc.1 hm).1; omega
        rw [wt_mul Ps (Nat.mul_pos ha0 hb0).ne' hm0, wt_mul Ps ha0.ne' hb0.ne']

/-- The sieve applied to the short interval of `b`. -/
lemma sum_b_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (r : ℕ)
    (hr : 2 * ∑ p ∈ Ps, (p : ℝ)⁻¹ ≤ r) (T₁ : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hE1 : sieveE Ps r ≤ sieveW Ps * ⌊η * (T₁ + 1)⌋₊) {a : ℕ} (ha : T₁ < a) :
    ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), wt Ps b ≤ 2 * sieveW Ps * (η * a) := by
  have hfl : ⌊η * (T₁ + 1)⌋₊ ≤ ⌊η * a⌋₊ := by
    apply Nat.floor_le_floor
    have : ((T₁ : ℝ) + 1) ≤ a := by exact_mod_cast ha
    exact mul_le_mul_of_nonneg_left this hη
  have hW := sieveW_pos Ps
  have hlen : ((a + ⌊η * a⌋₊ : ℕ) : ℝ) - a = (⌊η * a⌋₊ : ℝ) := by push_cast; ring
  have h := sieve_wt_long Ps hPs r hr (A := a) (B := a + ⌊η * a⌋₊) (by omega) (by
    rw [hlen]
    refine hE1.trans (mul_le_mul_of_nonneg_left ?_ hW.le)
    exact_mod_cast hfl)
  rw [hlen] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))

/-- The main estimate at one scale. -/
lemma triple_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (r : ℕ)
    (hr : 2 * ∑ p ∈ Ps, (p : ℝ)⁻¹ ≤ r) (N T₁ T₂ : ℕ) (hT : T₁ ≤ T₂) {η : ℝ} (hη : 0 ≤ η)
    (hE1 : sieveE Ps r ≤ sieveW Ps * ⌊η * (T₁ + 1)⌋₊) (hE2 : sieveE Ps r ≤ sieveW Ps * T₁)
    (hE3 : sieveE Ps r ≤ sieveW Ps * Nat.sqrt (N / T₁)) :
    ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), ∑ m ∈ Ioc 0 (N / (a * b)),
        wt Ps a * wt Ps b * wt Ps m ≤
      8 * sieveW Ps ^ 2 * η * N * ∑ a ∈ Ioc 0 T₂, wt Ps a / a := by
  classical
  have hW := sieveW_pos Ps
  have hW0 := hW.le
  have hwt := wt_nonneg Ps
  have hV1 : ∑ a ∈ Ioc T₁ T₂, wt Ps a / a ≤ ∑ a ∈ Ioc 0 T₂, wt Ps a / a :=
    sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by simp only [mem_Ioc] at ha ⊢; omega)
      fun a _ _ ↦ div_nonneg (hwt a) (Nat.cast_nonneg a)
  have hV2 : ∑ m ∈ Ioc 0 T₁, wt Ps m / m ≤ ∑ a ∈ Ioc 0 T₂, wt Ps a / a :=
    sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by simp only [mem_Ioc] at ha ⊢; omega)
      fun a _ _ ↦ div_nonneg (hwt a) (Nat.cast_nonneg a)
  -- Step A: one pair at a time.
  have stepA : ∀ a ∈ Ioc T₁ T₂, ∀ b ∈ Ioc a (a + ⌊η * a⌋₊),
      ∑ m ∈ Ioc 0 (N / (a * b)), wt Ps a * wt Ps b * wt Ps m ≤
        wt Ps a * wt Ps b * (2 * (sieveW Ps) * (N / ((a : ℝ) * b))) +
          ∑ m ∈ Ioc 0 T₁, if a * b * m ≤ N then wt Ps a * wt Ps b * wt Ps m else 0 := by
    intro a ha b hb
    have ha0 : 0 < a := by have := (mem_Ioc.1 ha).1; omega
    have hb0 : 0 < b := by have := (mem_Ioc.1 hb).1; omega
    have hab : 0 < a * b := Nat.mul_pos ha0 hb0
    have hnn : 0 ≤ ∑ m ∈ Ioc 0 T₁, if a * b * m ≤ N then wt Ps a * wt Ps b * wt Ps m else 0 :=
      sum_nonneg fun m _ ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hwt a) (hwt b)) (hwt m)
        · exact le_rfl
    have hnn' : 0 ≤ wt Ps a * wt Ps b * (2 * (sieveW Ps) * (N / ((a : ℝ) * b))) :=
      mul_nonneg (mul_nonneg (hwt a) (hwt b)) (mul_nonneg (by linarith) (by positivity))
    by_cases hM : T₁ ≤ N / (a * b)
    · rw [← mul_sum]
      have hs := sieve_wt_long Ps hPs r hr (A := 0) (B := N / (a * b)) (Nat.zero_le _) (by
        push_cast
        refine hE2.trans (mul_le_mul_of_nonneg_left ?_ hW.le)
        simp only [sub_zero]; exact_mod_cast hM)
      have hdiv : ((N / (a * b) : ℕ) : ℝ) ≤ N / ((a : ℝ) * b) := by
        have := Nat.cast_div_le (m := N) (n := a * b) (α := ℝ); push_cast at this; exact this
      push_cast at hs
      simp only [sub_zero] at hs
      have : ∑ m ∈ Ioc 0 (N / (a * b)), wt Ps m ≤ 2 * (sieveW Ps) * (N / ((a : ℝ) * b)) :=
        hs.trans (mul_le_mul_of_nonneg_left hdiv (by linarith))
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (hwt a) (hwt b))
      linarith
    · push Not at hM
      have hsub : Ioc 0 (N / (a * b)) = (Ioc 0 T₁).filter (· ≤ N / (a * b)) := by
        ext m; simp only [mem_Ioc, mem_filter]; omega
      rw [hsub, sum_filter]
      refine le_trans ?_ (le_add_of_nonneg_left hnn')
      refine sum_le_sum fun m _ ↦ ?_
      by_cases h : m ≤ N / (a * b)
      · have : a * b * m ≤ N := by rw [Nat.le_div_iff_mul_le hab] at h; linarith
        simp [h, this]
      · simp only [h, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (mul_nonneg (hwt a) (hwt b)) (hwt m)
        · exact le_rfl
  -- Step B: the pairs with `N/(ab) ≥ T₁`.
  have stepB : ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
      wt Ps a * wt Ps b * (2 * (sieveW Ps) * (N / ((a : ℝ) * b))) ≤
        4 * sieveW Ps ^ 2 * η * N * ∑ a ∈ Ioc T₁ T₂, wt Ps a / a := by
    rw [mul_sum]
    refine sum_le_sum fun a ha ↦ ?_
    have hTa : T₁ < a := (mem_Ioc.1 ha).1
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hsb := sum_b_le Ps hPs r hr T₁ hη hE1 hTa
    calc ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), wt Ps a * wt Ps b * (2 * (sieveW Ps) * (N / ((a : ℝ) * b)))
        ≤ ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), wt Ps a * 2 * (sieveW Ps) * N / (a : ℝ) ^ 2 * wt Ps b := by
          refine sum_le_sum fun b hb ↦ ?_
          have hab : (a : ℝ) ≤ b := by exact_mod_cast (mem_Ioc.1 hb).1.le
          have h1 : (N : ℝ) / ((a : ℝ) * b) ≤ N / (a : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            rw [sq]; exact mul_le_mul_of_nonneg_left hab ha0.le
          have := mul_le_mul_of_nonneg_left h1
            (show 0 ≤ wt Ps a * wt Ps b * (2 * (sieveW Ps)) from
              mul_nonneg (mul_nonneg (hwt a) (hwt b)) (by linarith))
          calc wt Ps a * wt Ps b * (2 * (sieveW Ps) * (N / ((a : ℝ) * b)))
              = wt Ps a * wt Ps b * (2 * (sieveW Ps)) * (N / ((a : ℝ) * b)) := by ring
            _ ≤ wt Ps a * wt Ps b * (2 * (sieveW Ps)) * (N / (a : ℝ) ^ 2) := this
            _ = _ := by ring
      _ = wt Ps a * 2 * (sieveW Ps) * N / (a : ℝ) ^ 2 * ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), wt Ps b := by
          rw [mul_sum]
      _ ≤ wt Ps a * 2 * (sieveW Ps) * N / (a : ℝ) ^ 2 * (2 * (sieveW Ps) * (η * a)) :=
          mul_le_mul_of_nonneg_left hsb (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hwt a)
            two_pos.le) hW0) (Nat.cast_nonneg _)) (by positivity))
      _ = 4 * sieveW Ps ^ 2 * η * N * (wt Ps a / a) := by field_simp; ring
  -- Step C: the pairs with `N/(ab) < T₁`, summed over `m` first.
  have stepC : ∀ m ∈ Ioc 0 T₁, ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
      (if a * b * m ≤ N then wt Ps a * wt Ps b * wt Ps m else 0) ≤
        4 * sieveW Ps ^ 2 * η * N * (wt Ps m / m) := by
    intro m hm
    have hm0 : 0 < m := (mem_Ioc.1 hm).1
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
    set Q := Nat.sqrt (N / m)
    have hQ : Nat.sqrt (N / T₁) ≤ Q :=
      Nat.sqrt_le_sqrt (Nat.div_le_div_left (mem_Ioc.1 hm).2 hm0)
    have hQ2 : ((Q : ℝ)) ^ 2 ≤ N / (m : ℝ) := by
      have h1 : Q * Q ≤ N / m := Nat.sqrt_le (N / m)
      have h2 : ((N / m : ℕ) : ℝ) ≤ N / (m : ℝ) := Nat.cast_div_le
      have : ((Q * Q : ℕ) : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; nlinarith
    -- if `a b m ≤ N` then `a ≤ Q`
    have hle : ∀ a b, a ≤ b → a * b * m ≤ N → a ≤ Q := by
      intro a b hab h
      rw [Nat.le_sqrt]
      rw [Nat.le_div_iff_mul_le hm0]
      calc a * a * m ≤ a * b * m := by gcongr
        _ ≤ N := h
    have hsa := sieve_wt_long Ps hPs r hr (A := 0) (B := Q) (Nat.zero_le _) (by
      push_cast; simp only [sub_zero]
      refine hE3.trans (mul_le_mul_of_nonneg_left ?_ hW.le)
      exact_mod_cast hQ)
    push_cast at hsa; simp only [sub_zero] at hsa
    calc ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
          (if a * b * m ≤ N then wt Ps a * wt Ps b * wt Ps m else 0)
        ≤ ∑ a ∈ Ioc T₁ T₂, if a ≤ Q then wt Ps m * wt Ps a * (2 * (sieveW Ps) * (η * a)) else 0 := by
          refine sum_le_sum fun a ha ↦ ?_
          have hTa : T₁ < a := (mem_Ioc.1 ha).1
          by_cases haQ : a ≤ Q
          · simp only [haQ, ↓reduceIte]
            have hsb := sum_b_le Ps hPs r hr T₁ hη hE1 hTa
            calc ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
                  (if a * b * m ≤ N then wt Ps a * wt Ps b * wt Ps m else 0)
                ≤ ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), wt Ps m * wt Ps a * wt Ps b := by
                  refine sum_le_sum fun b _ ↦ ?_
                  split_ifs
                  · exact le_of_eq (by ring)
                  · exact mul_nonneg (mul_nonneg (hwt m) (hwt a)) (hwt b)
              _ = wt Ps m * wt Ps a * ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), wt Ps b := by rw [mul_sum]
              _ ≤ _ := mul_le_mul_of_nonneg_left hsb (mul_nonneg (hwt m) (hwt a))
          · simp only [haQ, ↓reduceIte]
            refine le_of_eq (sum_eq_zero fun b hb ↦ ?_)
            have hab : a ≤ b := (mem_Ioc.1 hb).1.le
            have : ¬ a * b * m ≤ N := fun h ↦ haQ (hle a b hab h)
            simp [this]
      _ = ∑ a ∈ (Ioc T₁ T₂).filter (· ≤ Q), wt Ps m * wt Ps a * (2 * (sieveW Ps) * (η * a)) := by
          rw [sum_filter]
      _ ≤ ∑ a ∈ Ioc 0 Q, wt Ps m * wt Ps a * (2 * (sieveW Ps) * (η * a)) := by
          refine sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun a _ _ ↦ ?_
          · simp only [mem_filter, mem_Ioc] at ha ⊢; omega
          · exact mul_nonneg (mul_nonneg (hwt m) (hwt a))
              (mul_nonneg (mul_nonneg two_pos.le hW0) (mul_nonneg hη (Nat.cast_nonneg _)))
      _ ≤ ∑ a ∈ Ioc 0 Q, wt Ps m * wt Ps a * (2 * (sieveW Ps) * (η * Q)) := by
          refine sum_le_sum fun a ha ↦ ?_
          have : (a : ℝ) ≤ Q := by exact_mod_cast (mem_Ioc.1 ha).2
          have h0 := mul_nonneg (hwt m) (hwt a)
          have := mul_le_mul_of_nonneg_left this hη
          have := mul_le_mul_of_nonneg_left this (mul_nonneg two_pos.le hW0)
          exact mul_le_mul_of_nonneg_left this h0
      _ = wt Ps m * (2 * (sieveW Ps) * (η * Q)) * ∑ a ∈ Ioc 0 Q, wt Ps a := by
          rw [mul_sum]; exact sum_congr rfl fun a _ ↦ by ring
      _ ≤ wt Ps m * (2 * (sieveW Ps) * (η * Q)) * (2 * (sieveW Ps) * Q) :=
          mul_le_mul_of_nonneg_left hsa (mul_nonneg (hwt m)
            (mul_nonneg (mul_nonneg two_pos.le hW0) (mul_nonneg hη (Nat.cast_nonneg _))))
      _ = 4 * sieveW Ps ^ 2 * η * wt Ps m * (Q : ℝ) ^ 2 := by ring
      _ ≤ 4 * sieveW Ps ^ 2 * η * wt Ps m * (N / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ2 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            (pow_nonneg hW0 2)) hη) (hwt m))
      _ = 4 * sieveW Ps ^ 2 * η * N * (wt Ps m / m) := by ring
  -- Assembly.
  calc ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), ∑ m ∈ Ioc 0 (N / (a * b)),
        wt Ps a * wt Ps b * wt Ps m
      ≤ ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
          (wt Ps a * wt Ps b * (2 * (sieveW Ps) * (N / ((a : ℝ) * b))) +
            ∑ m ∈ Ioc 0 T₁, if a * b * m ≤ N then wt Ps a * wt Ps b * wt Ps m else 0) :=
        sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ stepA a ha b hb
    _ = ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
          wt Ps a * wt Ps b * (2 * (sieveW Ps) * (N / ((a : ℝ) * b))) +
        ∑ m ∈ Ioc 0 T₁, ∑ a ∈ Ioc T₁ T₂, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
          (if a * b * m ≤ N then wt Ps a * wt Ps b * wt Ps m else 0) := by
        simp_rw [sum_add_distrib]
        congr 1
        calc _ = ∑ a ∈ Ioc T₁ T₂, ∑ m ∈ Ioc 0 T₁, ∑ b ∈ Ioc a (a + ⌊η * a⌋₊),
              (if a * b * m ≤ N then wt Ps a * wt Ps b * wt Ps m else 0) :=
              sum_congr rfl fun a _ ↦ sum_comm
          _ = _ := sum_comm
    _ ≤ 4 * sieveW Ps ^ 2 * η * N * ∑ a ∈ Ioc T₁ T₂, wt Ps a / a +
        ∑ m ∈ Ioc 0 T₁, 4 * sieveW Ps ^ 2 * η * N * (wt Ps m / m) :=
        add_le_add stepB (sum_le_sum stepC)
    _ = 4 * sieveW Ps ^ 2 * η * N * ∑ a ∈ Ioc T₁ T₂, wt Ps a / a +
        4 * sieveW Ps ^ 2 * η * N * ∑ m ∈ Ioc 0 T₁, wt Ps m / m := by rw [← mul_sum]
    _ ≤ 4 * sieveW Ps ^ 2 * η * N * ∑ a ∈ Ioc 0 T₂, wt Ps a / a +
        4 * sieveW Ps ^ 2 * η * N * ∑ a ∈ Ioc 0 T₂, wt Ps a / a := by
        have : 0 ≤ 4 * sieveW Ps ^ 2 * η * N :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hW0 2)) hη) (Nat.cast_nonneg _)
        exact add_le_add (mul_le_mul_of_nonneg_left hV1 this) (mul_le_mul_of_nonneg_left hV2 this)
    _ = 8 * sieveW Ps ^ 2 * η * N * ∑ a ∈ Ioc 0 T₂, wt Ps a / a := by ring

/-- `3^(-Ω_Ps(k))/k` as a monoid morphism. -/
noncomputable def wtHom (Ps : Finset ℕ) : ℕ →* ℝ where
  toFun k := wt Ps k / k
  map_one' := by simp [wt, bigOmegaP]
  map_mul' a b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    rw [wt_mul Ps ha.ne' hb.ne']; push_cast; field_simp

lemma wt_prime (Ps : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    wt Ps p = if p ∈ Ps then 1 / 3 else 1 := by
  have : bigOmegaP Ps p = if p ∈ Ps then 1 else 0 := by
    rw [bigOmegaP]
    simp_rw [hp.factorization]
    rw [sum_congr rfl fun q _ ↦ Finsupp.single_apply]
    rw [sum_ite_eq]
  rw [wt, this]; split_ifs <;> simp

/-- The Euler product bound for `∑_{a ≤ T} 3^(-Ω(a))/a` when `Ps` is the set of primes up to
`z ≤ T`. -/
lemma sum_wt_div_le {z T : ℕ} (hzT : z ≤ T) :
    ∑ a ∈ Ioc 0 T, wt (Nat.primesLE z) a / a ≤
      Real.exp (recip T - (2 / 3) * recip z + 1) := by
  classical
  set Ps := Nat.primesLE z
  have hx : ∀ p ∈ Nat.primesLE T, wtHom Ps p < 1 := by
    intro p hp
    have hp' := (Nat.mem_primesLE.1 hp).2
    show wt Ps p / p < 1
    have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    rw [div_lt_one (by linarith)]
    linarith [wt_le_one Ps p]
  have he := euler_le (wtHom Ps) (fun k ↦ div_nonneg (wt_nonneg Ps k) (Nat.cast_nonneg k)) T hx
  have hlog := log_prod_inv_le (Nat.primesLE T) (wtHom Ps) hx
  have hterm : ∀ p ∈ Nat.primesLE T, wtHom Ps p / (1 - wtHom Ps p) ≤
      (if p ∈ Ps then (1 / 3) * (p : ℝ)⁻¹ else (p : ℝ)⁻¹) + ((p : ℝ) * (p - 1))⁻¹ := by
    intro p hp
    have hp' := (Nat.mem_primesLE.1 hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    show wt Ps p / p / (1 - wt Ps p / p) ≤ _
    rw [wt_prime Ps hp']
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have h3 : (3 : ℝ) * p - 1 ≠ 0 := by linarith
    split_ifs
    · have e1 : (1 / 3 : ℝ) / p / (1 - (1 / 3) / p) = 1 / (3 * p - 1) := by
        field_simp
      have e2 : (1 / 3 : ℝ) * (p : ℝ)⁻¹ + ((p : ℝ) * (p - 1))⁻¹ - 1 / (3 * p - 1) =
          (8 * p - 2) / (3 * p * (p - 1) * (3 * p - 1)) := by
        field_simp
        ring
      rw [e1, ← sub_nonneg, e2]
      apply div_nonneg (by linarith)
      have := mul_pos (mul_pos (by linarith : (0 : ℝ) < 3 * p) (by linarith : (0 : ℝ) < p - 1))
        (by linarith : (0 : ℝ) < 3 * p - 1)
      exact this.le
    · have e1 : (1 : ℝ) / p / (1 - 1 / p) = (p : ℝ)⁻¹ + ((p : ℝ) * (p - 1))⁻¹ := by
        field_simp
        ring
      rw [e1]
  have hsum : ∑ p ∈ Nat.primesLE T, wtHom Ps p / (1 - wtHom Ps p) ≤
      recip T - (2 / 3) * recip z + 1 := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_ite]
    have hfilt : (Nat.primesLE T).filter (· ∈ Ps) = Ps := by
      ext p; simp only [mem_filter, Nat.mem_primesLE, Ps]; constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans hzT, h2⟩, h1, h2⟩
    have hsplit := sum_filter_add_sum_filter_not (Nat.primesLE T) (· ∈ Ps) (fun p ↦ (p : ℝ)⁻¹)
    rw [hfilt] at hsplit
    rw [hfilt, ← mul_sum]
    have h1 := sum_inv_mul_pred_le T
    have hr : recip T = ∑ p ∈ Nat.primesLE T, (p : ℝ)⁻¹ := rfl
    have hz : recip z = ∑ p ∈ Ps, (p : ℝ)⁻¹ := rfl
    linarith
  have hpos : 0 < ∏ p ∈ Nat.primesLE T, (1 - wtHom Ps p)⁻¹ :=
    prod_pos fun p hp ↦ inv_pos.2 (by linarith [hx p hp])
  calc ∑ a ∈ Ioc 0 T, wt Ps a / a = ∑ a ∈ Ioc 0 T, wtHom Ps a := rfl
    _ ≤ ∏ p ∈ Nat.primesLE T, (1 - wtHom Ps p)⁻¹ := he
    _ = Real.exp (Real.log (∏ p ∈ Nat.primesLE T, (1 - wtHom Ps p)⁻¹)) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.2 (hlog.trans hsum)

/-- The multiples of `a b` with `a ≤ T`. -/
lemma card_small_le (N T : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (((Ioc 0 N).filter (fun n ↦ HasPair 0 T η n)).card : ℝ) ≤ η * N * (1 + Real.log T) := by
  classical
  have hsub : (Ioc 0 N).filter (fun n ↦ HasPair 0 T η n) ⊆
      (Ioc 0 T).biUnion fun a : ℕ ↦ (Ioc a (a + ⌊η * a⌋₊)).biUnion fun b ↦
        (Ioc 0 N).filter (a * b ∣ ·) := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨a, ha, b, hb, hab⟩ := hn.2
    simp only [mem_biUnion, mem_filter]
    exact ⟨a, ha, b, hb, hn.1, hab⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := Ioc 0 T) (t := fun a : ℕ ↦ (Ioc a (a + ⌊η * a⌋₊)).biUnion fun b ↦
        (Ioc 0 N).filter (a * b ∣ ·))
  have hbound : ∀ a ∈ Ioc 0 T, ((((Ioc a (a + ⌊η * a⌋₊)).biUnion fun b ↦
      (Ioc 0 N).filter (a * b ∣ ·)).card : ℕ) : ℝ) ≤ η * N * (a : ℝ)⁻¹ := by
    intro a ha
    have ha0 : 0 < a := (mem_Ioc.1 ha).1
    have har : (0 : ℝ) < a := by exact_mod_cast ha0
    have h3 := card_biUnion_le (s := Ioc a (a + ⌊η * a⌋₊)) (t := fun b ↦ (Ioc 0 N).filter (a * b ∣ ·))
    refine (Nat.cast_le.2 h3).trans ?_
    push_cast
    calc ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), (((Ioc 0 N).filter (a * b ∣ ·)).card : ℝ)
        ≤ ∑ b ∈ Ioc a (a + ⌊η * a⌋₊), (N : ℝ) / (a : ℝ) ^ 2 := by
          refine sum_le_sum fun b hb ↦ ?_
          have hab : a ≤ b := (mem_Ioc.1 hb).1.le
          rw [Nat.Ioc_filter_dvd_card_eq_div]
          have : ((N / (a * b) : ℕ) : ℝ) ≤ N / ((a * b : ℕ) : ℝ) := Nat.cast_div_le
          refine this.trans ?_
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          push_cast; rw [sq]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) har.le
      _ = (⌊η * a⌋₊ : ℝ) * ((N : ℝ) / (a : ℝ) ^ 2) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; congr 1; congr 1; omega
      _ ≤ (η * a) * ((N : ℝ) / (a : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = η * N * (a : ℝ)⁻¹ := by field_simp
  calc (((Ioc 0 N).filter (fun n ↦ HasPair 0 T η n)).card : ℝ)
      ≤ ∑ a ∈ Ioc 0 T, ((((Ioc a (a + ⌊η * a⌋₊)).biUnion fun b ↦
          (Ioc 0 N).filter (a * b ∣ ·)).card : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    _ ≤ ∑ a ∈ Ioc 0 T, η * N * (a : ℝ)⁻¹ := sum_le_sum hbound
    _ = η * N * ∑ a ∈ Ioc 0 T, (a : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ η * N * (1 + Real.log T) := by
        gcongr
        rcases Nat.eq_zero_or_pos T with rfl | hT
        · simp
        have h := harmonic_le_one_add_log T
        rw [harmonic_eq_sum_Icc, ← Finset.Icc_add_one_left_eq_Ioc] at *
        push_cast at h
        exact h

end LeanAportes.ErdosHall
