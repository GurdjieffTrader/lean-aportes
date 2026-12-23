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

public import LeanAportes.ErdosHall.Mertens

@[expose] public section

/-! # An upper bound sieve for `3^(-ω)` on intervals

For a finite set `Ps` of primes with `P = ∑_{p ∈ Ps} 1/p` and an integer `r ≥ 2P`, every interval
`(A, B]` satisfies `∑_{A < b ≤ B} 3^(-ω_Ps(b)) ≤ 2 (B - A) e^(-2P/3) + (|Ps| + 1)^(2r)`
(`sieve_le`). The proof expands `(1/3)^k = (1 - 2/3)^k` by the binomial theorem and truncates at
the even index `2r` (Bonferroni: the truncation is an upper bound), counts the multiples of each
squarefree `d` in `(A, B]` up to an error `1`, and bounds the omitted terms by Rankin's trick. -/

namespace LeanAportes.ErdosHall

open Finset Real

/-- `ω_Ps(b)`: the number of `p ∈ Ps` dividing `b`. -/
def omegaP (Ps : Finset ℕ) (b : ℕ) : ℕ := (Ps.filter (· ∣ b)).card

/-- `Ω_Ps(b)`: the number of prime factors of `b` in `Ps`, with multiplicity. -/
def bigOmegaP (Ps : Finset ℕ) (b : ℕ) : ℕ := ∑ p ∈ Ps, b.factorization p

/-- The partial sums `∑_{i ≤ j} C(k,i) (-q)^i` of `(1 - q)^k`. -/
noncomputable def bonf (q : ℝ) (j k : ℕ) : ℝ := ∑ i ∈ range (j + 1), (k.choose i : ℝ) * (-q) ^ i

lemma bonf_zero_left (q : ℝ) (k : ℕ) : bonf q 0 k = 1 := by simp [bonf]

lemma bonf_zero_right (q : ℝ) (j : ℕ) : bonf q j 0 = 1 := by
  rw [bonf, sum_range_succ']
  simp

lemma bonf_succ (q : ℝ) (j k : ℕ) : bonf q (j + 1) (k + 1) = bonf q (j + 1) k - q * bonf q j k := by
  simp only [bonf]
  rw [sum_range_succ', sum_range_succ' (fun i ↦ (k.choose i : ℝ) * (-q) ^ i)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, mul_sum,
    Nat.choose_zero_right]
  have : ∀ i ∈ range (j + 1), (k.choose i : ℝ) * (-q) ^ (i + 1) = -(q * ((k.choose i : ℝ) * (-q) ^ i)) := by
    intro i _; ring
  rw [sum_congr rfl this, sum_neg_distrib]
  ring

/-- Bonferroni: the partial sums alternate around `(1 - q)^k`. -/
lemma bonf_sign {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ k j : ℕ, 0 ≤ (-1) ^ (j + 1) * ((1 - q) ^ k - bonf q j k) := by
  intro k
  induction k with
  | zero => intro j; simp [bonf_zero_right]
  | succ k ih =>
    intro j
    cases j with
    | zero =>
      rw [bonf_zero_left]
      have : (1 - q) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      simp; linarith
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      have e : (-1 : ℝ) ^ (j + 1 + 1) * ((1 - q) ^ (k + 1) - (bonf q (j + 1) k - q * bonf q j k)) =
          (-1) ^ (j + 1 + 1) * ((1 - q) ^ k - bonf q (j + 1) k) +
            q * ((-1) ^ (j + 1) * ((1 - q) ^ k - bonf q j k)) := by ring
      rw [bonf_succ, e]
      exact add_nonneg h1 (mul_nonneg hq0 h2)

lemma pow_le_bonf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k r : ℕ) :
    (1 - q) ^ k ≤ bonf q (2 * r) k := by
  have := bonf_sign hq0 hq1 k (2 * r)
  rw [pow_succ, pow_mul] at this
  simp at this
  linarith

/-- The sum of `(-q)^|D|` over the subsets `D ⊆ T` with at most `j` elements. -/
lemma sum_powerset_le (q : ℝ) (j : ℕ) {α : Type*} (T : Finset α) :
    ∑ D ∈ T.powerset.filter (fun D ↦ D.card ≤ j), (-q) ^ D.card = bonf q j T.card := by
  rw [sum_filter, sum_powerset_apply_card (fun m ↦ if m ≤ j then (-q) ^ m else 0), bonf]
  have h1 : ∑ m ∈ range (T.card + 1), T.card.choose m • (if m ≤ j then (-q) ^ m else 0) =
      ∑ m ∈ (range (T.card + 1)).filter (· ≤ j), (T.card.choose m : ℝ) * (-q) ^ m := by
    rw [sum_filter]; refine sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp [nsmul_eq_mul]
  have h2 : ∑ i ∈ range (j + 1), (T.card.choose i : ℝ) * (-q) ^ i =
      ∑ m ∈ (range (j + 1)).filter (· ≤ T.card), (T.card.choose m : ℝ) * (-q) ^ m := by
    rw [sum_filter]; refine sum_congr rfl fun m _ ↦ ?_
    split_ifs with h
    · rfl
    · simp [Nat.choose_eq_zero_of_lt (not_le.1 h)]
  rw [h1, h2]; congr 1; ext m; simp only [mem_filter, mem_range]; omega

/-- The number of multiples of `d` in `(A, B]`. -/
lemma card_dvd_Ioc (A B d : ℕ) (hAB : A ≤ B) :
    ((Ioc A B).filter (d ∣ ·)).card = B / d - A / d := by
  have hu : (Ioc 0 B).filter (d ∣ ·) = (Ioc 0 A).filter (d ∣ ·) ∪ (Ioc A B).filter (d ∣ ·) := by
    rw [← filter_union]
    congr 1
    ext x; simp only [mem_Ioc, mem_union]; omega
  have hd : Disjoint ((Ioc 0 A).filter (d ∣ ·)) ((Ioc A B).filter (d ∣ ·)) := by
    apply disjoint_filter_filter
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
  have := card_union_of_disjoint hd
  rw [← hu, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at this
  omega

lemma abs_div_sub_le (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |((B / d - A / d : ℕ) : ℝ) - ((B : ℝ) - A) / d| ≤ 1 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hAd : A / d ≤ B / d := Nat.div_le_div_right hAB
  rw [Nat.cast_sub hAd]
  have hB1 : ((B / d : ℕ) : ℝ) * d ≤ B := by exact_mod_cast Nat.div_mul_le_self B d
  have hB2 : (B : ℝ) < ((B / d : ℕ) + 1 : ℝ) * d := by
    have := Nat.lt_div_mul_add (a := B) hd
    have : B < (B / d + 1) * d := by nlinarith [Nat.div_add_mod B d, Nat.mod_lt B hd]
    exact_mod_cast this
  have hA1 : ((A / d : ℕ) : ℝ) * d ≤ A := by exact_mod_cast Nat.div_mul_le_self A d
  have hA2 : (A : ℝ) < ((A / d : ℕ) + 1 : ℝ) * d := by
    have : A < (A / d + 1) * d := by nlinarith [Nat.div_add_mod A d, Nat.mod_lt A hd]
    exact_mod_cast this
  have e1 : (B : ℝ) / d < ((B / d : ℕ) : ℝ) + 1 := by rw [div_lt_iff₀ hdr]; linarith
  have e2 : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / d := by rw [le_div_iff₀ hdr]; linarith
  have e3 : (A : ℝ) / d < ((A / d : ℕ) : ℝ) + 1 := by rw [div_lt_iff₀ hdr]; linarith
  have e4 : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := by rw [le_div_iff₀ hdr]; linarith
  rw [sub_div, abs_le]
  constructor <;> linarith

lemma prod_dvd_iff (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (b : ℕ) :
    (∏ p ∈ D, p) ∣ b ↔ ∀ p ∈ D, p ∣ b := by
  constructor
  · intro h p hp; exact (dvd_prod_of_mem _ hp).trans h
  · intro h; exact Finset.prod_primes_dvd b (fun p hp ↦ (hD p hp).prime) h

lemma prod_pos_of_primes (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) : 0 < ∏ p ∈ D, p :=
  prod_pos fun p hp ↦ (hD p hp).pos

/-- The truncated sieve sum: `∑_{D ⊆ Ps, |D| ≤ 2r} (-2/3)^|D| / ∏ D`. -/
noncomputable def sieveMain (Ps : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ D ∈ Ps.powerset.filter (fun D ↦ D.card ≤ 2 * r), (-(2 / 3 : ℝ)) ^ D.card / ∏ p ∈ D, (p : ℝ)

lemma sieve_le_main (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (r A B : ℕ) (hAB : A ≤ B) :
    ∑ b ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaP Ps b ≤
      ((B : ℝ) - A) * sieveMain Ps r + (Ps.powerset.filter (fun D ↦ D.card ≤ 2 * r)).card := by
  classical
  set Ds := Ps.powerset.filter (fun D ↦ D.card ≤ 2 * r)
  set c : ℝ := -(2 / 3)
  -- Step 1: Bonferroni for each `b`.
  have step1 : ∀ b, (1 / 3 : ℝ) ^ omegaP Ps b ≤
      ∑ D ∈ Ds, if ∀ p ∈ D, p ∣ b then c ^ D.card else 0 := by
    intro b
    have hb := pow_le_bonf (q := 2 / 3) (by norm_num) (by norm_num) (omegaP Ps b) r
    rw [omegaP, ← sum_powerset_le] at hb
    rw [show (1 / 3 : ℝ) = 1 - 2 / 3 by norm_num]
    refine hb.trans (le_of_eq ?_)
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext D
    simp only [mem_filter, mem_powerset, Ds]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun p hp ↦ (mem_filter.1 (h1 hp)).1, h2⟩, fun p hp ↦ (mem_filter.1 (h1 hp)).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun p hp ↦ mem_filter.2 ⟨h1 hp, h3 p hp⟩, h2⟩
  -- Step 2: exchange the sums.
  have step2 : ∑ b ∈ Ioc A B, (∑ D ∈ Ds, if ∀ p ∈ D, p ∣ b then c ^ D.card else 0) =
      ∑ D ∈ Ds, c ^ D.card * (((B / ∏ p ∈ D, p) - (A / ∏ p ∈ D, p) : ℕ) : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun D hD ↦ ?_
    have hDp : ∀ p ∈ D, p.Prime := fun p hp ↦ hPs p (mem_powerset.1 (mem_filter.1 hD).1 hp)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [← card_dvd_Ioc A B _ hAB]
    congr 1
    ext b; simp only [mem_filter]
    rw [prod_dvd_iff D hDp]
  -- Step 3: compare with the main term.
  have step3 : ∀ D ∈ Ds, c ^ D.card * (((B / ∏ p ∈ D, p) - (A / ∏ p ∈ D, p) : ℕ) : ℝ) ≤
      ((B : ℝ) - A) * (c ^ D.card / ∏ p ∈ D, (p : ℝ)) + 1 := by
    intro D hD
    have hDp : ∀ p ∈ D, p.Prime := fun p hp ↦ hPs p (mem_powerset.1 (mem_filter.1 hD).1 hp)
    have hpos := prod_pos_of_primes D hDp
    have habs := abs_div_sub_le A B (∏ p ∈ D, p) hAB hpos
    have hc : |c ^ D.card| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by norm_num [c, abs_div])
    have e : ((B : ℝ) - A) * (c ^ D.card / ∏ p ∈ D, (p : ℝ)) =
        c ^ D.card * (((B : ℝ) - A) / ((∏ p ∈ D, p : ℕ) : ℝ)) := by
      push_cast; ring
    rw [e]
    have := abs_mul (c ^ D.card) ((((B / ∏ p ∈ D, p) - (A / ∏ p ∈ D, p) : ℕ) : ℝ) -
      ((B : ℝ) - A) / ((∏ p ∈ D, p : ℕ) : ℝ))
    have h4 : |c ^ D.card| * |(((B / ∏ p ∈ D, p) - (A / ∏ p ∈ D, p) : ℕ) : ℝ) -
        ((B : ℝ) - A) / ((∏ p ∈ D, p : ℕ) : ℝ)| ≤ 1 :=
      (mul_le_mul hc habs (abs_nonneg _) zero_le_one).trans (by norm_num)
    have h5 := le_abs_self (c ^ D.card * ((((B / ∏ p ∈ D, p) - (A / ∏ p ∈ D, p) : ℕ) : ℝ) -
      ((B : ℝ) - A) / ((∏ p ∈ D, p : ℕ) : ℝ)))
    nlinarith
  calc ∑ b ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaP Ps b
      ≤ ∑ b ∈ Ioc A B, (∑ D ∈ Ds, if ∀ p ∈ D, p ∣ b then c ^ D.card else 0) :=
        sum_le_sum fun b _ ↦ step1 b
    _ = _ := step2
    _ ≤ ∑ D ∈ Ds, (((B : ℝ) - A) * (c ^ D.card / ∏ p ∈ D, (p : ℝ)) + 1) := sum_le_sum step3
    _ = ((B : ℝ) - A) * sieveMain Ps r + Ds.card := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]; rfl

/-- `∏ (1 + x_p) ≤ exp (∑ x_p)` for `x_p ≥ -1`. -/
lemma prod_one_add_le_exp {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, -1 ≤ x i) :
    ∏ i ∈ s, (1 + x i) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun i hi ↦ by linarith [hx i hi]) fun i _ ↦ ?_
  linarith [Real.add_one_le_exp (x i)]

lemma sum_powerset_eq_prod (Ps : Finset ℕ) (c : ℝ) :
    ∑ D ∈ Ps.powerset, c ^ D.card / ∏ p ∈ D, (p : ℝ) = ∏ p ∈ Ps, (1 + c / p) := by
  rw [prod_one_add]
  refine sum_congr rfl fun D _ ↦ ?_
  rw [prod_div_distrib, prod_const]

/-- The main term is at most `e^(-2P/3) + 4^(-r) e^(4P/3)`. -/
lemma sieveMain_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (r : ℕ) :
    sieveMain Ps r ≤ Real.exp (-(2 / 3) * ∑ p ∈ Ps, (p : ℝ)⁻¹) +
      (4 : ℝ)⁻¹ ^ r * Real.exp ((4 / 3) * ∑ p ∈ Ps, (p : ℝ)⁻¹) := by
  classical
  have hpos : ∀ D ∈ Ps.powerset, 0 < ∏ p ∈ D, (p : ℝ) := fun D hD ↦
    prod_pos fun p hp ↦ by exact_mod_cast (hPs p (mem_powerset.1 hD hp)).pos
  set F : Finset ℕ → ℝ := fun D ↦ (-(2 / 3 : ℝ)) ^ D.card / ∏ p ∈ D, (p : ℝ)
  have hsplit := sum_filter_add_sum_filter_not Ps.powerset (fun D ↦ D.card ≤ 2 * r) F
  rw [sum_powerset_eq_prod] at hsplit
  have hmain : ∏ p ∈ Ps, (1 + -(2 / 3 : ℝ) / p) ≤ Real.exp (-(2 / 3) * ∑ p ∈ Ps, (p : ℝ)⁻¹) := by
    refine (prod_one_add_le_exp Ps _ fun p hp ↦ ?_).trans (le_of_eq ?_)
    · have : (2 : ℝ) ≤ p := by exact_mod_cast (hPs p hp).two_le
      rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]; linarith
    · rw [mul_sum]; congr 1
  -- the tail
  have htail : -(∑ D ∈ Ps.powerset.filter (fun D ↦ ¬ D.card ≤ 2 * r), F D) ≤
      (4 : ℝ)⁻¹ ^ r * Real.exp ((4 / 3) * ∑ p ∈ Ps, (p : ℝ)⁻¹) := by
    rw [← sum_neg_distrib]
    calc ∑ D ∈ Ps.powerset.filter (fun D ↦ ¬ D.card ≤ 2 * r), -F D
        ≤ ∑ D ∈ Ps.powerset.filter (fun D ↦ ¬ D.card ≤ 2 * r),
            (4 : ℝ)⁻¹ ^ r * ((4 / 3 : ℝ) ^ D.card / ∏ p ∈ D, (p : ℝ)) := by
          refine sum_le_sum fun D hD ↦ ?_
          rw [mem_filter] at hD
          have hP := hpos D hD.1
          have hk : 2 * r < D.card := by omega
          have h1 : -F D ≤ (2 / 3 : ℝ) ^ D.card / ∏ p ∈ D, (p : ℝ) := by
            have : |F D| = (2 / 3 : ℝ) ^ D.card / ∏ p ∈ D, (p : ℝ) := by
              simp only [F]; rw [abs_div, abs_pow, abs_neg, abs_of_pos hP]; norm_num
            linarith [neg_le_abs (F D)]
          refine h1.trans ?_
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hP.le
          have : (4 / 3 : ℝ) ^ D.card = 2 ^ D.card * (2 / 3) ^ D.card := by
            rw [← mul_pow]; norm_num
          rw [this, ← mul_assoc]
          refine le_mul_of_one_le_left (by positivity) ?_
          have h4 : (4 : ℝ) ^ r ≤ 2 ^ D.card := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          rw [inv_pow, le_inv_mul_iff₀ (by positivity)]; linarith
      _ ≤ ∑ D ∈ Ps.powerset, (4 : ℝ)⁻¹ ^ r * ((4 / 3 : ℝ) ^ D.card / ∏ p ∈ D, (p : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D hD _ ↦ by
            have := hpos D hD; positivity
      _ = (4 : ℝ)⁻¹ ^ r * ∏ p ∈ Ps, (1 + (4 / 3 : ℝ) / p) := by
          rw [← mul_sum, sum_powerset_eq_prod]
      _ ≤ (4 : ℝ)⁻¹ ^ r * Real.exp ((4 / 3) * ∑ p ∈ Ps, (p : ℝ)⁻¹) := by
          gcongr
          refine (prod_one_add_le_exp Ps _ fun p hp ↦ ?_).trans (le_of_eq ?_)
          · have : (0 : ℝ) ≤ p := by positivity
            have : 0 ≤ (4 / 3 : ℝ) / p := by positivity
            linarith
          · rw [mul_sum]; congr 1
  have : sieveMain Ps r = ∏ p ∈ Ps, (1 + -(2 / 3 : ℝ) / p) -
      ∑ D ∈ Ps.powerset.filter (fun D ↦ ¬ D.card ≤ 2 * r), F D := by
    rw [← hsplit]; simp only [sieveMain, F]; ring
  rw [this]
  linarith

lemma sum_choose_le_pow (n j : ℕ) : ∑ i ∈ range (j + 1), (n.choose i : ℝ) ≤ ((n : ℝ) + 1) ^ j := by
  rw [add_pow]
  refine sum_le_sum fun i hi ↦ ?_
  rw [one_pow, mul_one]
  have hij : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h1 : (n.choose i : ℝ) ≤ (n : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow n i
  have h2 : (1 : ℝ) ≤ j.choose i := by exact_mod_cast Nat.choose_pos hij
  have : (0 : ℝ) ≤ (n : ℝ) ^ i := by positivity
  nlinarith

lemma card_small_subsets_le (Ps : Finset ℕ) (j : ℕ) :
    ((Ps.powerset.filter (fun D ↦ D.card ≤ j)).card : ℝ) ≤ ((Ps.card : ℝ) + 1) ^ j := by
  have := sum_powerset_le (-1) j Ps
  simp only [neg_neg, one_pow, sum_const, nsmul_eq_mul, mul_one, bonf, mul_one] at this
  rw [this]
  exact sum_choose_le_pow _ _

/-- The sieve bound. -/
lemma sieve_le (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (r A B : ℕ) (hAB : A ≤ B)
    (hr : 2 * ∑ p ∈ Ps, (p : ℝ)⁻¹ ≤ r) :
    ∑ b ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaP Ps b ≤
      2 * ((B : ℝ) - A) * Real.exp (-(2 / 3) * ∑ p ∈ Ps, (p : ℝ)⁻¹) +
        ((Ps.card : ℝ) + 1) ^ (2 * r) := by
  set P := ∑ p ∈ Ps, (p : ℝ)⁻¹
  have h1 := sieve_le_main Ps hPs r A B hAB
  have h2 := sieveMain_le Ps hPs r
  have h3 := card_small_subsets_le Ps (2 * r)
  have hBA : (0 : ℝ) ≤ (B : ℝ) - A := by
    have : (A : ℝ) ≤ B := by exact_mod_cast hAB
    linarith
  -- `4^(-r) e^(4P/3) ≤ e^(-2P/3)` because `r log 4 ≥ 2P`.
  have h4 : (4 : ℝ)⁻¹ ^ r * Real.exp ((4 / 3) * P) ≤ Real.exp (-(2 / 3) * P) := by
    have hl4 : 1 ≤ Real.log 4 := by
      have := Real.add_one_le_exp 1
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      linarith
    have hP : 0 ≤ P := sum_nonneg fun p _ ↦ by positivity
    rw [inv_pow, ← Real.exp_log (show (0 : ℝ) < 4 ^ r by positivity), ← Real.exp_neg,
      ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
    nlinarith
  calc ∑ b ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaP Ps b
      ≤ ((B : ℝ) - A) * sieveMain Ps r + _ := h1
    _ ≤ ((B : ℝ) - A) * (2 * Real.exp (-(2 / 3) * P)) + ((Ps.card : ℝ) + 1) ^ (2 * r) := by
        gcongr
        linarith
    _ = _ := by ring

end LeanAportes.ErdosHall
