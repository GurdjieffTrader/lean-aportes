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

public import LeanAportes.ErdosHall.Count

@[expose] public section

/-! # The scales `⌊exp (s^k)⌋` and the bound for one `N`

Let `L = log N`, `ℓ = log L`, `s = L^(1/J)` and `T_k = ⌊exp (s^k)⌋`, so that `T_J = N`. A pair
`a < b ≤ a + ηa` with `a ≤ N` has `a ≤ T_1` or `T_j < a ≤ T_(j+1)` for some `1 ≤ j < J`
(`hasPair_split`). On the scale `j` the sieve runs over the primes up to `T_(j-1)`; with
`P = ∑_{p ≤ T_(j-1)} 1/p` and `K = P + cℓ`, the integers with `Ω_P(n) ≤ K` are counted by
`Count.lean` and the others by `Turan.lean` (`card_scale_le`). The upper and lower Mertens bounds of
`Mertens.lean` give `(log 3 - 2) P + ∑_{p ≤ T_(j+1)} 1/p ≤ (log 3 - 1 + 2/J) ℓ + O(1)`. The error
terms of the sieve are small once `s` is large compared with `ℓ = J log s`. -/

namespace LeanAportes.ErdosHall

open Finset Real

/-- The constant of the upper Mertens bound `recip_le`. -/
noncomputable def mertensC : ℝ := 5 - Real.log (Real.log 2)

lemma mertensC_pos : 0 < mertensC := by
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have : Real.log (Real.log 2) < 0 := Real.log_neg h0 h1
  unfold mertensC; linarith

/-- The scales `⌊exp (s^k)⌋`. -/
noncomputable def scale (s : ℝ) (k : ℕ) : ℕ := ⌊Real.exp (s ^ k)⌋₊

lemma one_le_pow_of_two_le {s : ℝ} (hs : 2 ≤ s) (k : ℕ) : 1 ≤ s ^ k := one_le_pow₀ (by linarith)

lemma scale_mono {s : ℝ} (hs : 2 ≤ s) {k k' : ℕ} (h : k ≤ k') : scale s k ≤ scale s k' :=
  Nat.floor_le_floor (Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) h))

lemma two_le_scale {s : ℝ} (hs : 2 ≤ s) (k : ℕ) : 2 ≤ scale s k := by
  apply Nat.le_floor
  have h1 : Real.exp 1 ≤ Real.exp (s ^ k) := Real.exp_le_exp.2 (one_le_pow_of_two_le hs k)
  have := Real.exp_one_gt_d9
  push_cast; linarith

lemma scale_le_exp (s : ℝ) (k : ℕ) : (scale s k : ℝ) ≤ Real.exp (s ^ k) :=
  Nat.floor_le (Real.exp_pos _).le

lemma scale_pos {s : ℝ} (hs : 2 ≤ s) (k : ℕ) : (0 : ℝ) < scale s k := by
  have := two_le_scale hs k
  have : (2 : ℝ) ≤ scale s k := by exact_mod_cast this
  linarith

lemma log_scale_le {s : ℝ} (hs : 2 ≤ s) (k : ℕ) : Real.log (scale s k) ≤ s ^ k :=
  calc Real.log (scale s k) ≤ Real.log (Real.exp (s ^ k)) :=
        Real.log_le_log (scale_pos hs k) (scale_le_exp s k)
    _ = s ^ k := Real.log_exp _

lemma exp_sub_one_le_scale {s : ℝ} (hs : 2 ≤ s) (k : ℕ) : Real.exp (s ^ k - 1) ≤ scale s k := by
  have h1 := Nat.sub_one_lt_floor (Real.exp (s ^ k))
  have e1 : Real.exp (s ^ k) = Real.exp (s ^ k - 1) * Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  have hy : 1 ≤ Real.exp (s ^ k - 1) :=
    Real.one_le_exp (by have := one_le_pow_of_two_le hs k; linarith)
  have he := Real.exp_one_gt_d9
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp (s ^ k - 1))
    (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2)
  have h2 : Real.exp (s ^ k - 1) * Real.exp 1 - 1 < ⌊Real.exp (s ^ k)⌋₊ := by rw [← e1]; exact h1
  unfold scale
  linarith

lemma le_log_scale {s : ℝ} (hs : 2 ≤ s) (k : ℕ) : s ^ k - 1 ≤ Real.log (scale s k) :=
  calc s ^ k - 1 = Real.log (Real.exp (s ^ k - 1)) := (Real.log_exp _).symm
    _ ≤ Real.log (scale s k) := Real.log_le_log (Real.exp_pos _) (exp_sub_one_le_scale hs k)

lemma recip_scale_le {s : ℝ} (hs : 2 ≤ s) (k : ℕ) :
    recip (scale s k) ≤ k * Real.log s + mertensC := by
  have h2 := two_le_scale hs k
  have h := recip_le h2
  have hlog : 0 < Real.log (scale s k) := Real.log_pos (by
    have : (2 : ℝ) ≤ scale s k := by exact_mod_cast h2
    linarith)
  have : Real.log (Real.log (scale s k)) ≤ k * Real.log s := by
    rw [← Real.log_pow]; exact Real.log_le_log hlog (log_scale_le hs k)
  unfold mertensC; linarith

lemma le_recip_scale {s : ℝ} (hs : 2 ≤ s) (k : ℕ) :
    k * Real.log s - 2 ≤ recip (scale s k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := recip_nonneg (scale s 0)
    simp only [Nat.cast_zero, zero_mul]; linarith
  · have h2 := two_le_scale hs k
    have h := le_recip h2
    have hs0 : 0 < s := by linarith
    have hsk : s ≤ s ^ k := le_self_pow₀ (by linarith) hk.ne'
    have hl : s ^ k / 2 ≤ Real.log (scale s k) := by have := le_log_scale hs k; linarith
    have : (k : ℝ) * Real.log s - Real.log 2 ≤ Real.log (Real.log (scale s k)) := by
      rw [← Real.log_pow, ← Real.log_div (pow_pos hs0 k).ne' (by norm_num)]
      exact Real.log_le_log (div_pos (pow_pos hs0 k) two_pos) hl
    have := Real.log_two_lt_d9; linarith

lemma scale_eq {s : ℝ} {J N : ℕ} (hN1 : 1 ≤ N) (hN : s ^ J = Real.log N) : scale s J = N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN1
  unfold scale; rw [hN, Real.exp_log this, Nat.floor_natCast]

lemma card_primesLE_le (z : ℕ) : (Nat.primesLE z).card ≤ z := by
  have : Nat.primesLE z ⊆ Ioc 0 z := fun p hp ↦ by
    have := Nat.mem_primesLE.1 hp
    exact mem_Ioc.2 ⟨this.2.pos, this.1⟩
  simpa using card_le_card this

/-- Every `a ≤ N` lies below `T_1` or in one of the scales. -/
lemma hasPair_split {s : ℝ} (hs : 2 ≤ s) {J N : ℕ} (hJN : scale s J = N) {η : ℝ} {n : ℕ}
    (h : HasPair 0 N η n) :
    HasPair 0 (scale s 1) η n ∨ ∃ j ∈ Ico 1 J, HasPair (scale s j) (scale s (j + 1)) η n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := h
  rw [mem_Ioc] at ha
  by_cases h1 : a ≤ scale s 1
  · exact Or.inl ⟨a, mem_Ioc.2 ⟨ha.1, h1⟩, b, hb, hab⟩
  · push Not at h1
    have haJ : a ≤ scale s J := by rw [hJN]; exact ha.2
    have hex : ∃ k, a ≤ scale s k := ⟨J, haJ⟩
    have hak : a ≤ scale s (Nat.find hex) := Nat.find_spec hex
    have hkJ : Nat.find hex ≤ J := Nat.find_min' hex haJ
    have hk2 : 2 ≤ Nat.find hex := by
      by_contra hlt
      push Not at hlt
      have : scale s (Nat.find hex) ≤ scale s 1 := scale_mono hs (by omega)
      omega
    have hprev : ¬ a ≤ scale s (Nat.find hex - 1) := Nat.find_min hex (by omega)
    refine Or.inr ⟨Nat.find hex - 1, mem_Ico.2 ⟨by omega, by omega⟩, a,
      mem_Ioc.2 ⟨by omega, ?_⟩, b, hb, hab⟩
    rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]

lemma le_mul_of_exp {E W Q B a b : ℝ} (hE : E ≤ Real.exp B) (hW : Real.exp (-a) ≤ W)
    (hQ : Real.exp b ≤ Q) (h : B ≤ -a + b) : E ≤ W * Q :=
  calc E ≤ Real.exp B := hE
    _ ≤ Real.exp (-a + b) := Real.exp_le_exp.2 h
    _ = Real.exp (-a) * Real.exp b := Real.exp_add _ _
    _ ≤ W * Q := mul_le_mul hW hQ (Real.exp_pos _).le ((Real.exp_pos _).le.trans hW)

lemma exp_le_floor {y t : ℝ} (ht : 0 ≤ t) (hy : Real.exp (t + 1) ≤ y) : Real.exp t ≤ ⌊y⌋₊ := by
  have h2 : Real.exp (t + 1) = Real.exp t * Real.exp 1 := Real.exp_add _ _
  have h3 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have he := Real.exp_one_gt_d9
  have h4 := Nat.sub_one_lt_floor y
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp t) (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2)
  linarith

lemma exp_le_sqrt_div {N T : ℕ} {X Y : ℝ} (hT0 : 0 < T) (hT : (T : ℝ) ≤ Real.exp X) (hY0 : 0 ≤ Y)
    (hN : (N : ℝ) = Real.exp (X + 2 * (Y + 1))) : Real.exp Y ≤ Nat.sqrt (N / T) := by
  by_contra hlt
  push Not at hlt
  have hm := Nat.lt_mul_div_succ N hT0
  have hsq := Nat.lt_succ_sqrt (N / T)
  have hm' : N < T * ((Nat.sqrt (N / T) + 1) * (Nat.sqrt (N / T) + 1)) :=
    hm.trans_le (Nat.mul_le_mul_left T (Nat.succ_le_of_lt hsq))
  have hm'' : (N : ℝ) < T * (((Nat.sqrt (N / T) : ℝ) + 1) * ((Nat.sqrt (N / T) : ℝ) + 1)) := by
    exact_mod_cast hm'
  have hq1 : (Nat.sqrt (N / T) : ℝ) + 1 ≤ Real.exp (Y + 1) := by
    have h2 : Real.exp (Y + 1) = Real.exp Y * Real.exp 1 := Real.exp_add _ _
    have h3 : 1 ≤ Real.exp Y := Real.one_le_exp hY0
    have he := Real.exp_one_gt_d9
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp Y) (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2)
    linarith
  have hsq2 := mul_le_mul hq1 hq1 (by positivity) (Real.exp_pos _).le
  have hNe : Real.exp (X + 2 * (Y + 1)) = Real.exp X * (Real.exp (Y + 1) * Real.exp (Y + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have := mul_le_mul hT hsq2 (by positivity) (Real.exp_pos _).le
  linarith

lemma sieveE_le_exp {s : ℝ} (hs : 2 ≤ s) (k : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hP : recip (scale s k) ≤ ℓ + mertensC) :
    sieveE (Nat.primesLE (scale s k)) ⌈2 * recip (scale s k)⌉₊ ≤
      Real.exp ((8 * ℓ + 8 * mertensC + 4) * s ^ k) := by
  have hC := mertensC_pos
  have hx1 := one_le_pow_of_two_le hs k
  have hcard : ((Nat.primesLE (scale s k)).card : ℝ) + 1 ≤ Real.exp (s ^ k + 1) := by
    have h1 : ((Nat.primesLE (scale s k)).card : ℝ) ≤ scale s k := by
      exact_mod_cast card_primesLE_le _
    have h2 := scale_le_exp s k
    have h3 : Real.exp (s ^ k + 1) = Real.exp (s ^ k) * Real.exp 1 := Real.exp_add _ _
    have h4 : 1 ≤ Real.exp (s ^ k) := Real.one_le_exp (by linarith)
    have he := Real.exp_one_gt_d9
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp (s ^ k))
      (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2)
    linarith
  have hP0 := recip_nonneg (scale s k)
  have hr2 : ((2 * ⌈2 * recip (scale s k)⌉₊ : ℕ) : ℝ) ≤ 4 * ℓ + 4 * mertensC + 2 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * recip (scale s k))
    push_cast; linarith
  unfold sieveE
  calc _ ≤ Real.exp (s ^ k + 1) ^ (2 * ⌈2 * recip (scale s k)⌉₊) :=
        pow_le_pow_left₀ (by positivity) hcard _
    _ = Real.exp (((2 * ⌈2 * recip (scale s k)⌉₊ : ℕ) : ℝ) * (s ^ k + 1)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have h1 := mul_le_mul_of_nonneg_right hr2 (by linarith : (0 : ℝ) ≤ s ^ k + 1)
        have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * ℓ + 4 * mertensC + 2)
          (by linarith : (0 : ℝ) ≤ s ^ k - 1)
        linarith

lemma exp_le_sieveW {z : ℕ} {ℓ : ℝ} (hP : recip z ≤ ℓ + mertensC) :
    Real.exp (-(ℓ + mertensC)) ≤ sieveW (Nat.primesLE z) := by
  have hP0 := recip_nonneg z
  have h1 : Real.exp (-(ℓ + mertensC)) ≤ Real.exp (-(2 / 3) * recip z) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 := Real.exp_pos (-(2 / 3) * recip z)
  show _ ≤ 2 * Real.exp (-(2 / 3) * recip z)
  linarith

lemma exponent_le {J j : ℕ} (hj1 : 1 ≤ j) (hjJ : j < J) {s c P R ℓ : ℝ} (hlogs : 0 ≤ Real.log s)
    (hℓ : ℓ = J * Real.log s) (hPlow : ((j - 1 : ℕ) : ℝ) * Real.log s - 2 ≤ P)
    (hR : R ≤ ((j + 1 : ℕ) : ℝ) * Real.log s + mertensC) :
    Real.log 3 * (P + 2 * (c * ℓ / 2)) + -(2 / 3) * P + -(2 / 3) * P + (R - (2 / 3) * P + 1) ≤
      (Real.log 3 - 1 + 2 / J + Real.log 3 * c) * ℓ + mertensC + 3 := by
  subst hℓ
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
  have hlog3' : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hjm1 : ((j - 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast (by omega : j - 1 ≤ J)
  have hjp1 : ((j + 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) + 2 := by
    rw [show j + 1 = (j - 1) + 2 by omega]; push_cast; ring
  have hJ0 : (J : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    linarith
  have hm1 : 0 ≤ (2 - Real.log 3) * (P - (((j - 1 : ℕ) : ℝ) * Real.log s - 2)) :=
    mul_nonneg (by linarith) (by linarith)
  have hm2 : 0 ≤ (Real.log 3 - 1) * ((J : ℝ) - ((j - 1 : ℕ) : ℝ)) * Real.log s :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hlogs
  have h2J : 2 / (J : ℝ) * (J * Real.log s) = 2 * Real.log s := by field_simp
  rw [hjp1] at hR
  linarith

lemma exc_arith {N P k ℓ c C : ℝ} (hN : 0 ≤ N) (hP0 : 0 ≤ P) (hP : P ≤ ℓ + C) (hk : k ≤ N)
    (hc : 0 < c) (hℓ : 0 < ℓ) :
    (N * P + 2 * P * k) / (c * ℓ / 2) ^ 2 + N / (c * ℓ / 2) ≤
      N * (12 * (ℓ + C) / (c * ℓ) ^ 2 + 2 / (c * ℓ)) := by
  have hnum : N * P + 2 * P * k ≤ 3 * N * (ℓ + C) := by
    have := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ 2 * P)
    have := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ 3 * N)
    linarith
  have hc' := hc.ne'
  have hℓ' := hℓ.ne'
  calc _ ≤ 3 * N * (ℓ + C) / (c * ℓ / 2) ^ 2 + N / (c * ℓ / 2) := by gcongr
    _ = _ := by field_simp; ring

/-- The count on the scale `j`. -/
lemma card_scale_le {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {J : ℕ} {s : ℝ} (hs : 2 ≤ s) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : s ^ J = Real.log N)
    (hH : (20 + β) * (J * Real.log s) + 20 * mertensC + 20 ≤ s) {j : ℕ} (hj : j ∈ Ico 1 J) :
    (((Ioc 0 N).filter (HasPair (scale s j) (scale s (j + 1)) ((Real.log N / 2) ^ (-β)))).card : ℝ) ≤
      N * (32 * (Real.log N / 2) ^ (-β) *
          Real.exp ((Real.log 3 - 1 + 2 / J + Real.log 3 * c) * Real.log (Real.log N) + mertensC + 3) +
        12 * (Real.log (Real.log N) + mertensC) / (c * Real.log (Real.log N)) ^ 2 +
        2 / (c * Real.log (Real.log N))) := by
  classical
  obtain ⟨hj1, hjJ⟩ := mem_Ico.1 hj
  have hC := mertensC_pos
  have hs0 : 0 < s := by linarith
  have hlogs : 0 < Real.log s := Real.log_pos (by linarith)
  have hLpos : 0 < Real.log N := by rw [← hN]; exact pow_pos hs0 J
  have hℓeq : Real.log (Real.log N) = J * Real.log s := by rw [← hN, Real.log_pow]
  rw [hℓeq]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (J : ℝ) * Real.log s := ⟨_, rfl⟩
  rw [← hℓ]
  rw [← hℓ] at hH
  have hℓpos : 0 < ℓ := by rw [hℓ]; exact mul_pos (by exact_mod_cast (by omega : 0 < J)) hlogs
  have hβℓ : 0 ≤ β * ℓ := mul_nonneg hβ.le hℓpos.le
  have hηlow : Real.exp (-(β * ℓ)) ≤ (Real.log N / 2) ^ (-β) := by
    have h1 : Real.log N ^ (-β) ≤ (Real.log N / 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have h2 : Real.log N ^ (-β) = Real.exp (-(β * ℓ)) := by
      rw [Real.rpow_def_of_pos hLpos, hℓeq, hℓ]; congr 1; ring
    linarith
  obtain ⟨η, hη⟩ : ∃ η, η = (Real.log N / 2) ^ (-β) := ⟨_, rfl⟩
  rw [← hη]
  rw [← hη] at hηlow
  have hη0 : 0 ≤ η := by rw [hη]; exact Real.rpow_nonneg (by linarith) _
  have hPs : ∀ p ∈ Nat.primesLE (scale s (j - 1)), p.Prime := fun p hp ↦ (Nat.mem_primesLE.1 hp).2
  have hr : 2 * ∑ p ∈ Nat.primesLE (scale s (j - 1)), (p : ℝ)⁻¹ ≤ ⌈2 * recip (scale s (j - 1))⌉₊ :=
    Nat.le_ceil _
  have hδ : 0 < c * ℓ / 2 := div_pos (mul_pos hc hℓpos) two_pos
  have hjm1 : ((j - 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast (by omega : j - 1 ≤ J)
  have hP0 := recip_nonneg (scale s (j - 1))
  have hPup : recip (scale s (j - 1)) ≤ ℓ + mertensC := by
    have := recip_scale_le hs (j - 1)
    have := mul_le_mul_of_nonneg_right hjm1 hlogs.le
    rw [hℓ]; linarith
  have hE := sieveE_le_exp hs (j - 1) hℓpos.le hPup
  have hW := exp_le_sieveW hPup
  have hx1 := one_le_pow_of_two_le hs (j - 1)
  have hsj : s ^ j = s * s ^ (j - 1) := by rw [← pow_succ', show j - 1 + 1 = j by omega]
  have hT₁low : Real.exp (s * s ^ (j - 1) - 1) ≤ scale s j := by
    rw [← hsj]; exact exp_sub_one_le_scale hs j
  have hB0 : 0 ≤ 8 * ℓ + 8 * mertensC + 4 := by linarith
  have hH2 : (8 * ℓ + 8 * mertensC + 4) + ℓ + mertensC + 1 ≤ s := by linarith
  have hH1 : (8 * ℓ + 8 * mertensC + 4) + ℓ + mertensC + β * ℓ + 2 ≤ s := by linarith
  have hH3 : 2 * (8 * ℓ + 8 * mertensC + 4) + 2 * ℓ + 2 * mertensC + 3 ≤ s := by linarith
  -- the three conditions of `triple_le`
  have hE2 : sieveE (Nat.primesLE (scale s (j - 1))) ⌈2 * recip (scale s (j - 1))⌉₊ ≤
      sieveW (Nat.primesLE (scale s (j - 1))) * scale s j := by
    refine le_mul_of_exp hE hW hT₁low ?_
    have := mul_le_mul_of_nonneg_right hH2 (by linarith : (0 : ℝ) ≤ s ^ (j - 1))
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ ℓ + mertensC + 1)
      (by linarith : (0 : ℝ) ≤ s ^ (j - 1) - 1)
    linarith
  have hE1 : sieveE (Nat.primesLE (scale s (j - 1))) ⌈2 * recip (scale s (j - 1))⌉₊ ≤
      sieveW (Nat.primesLE (scale s (j - 1))) * ⌊η * (scale s j + 1)⌋₊ := by
    have hsx := mul_le_mul_of_nonneg_left hx1 hs0.le
    have ht0 : 0 ≤ s * s ^ (j - 1) - 2 - β * ℓ := by linarith
    have hy : Real.exp (s * s ^ (j - 1) - 2 - β * ℓ + 1) ≤ η * (scale s j + 1) := by
      have e : Real.exp (s * s ^ (j - 1) - 2 - β * ℓ + 1) =
          Real.exp (-(β * ℓ)) * Real.exp (s * s ^ (j - 1) - 1) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      have h1 := mul_le_mul hηlow hT₁low (Real.exp_pos _).le hη0
      have h2 : η * (scale s j : ℝ) ≤ η * (scale s j + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hη0
      linarith
    refine le_mul_of_exp hE hW (exp_le_floor ht0 hy) ?_
    have := mul_le_mul_of_nonneg_right hH1 (by linarith : (0 : ℝ) ≤ s ^ (j - 1))
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ ℓ + mertensC + β * ℓ + 2)
      (by linarith : (0 : ℝ) ≤ s ^ (j - 1) - 1)
    linarith
  have hE3 : sieveE (Nat.primesLE (scale s (j - 1))) ⌈2 * recip (scale s (j - 1))⌉₊ ≤
      sieveW (Nat.primesLE (scale s (j - 1))) * Nat.sqrt (N / scale s j) := by
    have hX1 := one_le_pow_of_two_le hs (J - 1)
    have hxX : s ^ (j - 1) ≤ s ^ (J - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hLX : Real.log N = s * s ^ (J - 1) := by
      rw [← hN, ← pow_succ', show J - 1 + 1 = J by omega]
    have hT₁X : (scale s j : ℝ) ≤ Real.exp (s ^ (J - 1)) :=
      (Nat.cast_le.2 (scale_mono hs (by omega : j ≤ J - 1))).trans (scale_le_exp s _)
    have hY0 : 0 ≤ (s - 1) * s ^ (J - 1) / 2 - 1 := by
      have := mul_le_mul_of_nonneg_left hX1 (by linarith : (0 : ℝ) ≤ s - 1)
      linarith
    have hNe : (N : ℝ) = Real.exp (s ^ (J - 1) + 2 * ((s - 1) * s ^ (J - 1) / 2 - 1 + 1)) := by
      rw [← Real.exp_log (by exact_mod_cast hN1 : (0 : ℝ) < N), hLX]; congr 1; ring
    have hT0 : 0 < scale s j := by have := two_le_scale hs j; omega
    refine le_mul_of_exp hE hW (exp_le_sqrt_div hT0 hT₁X hY0 hNe) ?_
    have := mul_le_mul_of_nonneg_left hxX hB0
    have := mul_le_mul_of_nonneg_right hH3 (by linarith : (0 : ℝ) ≤ s ^ (J - 1))
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ ℓ + mertensC + 1)
      (by linarith : (0 : ℝ) ≤ s ^ (J - 1) - 1)
    linarith
  -- splitting according to `Ω_P(n)`
  have hsplit : (((Ioc 0 N).filter (HasPair (scale s j) (scale s (j + 1)) η)).card : ℝ) ≤
      (((Ioc 0 N).filter (fun n ↦ HasPair (scale s j) (scale s (j + 1)) η n ∧
          (bigOmegaP (Nat.primesLE (scale s (j - 1))) n : ℝ) ≤
            ∑ p ∈ Nat.primesLE (scale s (j - 1)), (p : ℝ)⁻¹ + 2 * (c * ℓ / 2))).card : ℝ) +
      (((Ioc 0 N).filter (fun n ↦ ∑ p ∈ Nat.primesLE (scale s (j - 1)), (p : ℝ)⁻¹ +
          2 * (c * ℓ / 2) < bigOmegaP (Nat.primesLE (scale s (j - 1))) n)).card : ℝ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : (bigOmegaP (Nat.primesLE (scale s (j - 1))) n : ℝ) ≤
        ∑ p ∈ Nat.primesLE (scale s (j - 1)), (p : ℝ)⁻¹ + 2 * (c * ℓ / 2)
    · exact Or.inl ⟨hn.1, hn.2, h⟩
    · exact Or.inr ⟨hn.1, not_le.1 h⟩
  -- the integers with few prime factors below `T_(j-1)`
  have hmain : (((Ioc 0 N).filter (fun n ↦ HasPair (scale s j) (scale s (j + 1)) η n ∧
          (bigOmegaP (Nat.primesLE (scale s (j - 1))) n : ℝ) ≤
            ∑ p ∈ Nat.primesLE (scale s (j - 1)), (p : ℝ)⁻¹ + 2 * (c * ℓ / 2))).card : ℝ) ≤
      N * (32 * η * Real.exp ((Real.log 3 - 1 + 2 / J + Real.log 3 * c) * ℓ + mertensC + 3)) := by
    have h1 := card_bad_le_triple (Nat.primesLE (scale s (j - 1))) N (scale s j) (scale s (j + 1)) η
      (∑ p ∈ Nat.primesLE (scale s (j - 1)), (p : ℝ)⁻¹ + 2 * (c * ℓ / 2))
    have h2 := triple_le (Nat.primesLE (scale s (j - 1))) hPs _ hr N (scale s j) (scale s (j + 1))
      (scale_mono hs (by omega)) hη0 hE1 hE2 hE3
    have h3 := sum_wt_div_le (z := scale s (j - 1)) (T := scale s (j + 1)) (scale_mono hs (by omega))
    have hA : 0 ≤ 8 * sieveW (Nat.primesLE (scale s (j - 1))) ^ 2 * η * N :=
      mul_nonneg (mul_nonneg (by positivity) hη0) (Nat.cast_nonneg _)
    have h3K : (3 : ℝ) ^ (∑ p ∈ Nat.primesLE (scale s (j - 1)), (p : ℝ)⁻¹ + 2 * (c * ℓ / 2)) =
        Real.exp (Real.log 3 * (recip (scale s (j - 1)) + 2 * (c * ℓ / 2))) :=
      Real.rpow_def_of_pos (by norm_num) _
    have heq : Real.exp (Real.log 3 * (recip (scale s (j - 1)) + 2 * (c * ℓ / 2))) *
        (8 * sieveW (Nat.primesLE (scale s (j - 1))) ^ 2 * η * N *
          Real.exp (recip (scale s (j + 1)) - (2 / 3) * recip (scale s (j - 1)) + 1)) =
        N * (32 * η * Real.exp (Real.log 3 * (recip (scale s (j - 1)) + 2 * (c * ℓ / 2)) +
          -(2 / 3) * recip (scale s (j - 1)) + -(2 / 3) * recip (scale s (j - 1)) +
          (recip (scale s (j + 1)) - (2 / 3) * recip (scale s (j - 1)) + 1))) := by
      rw [show sieveW (Nat.primesLE (scale s (j - 1))) =
        2 * Real.exp (-(2 / 3) * recip (scale s (j - 1))) from rfl]
      simp only [Real.exp_add]
      ring
    have hexp := exponent_le (c := c) hj1 hjJ hlogs.le hℓ (le_recip_scale hs (j - 1))
      (recip_scale_le hs (j + 1))
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hA) (by positivity)
      _ = _ := by rw [h3K]; exact heq
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by linarith)) (Nat.cast_nonneg _)
  -- the exceptional integers
  have hexc : (((Ioc 0 N).filter (fun n ↦ ∑ p ∈ Nat.primesLE (scale s (j - 1)), (p : ℝ)⁻¹ +
          2 * (c * ℓ / 2) < bigOmegaP (Nat.primesLE (scale s (j - 1))) n)).card : ℝ) ≤
      N * (12 * (ℓ + mertensC) / (c * ℓ) ^ 2 + 2 / (c * ℓ)) := by
    have h1 := card_exceptional_le (Nat.primesLE (scale s (j - 1))) hPs N hδ
    have hzN : ((Nat.primesLE (scale s (j - 1))).card : ℝ) ≤ N := by
      have : scale s (j - 1) ≤ N := (scale_mono hs (by omega : j - 1 ≤ J)).trans (scale_eq hN1 hN).le
      exact_mod_cast (card_primesLE_le _).trans this
    exact h1.trans (exc_arith (Nat.cast_nonneg _) hP0 hPup hzN hc hℓpos)
  calc _ ≤ _ := hsplit
    _ ≤ _ := add_le_add hmain hexc
    _ = _ := by ring

/-- The bound for one `N`, as `N` times a function of `log N`. -/
noncomputable def bound (β c : ℝ) (J : ℕ) (L : ℝ) : ℝ :=
  (L / 2) ^ (-β) * (1 + L ^ ((J : ℝ)⁻¹)) +
    ((J - 1 : ℕ) : ℝ) * (32 * (L / 2) ^ (-β) *
      Real.exp ((Real.log 3 - 1 + 2 / J + Real.log 3 * c) * Real.log L + mertensC + 3) +
      12 * (Real.log L + mertensC) / (c * Real.log L) ^ 2 + 2 / (c * Real.log L))

theorem card_hasPair_le {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {J : ℕ} (hJ : 1 ≤ J) {s : ℝ}
    (hs : 2 ≤ s) {N : ℕ} (hN1 : 1 ≤ N) (hN : s ^ J = Real.log N)
    (hH : (20 + β) * (J * Real.log s) + 20 * mertensC + 20 ≤ s) :
    (((Ioc 0 N).filter (HasPair 0 N ((Real.log N / 2) ^ (-β)))).card : ℝ) ≤
      N * bound β c J (Real.log N) := by
  classical
  have hs0 : 0 < s := by linarith
  have hLpos : 0 < Real.log N := by rw [← hN]; exact pow_pos hs0 J
  have hscale := fun j (hj : j ∈ Ico 1 J) ↦ card_scale_le hβ hc hs hN1 hN hH hj
  have hs1 : Real.log (scale s 1) ≤ Real.log N ^ ((J : ℝ)⁻¹) := by
    rw [← hN, Real.pow_rpow_inv_natCast hs0.le (by omega)]
    simpa using log_scale_le hs 1
  unfold bound
  obtain ⟨η, hη⟩ : ∃ η, η = (Real.log N / 2) ^ (-β) := ⟨_, rfl⟩
  rw [← hη]
  simp only [← hη] at hscale
  have hη0 : 0 ≤ η := by rw [hη]; exact Real.rpow_nonneg (by linarith) _
  have hsub : (Ioc 0 N).filter (HasPair 0 N η) ⊆ (Ioc 0 N).filter (HasPair 0 (scale s 1) η) ∪
      (Ico 1 J).biUnion (fun j ↦ (Ioc 0 N).filter (HasPair (scale s j) (scale s (j + 1)) η)) := by
    intro n hn
    rw [mem_filter] at hn
    rcases hasPair_split hs (scale_eq hN1 hN) hn.2 with h | ⟨j, hj, h⟩
    · exact mem_union_left _ (mem_filter.2 ⟨hn.1, h⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨hn.1, h⟩⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  set Z := 32 * η * Real.exp ((Real.log 3 - 1 + 2 / J + Real.log 3 * c) *
      Real.log (Real.log N) + mertensC + 3) +
    12 * (Real.log (Real.log N) + mertensC) / (c * Real.log (Real.log N)) ^ 2 +
    2 / (c * Real.log (Real.log N)) with hZ
  calc (((Ioc 0 N).filter (HasPair 0 N η)).card : ℝ)
      ≤ (((Ioc 0 N).filter (HasPair 0 (scale s 1) η)).card : ℝ) + ∑ j ∈ Ico 1 J,
          (((Ioc 0 N).filter (HasPair (scale s j) (scale s (j + 1)) η)).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ η * N * (1 + Real.log (scale s 1)) + ∑ j ∈ Ico 1 J, N * Z :=
        add_le_add (card_small_le N _ hη0) (sum_le_sum fun j hj ↦ hscale j hj)
    _ ≤ η * N * (1 + Real.log N ^ ((J : ℝ)⁻¹)) + ((J - 1 : ℕ) : ℝ) * (N * Z) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        have h1 : (1 : ℝ) + Real.log (scale s 1) ≤ 1 + Real.log N ^ ((J : ℝ)⁻¹) := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hη0 (Nat.cast_nonneg _))) le_rfl
    _ = _ := by ring

end LeanAportes.ErdosHall
