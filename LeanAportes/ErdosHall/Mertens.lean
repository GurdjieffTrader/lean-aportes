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

/-! # Sums over primes

Elementary bounds for `∑_{p ≤ n} 1/p`:

* `recip_le`: `∑_{p ≤ n} 1/p ≤ log log n + (5 - log log 2)` for `n ≥ 2`, from Chebyshev's bound
  `θ(n) ≤ n log 4` of Mathlib, the inequality `∑_{p ≤ n} ⌊n/p⌋ log p ≤ log n!` and a discrete
  summation by parts;
* `euler_le`: `∑_{k ≤ n} h k ≤ ∏_{p ≤ n} (1 - h p)⁻¹` for a completely multiplicative `h ≥ 0`
  with `h p < 1`, by unique factorization;
* `le_recip`: `log log n ≤ ∑_{p ≤ n} 1/p + 1`, from `euler_le` with `h k = 1/k`. -/

namespace LeanAportes.ErdosHall

open Finset Real

/-- `∑_{p ≤ n} 1/p`. -/
noncomputable def recip (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹

/-- `∑_{p ≤ n} (log p)/p`. -/
noncomputable def logRecip (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, Real.log p / p

lemma sum_primesLE_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ p ∈ Nat.primesLE (n + 1), f p =
      ∑ p ∈ Nat.primesLE n, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  by_cases h : (n + 1).Prime
  · have : Nat.primesLE (n + 1) = insert (n + 1) (Nat.primesLE n) := by
      ext p; simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge p (n + 1) with h3 | h3
        · exact Or.inr ⟨by omega, h2⟩
        · exact Or.inl (by omega)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, h⟩
        · exact ⟨by omega, h2⟩
    rw [this, sum_insert (by simp [Nat.mem_primesLE]), add_comm]; simp only [h, ↓reduceIte]
  · have : Nat.primesLE (n + 1) = Nat.primesLE n := by
      ext p; simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_or_ge p (n + 1) with h3 | h3
        · omega
        · exact absurd (show p = n + 1 by omega ▸ h2) h
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [this]; simp only [h, ↓reduceIte, add_zero]

lemma recip_nonneg (n : ℕ) : 0 ≤ recip n := sum_nonneg fun _ _ ↦ by positivity

lemma recip_mono {m n : ℕ} (h : m ≤ n) : recip m ≤ recip n := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans h, hp.2⟩
  · intro _ _ _; positivity

/-- The sum of `log p` over the primes dividing `n + 1` is at most `log (n + 1)`. -/
lemma sum_log_dvd_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    ∑ p ∈ s.filter (· ∣ n + 1), Real.log p ≤ Real.log (n + 1) := by
  have hdvd : ∏ p ∈ s.filter (· ∣ n + 1), p ∣ n + 1 :=
    Finset.prod_primes_dvd _ (fun p hp ↦ (hs p (mem_filter.1 hp).1).prime)
      (fun p hp ↦ (mem_filter.1 hp).2)
  have hle : ((∏ p ∈ s.filter (· ∣ n + 1), p : ℕ) : ℝ) ≤ (n + 1 : ℕ) :=
    Nat.cast_le.2 (Nat.le_of_dvd (Nat.succ_pos n) hdvd)
  have hpos : ∀ p ∈ s.filter (· ∣ n + 1), (p : ℝ) ≠ 0 := fun p hp ↦
    Nat.cast_ne_zero.2 (hs p (mem_filter.1 hp).1).ne_zero
  rw [← Real.log_prod hpos, ← Nat.cast_prod]
  have : (0 : ℝ) < ((∏ p ∈ s.filter (· ∣ n + 1), p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ by
      rw [h0] at hdvd; exact Nat.succ_ne_zero n (Nat.eq_zero_of_zero_dvd hdvd))
  calc Real.log ((∏ p ∈ s.filter (· ∣ n + 1), p : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log this hle
    _ = Real.log (n + 1) := by push_cast; ring_nf

/-- `∑_{p ≤ n} ⌊n/p⌋ log p ≤ log n!`. -/
lemma sum_div_log_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp [Nat.primesLE, Nat.primesBelow]
  | succ n ih =>
    have hsplit : ∀ p ∈ Nat.primesLE (n + 1), (((n + 1) / p : ℕ) : ℝ) * Real.log p =
        ((n / p : ℕ) : ℝ) * Real.log p + if p ∣ n + 1 then Real.log p else 0 := by
      intro p _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_filter]
    have h1 : ∑ p ∈ Nat.primesLE (n + 1), ((n / p : ℕ) : ℝ) * Real.log p =
        ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p := by
      rw [sum_primesLE_succ]
      split_ifs <;> simp [Nat.div_eq_of_lt (Nat.lt_succ_self n)]
    have h2 := sum_log_dvd_le (Nat.primesLE (n + 1)) (fun p hp ↦ (Nat.mem_primesLE.1 hp).2) n
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), h1]
    push_cast at h2 ⊢
    linarith

lemma theta_le (n : ℕ) : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)

/-- Mertens' first theorem, upper half: `∑_{p ≤ n} (log p)/p ≤ log n + log 4`. -/
lemma logRecip_le {n : ℕ} (hn : 1 ≤ n) : logRecip n ≤ Real.log n + Real.log 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : (n : ℝ) * logRecip n ≤ Real.log (n.factorial : ℝ) + Real.log 4 * n := by
    calc (n : ℝ) * logRecip n
        = ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p) * Real.log p := by
          rw [logRecip, mul_sum]; refine sum_congr rfl fun p _ ↦ by ring
      _ ≤ ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
          refine sum_le_sum fun p hp ↦ ?_
          have hp := (Nat.mem_primesLE.1 hp).2
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
          have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
          have : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ hp0]
            have h := Nat.div_add_mod n p
            have hm := Nat.mod_lt n hp.pos
            have : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast h.symm
            have hm' : ((n % p : ℕ) : ℝ) ≤ p := by exact_mod_cast hm.le
            nlinarith
          nlinarith
      _ = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p +
            ∑ p ∈ Nat.primesLE n, Real.log p := sum_add_distrib
      _ ≤ Real.log (n.factorial : ℝ) + Real.log 4 * n := add_le_add (sum_div_log_le n) (theta_le n)
  have hfac : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
      (by exact_mod_cast Nat.factorial_le_pow n)
  have : (n : ℝ) * logRecip n ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hn'

/-- `(log (n+1) - log n) / log (n+1) ≤ log log (n+1) - log log n`. -/
lemma step_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log n * ((Real.log n)⁻¹ - (Real.log (n + 1))⁻¹) ≤
      Real.log (Real.log (n + 1)) - Real.log (Real.log n) := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos h1
  have hl' : Real.log n < Real.log (n + 1) := Real.log_lt_log (by linarith) (by linarith)
  have hl'' : 0 < Real.log (n + 1) := hl.trans hl'
  rw [← Real.log_div hl''.ne' hl.ne']
  have := Real.one_sub_inv_le_log_of_pos (div_pos hl'' hl)
  rw [inv_div] at this
  calc Real.log n * ((Real.log n)⁻¹ - (Real.log (n + 1))⁻¹) = 1 - Real.log n / Real.log (n + 1) := by
        field_simp
    _ ≤ _ := this

/-- Mertens' second theorem, upper half. -/
lemma recip_le {n : ℕ} (hn : 2 ≤ n) :
    recip n ≤ Real.log (Real.log n) + (5 - Real.log (Real.log 2)) := by
  have hc2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  set c := Real.log 4
  have hc : 0 ≤ c := Real.log_nonneg (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `E n = recip n - logRecip n / log n` decreases up to the telescoping terms.
  have key : ∀ m, 2 ≤ m → recip m - logRecip m / Real.log m ≤
      Real.log (Real.log m) - c / Real.log m + (c / Real.log 2 - Real.log (Real.log 2)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hr : recip 2 = 1 / 2 := by
        rw [recip, show Nat.primesLE 2 = {2} by decide]; simp
      have hA : logRecip 2 = Real.log 2 / 2 := by
        rw [logRecip, show Nat.primesLE 2 = {2} by decide]; simp
      rw [hr, hA]; push_cast
      field_simp
      ring_nf; nlinarith
    | succ m hm ih =>
      have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
      have hlm : 0 < Real.log m := Real.log_pos hm1
      have hlm1 : 0 < Real.log (m + 1) := Real.log_pos (by linarith)
      have hrec : recip (m + 1) = recip m + if (m + 1).Prime then ((m + 1 : ℕ) : ℝ)⁻¹ else 0 := by
        rw [recip, recip, sum_primesLE_succ]
      have hA : logRecip (m + 1) = logRecip m +
          if (m + 1).Prime then Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) else 0 := by
        rw [logRecip, logRecip, sum_primesLE_succ]
      have hdiff : recip (m + 1) - logRecip (m + 1) / Real.log ((m + 1 : ℕ) : ℝ) =
          recip m - logRecip m / Real.log m +
            logRecip m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) := by
        have hlm1' : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; exact hlm1.ne'
        rw [hrec, hA]
        split_ifs
        · field_simp; ring
        · field_simp; ring
      have hAle := logRecip_le (n := m) (by omega)
      have hd : 0 ≤ (Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast
        rw [sub_nonneg]
        exact inv_anti₀ hlm (Real.log_le_log (by linarith) (by linarith))
      have hstep := step_le hm
      rw [hdiff]
      push_cast at hd ⊢
      have : logRecip m * ((Real.log m)⁻¹ - (Real.log (m + 1))⁻¹) ≤
          (Real.log m + c) * ((Real.log m)⁻¹ - (Real.log (m + 1))⁻¹) :=
        mul_le_mul_of_nonneg_right hAle hd
      have e : c / Real.log m - c / Real.log (m + 1) =
          c * ((Real.log m)⁻¹ - (Real.log (m + 1))⁻¹) := by ring
      nlinarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hln : 0 < Real.log n := Real.log_pos hn1
  have hln2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have k := key n hn
  have hAle := logRecip_le (n := n) (by omega)
  have : logRecip n / Real.log n ≤ 1 + c / Real.log n := by
    rw [div_le_iff₀ hln]; field_simp; linarith
  have hc' : c / Real.log n ≤ c / Real.log 2 := div_le_div_of_nonneg_left hc hl2 hln2
  have hc'' : c / Real.log 2 = 2 := by rw [hc2]; field_simp
  nlinarith

/-- A completely multiplicative function on `ℕ` with values in `ℝ`, as a monoid morphism. -/
lemma map_eq_prod_factorization {M : Type*} [CommMonoid M] (h : ℕ →* M) {k : ℕ} (hk : k ≠ 0)
    (s : Finset ℕ) (hs : k.primeFactors ⊆ s) : h k = ∏ p ∈ s, h p ^ k.factorization p := by
  have e : (k.factorization.prod fun p e ↦ p ^ e) = ∏ p ∈ s, p ^ k.factorization p :=
    Finsupp.prod_of_support_subset _ (by rw [Nat.support_factorization]; exact hs) _
      (fun _ _ ↦ pow_zero _)
  calc h k = h (k.factorization.prod fun p e ↦ p ^ e) := by
        rw [Nat.prod_factorization_pow_eq_self hk]
    _ = h (∏ p ∈ s, p ^ k.factorization p) := by rw [e]
    _ = ∏ p ∈ s, h p ^ k.factorization p := by rw [map_prod]; simp only [map_pow]

lemma primeFactors_subset {k n : ℕ} (hk : k ≠ 0) (hkn : k ≤ n) : k.primeFactors ⊆ Nat.primesLE n := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  exact Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hp.2.1).trans hkn, hp.1⟩

lemma geom_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ e ∈ range n, x ^ e ≤ (1 - x)⁻¹ := by
  rw [geom_sum_eq h1.ne n, div_le_iff_of_neg (by linarith)]
  have : (1 - x)⁻¹ * (x - 1) = -1 := by
    rw [show x - 1 = -(1 - x) by ring, mul_neg, inv_mul_cancel₀ (by linarith)]
  rw [this]; linarith [pow_nonneg h0 n]

/-- Finite Euler product: `∑_{1 ≤ k ≤ n} h k ≤ ∏_{p ≤ n} (1 - h p)⁻¹`. -/
lemma euler_le (h : ℕ →* ℝ) (h0 : ∀ k, 0 ≤ h k) (n : ℕ)
    (h1 : ∀ p ∈ Nat.primesLE n, h p < 1) :
    ∑ k ∈ Ioc 0 n, h k ≤ ∏ p ∈ Nat.primesLE n, (1 - h p)⁻¹ := by
  classical
  set S := Nat.primesLE n
  -- the exponent vector of `k`
  let φ : ℕ → S → ℕ := fun k p ↦ k.factorization p
  let G : (S → ℕ) → ℝ := fun f ↦ ∏ p : S, h p ^ f p
  have hG0 : ∀ f, 0 ≤ G f := fun f ↦ prod_nonneg fun p _ ↦ pow_nonneg (h0 _) _
  have hrep : ∀ k ∈ Ioc 0 n, h k = G (φ k) := by
    intro k hk
    rw [mem_Ioc] at hk
    rw [map_eq_prod_factorization h hk.1.ne' S (primeFactors_subset hk.1.ne' hk.2)]
    exact (prod_coe_sort S fun p ↦ h p ^ k.factorization p).symm
  have hkrep : ∀ k ∈ Ioc 0 n, (∏ p : S, (p : ℕ) ^ φ k p) = k := by
    intro k hk
    rw [mem_Ioc] at hk
    have := map_eq_prod_factorization (MonoidHom.id ℕ) hk.1.ne' S (primeFactors_subset hk.1.ne' hk.2)
    simp only [MonoidHom.id_apply] at this
    exact (prod_coe_sort S fun p ↦ p ^ k.factorization p).trans this.symm
  have hinj : Set.InjOn φ (Ioc 0 n : Set ℕ) := by
    intro k hk k' hk' he
    rw [← hkrep k hk, ← hkrep k' hk', he]
  have hsub : (Ioc 0 n).image φ ⊆ Fintype.piFinset fun _ : S ↦ range (n + 1) := by
    intro f hf
    rw [mem_image] at hf
    obtain ⟨k, hk, rfl⟩ := hf
    rw [Fintype.mem_piFinset]
    intro p
    rw [mem_range]
    have hk' := mem_Ioc.1 hk
    exact Nat.lt_succ_of_le ((Nat.factorization_lt _ hk'.1.ne').le.trans hk'.2)
  calc ∑ k ∈ Ioc 0 n, h k = ∑ k ∈ Ioc 0 n, G (φ k) := sum_congr rfl hrep
    _ = ∑ f ∈ (Ioc 0 n).image φ, G f := (sum_image hinj).symm
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : S ↦ range (n + 1)), G f :=
        sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ hG0 f
    _ = ∏ p : S, ∑ e ∈ range (n + 1), h p ^ e := (prod_univ_sum _ _).symm
    _ ≤ ∏ p : S, (1 - h p)⁻¹ := by
        refine prod_le_prod₀ (fun p _ ↦ sum_nonneg fun e _ ↦ pow_nonneg (h0 _) _) fun p _ ↦ ?_
        exact geom_le (h0 p) (h1 p p.2) (n + 1)
    _ = ∏ p ∈ S, (1 - h p)⁻¹ := prod_coe_sort S fun p ↦ (1 - h p)⁻¹

/-- `-log (1 - x) ≤ x / (1 - x)` for `0 ≤ x < 1`. -/
lemma neg_log_one_sub_le {x : ℝ} (hx1 : x < 1) : -Real.log (1 - x) ≤ x / (1 - x) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
  linarith

lemma log_prod_inv_le (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ s, x p < 1) :
    Real.log (∏ p ∈ s, (1 - x p)⁻¹) ≤ ∑ p ∈ s, x p / (1 - x p) := by
  rw [Real.log_prod (fun p hp ↦ inv_ne_zero (by linarith [hx p hp]))]
  refine sum_le_sum fun p hp ↦ ?_
  rw [Real.log_inv]
  exact neg_log_one_sub_le (hx p hp)

/-- `∑_{2 ≤ k ≤ n} 1/(k(k-1)) ≤ 1`, so the same holds over the primes. -/
lemma sum_inv_mul_pred_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, ((p : ℝ) * (p - 1))⁻¹ ≤ 1 := by
  have key : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Icc 2 m, ((k : ℝ) * (k - 1))⁻¹ ≤ 1 - (m : ℝ)⁻¹ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      push_cast
      have : ((m + 1 : ℝ) * (m + 1 - 1))⁻¹ = (m : ℝ)⁻¹ - (m + 1 : ℝ)⁻¹ := by
        rw [show (m + 1 : ℝ) - 1 = m by ring]; field_simp; ring
      linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show Nat.primesLE 0 = ∅ by decide]; simp
  calc ∑ p ∈ Nat.primesLE n, ((p : ℝ) * (p - 1))⁻¹ ≤ ∑ k ∈ Icc 2 n, ((k : ℝ) * (k - 1))⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Nat.mem_primesLE] at hp
          exact mem_Icc.2 ⟨hp.2.two_le, hp.1⟩
        · intro k hk _
          have := (mem_Icc.1 hk).1
          have : (2 : ℝ) ≤ k := by exact_mod_cast this
          have : 0 < (k : ℝ) * (k - 1) := by nlinarith
          positivity
    _ ≤ 1 - (n : ℝ)⁻¹ := key n hn
    _ ≤ 1 := by have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
                linarith

/-- `1/k` as a monoid morphism. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun k := (k : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by push_cast; rw [mul_inv]

/-- Mertens' second theorem, lower half: `log log n ≤ ∑_{p ≤ n} 1/p + 1`. -/
lemma le_recip {n : ℕ} (hn : 2 ≤ n) : Real.log (Real.log n) ≤ recip n + 1 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hx : ∀ p ∈ Nat.primesLE n, invHom p < 1 := by
    intro p hp
    have := (Nat.mem_primesLE.1 hp).2.one_lt
    show (p : ℝ)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)
  have he := euler_le invHom (fun k ↦ by show (0 : ℝ) ≤ (k : ℝ)⁻¹; positivity) n hx
  have hharm : Real.log n ≤ ∑ k ∈ Ioc 0 n, invHom k := by
    have := log_le_harmonic_floor (n : ℝ) (by positivity)
    rw [Nat.floor_natCast, harmonic_eq_sum_Icc] at this
    push_cast at this
    refine this.trans (le_of_eq ?_)
    rw [← Finset.Icc_add_one_left_eq_Ioc]; rfl
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have h2 := log_prod_inv_le (Nat.primesLE n) invHom hx
  have h3 : ∑ p ∈ Nat.primesLE n, invHom p / (1 - invHom p) ≤ recip n + 1 := by
    have : ∀ p ∈ Nat.primesLE n, invHom p / (1 - invHom p) =
        (p : ℝ)⁻¹ + ((p : ℝ) * (p - 1))⁻¹ := by
      intro p hp
      have := (Nat.mem_primesLE.1 hp).2.two_le
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast this
      show (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) = _
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [sum_congr rfl this, sum_add_distrib]
    linarith [sum_inv_mul_pred_le n, show recip n = ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹ from rfl]
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE n, (1 - invHom p)⁻¹ :=
    prod_pos fun p hp ↦ inv_pos.2 (by linarith [hx p hp])
  calc Real.log (Real.log n) ≤ Real.log (∏ p ∈ Nat.primesLE n, (1 - invHom p)⁻¹) :=
        Real.log_le_log hlog (hharm.trans he)
    _ ≤ _ := h2.trans h3

end LeanAportes.ErdosHall
