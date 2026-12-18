/-
Copyright 2026 The Formal Conjectures Authors.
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

/-! The definitions and the three statements are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/ErdosProblems/222.lean,
without the `@[category]` attribute. -/

namespace Erdos222

open Filter Asymptotics

/-- `n` is a sum of two squares of natural numbers (equivalently, of integers). -/
def IsSumTwoSq (n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/-- The `k`-th sum of two squares, indexed from `0` (so `sumTwoSq 0 = 0`, `sumTwoSq 1 = 1`,
`sumTwoSq 2 = 2`, `sumTwoSq 3 = 4`, …). -/
noncomputable def sumTwoSq (k : ℕ) : ℕ := Nat.nth IsSumTwoSq k

end Erdos222

open Erdos222

namespace Aportes.Hueco222

/-- Si `x ≡ p (mod p²)` con `p` primo, `p ≡ 3 (mod 4)`, `x` no es suma de dos cuadrados: de
`p ∣ a² + b²` sale `p ∣ a` y `p ∣ b` (si no, `-1` sería un cuadrado módulo `p`), y entonces `p²`
divide a `x`. -/
lemma no_suma {p x : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) (hx : x % (p ^ 2) = p) :
    ¬ IsSumTwoSq x := by
  have := Fact.mk hp
  rintro ⟨a, b, hab⟩
  have hp1 := hp.one_lt
  have hxq : x = p * (p * (x / p ^ 2) + 1) := by
    have := Nat.div_add_mod x (p ^ 2)
    rw [hx] at this
    generalize x / p ^ 2 = q at this ⊢
    rw [← this]; ring
  have hdx : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := by
    rw [← hab, ZMod.natCast_eq_zero_iff, hxq]; exact dvd_mul_right _ _
  push_cast at hdx
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb (eq_neg_of_add_eq_zero_left hdx) h4
  rw [hb] at hdx
  have ha : (a : ZMod p) = 0 := by simpa using hdx
  obtain ⟨a', rfl⟩ := (ZMod.natCast_eq_zero_iff a p).mp ha
  obtain ⟨b', rfl⟩ := (ZMod.natCast_eq_zero_iff b p).mp hb
  have : x % p ^ 2 = 0 := by
    rw [hab]; apply Nat.mod_eq_zero_of_dvd; exact ⟨a' ^ 2 + b' ^ 2, by ring⟩
  omega

/-- Un bloque de `L` no sumas consecutivas, estable módulo `M`. -/
lemma bloque (L : ℕ) : ∃ n M : ℕ, 0 < M ∧
    ∀ m, m ≡ n [MOD M] → ∀ i < L, ¬ IsSumTwoSq (m + i) := by
  induction L with
  | zero => exact ⟨0, 1, one_pos, fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ L ih =>
    obtain ⟨n, M, hM, h⟩ := ih
    have hu : IsUnit (3 : ZMod 4) := by decide
    obtain ⟨p, hpgt, hp, hp3⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (M + L)
    have h4 : p % 4 = 3 := by
      have := (ZMod.natCast_eq_natCast_iff' p 3 4).mp (by simpa using hp3)
      simpa using this
    have hco : M.Coprime (p ^ 2) := by
      refine Nat.Coprime.pow_right 2 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
      intro hd
      have := Nat.le_of_dvd hM hd
      omega
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco n (p ^ 2 + p - L)
    refine ⟨k, M * p ^ 2, Nat.mul_pos hM (pow_pos hp.pos 2), fun m hm i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hiL
    · exact h m ((Nat.ModEq.of_mul_right _ hm).trans hk1) i hi
    · subst hiL
      apply no_suma hp h4
      have h2 : m ≡ p ^ 2 + p - i [MOD p ^ 2] := (Nat.ModEq.of_mul_left _ hm).trans hk2
      have h3 : m + i ≡ p ^ 2 + p - i + i [MOD p ^ 2] := Nat.ModEq.add_right i h2
      have hp2 : p < p ^ 2 := by nlinarith [hp.one_lt]
      have h5 : p ^ 2 + p - i + i = p + p ^ 2 * 1 := by omega
      rw [h5] at h3
      unfold Nat.ModEq at h3
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]

lemma infinitas : (Set.ofPred IsSumTwoSq).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ⟨(a + 1) ^ 2, ?_, by nlinarith⟩
  exact Set.mem_ofPred.mpr ⟨a + 1, 0, by ring⟩

theorem hueco (L : ℕ) : ∃ k, L ≤ sumTwoSq (k + 1) - sumTwoSq k := by
  classical
  obtain ⟨n, M, hM, h⟩ := bloque L
  set N := n + M with hN
  have hblk : ∀ i < L, ¬ IsSumTwoSq (N + i) := h N (by
    simp only [hN]; exact Nat.add_modEq_right)
  have hN1 : 1 ≤ N := by omega
  have h0 : IsSumTwoSq 0 := ⟨0, 0, rfl⟩
  have hc1 : 1 ≤ Nat.count IsSumTwoSq N := by
    have : Nat.count IsSumTwoSq 1 = 1 := by simp [Nat.count_succ, h0]
    exact this ▸ Nat.count_monotone _ hN1
  refine ⟨Nat.count IsSumTwoSq N - 1, ?_⟩
  have hk : Nat.count IsSumTwoSq N - 1 + 1 = Nat.count IsSumTwoSq N := by omega
  unfold sumTwoSq
  rw [hk]
  have hlt : Nat.nth IsSumTwoSq (Nat.count IsSumTwoSq N - 1) < N :=
    Nat.nth_lt_of_lt_count (by omega)
  have hge : N ≤ Nat.nth IsSumTwoSq (Nat.count IsSumTwoSq N) := Nat.le_nth_count infinitas N
  have hmem : IsSumTwoSq (Nat.nth IsSumTwoSq (Nat.count IsSumTwoSq N)) :=
    Nat.nth_mem_of_infinite infinitas _
  have hge2 : N + L ≤ Nat.nth IsSumTwoSq (Nat.count IsSumTwoSq N) := by
    by_contra hc
    push Not at hc
    have := hblk (Nat.nth IsSumTwoSq (Nat.count IsSumTwoSq N) - N) (by omega)
    rw [show N + (Nat.nth IsSumTwoSq (Nat.count IsSumTwoSq N) - N) =
      Nat.nth IsSumTwoSq (Nat.count IsSumTwoSq N) by omega] at this
    exact this hmem
  omega

/-- Para cada `x` hay una suma de dos cuadrados `s` con `x ≤ s ≤ x + 2c` y `(2c)⁴ ≤ 64 x`:
`a = ⌊√x⌋`, `r = x - a² ≤ 2a`, `c = ⌊√r⌋` y `s = a² + c²` o `a² + (c + 1)²`. -/
lemma suma_cerca (x : ℕ) : ∃ s c : ℕ, IsSumTwoSq s ∧ x ≤ s ∧ s ≤ x + 2 * c ∧
    (2 * c) ^ 4 ≤ 64 * x := by
  set a := Nat.sqrt x
  have ha1 : a ^ 2 ≤ x := Nat.sqrt_le' x
  have ha2 : x < (a + 1) ^ 2 := Nat.lt_succ_sqrt' x
  set r := x - a ^ 2
  have hr : r ≤ 2 * a := by
    have : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
    omega
  set c := Nat.sqrt r
  have hc1 : c ^ 2 ≤ r := Nat.sqrt_le' r
  have hc2 : r < (c + 1) ^ 2 := Nat.lt_succ_sqrt' r
  have h4 : (2 * c) ^ 4 ≤ 64 * x := by
    have e1 : c ^ 4 ≤ r ^ 2 := by nlinarith
    have e2 : r ^ 2 ≤ 4 * a ^ 2 := by nlinarith
    nlinarith
  by_cases hcr : c ^ 2 = r
  · exact ⟨a ^ 2 + c ^ 2, c, ⟨a, c, rfl⟩, by omega, by omega, h4⟩
  · refine ⟨a ^ 2 + (c + 1) ^ 2, c, ⟨a, c + 1, rfl⟩, by omega, ?_, h4⟩
    have : c ^ 2 + 1 ≤ r := by omega
    have hx : x = a ^ 2 + r := by omega
    have : (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 := by ring
    omega

theorem hueco_le (k : ℕ) :
    ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k) ≤ 2 + (64 * ((sumTwoSq k : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
  set m := sumTwoSq k with hm
  obtain ⟨s, c, hs, hs1, hs2, hc⟩ := suma_cerca (m + 1)
  have hle : sumTwoSq (k + 1) ≤ s := by
    by_contra hlt
    push Not at hlt
    have := Nat.le_nth_of_lt_nth_succ hlt hs
    unfold sumTwoSq at hm
    omega
  have hc' : (2 * (c : ℝ)) ≤ (64 * ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ 2 * c := by positivity
    have hcR : ((2 * (c : ℝ)) ^ (4 : ℕ)) ≤ 64 * ((m : ℝ) + 1) := by exact_mod_cast hc
    calc (2 * (c : ℝ)) = ((2 * (c : ℝ)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
      _ ≤ (64 * ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) hcR (by norm_num)
  have h1 : (sumTwoSq (k + 1) : ℝ) ≤ (m : ℝ) + 1 + 2 * c := by
    have : sumTwoSq (k + 1) ≤ m + 1 + 2 * c := by omega
    exact_mod_cast this
  linarith

open Filter Asymptotics in
theorem hueco_O : (fun k => ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k)) =O[atTop]
    fun k => ((sumTwoSq k : ℝ)) ^ (1 / 4 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hpos : 1 ≤ sumTwoSq k := by
    have := (Nat.nth_lt_nth infinitas).2 (show 0 < k by omega)
    unfold sumTwoSq; omega
  have hmono : sumTwoSq k ≤ sumTwoSq (k + 1) := (Nat.nth_le_nth infinitas).2 (by omega)
  set n : ℝ := (sumTwoSq k : ℝ) with hn_def
  have hn : 1 ≤ n := by rw [hn_def]; exact_mod_cast hpos
  have hm : n ≤ (sumTwoSq (k + 1) : ℝ) := by rw [hn_def]; exact_mod_cast hmono
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hb := hueco_le k
  rw [← hn_def] at hb
  have h1 : (64 * (n + 1)) ^ (1 / 4 : ℝ) ≤ (128 * n) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h2 : (128 * n) ^ (1 / 4 : ℝ) = (128 : ℝ) ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ) :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h3 : (128 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
    calc (128 : ℝ) ^ (1 / 4 : ℝ) ≤ ((4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : 1 ≤ n ^ (1 / 4 : ℝ) := Real.one_le_rpow hn (by norm_num)
  nlinarith

end Aportes.Hueco222

namespace Erdos222

open Filter Asymptotics

/-- An explicit version of the Bambah–Chowla upper bound:
$n_{k+1} - n_k \le 2 + (64(n_k + 1))^{1/4}$. -/
theorem sumTwoSq_gap_le (k : ℕ) :
    ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k) ≤ 2 + (64 * ((sumTwoSq k : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
  Aportes.Hueco222.hueco_le k

/-- **Bambah–Chowla** (1947): $n_{k+1} - n_k \ll n_k^{1/4}$. -/
theorem sumTwoSq_gap_isBigO :
    (fun k => ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k)) =O[atTop]
      fun k => ((sumTwoSq k : ℝ)) ^ (1 / 4 : ℝ) :=
  Aportes.Hueco222.hueco_O

/-- The gaps `n_{k+1} - n_k` between consecutive sums of two squares are unbounded. -/
theorem sumTwoSq_gap_unbounded (L : ℕ) : ∃ k, L ≤ sumTwoSq (k + 1) - sumTwoSq k :=
  Aportes.Hueco222.hueco L

end Erdos222

end
