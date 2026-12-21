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

public import LeanAportes.Erdos1208.Incidence.Product
public import LeanAportes.Erdos1208.Incidence.Cutting
public import LeanAportes.Erdos1208.Sidon.Graph

@[expose] public section

/-! # Rich distances from a cutting of circles into pseudo-segments

From a cutting of any `N` circles into pseudo-segments with `O(N^{5/3})` cuts (Tamaki and Tokuyama),
Székely's argument gives `I(X, C) ≲ |X|^{2/3}|C|^{2/3} + |C|^{5/3} + |X|`, and the product partition
turns it into a bound for the pairs of `Q` at distances in `D`, with the exponents left free. -/

namespace LeanAportes.Erdos1208.Sidon

open Finset Real Incidence

/-- A cutting of any `N` circles into pseudo-segments with `O(N^{5/3})` cuts, the bound of Tamaki and
Tokuyama. `Incidence.exists_cuttingBound` proves it by the method of Sharir and Zahl. -/
def CuttingBound (K : ℝ) : Prop :=
  ∀ C : Finset (Point × ℝ), (∀ c ∈ C, 0 < c.2) →
    ∃ cuts : Point × ℝ → Finset ℝ, IsCutting C cuts ∧
      (∑ c ∈ C, ((cuts c).card : ℝ)) ≤ K * (C.card : ℝ) ^ (5 / 3 : ℝ)

theorem inner_of_cutting {K : ℝ} (hK : 0 ≤ K) (hcut : CuttingBound K) (X : Finset Point)
    (C : Finset (Point × ℝ)) (hC : ∀ c ∈ C, 0 < c.2) :
    (incidences X C : ℝ) ≤
      (6 + K) * ((X.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ) + (C.card : ℝ) ^ (5 / 3 : ℝ) +
        X.card) := by
  obtain ⟨cuts, hc, hsum⟩ := hcut C hC
  have h := incidences_le_of_cutting (X := X) hc
  have hA : 0 ≤ (X.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ) :=
    mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (Nat.cast_nonneg _) _)
  have hN : 0 ≤ (C.card : ℝ) ^ (5 / 3 : ℝ) := rpow_nonneg (Nat.cast_nonneg _) _
  have hX : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  nlinarith

theorem pow_rpow' {l : ℝ} (hl : 0 ≤ l) (k : ℕ) (r : ℝ) : (l ^ k) ^ r = l ^ ((k : ℝ) * r) := by
  rw [← rpow_natCast, ← rpow_mul hl]

/-- A bound `x ≤ a l^k` raised to the power `r`. -/
theorem rpow_le_of_le {l x a r : ℝ} {k : ℕ} (hl : 0 ≤ l) (hx : 0 ≤ x) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (h : x ≤ a * l ^ k) : x ^ r ≤ a ^ r * l ^ ((k : ℝ) * r) := by
  calc x ^ r ≤ (a * l ^ k) ^ r := rpow_le_rpow hx h hr
    _ = a ^ r * l ^ ((k : ℝ) * r) := by rw [mul_rpow ha (pow_nonneg hl k), pow_rpow' hl]

theorem ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

theorem pow_le_pow_of {l : ℝ} (hl : 1 ≤ l) {a b : ℕ} (h : a ≤ b) : l ^ a ≤ l ^ b :=
  pow_le_pow_right₀ hl h

/-- `l ^ (a * (2/3) + b * (1/3)) ≤ l ^ E` from `2a + b ≤ 3E`. -/
theorem rpow_mix_le {l : ℝ} (hl : 1 ≤ l) {a b E : ℕ} (h : 2 * a + b ≤ 3 * E) :
    l ^ ((a : ℝ) * (2 / 3) + (b : ℝ) * (1 / 3)) ≤ l ^ E := by
  rw [← rpow_natCast l E]
  apply rpow_le_rpow_of_exponent_le hl
  have := (Nat.cast_le (α := ℝ)).2 h
  push_cast at this
  linarith

/-- **The rich sum.** For `|Q| ≤ l^N` and `|D| ≤ 2 l^A`, the product partition with degree `⌈l^g⌉`
and groups of `⌈l^μ⌉` radii bounds `I(Q, Q × D)` by `K₁ l^E` once the exponents satisfy the
displayed linear inequalities. -/
theorem richSum_le {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hin : ∀ (X : Finset Point) (C : Finset (Point × ℝ)), (∀ c ∈ C, 0 < c.2) →
      (incidences X C : ℝ) ≤ K₀ * ((X.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ) +
        (C.card : ℝ) ^ (5 / 3 : ℝ) + X.card)) :
    ∃ K₁ : ℝ, ∀ N A g μ k E : ℕ, k + 2 * g = N → A ≤ g + μ → N + A + g ≤ E → N + 2 * g ≤ E →
      2 * (N + 2 * g) + (k + μ + (N + A)) ≤ 3 * E → 2 * (k + μ) + 3 * (N + A) ≤ 3 * E →
      ∀ (l : ℝ) (Q : Finset Point) (D : Finset ℝ), 1 ≤ l → (Q.card : ℝ) ≤ l ^ N →
        (∀ d ∈ D, 0 < d) → (D.card : ℝ) ≤ 2 * l ^ A →
          (incidences Q (Q ×ˢ D) : ℝ) ≤ K₁ * l ^ E := by
  obtain ⟨C₁, hC₁, hprod⟩ := incidences_product_le
  set c1 : ℝ := (84 : ℝ) ^ (2 / 3 : ℝ) * (4 * C₁) ^ (1 / 3 : ℝ)
  set c2 : ℝ := (2 * C₁) ^ (2 / 3 : ℝ) * 2
  refine ⟨15 + K₀ * (c1 + c2 + 84), fun N A g μ k E hk hAg h2 h3 h5 h6 l Q D hl hQ hD hDc => ?_⟩
  have hl0 : 0 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hpos : ∀ a : ℕ, 0 ≤ l ^ a := fun a => pow_nonneg hl0 a
  have hone : ∀ a : ℕ, 1 ≤ l ^ a := fun a => one_le_pow₀ hl
  have hC0 : (0 : ℝ) ≤ C₁ := by linarith
  set deg := ⌈l ^ g⌉₊
  set m := ⌈l ^ μ⌉₊
  have hgl : l ^ g ≤ (deg : ℝ) := Nat.le_ceil _
  have hgu : (deg : ℝ) ≤ 2 * l ^ g := ceil_le_two_mul (hone g)
  have hml : l ^ μ ≤ (m : ℝ) := Nat.le_ceil _
  have hmu : (m : ℝ) ≤ 2 * l ^ μ := ceil_le_two_mul (hone μ)
  have hdeg1 : 1 ≤ deg := by
    have : (1 : ℝ) ≤ deg := (hone g).trans hgl
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := (hone μ).trans hml
    exact_mod_cast this
  have h := hprod hK₀ (by norm_num : (1 : ℝ) ≤ 5 / 3) hin Q D hD deg m hdeg1 hm1
  rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num] at h
  set n : ℝ := (Q.card : ℝ)
  set Dd : ℝ := (D.card : ℝ)
  set gg : ℝ := (deg : ℝ)
  set mm : ℝ := (m : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hD0 : 0 ≤ Dd := Nat.cast_nonneg _
  have hg0 : 0 < gg := lt_of_lt_of_le (pow_pos hlp g) hgl
  have hmm0 : 0 < mm := lt_of_lt_of_le (pow_pos hlp μ) hml
  have hgg2 : gg ^ 2 ≤ 4 * l ^ (2 * g) := by
    have : gg ^ 2 ≤ (2 * l ^ g) ^ 2 := pow_le_pow_left₀ hg0.le hgu 2
    rw [mul_pow, ← pow_mul, mul_comm g 2] at this
    linarith
  -- the zero-set part
  have h2g : 2 * gg + 1 ≤ 5 * l ^ g := by linarith [hone g]
  have ha : n + gg ^ 2 + n * Dd * (2 * gg + 1) ≤ 15 * l ^ E := by
    have e1 : n ≤ l ^ E := hQ.trans (pow_le_pow_of hl (by omega))
    have e2 : gg ^ 2 ≤ 4 * l ^ E := hgg2.trans (by linarith [pow_le_pow_of hl (show 2 * g ≤ E by omega)])
    have e3 : n * Dd * (2 * gg + 1) ≤ l ^ N * (2 * l ^ A) * (5 * l ^ g) :=
      mul_le_mul (mul_le_mul hQ hDc hD0 (hpos _)) h2g (by linarith) (by positivity)
    have e4 : l ^ N * (2 * l ^ A) * (5 * l ^ g) = 10 * l ^ (N + A + g) := by
      rw [pow_add, pow_add]; ring
    linarith [pow_le_pow_of hl h2]
  -- the sizes of the subproblems
  set Xs : ℝ := n * (18 * gg ^ 2 + Dd / mm * (2 * gg + 2))
  set B : ℝ := C₁ * n / gg ^ 2 * mm
  set NN : ℝ := n * Dd
  have hDm : Dd / mm ≤ 2 * l ^ g := by
    rw [div_le_iff₀ hmm0]
    have e : Dd ≤ 2 * l ^ g * l ^ μ := by
      rw [mul_assoc, ← pow_add]; exact hDc.trans (by linarith [pow_le_pow_of hl hAg])
    have : 2 * l ^ g * l ^ μ ≤ 2 * l ^ g * mm := mul_le_mul_of_nonneg_left hml (by positivity)
    linarith
  have hXs : Xs ≤ 84 * l ^ (N + 2 * g) := by
    have e2 : Dd / mm * (2 * gg + 2) ≤ 2 * l ^ g * (6 * l ^ g) :=
      mul_le_mul hDm (by linarith [hone g]) (by linarith) (by positivity)
    have e3 : 2 * l ^ g * (6 * l ^ g) = 12 * l ^ (2 * g) := by rw [two_mul g, pow_add]; ring
    have e4 : Xs ≤ l ^ N * (84 * l ^ (2 * g)) :=
      mul_le_mul hQ (by linarith) (by positivity) (hpos _)
    have e5 : l ^ N * (84 * l ^ (2 * g)) = 84 * l ^ (N + 2 * g) := by rw [pow_add]; ring
    linarith
  have hXs0 : 0 ≤ Xs := by positivity
  have hB : B ≤ 2 * C₁ * l ^ (k + μ) := by
    have hg2 : l ^ (2 * g) ≤ gg ^ 2 := by
      have := pow_le_pow_left₀ (hpos g) hgl 2
      rwa [← pow_mul, mul_comm g 2] at this
    have e1 : n / gg ^ 2 ≤ l ^ k := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hg2 (hpos k)
      have e : l ^ k * l ^ (2 * g) = l ^ N := by rw [← pow_add, hk]
      linarith
    have e2 : B = C₁ * (n / gg ^ 2) * mm := by simp only [B]; ring
    rw [e2]
    have := mul_le_mul (mul_le_mul_of_nonneg_left e1 hC0) hmu hmm0.le (mul_nonneg hC0 (hpos _))
    have e3 : C₁ * l ^ k * (2 * l ^ μ) = 2 * C₁ * l ^ (k + μ) := by rw [pow_add]; ring
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hN : NN ≤ 2 * l ^ (N + A) := by
    have := mul_le_mul hQ hDc hD0 (hpos _)
    have e : l ^ N * (2 * l ^ A) = 2 * l ^ (N + A) := by rw [pow_add]; ring
    simp only [NN]; linarith
  have hN0 : 0 ≤ NN := by positivity
  -- the three terms
  have hBN : B * NN ≤ 4 * C₁ * l ^ (k + μ + (N + A)) := by
    have := mul_le_mul hB hN hN0 (by positivity)
    have e : 2 * C₁ * l ^ (k + μ) * (2 * l ^ (N + A)) = 4 * C₁ * l ^ (k + μ + (N + A)) := by
      rw [pow_add l (k + μ)]; ring
    linarith
  have t1 : Xs ^ (2 / 3 : ℝ) * (B * NN) ^ (1 / 3 : ℝ) ≤ c1 * l ^ E := by
    have r1 := rpow_le_of_le hl0 hXs0 (by norm_num) (by norm_num : (0 : ℝ) ≤ 2 / 3) hXs
    have r2 := rpow_le_of_le hl0 (mul_nonneg hB0 hN0) (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 3) hBN
    have := mul_le_mul r1 r2 (rpow_nonneg (mul_nonneg hB0 hN0) _) (by positivity)
    have e : (84 : ℝ) ^ (2 / 3 : ℝ) * l ^ (((N + 2 * g : ℕ) : ℝ) * (2 / 3 : ℝ)) *
        ((4 * C₁) ^ (1 / 3 : ℝ) * l ^ (((k + μ + (N + A) : ℕ) : ℝ) * (1 / 3 : ℝ))) =
        c1 * l ^ (((N + 2 * g : ℕ) : ℝ) * (2 / 3 : ℝ) + ((k + μ + (N + A) : ℕ) : ℝ) * (1 / 3 : ℝ)) := by
      rw [rpow_add hlp]; simp only [c1]; ring
    have hexp := rpow_mix_le hl h5
    have hc1 : 0 ≤ c1 := by positivity
    calc _ ≤ _ := this
      _ = _ := e
      _ ≤ c1 * l ^ E := mul_le_mul_of_nonneg_left hexp hc1
  have t2 : B ^ (2 / 3 : ℝ) * NN ≤ c2 * l ^ E := by
    have r1 := rpow_le_of_le hl0 hB0 (by linarith) (by norm_num : (0 : ℝ) ≤ 2 / 3) hB
    have := mul_le_mul r1 hN hN0 (by positivity)
    have hmix : 2 * (k + μ) + 3 * (N + A) ≤ 3 * E := h6
    have e : (2 * C₁) ^ (2 / 3 : ℝ) * l ^ (((k + μ : ℕ) : ℝ) * (2 / 3 : ℝ)) * (2 * l ^ (N + A)) =
        c2 * l ^ (((k + μ : ℕ) : ℝ) * (2 / 3 : ℝ) + ((3 * (N + A) : ℕ) : ℝ) * (1 / 3 : ℝ)) := by
      rw [rpow_add hlp]
      have : l ^ (((3 * (N + A) : ℕ) : ℝ) * (1 / 3 : ℝ)) = l ^ (N + A) := by
        rw [← rpow_natCast l (N + A)]; congr 1; push_cast; ring
      rw [this]; simp only [c2]; ring
    have hexp := rpow_mix_le hl hmix
    have hc2 : 0 ≤ c2 := by positivity
    calc _ ≤ _ := this
      _ = _ := e
      _ ≤ c2 * l ^ E := mul_le_mul_of_nonneg_left hexp hc2
  have t3 : Xs ≤ 84 * l ^ E := hXs.trans (by linarith [pow_le_pow_of hl h3])
  have hsum := add_le_add (add_le_add t1 t2) t3
  have := mul_le_mul_of_nonneg_left hsum hK₀
  calc (incidences Q (Q ×ˢ D) : ℝ) ≤ _ := h
    _ ≤ 15 * l ^ E + K₀ * (c1 * l ^ E + c2 * l ^ E + 84 * l ^ E) := by
        simp only [Xs, B, NN] at this
        linarith
    _ = (15 + K₀ * (c1 + c2 + 84)) * l ^ E := by ring

end LeanAportes.Erdos1208.Sidon
