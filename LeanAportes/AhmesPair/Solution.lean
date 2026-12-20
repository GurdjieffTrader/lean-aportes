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

/-! The definition `IsRationalPairSequence` and the statement `erdos_265.variants.kovac_tao` are copied
verbatim from google-deepmind/formal-conjectures (commit eba4bb653),
FormalConjectures/ErdosProblems/265.lean, without the `@[category]` attribute.

* [KoTa24] V. Kovač and T. Tao, *On several irrationality problems for Ahmes series*. Acta Math.
  Hungar. 175 (2025), pp. 572--608. arXiv:2406.17593.
* [erdosproblems.com/265](https://www.erdosproblems.com/265) -/

open Filter
open scoped Topology

namespace Erdos265

/-- A strictly increasing sequence of positive integers for which both reciprocal series
converge to rational numbers. If the sequence begins with $1$, that term is retained in the
first series and omitted from the second, where its denominator would be zero.
Deleting this finite prefix changes the first sum by a rational number. -/
def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

end Erdos265

/-!
# Two rational Ahmes series with doubly exponential denominators

Kovač and Tao: there are a number `β > 1` and an increasing sequence of positive integers `a n` with
`a n ^ (1 / β ^ n) → ∞` such that the sums of `1 / a n` and of `1 / (a n - 1)` are both rational.

The terms come in pairs `m² + p`, `2 m² + q` with `|p|, |q| ≤ m`, where `m = 2 ^ e k` and the
exponents `e k` grow by a factor of at least `8 / 7`. Moving `p` and `q` changes the sums of `1 / a`
and `1 / (a (a - 1))` by about `(4 p + q) / (4 m⁴)` and `(8 p + q) / (4 m⁶)`. So any error of size
`m⁻³ / 16` in the first sum and `m⁻⁵ / 16` in the second can be reduced to `256 m⁻⁴` and `256 m⁻⁶`
(`step`), which is small enough for the next pair to correct it. Hence the pairs of sums fill a
rectangle, and the rectangle contains a rational point.
-/

namespace AhmesPair

open Filter Finset
open scoped Topology

/- ### One pair of terms -/

lemma first_diff {A n m : ℝ} (hm : 4 ≤ m) (hA : m ^ 2 ≤ A) (hn : |n| ≤ m) :
    |1 / A - 1 / (A + n) - n / A ^ 2| ≤ 2 * m ^ 2 / A ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hn
  have hA0 : 0 < A := by nlinarith
  have hD : A / 2 ≤ A + n := by nlinarith
  have hD0 : 0 < A + n := by linarith
  have h3 : 1 / A - 1 / (A + n) - n / A ^ 2 = -(n ^ 2 / (A ^ 2 * (A + n))) := by
    field_simp
    ring
  rw [h3, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : n ^ 2 ≤ m ^ 2 := sq_le_sq' h1 h2
  calc n ^ 2 * A ^ 3 ≤ m ^ 2 * A ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 2 * m ^ 2 * (A ^ 2 * (A / 2)) := by ring
    _ ≤ 2 * m ^ 2 * (A ^ 2 * (A + n)) := by gcongr

lemma second_diff {A n m : ℝ} (hm : 4 ≤ m) (hA : m ^ 2 ≤ A) (hn : |n| ≤ m) :
    |1 / (A * (A - 1)) - 1 / ((A + n) * (A + n - 1)) - 2 * n / A ^ 3| ≤ 160 * m ^ 2 / A ^ 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hn
  have hA4 : 4 * m ≤ A := by nlinarith
  have hA0 : 0 < A := by linarith
  have hd1 : A / 2 ≤ A - 1 := by linarith
  have hd2 : A / 2 ≤ A + n := by linarith
  have hd3 : A / 2 ≤ A + n - 1 := by linarith
  have p1 : 0 < A - 1 := by linarith
  have p2 : 0 < A + n := by linarith
  have p3 : 0 < A + n - 1 := by linarith
  set B : ℝ := (3 - 3 * n) * A ^ 2 + (-2 * n * (n - 1) + 2 * (2 * n - 1)) * A + 2 * n * (n - 1)
    with hB
  have h3 : 1 / (A * (A - 1)) - 1 / ((A + n) * (A + n - 1)) - 2 * n / A ^ 3 =
      n * B / (A ^ 3 * ((A - 1) * (A + n) * (A + n - 1))) := by
    rw [hB]
    field_simp
    ring
  have hB1 : |B| ≤ 20 * m * A ^ 2 := by
    have hn2 : |n * (n - 1)| ≤ 2 * m ^ 2 := by
      rw [abs_mul]
      have : |n - 1| ≤ 2 * m := abs_le.2 ⟨by linarith, by linarith⟩
      calc |n| * |n - 1| ≤ m * (2 * m) := by gcongr
        _ = _ := by ring
    obtain ⟨h4, h5⟩ := abs_le.1 hn2
    have c1 : |3 - 3 * n| ≤ 6 * m := abs_le.2 ⟨by linarith, by linarith⟩
    have c2 : |-2 * n * (n - 1) + 2 * (2 * n - 1)| ≤ 4 * A + 6 * m :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have c3 : |2 * n * (n - 1)| ≤ 4 * A := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have c4 : |B| ≤ 6 * m * A ^ 2 + (4 * A + 6 * m) * A + 4 * A := by
      rw [hB]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) c3)
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < A ^ 2)]
        gcongr
      · rw [abs_mul, abs_of_pos hA0]
        gcongr
    have c5 : 4 * A ^ 2 ≤ m * A ^ 2 := mul_le_mul_of_nonneg_right hm (by positivity)
    have c6 : m * A ≤ A ^ 2 := by nlinarith
    have c7 : A ≤ A ^ 2 := by nlinarith
    nlinarith
  have hD : A ^ 3 / 8 ≤ (A - 1) * (A + n) * (A + n - 1) := by
    calc A ^ 3 / 8 = A / 2 * (A / 2) * (A / 2) := by ring
      _ ≤ _ := by gcongr
  rw [h3, abs_div, abs_of_pos (by positivity : 0 < A ^ 3 * ((A - 1) * (A + n) * (A + n - 1))),
    abs_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc |n| * |B| * A ^ 4 ≤ m * (20 * m * A ^ 2) * A ^ 4 := by gcongr
    _ = 160 * m ^ 2 * (A ^ 3 * (A ^ 3 / 8)) := by ring
    _ ≤ _ := by gcongr

/-- A pair of terms corrects an error `(x, y)`. -/
lemma step {m x y : ℝ} (hm : 16 ≤ m) (hx : |x| ≤ 1 / (16 * m ^ 3)) (hy : |y| ≤ 1 / (16 * m ^ 5)) :
    ∃ p q : ℤ, |(p : ℝ)| ≤ m ∧ |(q : ℝ)| ≤ m ∧
      |x + (1 / m ^ 2 - 1 / (m ^ 2 + p)) + (1 / (2 * m ^ 2) - 1 / (2 * m ^ 2 + q))| ≤
        256 / m ^ 4 ∧
      |y + (1 / (m ^ 2 * (m ^ 2 - 1)) - 1 / ((m ^ 2 + p) * (m ^ 2 + p - 1))) +
        (1 / (2 * m ^ 2 * (2 * m ^ 2 - 1)) - 1 / ((2 * m ^ 2 + q) * (2 * m ^ 2 + q - 1)))| ≤
        256 / m ^ 6 := by
  have hm0 : 0 < m := by linarith
  set X : ℝ := -4 * m ^ 4 * x with hX
  set Y : ℝ := -4 * m ^ 6 * y with hY
  have hX1 : |X| ≤ m / 4 := by
    rw [hX, abs_mul, abs_of_neg (by nlinarith [pow_pos hm0 4] : -4 * m ^ 4 < 0)]
    calc -(-4 * m ^ 4) * |x| ≤ -(-4 * m ^ 4) * (1 / (16 * m ^ 3)) :=
          mul_le_mul_of_nonneg_left hx (by nlinarith [pow_pos hm0 4])
      _ = m / 4 := by
        field_simp
        ring
  have hY1 : |Y| ≤ m / 4 := by
    rw [hY, abs_mul, abs_of_neg (by nlinarith [pow_pos hm0 6] : -4 * m ^ 6 < 0)]
    calc -(-4 * m ^ 6) * |y| ≤ -(-4 * m ^ 6) * (1 / (16 * m ^ 5)) :=
          mul_le_mul_of_nonneg_left hy (by nlinarith [pow_pos hm0 6])
      _ = m / 4 := by
        field_simp
        ring
  obtain ⟨p, hp⟩ : ∃ p : ℤ, |(Y - X) / 4 - p| ≤ 1 / 2 := ⟨_, abs_sub_round _⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, |X - 4 * p - q| ≤ 1 / 2 := ⟨_, abs_sub_round _⟩
  rw [abs_le] at hX1 hY1 hp hq
  have hp1 : |(p : ℝ)| ≤ m := abs_le.2 ⟨by linarith, by linarith⟩
  have hq1 : |(q : ℝ)| ≤ m := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨p, q, hp1, hq1, ?_, ?_⟩
  · have h1 := first_diff (by linarith) le_rfl hp1
    have h2 := first_diff (A := 2 * m ^ 2) (by linarith) (by nlinarith) hq1
    have e1 : 2 * m ^ 2 / (m ^ 2) ^ 3 = 2 * (1 / m ^ 4) := by
      field_simp
    have e2 : 2 * m ^ 2 / (2 * m ^ 2) ^ 3 = 1 / 4 * (1 / m ^ 4) := by
      field_simp
      ring
    have e3 : x + (p / (m ^ 2) ^ 2 + q / (2 * m ^ 2) ^ 2) = (4 * p + q - X) / 4 * (1 / m ^ 4) := by
      rw [hX]
      field_simp
      ring
    have h3 : |(4 * p + q - X) / 4 * (1 / m ^ 4)| ≤ 1 * (1 / m ^ 4) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m ^ 4)]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    rw [← e3] at h3
    rw [e1] at h1
    rw [e2] at h2
    have h4 : 256 / m ^ 4 = 256 * (1 / m ^ 4) := by ring
    have h5 : 0 < 1 / m ^ 4 := by positivity
    rw [h4]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  · have h1 := second_diff (by linarith) le_rfl hp1
    have h2 := second_diff (A := 2 * m ^ 2) (by linarith) (by nlinarith) hq1
    have e1 : 160 * m ^ 2 / (m ^ 2) ^ 4 = 160 * (1 / m ^ 6) := by
      field_simp
    have e2 : 160 * m ^ 2 / (2 * m ^ 2) ^ 4 = 10 * (1 / m ^ 6) := by
      field_simp
      ring
    have e3 : y + (2 * p / (m ^ 2) ^ 3 + 2 * q / (2 * m ^ 2) ^ 3) =
        (8 * p + q - Y) / 4 * (1 / m ^ 6) := by
      rw [hY]
      field_simp
      ring
    have h3 : |(8 * p + q - Y) / 4 * (1 / m ^ 6)| ≤ 1 * (1 / m ^ 6) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m ^ 6)]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    rw [← e3] at h3
    rw [e1] at h1
    rw [e2] at h2
    have h4 : 256 / m ^ 6 = 256 * (1 / m ^ 6) := by ring
    have h5 : 0 < 1 / m ^ 6 := by positivity
    rw [h4]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith

/- ### The exponents -/

/-- The exponents of the sizes of the pairs. -/
def e : ℕ → ℕ
  | 0 => 72
  | k + 1 => e k + e k / 6

lemma e_ge (k : ℕ) : 72 ≤ e k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (Nat.le_add_right _ _)

lemma e_succ (k : ℕ) : e (k + 1) = e k + e k / 6 := rfl

lemma e_lt (k : ℕ) : e k + 1 ≤ e (k + 1) := by
  have := e_ge k
  rw [e_succ]
  omega

lemma e_ge_self (k : ℕ) : k ≤ e k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact (Nat.succ_le_succ ih).trans (e_lt k)

lemma e_growth (k : ℕ) : 2 * (8 / 7 : ℝ) ^ k ≤ e k := by
  induction k with
  | zero => norm_num [e]
  | succ k ih =>
    have h1 := e_ge k
    have h2 : 8 * e k ≤ 7 * e (k + 1) := by
      rw [e_succ]
      omega
    have h3 : (8 : ℝ) * e k ≤ 7 * e (k + 1) := by exact_mod_cast h2
    rw [pow_succ]
    linarith

/-- The size of the `k`-th pair. -/
noncomputable def m (k : ℕ) : ℝ := 2 ^ e k

lemma m_ge (k : ℕ) : 16 ≤ m k := by
  have h1 : (2 : ℝ) ^ 4 ≤ 2 ^ e k := pow_le_pow_right₀ one_le_two (by linarith [e_ge k])
  rw [m]
  linarith

lemma m_pos (k : ℕ) : 0 < m k := by linarith [m_ge k]

lemma m_succ (k : ℕ) : 2 * m k ≤ m (k + 1) := by
  have h1 : (2 : ℝ) ^ (e k + 1) ≤ 2 ^ e (k + 1) := pow_le_pow_right₀ one_le_two (e_lt k)
  rw [pow_succ] at h1
  rw [m, m]
  linarith

lemma next_first (k : ℕ) : 256 / m k ^ 4 ≤ 1 / (16 * m (k + 1) ^ 3) := by
  have h1 := m_pos k
  have h2 := m_pos (k + 1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (2 : ℝ) ^ (12 + e (k + 1) * 3) ≤ 2 ^ (e k * 4) :=
    pow_le_pow_right₀ one_le_two (by have := e_ge k; rw [e_succ]; omega)
  rw [pow_add, pow_mul, pow_mul] at h3
  rw [m, m]
  linarith

lemma next_second (k : ℕ) : 256 / m k ^ 6 ≤ 1 / (16 * m (k + 1) ^ 5) := by
  have h1 := m_pos k
  have h2 := m_pos (k + 1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (2 : ℝ) ^ (12 + e (k + 1) * 5) ≤ 2 ^ (e k * 6) :=
    pow_le_pow_right₀ one_le_two (by have := e_ge k; rw [e_succ]; omega)
  rw [pow_add, pow_mul, pow_mul] at h3
  rw [m, m]
  linarith

lemma inv_m_le (k : ℕ) : 1 / m k ≤ (1 / 2) ^ k := by
  have h1 : (2 : ℝ) ^ k ≤ 2 ^ e k := pow_le_pow_right₀ one_le_two (e_ge_self k)
  rw [one_div_pow, m]
  exact one_div_le_one_div_of_le (by positivity) h1

lemma summable_inv_m : Summable fun k => 1 / m k :=
  Summable.of_nonneg_of_le (fun k => (one_div_pos.2 (m_pos k)).le) inv_m_le summable_geometric_two

lemma tendsto_inv_m : Tendsto (fun k => 1 / m k) atTop (𝓝 0) := summable_inv_m.tendsto_atTop_zero

/- ### Summation in pairs -/

lemma hasSum_of_pairs {F s x : ℕ → ℝ} (h0 : Summable fun k => F (2 * k))
    (h1 : Summable fun k => F (2 * k + 1)) (hs : Summable s) (hx : Tendsto x atTop (𝓝 0))
    (hrec : ∀ k, x (k + 1) = x k + s k - (F (2 * k) + F (2 * k + 1))) :
    HasSum F (∑' k, s k + x 0) := by
  have h2 := h0.hasSum.even_add_odd h1.hasSum
  have h3 := (h0.hasSum.add h1.hasSum).tendsto_sum_nat
  have h4 : ∀ K, ∑ k ∈ range K, (F (2 * k) + F (2 * k + 1)) = ∑ k ∈ range K, s k + x 0 - x K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, sum_range_succ, ih, hrec]
      ring
  simp_rw [h4] at h3
  have h5 := (hs.hasSum.tendsto_sum_nat.add_const (x 0)).sub hx
  rw [sub_zero] at h5
  rwa [tendsto_nhds_unique h3 h5] at h2

/-- The sequence exists for every small initial error. -/
theorem exists_seq {x₀ y₀ : ℝ} (hx₀ : |x₀| ≤ 1 / (16 * m 0 ^ 3)) (hy₀ : |y₀| ≤ 1 / (16 * m 0 ^ 5)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, m (n / 2) ≤ a n) ∧
      HasSum (fun n => (1 : ℝ) / a n) (∑' k, (1 / m k ^ 2 + 1 / (2 * m k ^ 2)) + x₀) ∧
      HasSum (fun n => (1 : ℝ) / (a n * (a n - 1)))
        (∑' k, (1 / (m k ^ 2 * (m k ^ 2 - 1)) + 1 / (2 * m k ^ 2 * (2 * m k ^ 2 - 1))) + y₀) := by
  have hstep : ∀ m x y : ℝ, ∃ p q : ℤ, 16 ≤ m → |x| ≤ 1 / (16 * m ^ 3) → |y| ≤ 1 / (16 * m ^ 5) →
      |(p : ℝ)| ≤ m ∧ |(q : ℝ)| ≤ m ∧
      |x + (1 / m ^ 2 - 1 / (m ^ 2 + p)) + (1 / (2 * m ^ 2) - 1 / (2 * m ^ 2 + q))| ≤
        256 / m ^ 4 ∧
      |y + (1 / (m ^ 2 * (m ^ 2 - 1)) - 1 / ((m ^ 2 + p) * (m ^ 2 + p - 1))) +
        (1 / (2 * m ^ 2 * (2 * m ^ 2 - 1)) - 1 / ((2 * m ^ 2 + q) * (2 * m ^ 2 + q - 1)))| ≤
        256 / m ^ 6 := by
    intro m x y
    by_cases h : 16 ≤ m ∧ |x| ≤ 1 / (16 * m ^ 3) ∧ |y| ≤ 1 / (16 * m ^ 5)
    · obtain ⟨p, q, hpq⟩ := step h.1 h.2.1 h.2.2
      exact ⟨p, q, fun _ _ _ => hpq⟩
    · exact ⟨0, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose P Q hPQ using hstep
  let st : ℕ → ℝ × ℝ := fun k => Nat.rec (x₀, y₀) (fun k z =>
    (z.1 + (1 / m k ^ 2 - 1 / (m k ^ 2 + P (m k) z.1 z.2)) +
        (1 / (2 * m k ^ 2) - 1 / (2 * m k ^ 2 + Q (m k) z.1 z.2)),
      z.2 + (1 / (m k ^ 2 * (m k ^ 2 - 1)) -
          1 / ((m k ^ 2 + P (m k) z.1 z.2) * (m k ^ 2 + P (m k) z.1 z.2 - 1))) +
        (1 / (2 * m k ^ 2 * (2 * m k ^ 2 - 1)) -
          1 / ((2 * m k ^ 2 + Q (m k) z.1 z.2) * (2 * m k ^ 2 + Q (m k) z.1 z.2 - 1))))) k
  let p : ℕ → ℤ := fun k => P (m k) (st k).1 (st k).2
  let q : ℕ → ℤ := fun k => Q (m k) (st k).1 (st k).2
  have hst1 : ∀ k, (st (k + 1)).1 = (st k).1 + (1 / m k ^ 2 - 1 / (m k ^ 2 + p k)) +
      (1 / (2 * m k ^ 2) - 1 / (2 * m k ^ 2 + q k)) := fun k => rfl
  have hst2 : ∀ k, (st (k + 1)).2 = (st k).2 + (1 / (m k ^ 2 * (m k ^ 2 - 1)) -
        1 / ((m k ^ 2 + p k) * (m k ^ 2 + p k - 1))) +
      (1 / (2 * m k ^ 2 * (2 * m k ^ 2 - 1)) -
        1 / ((2 * m k ^ 2 + q k) * (2 * m k ^ 2 + q k - 1))) := fun k => rfl
  have hb : ∀ k, |(st k).1| ≤ 1 / (16 * m k ^ 3) ∧ |(st k).2| ≤ 1 / (16 * m k ^ 5) := by
    intro k
    induction k with
    | zero => exact ⟨hx₀, hy₀⟩
    | succ k ih =>
      have h := hPQ (m k) _ _ (m_ge k) ih.1 ih.2
      refine ⟨?_, ?_⟩
      · rw [hst1]
        exact h.2.2.1.trans (next_first k)
      · rw [hst2]
        exact h.2.2.2.trans (next_second k)
  have hp : ∀ k, |(p k : ℝ)| ≤ m k := fun k => (hPQ (m k) _ _ (m_ge k) (hb k).1 (hb k).2).1
  have hq : ∀ k, |(q k : ℝ)| ≤ m k := fun k => (hPQ (m k) _ _ (m_ge k) (hb k).1 (hb k).2).2.1
  let a : ℕ → ℕ := fun n => if n % 2 = 0 then ((2 ^ e (n / 2)) ^ 2 + p (n / 2)).toNat
    else (2 * (2 ^ e (n / 2)) ^ 2 + q (n / 2)).toNat
  have hmm : ∀ k, 16 * m k ≤ m k ^ 2 := fun k => by nlinarith [m_ge k]
  have ha0 : ∀ k, (a (2 * k) : ℝ) = m k ^ 2 + p k := by
    intro k
    have h1 : (2 * k) % 2 = 0 := by omega
    have h2 : 2 * k / 2 = k := by omega
    have h3 : (0 : ℤ) ≤ (2 ^ e k) ^ 2 + p k := by
      have h4 : (0 : ℝ) ≤ m k ^ 2 + p k := by linarith [(abs_le.1 (hp k)).1, hmm k, m_pos k]
      rw [m] at h4
      exact_mod_cast h4
    have h5 : ((a (2 * k) : ℕ) : ℤ) = (2 ^ e k) ^ 2 + p k := by
      simp only [a, h1, h2, ite_true]
      exact Int.toNat_of_nonneg h3
    have h6 := congrArg (Int.cast (R := ℝ)) h5
    push_cast at h6
    rw [m]
    exact h6
  have ha1 : ∀ k, (a (2 * k + 1) : ℝ) = 2 * m k ^ 2 + q k := by
    intro k
    have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : (0 : ℤ) ≤ 2 * (2 ^ e k) ^ 2 + q k := by
      have h4 : (0 : ℝ) ≤ 2 * m k ^ 2 + q k := by linarith [(abs_le.1 (hq k)).1, hmm k, m_pos k]
      rw [m] at h4
      exact_mod_cast h4
    have h5 : ((a (2 * k + 1) : ℕ) : ℤ) = 2 * (2 ^ e k) ^ 2 + q k := by
      simp only [a, h1, h2, ite_false]
      exact Int.toNat_of_nonneg h3
    have h6 := congrArg (Int.cast (R := ℝ)) h5
    push_cast at h6
    rw [m]
    exact h6
  have hlow : ∀ n, m (n / 2) ≤ a n := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [ha0, show 2 * k / 2 = k by omega]
      linarith [(abs_le.1 (hp k)).1, hmm k, m_pos k]
    · rw [ha1, show (2 * k + 1) / 2 = k by omega]
      linarith [(abs_le.1 (hq k)).1, hmm k, m_pos k]
  have hm1 : ∀ k, 0 < 1 / m k := fun k => one_div_pos.2 (m_pos k)
  -- every term of both series is at most `1 / m k`
  have hA : ∀ n, (1 : ℝ) / a n ≤ 1 / m (n / 2) := fun n =>
    one_div_le_one_div_of_le (m_pos _) (hlow n)
  have hB0 : ∀ n, (0 : ℝ) ≤ 1 / (a n * (a n - 1)) := fun n => by
    have h1 := (m_ge (n / 2)).trans (hlow n)
    have h2 : (0 : ℝ) < a n - 1 := by linarith
    positivity
  have hB : ∀ n, (1 : ℝ) / (a n * (a n - 1)) ≤ 1 / m (n / 2) := fun n => by
    have h1 := (m_ge (n / 2)).trans (hlow n)
    refine one_div_le_one_div_of_le (m_pos _) ((hlow n).trans ?_)
    nlinarith
  have d0 : ∀ k, 2 * k / 2 = k := fun k => by omega
  have d1 : ∀ k, (2 * k + 1) / 2 = k := fun k => by omega
  refine ⟨a, strictMono_nat_of_lt_succ fun n => ?_, hlow, ?_, ?_⟩
  · have h : (a n : ℝ) < a (n + 1) := by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [ha0, ha1]
        linarith [(abs_le.1 (hp k)).2, (abs_le.1 (hq k)).1, hmm k, m_pos k]
      · rw [ha1, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ha0]
        have h1 := m_succ k
        have h2 := m_ge k
        have h3 : 2 * m k * (2 * m k - 1) ≤ m (k + 1) * (m (k + 1) - 1) :=
          mul_le_mul h1 (by linarith) (by linarith) (m_pos _).le
        nlinarith [(abs_le.1 (hq k)).2, (abs_le.1 (hp (k + 1))).1, hmm k, m_pos k]
    exact_mod_cast h
  · refine hasSum_of_pairs (x := fun k => (st k).1) ?_ ?_ ?_ ?_ ?_
    · exact Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => by simpa only [d0] using hA (2 * k)) summable_inv_m
    · exact Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => by simpa only [d1] using hA (2 * k + 1)) summable_inv_m
    · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (summable_inv_m.mul_left 2)
      have h1 := m_pos k
      have h2 : 1 / m k ^ 2 ≤ 1 / m k :=
        one_div_le_one_div_of_le h1 (by linarith [hmm k])
      have h3 : 1 / (2 * m k ^ 2) ≤ 1 / m k :=
        one_div_le_one_div_of_le h1 (by linarith [hmm k])
      linarith
    · refine squeeze_zero_norm (fun k => ?_) tendsto_inv_m
      refine (hb k).1.trans (one_div_le_one_div_of_le (m_pos k) ?_)
      have h1 := m_ge k
      have h2 : m k ≤ m k ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [pow_pos (m_pos k) 3]
    · intro k
      simp only [hst1, ha0, ha1]
      ring
  · refine hasSum_of_pairs (x := fun k => (st k).2) ?_ ?_ ?_ ?_ ?_
    · exact Summable.of_nonneg_of_le (fun k => hB0 _)
        (fun k => by simpa only [d0] using hB (2 * k)) summable_inv_m
    · exact Summable.of_nonneg_of_le (fun k => hB0 _)
        (fun k => by simpa only [d1] using hB (2 * k + 1)) summable_inv_m
    · have h0 : ∀ k, 1 < m k ^ 2 := fun k => by linarith [hmm k, m_ge k]
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_inv_m.mul_left 2)
      · have h1 := h0 k
        have h2 : 0 < m k ^ 2 - 1 := by linarith
        have h3 : 0 < 2 * m k ^ 2 - 1 := by linarith
        positivity
      · have h1 := m_pos k
        have h4 := m_ge k
        have h5 := hmm k
        have h2 : 1 / (m k ^ 2 * (m k ^ 2 - 1)) ≤ 1 / m k :=
          one_div_le_one_div_of_le h1 (by nlinarith)
        have h3 : 1 / (2 * m k ^ 2 * (2 * m k ^ 2 - 1)) ≤ 1 / m k :=
          one_div_le_one_div_of_le h1 (by nlinarith)
        linarith
    · refine squeeze_zero_norm (fun k => ?_) tendsto_inv_m
      refine (hb k).2.trans (one_div_le_one_div_of_le (m_pos k) ?_)
      have h1 := m_ge k
      have h2 : m k ≤ m k ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [pow_pos (m_pos k) 5]
    · intro k
      simp only [hst2, ha0, ha1]
      ring

/-- A sequence with `a n` at least `m (n / 2)` grows doubly exponentially. -/
lemma growth {a : ℕ → ℕ} (ha : ∀ n, m (n / 2) ≤ a n) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (41 / 40 : ℝ) ^ n)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (42 / 41) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono (fun n => ?_) h1
  have hpos : (0 : ℝ) < a n := (m_pos _).trans_le (ha n)
  have h2 : (21 / 20 : ℝ) ^ n ≤ e (n / 2) := by
    refine le_trans ?_ (e_growth (n / 2))
    calc (21 / 20 : ℝ) ^ n ≤ (21 / 20) ^ (2 * (n / 2) + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 21 / 20 * ((21 / 20) ^ 2) ^ (n / 2) := by rw [pow_succ, pow_mul, mul_comm]
      _ ≤ 2 * (8 / 7) ^ (n / 2) := by
        gcongr <;> norm_num
  have h3 : (e (n / 2) : ℝ) / 2 ≤ Real.log (a n) := by
    have h4 := Real.log_le_log (m_pos _) (ha n)
    rw [m, Real.log_pow] at h4
    have h5 := Real.log_two_gt_d9
    have h6 : (0 : ℝ) ≤ e (n / 2) := Nat.cast_nonneg _
    nlinarith
  have h4 : (1 / 2 : ℝ) * (42 / 41) ^ n ≤ Real.log (a n) * (1 / (41 / 40 : ℝ) ^ n) := by
    have h5 : (42 / 41 : ℝ) ^ n = (21 / 20) ^ n * (1 / (41 / 40 : ℝ) ^ n) := by
      rw [mul_one_div, ← div_pow]
      norm_num
    rw [h5, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [Real.rpow_def_of_pos hpos]
  linarith [Real.add_one_le_exp (Real.log (a n) * (1 / (41 / 40 : ℝ) ^ n))]

/-- **Kovač and Tao.** Two Ahmes series with rational sums and doubly exponential denominators. -/
theorem kovac_tao :
    ∃ β : ℝ, 1 < β ∧ ∃ a : ℕ → ℕ, Erdos265.IsRationalPairSequence a ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (β ^ n))) atTop atTop := by
  have hm := m_pos 0
  set S := ∑' k, (1 / m k ^ 2 + 1 / (2 * m k ^ 2)) with hS
  set T := ∑' k, (1 / (m k ^ 2 * (m k ^ 2 - 1)) + 1 / (2 * m k ^ 2 * (2 * m k ^ 2 - 1))) with hT
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show S < S + 1 / (16 * m 0 ^ 3) by
    linarith [show 0 < 1 / (16 * m 0 ^ 3) by positivity])
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show T < T + 1 / (16 * m 0 ^ 5) by
    linarith [show 0 < 1 / (16 * m 0 ^ 5) by positivity])
  obtain ⟨a, ha, hlow, h1, h2⟩ := exists_seq (x₀ := q - S) (y₀ := r - T)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [← hS, add_sub_cancel] at h1
  rw [← hT, add_sub_cancel] at h2
  have h16 : ∀ n, (16 : ℝ) ≤ a n := fun n => (m_ge _).trans (hlow n)
  have hne : ∀ n, a n ≠ 1 := fun n h => by
    have := h16 n
    rw [h] at this
    norm_num at this
  refine ⟨41 / 40, by norm_num, a, ⟨ha, ?_, ⟨q, h1⟩, ⟨q + r, ?_⟩⟩, growth hlow⟩
  · have h3 : (1 : ℝ) ≤ a 0 := by linarith [h16 0]
    exact_mod_cast h3
  · have h3 : HasSum (fun n => (1 : ℝ) / ((a n : ℝ) - 1)) ((q + r : ℚ) : ℝ) := by
      rw [Rat.cast_add]
      refine (h1.add h2).congr_fun fun n => ?_
      have h4 := h16 n
      have h5 : (a n : ℝ) ≠ 0 := by linarith
      have h6 : (a n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    exact (Equiv.subtypeUnivEquiv hne).hasSum_iff.2 h3

end AhmesPair

namespace Erdos265

/-- Kovač and Tao [KoTa24] proved that such a sequence can grow doubly exponentially:
$a_n^{1/\beta^n}\to\infty$ for some $\beta>1$. -/
theorem erdos_265.variants.kovac_tao :
    ∃ β : ℝ, 1 < β ∧ ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (β ^ n))) atTop atTop := by
  exact AhmesPair.kovac_tao

end Erdos265

end
