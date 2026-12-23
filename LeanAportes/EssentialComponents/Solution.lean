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

/-! The definitions `IsLacunary` and `Set.IsEssentialComponent` and the statements `erdos_37` and
`erdos_37.variants.ruzsa_lower` are copied verbatim from google-deepmind/formal-conjectures (commit
0c764cae1), files FormalConjecturesForMathlib/NumberTheory/Lacunary.lean,
FormalConjecturesForMathlib/Combinatorics/Additive/EssentialComponent.lean and
FormalConjectures/ErdosProblems/37.lean, without the `@[category]` attributes.

* [Ru87] I. Z. Ruzsa, *Essential components*, Proc. London Math. Soc. (3) 54 (1987), pp. 38--56.
-/

open Filter
open scoped Pointwise

/-- Say a sequence is lacunary if there exists some $\lambda > 1$ such that
$a_{n+1}/a_n > \lambda$ for all sufficiently large $n$. -/
def IsLacunary (n : ℕ → ℕ) : Prop := ∃ c > (1 : ℝ), ∀ᶠ k in atTop, c * n k < n (k + 1)

/--
We say that $A\subset \mathbb{N}$ is an essential component if $d_s(A \oplus B)>d_s(B)$ for every
$B\subset \mathbb{N}$ with $0<d_s(B)<1$ where $d_s$ is the Schnirelmann density.
Here, the sumset is the appropriate one for Schnirelmann density, $A \oplus B = \{a+b \mid a \in A \cup \{0\}, b \in B \cup \{0\}\}$ (i.e. $(A \cup \{0\}) + (B \cup \{0\})$).
This avoids the trivial case where the sumset misses $1$ simply because neither $A$ nor $B$ contains $0$.
-/
def Set.IsEssentialComponent (A : Set ℕ) : Prop :=
  open scoped Classical in
  ∀ B : Set ℕ,
    let b := schnirelmannDensity B;
    0 < b → b < 1 → schnirelmannDensity ((A ∪ {0}) + (B ∪ {0})) > b

namespace Ruzsa

open Finset

/-- `P` has density `d` in every window of length at least `ℓ`, with relative error `ρ`. -/
def Unif (P : ℕ → Prop) (d ρ ℓ : ℝ) : Prop :=
  open scoped Classical in
  ∀ u v : ℕ, u ≤ v → ℓ ≤ (v : ℝ) - u →
    |(#{x ∈ Ico u v | P x} : ℝ) - d * ((v : ℝ) - u)| ≤ ρ * ((v : ℝ) - u)

/-- The number of `j ∈ [p, q)` of a given parity. -/
lemma card_parity (e : Prop) [Decidable e] (p q : ℕ) (h : p ≤ q) :
    |(#{j ∈ Ico p q | (Even j ↔ e)} : ℝ) - ((q : ℝ) - p) / 2| ≤ 1 / 2 := by
  have key : ∀ q, p ≤ q → (#{j ∈ Ico p q | (Even j ↔ e)} : ℕ) =
      if e then (q + 1) / 2 - (p + 1) / 2 else q / 2 - p / 2 := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      rw [Nat.Ico_succ_right_eq_insert_Ico hq, filter_insert]
      by_cases he : e <;> by_cases hj : Even q <;> simp only [he, hj, iff_true, iff_false,
        not_true_eq_false, ite_true, ite_false] at ih ⊢
      · rw [card_insert_of_notMem (by simp), ih]
        obtain ⟨r, rfl⟩ := hj; omega
      · rw [ih]; rw [Nat.not_even_iff_odd] at hj; obtain ⟨r, rfl⟩ := hj; omega
      · rw [ih]; obtain ⟨r, rfl⟩ := hj; omega
      · rw [card_insert_of_notMem (by simp), ih]
        rw [Nat.not_even_iff_odd] at hj; obtain ⟨r, rfl⟩ := hj; omega
  rw [key q h]
  split_ifs
  · have h1 : (p + 1) / 2 ≤ (q + 1) / 2 := by omega
    have h2 : 2 * ((q + 1) / 2 - (p + 1) / 2) ≤ q - p + 1 ∧ q - p ≤ 2 * ((q + 1) / 2 - (p + 1) / 2) + 1 := by omega
    obtain ⟨a, b⟩ := h2
    have a' : (2 : ℝ) * (((q + 1) / 2 - (p + 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) - p + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 a; push_cast [Nat.cast_sub h] at this; exact_mod_cast this
    have b' : (q : ℝ) - p ≤ (2 : ℝ) * (((q + 1) / 2 - (p + 1) / 2 : ℕ) : ℝ) + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 b; push_cast [Nat.cast_sub h] at this; exact_mod_cast this
    rw [abs_le]; constructor <;> linarith
  · have h2 : 2 * (q / 2 - p / 2) ≤ q - p + 1 ∧ q - p ≤ 2 * (q / 2 - p / 2) + 1 := by omega
    obtain ⟨a, b⟩ := h2
    have a' : (2 : ℝ) * ((q / 2 - p / 2 : ℕ) : ℝ) ≤ (q : ℝ) - p + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 a; push_cast [Nat.cast_sub h] at this; exact_mod_cast this
    have b' : (q : ℝ) - p ≤ (2 : ℝ) * ((q / 2 - p / 2 : ℕ) : ℝ) + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 b; push_cast [Nat.cast_sub h] at this; exact_mod_cast this
    rw [abs_le]; constructor <;> linarith

/-- The natural numbers with `⌊φ x⌋ = j` form the interval `[⌈j/φ⌉, ⌈(j+1)/φ⌉)`. -/
lemma floor_eq_iff {φ : ℝ} (hφ : 0 < φ) (j x : ℕ) :
    ⌊φ * x⌋₊ = j ↔ x ∈ Ico ⌈(j : ℝ) / φ⌉₊ ⌈((j + 1 : ℕ) : ℝ) / φ⌉₊ := by
  rw [Nat.floor_eq_iff (by positivity), mem_Ico, Nat.ceil_le, Nat.lt_ceil, div_le_iff₀ hφ, lt_div_iff₀ hφ]
  push_cast
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

/-- The count of `P` in the blocks of the given parity, without the two ends of the window. -/
lemma block_sum (P : ℕ → Prop) [DecidablePred P] {φ : ℝ} (hφ : 0 < φ) (e : Prop) [Decidable e] (p n : ℕ) (hn : p ≤ n) :
    #{x ∈ (Ico ⌈(p : ℝ) / φ⌉₊ ⌈(n : ℝ) / φ⌉₊ : Finset ℕ) | (Even ⌊φ * (x : ℕ)⌋₊ ↔ e) ∧ P x} =
      ∑ j ∈ Ico p n with (Even j ↔ e), #{x ∈ (Ico ⌈(j : ℝ) / φ⌉₊ ⌈((j + 1 : ℕ) : ℝ) / φ⌉₊ : Finset ℕ) | P x} := by
  have hbm : ∀ i j : ℕ, i ≤ j → ⌈(i : ℝ) / φ⌉₊ ≤ ⌈(j : ℝ) / φ⌉₊ := fun i j hij => Nat.ceil_mono (by gcongr)
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [← Ico_union_Ico_eq_Ico (hbm _ _ hn) (hbm _ _ (Nat.le_succ n)), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.Ico_succ_right_eq_insert_Ico hn, filter_insert]
    have h1 : {x ∈ (Ico ⌈(n : ℝ) / φ⌉₊ ⌈((n + 1 : ℕ) : ℝ) / φ⌉₊ : Finset ℕ) | (Even ⌊φ * (x : ℕ)⌋₊ ↔ e) ∧ P x} =
        if (Even n ↔ e) then {x ∈ (Ico ⌈(n : ℝ) / φ⌉₊ ⌈((n + 1 : ℕ) : ℝ) / φ⌉₊ : Finset ℕ) | P x} else ∅ := by
      ext x
      by_cases hx : x ∈ Ico ⌈(n : ℝ) / φ⌉₊ ⌈((n + 1 : ℕ) : ℝ) / φ⌉₊
      · have h2 := (floor_eq_iff hφ n x).2 hx
        rw [mem_filter, h2]
        split_ifs with h <;> simp [h]
      · rw [mem_filter]
        split_ifs with h
        · rw [mem_filter]; simp only [hx, false_and]
        · simp only [hx, false_and, notMem_empty]
    rw [h1]
    split_ifs with h
    · rw [sum_insert (by simp), add_comm]
    · simp

/-- The complete blocks inside the window `[u, v)`. -/
lemma block_ends {φ R : ℝ} (hφ : 0 < φ) (hR : 4 ≤ R) (u v : ℕ) (hw : R ≤ φ * ((v : ℝ) - u)) :
    ∃ p q : ℕ, p ≤ q ∧ u ≤ ⌈(p : ℝ) / φ⌉₊ ∧ ⌈(q : ℝ) / φ⌉₊ ≤ v ∧ (⌈(p : ℝ) / φ⌉₊ : ℝ) - u ≤ 1 / φ + 1 ∧
      (v : ℝ) - ⌈(q : ℝ) / φ⌉₊ ≤ 1 / φ ∧ |((q : ℝ) - p) - φ * ((v : ℝ) - u)| ≤ 2 := by
  have hp1 : φ * u ≤ ⌈φ * u⌉₊ := Nat.le_ceil _
  have hp2 : (⌈φ * u⌉₊ : ℝ) < φ * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq1 : (⌊φ * v⌋₊ : ℝ) ≤ φ * v := Nat.floor_le (by positivity)
  have hq2 : φ * v < ⌊φ * v⌋₊ + 1 := Nat.lt_floor_add_one _
  set p := ⌈φ * u⌉₊
  set q := ⌊φ * v⌋₊
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (p : ℝ) ≤ q := by linarith [mul_sub φ (v : ℝ) u]
    exact_mod_cast this
  · have : (u : ℝ) ≤ ⌈(p : ℝ) / φ⌉₊ := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [le_div_iff₀ hφ]; linarith
    exact_mod_cast this
  · refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hφ]; linarith
  · have h1 : (⌈(p : ℝ) / φ⌉₊ : ℝ) < p / φ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (p : ℝ) / φ ≤ u + 1 / φ := by
      rw [div_le_iff₀ hφ, add_mul, one_div, inv_mul_cancel₀ hφ.ne']; linarith
    linarith
  · have h1 : (q : ℝ) / φ ≤ ⌈(q : ℝ) / φ⌉₊ := Nat.le_ceil _
    have h2 : (v : ℝ) ≤ q / φ + 1 / φ := by
      rw [← add_div, le_div_iff₀ hφ]; linarith
    linarith
  · rw [abs_le]; constructor <;> linarith [mul_sub φ (v : ℝ) u]

/-- The arithmetic of the step. `T` is the length of a block and `n` the number of blocks counted. -/
lemma step_arith {d ρ φ R T w n s a1 a2 : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hR : 4 ≤ R) (hT : T * φ = 1) (hTR : R ≤ T) (hw : R ≤ φ * w) (hn : |n - φ * w / 2| ≤ 3 / 2)
    (hs : |s - n * (d * T)| ≤ n * (1 + ρ * (T + 1))) (h1 : 0 ≤ a1) (h1' : a1 ≤ T + 1) (h2 : 0 ≤ a2) (h2' : a2 ≤ T) :
    |a1 + s + a2 - d / 2 * w| ≤ (ρ + 8 / R) * w := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hT0 : 0 < T := by linarith
  have hwT : φ * w * T = w := by rw [mul_right_comm, mul_comm φ T, hT, one_mul]
  have hw0 : 0 < w := by rw [← hwT]; exact mul_pos (by linarith) hT0
  obtain ⟨hn1, hn2⟩ := abs_le.1 hn
  have hn3 : n ≤ φ * w := by linarith
  have hdT0 : 0 ≤ d * T := by positivity
  have hdT1 : d * T ≤ T := by calc d * T ≤ 1 * T := by gcongr
                                _ = T := one_mul T
  have hm : |n * (d * T) - d / 2 * w| ≤ 3 / 2 * T := by
    have : n * (d * T) - d / 2 * w = (n - φ * w / 2) * (d * T) := by
      calc n * (d * T) - d / 2 * w = n * (d * T) - d / 2 * (φ * w * T) := by rw [hwT]
        _ = _ := by ring
    rw [this, abs_mul, abs_of_nonneg hdT0]
    exact mul_le_mul hn hdT1 hdT0 (by norm_num)
  have hs2 : n * (1 + ρ * (T + 1)) ≤ 2 * (φ * w) + ρ * w := by
    have h1 : n * (1 + ρ * (T + 1)) ≤ φ * w * (1 + ρ * (T + 1)) := by gcongr
    have h2 : φ * w * (1 + ρ * (T + 1)) = φ * w + ρ * (φ * w * T) + ρ * (φ * w) := by ring
    rw [hwT] at h2
    have h3 : ρ * (φ * w) ≤ 1 * (φ * w) := mul_le_mul_of_nonneg_right hρ1 (by linarith)
    linarith
  have hf1 : φ * w ≤ w / R := by
    rw [le_div_iff₀ hR0]
    calc φ * w * R ≤ φ * w * T := mul_le_mul_of_nonneg_left hTR (by linarith)
      _ = w := hwT
  have hf2 : T ≤ w / R := by
    rw [le_div_iff₀ hR0]
    calc T * R ≤ T * (φ * w) := by gcongr
      _ = w := by rw [mul_comm, hwT]
  have hgoal : (ρ + 8 / R) * w = ρ * w + 8 * (w / R) := by ring
  rw [hgoal]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  rw [abs_le]
  constructor <;> linarith

open scoped Classical in
/-- A block contains `d / φ` elements of `P`, up to a small error. -/
lemma block_card {P : ℕ → Prop} {d ρ ℓ φ : ℝ} (hP : Unif P d ρ ℓ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hρ0 : 0 ≤ ρ) (hφ : 0 < φ) (hℓ : ℓ ≤ 1 / φ - 1) (j : ℕ) :
    |(#{x ∈ (Ico ⌈(j : ℝ) / φ⌉₊ ⌈((j + 1 : ℕ) : ℝ) / φ⌉₊ : Finset ℕ) | P x} : ℝ) - d * (1 / φ)| ≤ 1 + ρ * (1 / φ + 1) := by
  have h1 : (j : ℝ) / φ ≤ ⌈(j : ℝ) / φ⌉₊ := Nat.le_ceil _
  have h2 : (⌈(j : ℝ) / φ⌉₊ : ℝ) < j / φ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : ((j + 1 : ℕ) : ℝ) / φ ≤ ⌈((j + 1 : ℕ) : ℝ) / φ⌉₊ := Nat.le_ceil _
  have h4 : (⌈((j + 1 : ℕ) : ℝ) / φ⌉₊ : ℝ) < ((j + 1 : ℕ) : ℝ) / φ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h5 : ((j + 1 : ℕ) : ℝ) / φ = j / φ + 1 / φ := by push_cast; rw [add_div]
  have hle : ⌈(j : ℝ) / φ⌉₊ ≤ ⌈((j + 1 : ℕ) : ℝ) / φ⌉₊ := Nat.ceil_mono (by gcongr; simp)
  rw [h5] at h3 h4
  have h6 := hP _ _ hle (by rw [h5]; linarith)
  rw [h5] at h6
  set y : ℝ := (⌈(j : ℝ) / φ + 1 / φ⌉₊ : ℝ) - ⌈(j : ℝ) / φ⌉₊ with hy
  have hy1 : y ≤ 1 / φ + 1 := by linarith
  have hy2 : 1 / φ - 1 ≤ y := by linarith
  have e1 : ρ * y ≤ ρ * (1 / φ + 1) := by gcongr
  have e2 : d * y ≤ d * (1 / φ) + d := by nlinarith
  have e3 : d * (1 / φ) - d ≤ d * y := by nlinarith
  obtain ⟨a, b⟩ := abs_le.1 h6
  rw [h5]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- One step: adding a much slower frequency halves the density. -/
lemma Unif.step {P : ℕ → Prop} {d ρ ℓ φ R : ℝ} (hP : Unif P d ρ ℓ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hφ : 0 < φ) (hR : 4 ≤ R) (hφR : φ ≤ 1 / R) (hℓ : ℓ ≤ 1 / (2 * φ)) (e : Prop) :
    Unif (fun x => (Even ⌊φ * x⌋₊ ↔ e) ∧ P x) (d / 2) (ρ + 8 / R) (R / φ) := by
  classical
  intro u v huv hw
  have hR0 : (0 : ℝ) < R := by linarith
  have hTφ : 1 / φ * φ = 1 := by field_simp
  have hTR : R ≤ 1 / φ := by rw [le_div_iff₀ hφ]; rw [le_div_iff₀ hR0] at hφR; linarith
  have hφw : R ≤ φ * ((v : ℝ) - u) := by rwa [div_le_iff₀' hφ] at hw
  have hℓ' : ℓ ≤ 1 / φ - 1 := by
    have : 1 / (2 * φ) = 1 / φ / 2 := by field_simp
    rw [this] at hℓ; linarith
  obtain ⟨p, q, hpq, h1, h2, h3, h4, h5⟩ := block_ends hφ hR u v hφw
  have hbm : ⌈(p : ℝ) / φ⌉₊ ≤ ⌈(q : ℝ) / φ⌉₊ := Nat.ceil_mono (by gcongr)
  have hsplit : #{x ∈ Ico u v | (Even ⌊φ * (x : ℕ)⌋₊ ↔ e) ∧ P x} =
      #{x ∈ (Ico u ⌈(p : ℝ) / φ⌉₊ : Finset ℕ) | (Even ⌊φ * (x : ℕ)⌋₊ ↔ e) ∧ P x} +
        (∑ j ∈ Ico p q with (Even j ↔ e), #{x ∈ (Ico ⌈(j : ℝ) / φ⌉₊ ⌈((j + 1 : ℕ) : ℝ) / φ⌉₊ : Finset ℕ) | P x}) +
        #{x ∈ (Ico ⌈(q : ℝ) / φ⌉₊ v : Finset ℕ) | (Even ⌊φ * (x : ℕ)⌋₊ ↔ e) ∧ P x} := by
    rw [← block_sum P hφ e p q hpq, ← card_union_of_disjoint, ← filter_union, Ico_union_Ico_eq_Ico h1 hbm,
      ← card_union_of_disjoint, ← filter_union, Ico_union_Ico_eq_Ico (h1.trans hbm) h2]
    · exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
    · exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
  have hcard := card_parity e p q hpq
  have hsum : |((∑ j ∈ Ico p q with (Even j ↔ e), #{x ∈ (Ico ⌈(j : ℝ) / φ⌉₊ ⌈((j + 1 : ℕ) : ℝ) / φ⌉₊ : Finset ℕ) | P x} : ℕ) : ℝ) -
      #{j ∈ Ico p q | (Even j ↔ e)} * (d * (1 / φ))| ≤ #{j ∈ Ico p q | (Even j ↔ e)} * (1 + ρ * (1 / φ + 1)) := by
    push_cast
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j _ => by
      have := block_card hP hd0 hd1 hρ0 hφ hℓ' j
      push_cast at this; exact this
  have hE1 : (#{x ∈ (Ico u ⌈(p : ℝ) / φ⌉₊ : Finset ℕ) | (Even ⌊φ * (x : ℕ)⌋₊ ↔ e) ∧ P x} : ℝ) ≤ 1 / φ + 1 := by
    refine le_trans ?_ h3
    rw [← Nat.cast_sub h1, ← Nat.card_Ico]; exact_mod_cast card_filter_le _ _
  have hE2 : (#{x ∈ (Ico ⌈(q : ℝ) / φ⌉₊ v : Finset ℕ) | (Even ⌊φ * (x : ℕ)⌋₊ ↔ e) ∧ P x} : ℝ) ≤ 1 / φ := by
    refine le_trans ?_ h4
    rw [← Nat.cast_sub h2, ← Nat.card_Ico]; exact_mod_cast card_filter_le _ _
  have hres := step_arith hd0 hd1 hρ0 hρ1 hR hTφ hTR hφw (n := #{j ∈ Ico p q | (Even j ↔ e)})
    (by rw [abs_le] at hcard h5 ⊢; constructor <;> linarith [hcard.1, hcard.2, h5.1, h5.2])
    hsum (Nat.cast_nonneg _) hE1 (Nat.cast_nonneg _) hE2
  have hfin : |(#{x ∈ Ico u v | (Even ⌊φ * (x : ℕ)⌋₊ ↔ e) ∧ P x} : ℝ) - d / 2 * ((v : ℝ) - u)| ≤
      (ρ + 8 / R) * ((v : ℝ) - u) := by
    rw [hsplit]; push_cast at hres ⊢; exact hres
  convert hfin

open scoped Classical in
/-- The number of frequencies whose parity at `x` is even. -/
noncomputable def G (K : ℕ) (φ : ℕ → ℝ) (x : ℕ) : ℕ := #{k ∈ range K | Even ⌊φ k * x⌋₊}

/-- `x` has the pattern of parities `s` for the first `K` frequencies. -/
def Pat (K : ℕ) (φ : ℕ → ℝ) (s : ℕ → Prop) (x : ℕ) : Prop := ∀ k < K, (Even ⌊φ k * x⌋₊ ↔ s k)

lemma pat_succ (K : ℕ) (φ : ℕ → ℝ) (s : ℕ → Prop) (x : ℕ) :
    Pat (K + 1) φ s x ↔ (Even ⌊φ 0 * x⌋₊ ↔ s 0) ∧ Pat K (fun k => φ (k + 1)) (fun k => s (k + 1)) x := by
  constructor
  · intro h; exact ⟨h 0 (by omega), fun k hk => h (k + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => exact h0
    | succ k => exact h k (by omega)

lemma unif_pat {R : ℝ} (hR : 4 ≤ R) (K : ℕ) : ∀ (φ : ℕ → ℝ) (s : ℕ → Prop), 8 * K / R ≤ 1 → (∀ k, 0 < φ k) →
    (∀ k, 2 * R * φ k ≤ φ (k + 1)) → (∀ k < K, φ k ≤ 1 / R) →
    Unif (Pat K φ s) (1 / 2 ^ K) (8 * K / R) (R / φ 0) := by
  have hR0 : (0 : ℝ) < R := by linarith
  induction K with
  | zero =>
    intro φ s _ _ _ _ u v huv _
    have : ∀ x, Pat 0 φ s x := fun x k hk => absurd hk (by omega)
    simp [this, Nat.cast_sub huv]
  | succ K ih =>
    intro φ s hK h0 h1 h2
    have hK' : 8 * (K : ℝ) / R ≤ 1 := by
      refine le_trans ?_ hK; gcongr; simp
    have h3 := ih (fun k => φ (k + 1)) (fun k => s (k + 1)) hK' (fun k => h0 _) (fun k => h1 _)
      (fun k hk => h2 _ (by omega))
    have h4 := h3.step (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
      (by positivity) hK' (h0 0) hR (h2 0 (by omega)) ?_ (s 0)
    · have e1 : (1 : ℝ) / 2 ^ K / 2 = 1 / 2 ^ (K + 1) := by rw [pow_succ]; field_simp
      have e2 : 8 * (K : ℝ) / R + 8 / R = 8 * ((K + 1 : ℕ) : ℝ) / R := by push_cast; ring
      rw [e1, e2] at h4
      have e3 : Pat (K + 1) φ s = fun x : ℕ => (Even ⌊φ 0 * x⌋₊ ↔ s 0) ∧
          Pat K (fun k => φ (k + 1)) (fun k => s (k + 1)) x := by
        funext x; exact propext (pat_succ K φ s x)
      rw [e3]; exact h4
    · simp only [zero_add]
      rw [div_le_div_iff₀ (h0 1) (by have := h0 0; positivity)]
      have := h1 0; simp only [zero_add] at this; nlinarith

/-- The number of `x ∈ [1, n]` with at least `t` even parities. -/
lemma count_level {R : ℝ} (hR : 4 ≤ R) (K : ℕ) (φ : ℕ → ℝ) (hK : 8 * K / R ≤ 1) (h0 : ∀ k, 0 < φ k)
    (h1 : ∀ k, 2 * R * φ k ≤ φ (k + 1)) (h2 : ∀ k < K, φ k ≤ 1 / R) (n t : ℕ) (hn : R / φ 0 ≤ n) :
    |(#{x ∈ Ioc 0 n | t ≤ G K φ x} : ℝ) - #{s ∈ (range K).powerset | t ≤ #s} / 2 ^ K * n| ≤
      2 ^ K * (8 * K / R) * n := by
  classical
  have hI : Ioc 0 n = Ico 1 (n + 1) := by ext; simp only [mem_Ioc, mem_Ico]; omega
  have hcount : #{x ∈ Ioc 0 n | t ≤ G K φ x} =
      ∑ s ∈ (range K).powerset with t ≤ #s, #{x ∈ Ico 1 (n + 1) | Pat K φ (· ∈ s) x} := by
    have hmap : ∀ x ∈ {x ∈ Ioc 0 n | t ≤ G K φ x}, {k ∈ range K | Even ⌊φ k * x⌋₊} ∈
        {s ∈ (range K).powerset | t ≤ #s} := by
      intro x hx; simp only [mem_filter, mem_powerset] at hx ⊢
      exact ⟨filter_subset _ _, by have := hx.2; unfold G at this; convert this⟩
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun s hs => congrArg _ ?_
    simp only [mem_filter, mem_powerset] at hs
    ext x
    rw [hI]
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, rfl⟩
      exact ⟨a, fun k hk => by simp [hk]⟩
    · rintro ⟨a, b⟩
      have : {k ∈ range K | Even ⌊φ k * x⌋₊} = s := by
        ext k; simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨c, d⟩; exact (b k c).1 d
        · intro c; have := mem_range.1 (hs.1 c); exact ⟨this, (b k this).2 c⟩
      refine ⟨⟨a, ?_⟩, this⟩
      unfold G; convert hs.2
  rw [hcount]
  push_cast
  have h3 : ∀ s : Finset ℕ, |(#{x ∈ Ico 1 (n + 1) | Pat K φ (· ∈ s) x} : ℝ) - 1 / 2 ^ K * n| ≤ 8 * K / R * n := by
    intro s
    have := unif_pat hR K φ (· ∈ s) hK h0 h1 h2 1 (n + 1) (by omega) (by push_cast; linarith)
    push_cast at this
    simp only [add_sub_cancel_right] at this
    convert this
  have h4 : (#{s ∈ (range K).powerset | t ≤ #s} : ℝ) / 2 ^ K * n =
      ∑ s ∈ (range K).powerset with t ≤ #s, (1 / 2 ^ K * n : ℝ) := by
    rw [sum_const, nsmul_eq_mul]; ring
  rw [h4, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => h3 s).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  have hR0 : (0 : ℝ) < R := by linarith
  gcongr
  have : #{s ∈ (range K).powerset | t ≤ #s} ≤ 2 ^ K := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powerset, card_range]
  exact_mod_cast this

/-- Simultaneous Dirichlet approximation by even integers. -/
lemma dirichlet_even (H : Finset ℕ) (β : ℝ) (q : ℕ) (hq : 0 < q) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ q ^ #H ∧ ∀ a ∈ H, ∃ p : ℤ, |(t * β) * a - 2 * p| ≤ 2 / q := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℕ → (H → Fin q) := fun t a =>
    ⟨⌊Int.fract (t * β * (a : ℕ) / 2) * q⌋₊, by
      rw [Nat.floor_lt (by positivity)]
      calc Int.fract (t * β * (a : ℕ) / 2) * q < 1 * q := by gcongr; exact Int.fract_lt_one _
        _ = q := one_mul _⟩
  obtain ⟨x, hx, y, hy, hxy, hF⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (q ^ #H + 1)) (t := (univ : Finset (H → Fin q))) (f := F) (by simp) (by intro x _; simp)
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hxy.symm hF.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  refine ⟨y - x, by omega, by rw [mem_range] at hy; omega, fun a ha => ?_⟩
  have h1 : ⌊Int.fract (x * β * (a : ℕ) / 2) * q⌋₊ = ⌊Int.fract (y * β * (a : ℕ) / 2) * q⌋₊ := by
    have := congrFun hF ⟨a, ha⟩
    simpa [F] using congrArg Fin.val this
  set X := x * β * (a : ℕ) / 2 with hX
  set Y := y * β * (a : ℕ) / 2 with hY
  have x1 := Nat.floor_le (a := Int.fract X * q) (by positivity)
  have x2 := Nat.lt_floor_add_one (Int.fract X * q)
  have y1 := Nat.floor_le (a := Int.fract Y * q) (by positivity)
  have y2 := Nat.lt_floor_add_one (Int.fract Y * q)
  rw [h1] at x1 x2
  have h2 : |Int.fract Y - Int.fract X| ≤ 1 / q := by
    rw [abs_le, ← neg_div, div_le_iff₀ hq0, le_div_iff₀ hq0]
    constructor <;> linarith [sub_mul (Int.fract Y) (Int.fract X) (q : ℝ)]
  refine ⟨⌊Y⌋ - ⌊X⌋, ?_⟩
  have h3 : ((y - x : ℕ) : ℝ) * β * a - 2 * ((⌊Y⌋ - ⌊X⌋ : ℤ) : ℝ) = 2 * (Int.fract Y - Int.fract X) := by
    rw [Nat.cast_sub hlt.le, Int.fract, Int.fract]; push_cast; rw [hX, hY]; ring
  rw [h3, abs_mul, abs_two]
  calc 2 * |Int.fract Y - Int.fract X| ≤ 2 * (1 / q) := by gcongr
    _ = 2 / q := by ring

/-- The arithmetic of the exponents in the recursive step. -/
lemma expo_step {r Λ G h : ℕ} (hΛ : 3 * r + 3 ≤ Λ) (hG : 1 ≤ G) (hh : h ≤ Λ * (G + 1)) :
    r * h + (r + 1) + G ≤ Λ ^ 2 * G := by
  have h1 : r * h ≤ r * (Λ * (2 * G)) := by gcongr; exact hh.trans (by gcongr; omega)
  have h2 : (r + 1) + G ≤ (r + 2) * G := by nlinarith
  have h3 : (3 * r + 3) * Λ * G ≤ Λ ^ 2 * G := by rw [sq]; gcongr
  have h4 : (r + 2) * G ≤ (r + 3) * Λ * G := by
    gcongr
    nlinarith
  nlinarith

/-- The sequence of frequencies: well separated, not too large, and each one almost even at the elements of `A`
that are too large for the previous one. -/
lemma exists_freq (A : Finset ℕ) {M D q R r Λ : ℕ} (hM : 0 < M) (hD : 0 < D) (hMD : M ≤ D * 2 ^ (Λ + 1)) (hq : 0 < q)
    (hR : 0 < R) (hqr : R * q ≤ 2 ^ r) (hΛ : 3 * r + 3 ≤ Λ)
    (hA : ∀ L : ℕ, #{a ∈ A | M / 2 ^ L < a ∧ a ≤ M} ≤ Λ * (L + 1)) :
    ∃ φ : ℕ → ℝ, φ 0 = R / D ∧ (∀ k, 0 < φ k) ∧ (∀ k, 2 * R * φ k ≤ φ (k + 1)) ∧
      (∀ k, φ k ≤ 2 / q * 2 ^ (Λ ^ (2 * (k + 1))) / M) ∧
      ∀ k, ∀ a ∈ A, a ≤ M → 2 / q / φ k < a → ∃ p : ℤ, |φ (k + 1) * a - 2 * p| ≤ 2 / q := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hqr' : (R : ℝ) * q ≤ 2 ^ r := by exact_mod_cast hqr
  have hqr1 : (q : ℝ) ≤ 2 ^ r := by nlinarith
  have hqr2 : (R : ℝ) ≤ 2 ^ r := by nlinarith
  have hΛ1 : 1 ≤ Λ := by omega
  let Inv : ℕ → ℝ → Prop := fun k x => 0 < x ∧ x ≤ 2 / q * 2 ^ (Λ ^ (2 * (k + 1))) / M
  have h0 : Inv 0 (R / D) := by
    refine ⟨by positivity, ?_⟩
    have hMD' : (M : ℝ) ≤ D * 2 ^ (Λ + 1) := by exact_mod_cast hMD
    have he : r + (Λ + 1) ≤ Λ ^ (2 * (0 + 1)) + 1 := by
      have : Λ * (3 * r + 3) ≤ Λ ^ 2 := by rw [sq]; gcongr
      simp only [zero_add, mul_one]; nlinarith
    have h1 : (R : ℝ) * q * M ≤ 2 * 2 ^ (Λ ^ (2 * (0 + 1))) * D := by
      calc (R : ℝ) * q * M ≤ 2 ^ r * (D * 2 ^ (Λ + 1)) := by gcongr
        _ = 2 ^ (r + (Λ + 1)) * D := by rw [pow_add]; ring
        _ ≤ 2 ^ (Λ ^ (2 * (0 + 1)) + 1) * D := by gcongr; norm_num
        _ = _ := by rw [pow_succ]; ring
    rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ hD0 (by positivity)]
    calc (R : ℝ) * (q * M) = R * q * M := by ring
      _ ≤ _ := h1
  have hstep : ∀ k x, Inv k x → ∃ y, Inv (k + 1) y ∧ 2 * R * x ≤ y ∧
      ∀ a ∈ A, a ≤ M → 2 / q / x < a → ∃ p : ℤ, |y * a - 2 * p| ≤ 2 / q := by
    rintro k x ⟨hx0, hx1⟩
    set G := Λ ^ (2 * (k + 1)) with hG
    set H := {a ∈ A | a ≤ M ∧ (2 / q / x : ℝ) < a} with hH
    have hHc : #H ≤ Λ * (G + 1) := by
      refine (card_le_card ?_).trans (hA G)
      intro a ha
      simp only [hH, mem_filter] at ha ⊢
      refine ⟨ha.1, ?_, ha.2.1⟩
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have h1 : (2 / q : ℝ) < a * x := by have := ha.2.2; rwa [div_lt_iff₀ hx0] at this
      have ha0 : (0 : ℝ) < a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · rw [h] at h1; simp at h1; exact absurd h1 (not_lt.2 (by positivity))
        · exact_mod_cast h
      have h2 : (2 / q : ℝ) < a * (2 / q * 2 ^ G / M) := h1.trans_le (by gcongr)
      have h3 : (2 / q : ℝ) * M < 2 / q * (a * 2 ^ G) := by
        have := mul_lt_mul_of_pos_right h2 hM0
        have e : (a : ℝ) * (2 / q * 2 ^ G / M) * M = 2 / q * (a * 2 ^ G) := by field_simp
        rwa [e] at this
      have h4 : (M : ℝ) < a * 2 ^ G := lt_of_mul_lt_mul_left h3 (by positivity)
      exact_mod_cast h4
    obtain ⟨t, ht1, ht2, ht⟩ := dirichlet_even H (2 * R * x) q hq
    have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    have ht2' : (t : ℝ) ≤ 2 ^ (r * #H) := by
      calc (t : ℝ) ≤ (q : ℝ) ^ #H := by exact_mod_cast ht2
        _ ≤ (2 ^ r) ^ #H := by gcongr
        _ = _ := by rw [pow_mul]
    refine ⟨t * (2 * R * x), ⟨by positivity, ?_⟩, ?_, ?_⟩
    · have hG1 : 1 ≤ G := Nat.one_le_pow _ _ hΛ1
      have he := expo_step hΛ hG1 hHc
      have he' : Λ ^ (2 * (k + 1 + 1)) = Λ ^ 2 * G := by rw [hG, ← pow_add]; ring_nf
      rw [he']
      calc (t : ℝ) * (2 * R * x) ≤ 2 ^ (r * #H) * (2 * 2 ^ r * (2 / q * 2 ^ G / M)) := by gcongr
        _ = 2 / q * 2 ^ (r * #H + (r + 1) + G) / M := by rw [pow_add, pow_add, pow_succ]; ring
        _ ≤ _ := by gcongr; norm_num
    · nlinarith [show (0 : ℝ) < 2 * R * x by positivity]
    · intro a ha haM hax
      exact ht a (by simp only [hH, mem_filter]; exact ⟨ha, haM, hax⟩)
  choose! nxt hn1 hn2 hn3 using hstep
  let f : (k : ℕ) → {x : ℝ // Inv k x} := fun k =>
    Nat.rec ⟨R / D, h0⟩ (fun k x => ⟨nxt k x.1, hn1 k x.1 x.2⟩) k
  exact ⟨fun k => (f k).1, rfl, fun k => (f k).2.1, fun k => hn2 k (f k).1 (f k).2, fun k => (f k).2.2,
    fun k => hn3 k (f k).1 (f k).2⟩

lemma centralBinom_sq (n : ℕ) : (n.centralBinom) ^ 2 * (2 * n + 1) ≤ (4 ^ n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h1 : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1)) ≤ (n + 1) ^ 2 * (4 ^ (n + 1)) ^ 2 := by
      calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1))
          = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
        _ = 4 * (2 * n + 1) * (2 * n + 3) * (n.centralBinom ^ 2 * (2 * n + 1)) := by rw [h]; ring
        _ ≤ 4 * (2 * n + 1) * (2 * n + 3) * (4 ^ n) ^ 2 := by gcongr
        _ ≤ (16 * (n + 1) ^ 2) * (4 ^ n) ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)

/-- The mass of the two central levels tends to zero. -/
lemma exists_choose_small (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ 2 * ((2 * L + 1).choose L : ℝ) ≤ ε * 2 ^ (2 * L + 1) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (4 / ε ^ 2)
  refine ⟨L + 1, by omega, ?_⟩
  set n := L + 1 with hn
  have hc : 2 * (2 * n + 1).choose n = (n + 1).centralBinom := by
    have h1 := Nat.choose_succ_succ' (2 * n + 1) n
    rw [Nat.choose_symm_half] at h1
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, h1]; ring
  have h1 := centralBinom_sq (n + 1)
  have h1' : ((n + 1).centralBinom : ℝ) ^ 2 * (2 * (n + 1) + 1) ≤ (4 ^ (n + 1)) ^ 2 := by exact_mod_cast h1
  have h2 : (4 : ℝ) / ε ^ 2 ≤ 2 * (n + 1) + 1 := by rw [hn]; push_cast; nlinarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  have h3 : ((n + 1).centralBinom : ℝ) ^ 2 ≤ (ε * 2 ^ (2 * n + 1)) ^ 2 := by
    have h4 : ((n + 1).centralBinom : ℝ) ^ 2 * (4 / ε ^ 2) ≤ (4 ^ (n + 1)) ^ 2 :=
      le_trans (by gcongr) h1'
    have h5 : ((n + 1).centralBinom : ℝ) ^ 2 ≤ (4 ^ (n + 1)) ^ 2 * (ε ^ 2 / 4) := by
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ ε ^ 2 / 4 by positivity)
      have e : ((n + 1).centralBinom : ℝ) ^ 2 * (4 / ε ^ 2) * (ε ^ 2 / 4) = (n + 1).centralBinom ^ 2 := by
        field_simp
      rwa [e] at this
    refine h5.trans_eq ?_
    have : (4 : ℝ) ^ (n + 1) = 2 * 2 ^ (2 * n + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    rw [this]; ring
  have h6 := abs_le_of_sq_le_sq h3 (by positivity)
  have h7 : (2 : ℝ) * ((2 * n + 1).choose n : ℝ) = (n + 1).centralBinom := by exact_mod_cast hc
  rw [h7]; exact (le_abs_self _).trans h6

/-- The number of subsets of `range K` with at least `t` elements. -/
def W (K t : ℕ) : ℕ := #{s ∈ (range K).powerset | t ≤ #s}

lemma W_succ (K t : ℕ) : W K t = K.choose t + W K (t + 1) := by
  classical
  have h : {s ∈ (range K).powerset | t ≤ #s} =
      powersetCard t (range K) ∪ {s ∈ (range K).powerset | t + 1 ≤ #s} := by
    ext s; simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨a, b⟩; rcases Nat.eq_or_lt_of_le b with h | h
      · exact Or.inl ⟨a, h.symm⟩
      · exact Or.inr ⟨a, h⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨a, b.ge⟩
      · exact ⟨a, by omega⟩
  rw [W, h, card_union_of_disjoint, card_powersetCard, card_range, W]
  rw [disjoint_left]; intro s hs hs'
  simp only [mem_filter, mem_powersetCard] at hs hs'; omega

lemma W_half (L : ℕ) : W (2 * L + 1) (L + 1) = 4 ^ L := by
  classical
  have h1 : W (2 * L + 1) (L + 1) = #{s ∈ (range (2 * L + 1)).powerset | #s ≤ L} := by
    refine card_nbij' (fun s => range (2 * L + 1) \ s) (fun s => range (2 * L + 1) \ s) ?_ ?_ ?_ ?_
    · intro s hs; simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hs ⊢
      refine ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset hs.1, card_range]; omega
    · intro s hs; simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hs ⊢
      refine ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset hs.1, card_range]; omega
    · intro s hs; simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hs
      exact Finset.sdiff_sdiff_eq_self hs.1
    · intro s hs; simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hs
      exact Finset.sdiff_sdiff_eq_self hs.1
  have h2 : W (2 * L + 1) (L + 1) + #{s ∈ (range (2 * L + 1)).powerset | #s ≤ L} = 2 ^ (2 * L + 1) := by
    have := card_filter_add_card_filter_not (s := (range (2 * L + 1)).powerset) (fun s => L + 1 ≤ #s)
    rw [card_powerset, card_range] at this
    rw [← this, W]; congr 2; ext s; simp only [mem_filter]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  have h3 : 2 ^ (2 * L + 1) = 2 * 4 ^ L := by rw [pow_succ, pow_mul]; ring
  omega

/-- A scale `M = N / 2 ^ i` such that `A` has at most `Λ (L + 1)` elements in `(M / 2 ^ L, M]` for all `L`. -/
lemma exists_scale (A : Finset ℕ) (N Λ J : ℕ) (hΛ : 0 < Λ) (h : #{a ∈ A | 1 ≤ a ∧ a ≤ N} < Λ * J) :
    ∃ i < J, ∀ L : ℕ, #{a ∈ A | N / 2 ^ i / 2 ^ L < a ∧ a ≤ N / 2 ^ i} ≤ Λ * (L + 1) := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ s ≤ J, ∃ i, s ≤ i ∧ Λ * i ≤ #{a ∈ A | N / 2 ^ i < a ∧ a ≤ N} := by
    intro s
    induction s with
    | zero => intro _; exact ⟨0, le_rfl, by simp⟩
    | succ s ih =>
      intro hs
      obtain ⟨i, hi, hc⟩ := ih (by omega)
      by_cases his : s + 1 ≤ i
      · exact ⟨i, his, hc⟩
      obtain ⟨L, hL⟩ := hcon i (by omega)
      have hL1 : 1 ≤ L := by
        by_contra h0
        have : L = 0 := by omega
        subst this
        have : {a ∈ A | N / 2 ^ i / 2 ^ 0 < a ∧ a ≤ N / 2 ^ i} = ∅ := by
          ext a; simp only [mem_filter, pow_zero, Nat.div_one, notMem_empty, iff_false]; omega
        rw [this] at hL; simp at hL
      refine ⟨i + L, by omega, ?_⟩
      have hsub : {a ∈ A | N / 2 ^ i / 2 ^ L < a ∧ a ≤ N / 2 ^ i} ∪ {a ∈ A | N / 2 ^ i < a ∧ a ≤ N} ⊆
          {a ∈ A | N / 2 ^ (i + L) < a ∧ a ≤ N} := by
        intro a
        simp only [mem_union, mem_filter, pow_add, ← Nat.div_div_eq_div_mul]
        have h1 : N / 2 ^ i ≤ N := Nat.div_le_self _ _
        have h2 : N / 2 ^ i / 2 ^ L ≤ N / 2 ^ i := Nat.div_le_self _ _
        rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> exact ⟨a, by omega, by omega⟩
      refine le_trans ?_ (card_le_card hsub)
      rw [card_union_of_disjoint]
      · have : Λ * (i + L) = Λ * i + Λ * L := by ring
        have : Λ * (L + 1) = Λ * L + Λ := by ring
        omega
      · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega
  obtain ⟨i, hi, hc⟩ := key J le_rfl
  have h1 : #{a ∈ A | N / 2 ^ i < a ∧ a ≤ N} ≤ #{a ∈ A | 1 ≤ a ∧ a ≤ N} := by
    refine card_le_card fun a => ?_
    simp only [mem_filter]; rintro ⟨a, b, c⟩; exact ⟨a, Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by rintro rfl; simp at b)), c⟩
  have : Λ * J ≤ Λ * i := by gcongr
  omega

/-- A set of natural numbers inside `[α, α + ℓ)` has at most `ℓ + 1` elements. -/
lemma card_le_of_window (S : Finset ℕ) {α ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ x ∈ S, α ≤ x ∧ (x : ℝ) < α + ℓ) :
    (#S : ℝ) ≤ ℓ + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp; linarith
  have hsub : S ⊆ Icc (S.min' hS) (S.max' hS) := fun x hx => mem_Icc.2 ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  have h1 := (h _ (min'_mem S hS)).1
  have h2 := (h _ (max'_mem S hS)).2
  have h3 : #S ≤ S.max' hS + 1 - S.min' hS := (card_le_card hsub).trans_eq (Nat.card_Icc _ _)
  have h4 : S.min' hS ≤ S.max' hS := min'_le _ _ (max'_mem S hS)
  have h5 : (#S : ℝ) ≤ (S.max' hS : ℝ) + 1 - S.min' hS := by
    have := (Nat.cast_le (α := ℝ)).2 h3
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
  linarith

/-- `x` is close to an end of a block of the frequency `φ`. -/
def Near (φ η : ℝ) (x : ℕ) : Prop := Int.fract (φ * x) < η ∨ 1 - η ≤ Int.fract (φ * x)

/-- The `x ≤ M` such that `φ x ∈ [α, α + η)`. -/
noncomputable def slab (φ α η : ℝ) (M : ℕ) : Finset ℕ :=
  open scoped Classical in {x ∈ Ioc 0 M | α ≤ φ * ((x : ℕ) : ℝ) ∧ φ * ((x : ℕ) : ℝ) < α + η}

lemma mem_slab {φ α η : ℝ} {M x : ℕ} :
    x ∈ slab φ α η M ↔ (0 < x ∧ x ≤ M) ∧ α ≤ φ * (x : ℝ) ∧ φ * (x : ℝ) < α + η := by
  simp only [slab, mem_filter, mem_Ioc]

lemma card_slab {φ η : ℝ} (hφ : 0 < φ) (hη0 : 0 ≤ η) (α : ℝ) (M : ℕ) : (#(slab φ α η M) : ℝ) ≤ η / φ + 1 := by
  refine card_le_of_window _ (α := α / φ) (by positivity) fun x hx => ?_
  obtain ⟨_, h1, h2⟩ := mem_slab.1 hx
  rw [← add_div, div_le_iff₀ hφ, lt_div_iff₀ hφ]
  constructor <;> linarith

lemma near_mem_slab {φ η : ℝ} (hφ : 0 < φ) {M x : ℕ} (hx0 : 0 < x) (hxM : x ≤ M) (h : Near φ η x) :
    ∃ j ∈ range (⌊φ * (M : ℝ)⌋₊ + 1), x ∈ slab φ j η M ∪ slab φ (j + 1 - η) η M := by
  have hp : 0 ≤ φ * (x : ℝ) := by positivity
  have hf : Int.fract (φ * (x : ℝ)) = φ * x - ⌊φ * (x : ℝ)⌋₊ := by
    rw [Int.fract, ← natCast_floor_eq_intCast_floor hp]
  have h1 := Nat.floor_le hp
  have h2 := Nat.lt_floor_add_one (φ * (x : ℝ))
  have hxM' : (x : ℝ) ≤ M := by exact_mod_cast hxM
  refine ⟨⌊φ * (x : ℝ)⌋₊, mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr))), ?_⟩
  rw [mem_union, mem_slab, mem_slab]
  rcases h with h | h <;> rw [hf] at h
  · exact Or.inl ⟨⟨hx0, hxM⟩, h1, by linarith⟩
  · exact Or.inr ⟨⟨hx0, hxM⟩, by linarith, by linarith⟩

open scoped Classical in
lemma card_near_aux {φ η : ℝ} (hφ : 0 < φ) (hη0 : 0 ≤ η) (M : ℕ) :
    (#{x ∈ Ioc 0 M | Near φ η x} : ℝ) ≤ (φ * M + 1) * (2 * (η / φ + 1)) := by
  set J := range (⌊φ * (M : ℝ)⌋₊ + 1) with hJ
  have hsub : {x ∈ Ioc 0 M | Near φ η x} ⊆ J.biUnion fun j => slab φ j η M ∪ slab φ (j + 1 - η) η M := by
    intro x hx
    rw [mem_filter, mem_Ioc] at hx
    exact mem_biUnion.2 (near_mem_slab hφ hx.1.1 hx.1.2 hx.2)
  have hone : ∀ j ∈ J, (#(slab φ j η M ∪ slab φ (j + 1 - η) η M) : ℝ) ≤ 2 * (η / φ + 1) := by
    intro j _
    have a1 := card_slab hφ hη0 j M
    have a2 := card_slab hφ hη0 (j + 1 - η) M
    have a3 : (#(slab φ j η M ∪ slab φ (j + 1 - η) η M) : ℝ) ≤ #(slab φ j η M) + #(slab φ (j + 1 - η) η M) := by
      exact_mod_cast card_union_le _ _
    linarith
  have h2 : (#J : ℝ) ≤ φ * M + 1 := by
    rw [hJ, card_range]; push_cast
    linarith [Nat.floor_le (show 0 ≤ φ * (M : ℝ) by positivity)]
  calc (#{x ∈ Ioc 0 M | Near φ η x} : ℝ) ≤ ∑ j ∈ J, (#(slab φ j η M ∪ slab φ (j + 1 - η) η M) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ j ∈ J, 2 * (η / φ + 1) := sum_le_sum hone
    _ = #J * (2 * (η / φ + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

open scoped Classical in
lemma card_near {φ η R : ℝ} (hφ : 0 < φ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hR : 1 ≤ R) (hφR : φ ≤ 1 / R) (M : ℕ)
    (hM : R / φ ≤ M) : (#{x ∈ Ioc 0 M | Near φ η x} : ℝ) ≤ (2 * η + 8 / R) * M := by
  have hR0 : (0 : ℝ) < R := by linarith
  refine (card_near_aux hφ hη0 M).trans ?_
  have hM0 : (0 : ℝ) ≤ M := by positivity
  set t := 1 / φ with ht
  have htφ : φ * t = 1 := by rw [ht]; field_simp
  have e1 : η / φ = η * t := by rw [ht]; ring
  have h3 : t ≤ M / R := by
    rw [le_div_iff₀ hR0]
    calc t * R = R / φ := by rw [ht]; ring
      _ ≤ M := hM
  have h4 : φ * M ≤ M / R := by
    calc φ * M ≤ 1 / R * M := by gcongr
      _ = M / R := by ring
  have h5 : 1 ≤ t := by
    rw [ht, le_div_iff₀ hφ, one_mul]; refine hφR.trans ?_; rw [div_le_one hR0]; exact hR
  have h6 : 0 ≤ M / R := by positivity
  have h7 : η * t ≤ t := mul_le_of_le_one_left (by linarith) hη1
  have e2 : (φ * M + 1) * (2 * (η / φ + 1)) = 2 * η * M * (φ * t) + 2 * (φ * M) + 2 * (η * t) + 2 := by rw [e1]; ring
  have e3 : (2 * η + 8 / R) * M = 2 * η * M + 8 * (M / R) := by ring
  rw [e2, e3, htφ]
  linarith

/-- Away from the ends of the blocks, if `φ a` is almost an even integer then subtracting `a` keeps the parity. -/
lemma parity_shift {φ η : ℝ} (hφ : 0 < φ) {a s : ℕ} (p : ℤ) (hp : |φ * a - 2 * p| ≤ η)
    (hx : ¬ Near φ η (a + s)) : (Even ⌊φ * (a + s : ℕ)⌋₊ ↔ Even ⌊φ * s⌋₊) := by
  simp only [Near, not_or, not_lt, not_le] at hx
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have hfl : ⌊φ * (s : ℝ)⌋ = ⌊φ * ((a + s : ℕ) : ℝ)⌋ - 2 * p := by
    rw [Int.floor_eq_iff]
    have h3 := Int.floor_add_fract (φ * ((a + s : ℕ) : ℝ))
    have h4 : φ * ((a + s : ℕ) : ℝ) = φ * a + φ * s := by push_cast; ring
    push_cast at h3 h4 h1 h2 ⊢
    constructor <;> linarith
  have e1 : Even ⌊φ * ((a + s : ℕ) : ℝ)⌋₊ ↔ Even ⌊φ * ((a + s : ℕ) : ℝ)⌋ := by
    rw [← Int.natCast_floor_eq_floor (show 0 ≤ φ * ((a + s : ℕ) : ℝ) by positivity)]
    simp
  have e2 : Even ⌊φ * (s : ℝ)⌋₊ ↔ Even ⌊φ * (s : ℝ)⌋ := by
    rw [← Int.natCast_floor_eq_floor (show 0 ≤ φ * (s : ℝ) by positivity)]
    simp
  rw [e1, e2, hfl, Int.even_sub]
  simp

/-- If at most one frequency is bad for `a` and `a + s` is away from the ends, then `G` drops by at most one. -/
lemma G_shift {K : ℕ} {φ : ℕ → ℝ} {η : ℝ} (hφ : ∀ k, 0 < φ k) {a s : ℕ}
    (hbad : ∀ k < K, ∀ k' < K, (¬ ∃ p : ℤ, |φ k * a - 2 * p| ≤ η) → (¬ ∃ p : ℤ, |φ k' * a - 2 * p| ≤ η) → k = k')
    (hx : ∀ k < K, ¬ Near (φ k) η (a + s)) : G K φ s ≤ G K φ (a + s) + 1 := by
  classical
  unfold G
  set B := {k ∈ range K | ¬ ∃ p : ℤ, |φ k * a - 2 * p| ≤ η} with hB
  have hB1 : #B ≤ 1 := by
    rw [card_le_one]; intro k hk k' hk'
    simp only [hB, mem_filter, mem_range] at hk hk'
    exact hbad k hk.1 k' hk'.1 hk.2 hk'.2
  have hsub : {k ∈ range K | Even ⌊φ k * s⌋₊} ⊆ {k ∈ range K | Even ⌊φ k * (a + s : ℕ)⌋₊} ∪ B := by
    intro k hk
    simp only [mem_filter, mem_range, mem_union, hB] at hk ⊢
    by_cases h : ∃ p : ℤ, |φ k * a - 2 * p| ≤ η
    · obtain ⟨p, hp⟩ := h
      exact Or.inl ⟨hk.1, (parity_shift (hφ k) p hp (hx k hk.1)).2 hk.2⟩
    · exact Or.inr ⟨hk.1, h⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  convert this.trans (Nat.add_le_add_left hB1 _)

/-- The constants that depend only on `ε`. -/
lemma exists_params (ε : ℝ) (hε : 0 < ε) : ∃ L R q : ℕ, 1 ≤ L ∧ 4 ≤ R ∧ 2 ≤ q ∧
    2 * ((2 * L + 1).choose L : ℝ) ≤ ε / 8 * 2 ^ (2 * L + 1) ∧ 8 * ((2 * L + 1 : ℕ) : ℝ) / R ≤ 1 ∧
    2 ^ (2 * L + 1) * (8 * ((2 * L + 1 : ℕ) : ℝ) / R) ≤ 1 / (2 * 2 ^ (2 * L + 1)) ∧
    2 ^ (2 * L + 1) * (8 * ((2 * L + 1 : ℕ) : ℝ) / R) ≤ ε / 8 ∧
    ((2 * L + 1 : ℕ) : ℝ) * (2 * (2 / q) + 8 / R) ≤ ε / 4 := by
  obtain ⟨L, hL1, hL⟩ := exists_choose_small (ε / 8) (by positivity)
  set K := 2 * L + 1 with hK
  obtain ⟨R, hR⟩ := exists_nat_ge (4 + 16 * (K : ℝ) * (2 ^ K * 2 ^ K) + 64 * K * 2 ^ K / ε)
  obtain ⟨q, hq⟩ := exists_nat_ge (2 + 32 * (K : ℝ) / ε)
  have hP : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have p1 : 0 ≤ 16 * (K : ℝ) * (2 ^ K * 2 ^ K) := by positivity
  have p2 : 0 ≤ 64 * (K : ℝ) * 2 ^ K / ε := by positivity
  have p3 : 0 ≤ 32 * (K : ℝ) / ε := by positivity
  have hR4 : (4 : ℝ) ≤ R := by linarith
  have hq2 : (2 : ℝ) ≤ q := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have r1 : 16 * (K : ℝ) * (2 ^ K * 2 ^ K) ≤ R := by linarith
  have r2 : 64 * (K : ℝ) * 2 ^ K ≤ ε * R := by
    have : 64 * (K : ℝ) * 2 ^ K / ε ≤ R := by linarith
    rwa [div_le_iff₀' hε] at this
  have r3 : 32 * (K : ℝ) ≤ ε * q := by
    have : 32 * (K : ℝ) / ε ≤ q := by linarith
    rwa [div_le_iff₀' hε] at this
  have r4 : (K : ℝ) ≤ K * 2 ^ K := le_mul_of_one_le_right hK0 hP
  have r5 : (K : ℝ) * 2 ^ K ≤ K * (2 ^ K * 2 ^ K) := by
    gcongr; exact le_mul_of_one_le_right (by positivity) hP
  refine ⟨L, R, q, hL1, by exact_mod_cast hR4, by exact_mod_cast hq2, hL, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one hR0]; linarith
  · rw [← mul_div_assoc, div_le_div_iff₀ hR0 (by positivity)]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ hR0]; linarith
  · have h1 : (K : ℝ) * (2 / q) ≤ ε / 16 := by
      rw [← mul_div_assoc, div_le_iff₀ hq0]; linarith
    have h2 : (K : ℝ) * (8 / R) ≤ ε / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hR0]; linarith
    linarith

/-- A condition that holds for every large `Λ`. -/
lemma exists_threshold (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ Λ₀ : ℕ, n ≤ Λ₀ ∧ ∀ Λ ≥ Λ₀, (2 + 2 * (Λ : ℝ) * (Λ + 1)) ≤ ε / 4 * 2 ^ Λ := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)).eventually_le_const
    (show (0 : ℝ) < ε / 24 by positivity)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max a n) 1, (le_max_right _ _).trans (le_max_left _ _), fun Λ hΛ => ?_⟩
  have h1 := ha Λ (((le_max_left _ _).trans (le_max_left _ _)).trans hΛ)
  have h2 : (1 : ℝ) ≤ Λ := by exact_mod_cast (le_max_right _ _).trans hΛ
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

/-- For each `a ≤ M` in `A` there is at most one bad frequency. -/
lemma bad_unique {A : Finset ℕ} {M : ℕ} {φ : ℕ → ℝ} {η : ℝ} (h0 : ∀ k, 0 < φ k) (hη : 0 ≤ η)
    (hmono : Monotone φ)
    (h : ∀ k, ∀ a ∈ A, a ≤ M → η / φ k < a → ∃ p : ℤ, |φ (k + 1) * a - 2 * p| ≤ η) {a : ℕ} (ha : a = 0 ∨ a ∈ A)
    (haM : a ≤ M) (k k' : ℕ) (hk : ¬ ∃ p : ℤ, |φ k * a - 2 * p| ≤ η) (hk' : ¬ ∃ p : ℤ, |φ k' * a - 2 * p| ≤ η) :
    k = k' := by
  wlog hlt : k < k' generalizing k k'
  · rcases eq_or_lt_of_le (not_lt.1 hlt) with h1 | h1
    · exact h1.symm
    · exact (this k' k hk' hk h1).symm
  exfalso
  rcases ha with rfl | ha
  · exact hk ⟨0, by simpa using hη⟩
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
  have h1 : (a : ℝ) ≤ η / φ j := by
    by_contra h2; exact hk' (h j a ha haM (not_le.1 h2))
  refine hk ⟨0, ?_⟩
  have h2 : φ k * a ≤ η := by
    rw [le_div_iff₀ (h0 j)] at h1
    calc φ k * a ≤ φ j * a := by gcongr; exact hmono (by omega)
      _ ≤ η := by linarith
  have h3 : 0 ≤ φ k * a := mul_nonneg (h0 k).le (by positivity)
  rw [Int.cast_zero, mul_zero, sub_zero, abs_of_nonneg h3]; exact h2

open scoped Classical in
/-- The sumset is covered by four pieces. -/
lemma sumset_card {A : Finset ℕ} {M D m K L : ℕ} {φ : ℕ → ℝ} {η R : ℝ} (hφ : ∀ k, 0 < φ k) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hR : 1 ≤ R) (hsmall : ∀ k < K, φ k ≤ 1 / R) (hlarge : ∀ k < K, R / φ k ≤ M) (hL : 1 ≤ L) (hmD : m ≤ D)
    (hbad : ∀ a, (a = 0 ∨ a ∈ A) → a ≤ M → ∀ k < K, ∀ k' < K, (¬ ∃ p : ℤ, |φ k * a - 2 * p| ≤ η) →
      (¬ ∃ p : ℤ, |φ k' * a - 2 * p| ≤ η) → k = k') :
    (#{x ∈ Ioc 0 M | ∃ a s, (a = 0 ∨ a ∈ A) ∧ (s ≤ m ∨ s ∈ {y ∈ Ioc m M | y ≤ D ∨ L ≤ G K φ y}) ∧ x = a + s} : ℝ) ≤
      2 * D + #{a ∈ A | D < a ∧ a ≤ M} * (D + 1) + K * ((2 * η + 8 / R) * M) + #{x ∈ Ioc 0 M | L - 1 ≤ G K φ x} := by
  set X := {x ∈ Ioc 0 M | ∃ a s, (a = 0 ∨ a ∈ A) ∧ (s ≤ m ∨ s ∈ {y ∈ Ioc m M | y ≤ D ∨ L ≤ G K φ y}) ∧ x = a + s}
  have hsub : X ⊆ Ioc 0 (2 * D) ∪ {a ∈ A | D < a ∧ a ≤ M}.biUnion (fun a => Icc a (a + D)) ∪
      (range K).biUnion (fun k => {x ∈ Ioc 0 M | Near (φ k) η x}) ∪ {x ∈ Ioc 0 M | L - 1 ≤ G K φ x} := by
    intro x hx
    obtain ⟨hxM, a, s, ha, hs, rfl⟩ := mem_filter.1 hx
    have hxM' := mem_Ioc.1 hxM
    simp only [mem_union, mem_biUnion, mem_filter, mem_range]
    by_cases hsD : s ≤ D
    · left; left
      by_cases haD : a ≤ D
      · left; exact mem_Ioc.2 ⟨hxM'.1, by omega⟩
      · right
        refine ⟨a, ⟨?_, by omega, by omega⟩, mem_Icc.2 ⟨by omega, by omega⟩⟩
        exact ha.resolve_left (by omega)
    · have hs' : L ≤ G K φ s := by
        rcases hs with h | h
        · omega
        · exact (mem_filter.1 h).2.resolve_left hsD
      by_cases hn : ∃ k < K, Near (φ k) η (a + s)
      · obtain ⟨k, hk, hk'⟩ := hn
        left; right; exact ⟨k, hk, hxM, hk'⟩
      · right
        push Not at hn
        have := G_shift hφ (hbad a ha (by omega)) hn
        exact ⟨hxM, by omega⟩
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_biUnion_le)) _))
  have h2 : #({a ∈ A | D < a ∧ a ≤ M}.biUnion (fun a => Icc a (a + D))) ≤ #{a ∈ A | D < a ∧ a ≤ M} * (D + 1) := by
    refine card_biUnion_le_card_mul _ _ _ fun a _ => ?_
    rw [Nat.card_Icc]; omega
  have h3 : ((∑ k ∈ range K, #{x ∈ Ioc 0 M | Near (φ k) η x} : ℕ) : ℝ) ≤ K * ((2 * η + 8 / R) * M) := by
    push_cast
    calc ∑ k ∈ range K, (#{x ∈ Ioc 0 M | Near (φ k) η x} : ℝ) ≤ ∑ k ∈ range K, (2 * η + 8 / R) * M :=
          sum_le_sum fun k hk => card_near (hφ k) hη0 hη1 hR (hsmall k (mem_range.1 hk)) M (hlarge k (mem_range.1 hk))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [Nat.card_Ioc] at h1
  have h1' := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  push_cast at h1' h2' h3
  push_cast [Nat.sub_zero] at h1'
  linarith

lemma pow_aux {Λ K : ℕ} (hΛ : 2 ≤ Λ) (hK : 1 ≤ K) :
    Λ ^ (2 * K) + Λ ≤ Λ ^ (2 * K + 1) ∧ Λ + Λ ≤ Λ ^ (2 * K + 1) := by
  have h1 : Λ ≤ Λ ^ (2 * K) := Nat.le_self_pow (by omega) _
  have h2 : 2 * Λ ^ (2 * K) ≤ Λ ^ (2 * K + 1) := by rw [pow_succ']; gcongr
  constructor <;> omega

/-- The cut `D = M / 2 ^ Λ`. -/
lemma cut_aux {M Λ E : ℕ} (hE : Λ + Λ ≤ Λ ^ E) (hM : 2 ^ (Λ ^ E) ≤ M) :
    2 ^ Λ ≤ M / 2 ^ Λ ∧ M / 2 ^ Λ * 2 ^ Λ ≤ M ∧ M ≤ M / 2 ^ Λ * 2 ^ (Λ + 1) := by
  have hp : 0 < 2 ^ Λ := by positivity
  have h1 : 2 ^ Λ ≤ M / 2 ^ Λ := by
    rw [Nat.le_div_iff_mul_le hp, ← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) hE).trans hM
  refine ⟨h1, Nat.div_mul_le_self _ _, ?_⟩
  have h2 := Nat.div_add_mod M (2 ^ Λ)
  have h3 := Nat.mod_lt M hp
  have h4 : 2 ^ Λ ≤ 2 ^ Λ * (M / 2 ^ Λ) := Nat.le_mul_of_pos_right _ (hp.trans_le h1)
  have h5 : M / 2 ^ Λ * 2 ^ (Λ + 1) = 2 * (2 ^ Λ * (M / 2 ^ Λ)) := by rw [pow_succ]; ring
  omega

open scoped Classical in
/-- The lower bound for every initial segment. -/
lemma lower_count {K L m D M : ℕ} {φ : ℕ → ℝ} (hmK : (m : ℝ) * 2 ^ K ≤ D)
    (hc : ∀ n : ℕ, D ≤ n → (n : ℝ) / 2 + n / (2 * 2 ^ K) ≤ #{x ∈ Ioc 0 n | L ≤ G K φ x}) (n : ℕ) (hmn : m ≤ n)
    (hnM : n ≤ M) :
    ((n : ℝ) - m) / 2 ≤ #{x ∈ {y ∈ Ioc m M | y ≤ D ∨ L ≤ G K φ y} | x ≤ n} := by
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  rcases le_or_gt n D with h | h
  · have : Ioc m n ⊆ {x ∈ {y ∈ Ioc m M | y ≤ D ∨ L ≤ G K φ y} | x ≤ n} := by
      intro x hx
      rw [mem_Ioc] at hx
      rw [mem_filter, mem_filter, mem_Ioc]
      exact ⟨⟨⟨hx.1, by omega⟩, Or.inl (by omega)⟩, hx.2⟩
    have h1 := (Nat.cast_le (α := ℝ)).2 (card_le_card this)
    rw [Nat.card_Ioc, Nat.cast_sub hmn] at h1
    linarith
  · have hsub : {x ∈ Ioc 0 n | L ≤ G K φ x} ⊆ Ioc 0 m ∪ {x ∈ {y ∈ Ioc m M | y ≤ D ∨ L ≤ G K φ y} | x ≤ n} := by
      intro x hx
      rw [mem_filter, mem_Ioc] at hx
      rw [mem_union, mem_filter, mem_filter, mem_Ioc, mem_Ioc]
      by_cases hxm : x ≤ m
      · exact Or.inl ⟨hx.1.1, hxm⟩
      · exact Or.inr ⟨⟨⟨by omega, by omega⟩, Or.inr hx.2⟩, hx.1.2⟩
    have h1 := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.card_Ioc, Nat.sub_zero, Nat.cast_add] at h1
    have h2 := hc n h.le
    have h3 : (m : ℝ) / 2 ≤ n / (2 * 2 ^ K) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (D : ℝ) ≤ n := by exact_mod_cast h.le
      linarith
    linarith

open scoped Classical in
lemma finite_stage (ε : ℝ) (hε : 0 < ε) (m : ℕ) : ∃ E Λ₀ : ℕ, ∀ Λ ≥ Λ₀, ∀ (A : Finset ℕ) (M : ℕ),
    2 ^ (Λ ^ E) ≤ M → (∀ L : ℕ, #{a ∈ A | M / 2 ^ L < a ∧ a ≤ M} ≤ Λ * (L + 1)) →
    m < M ∧ ∃ S ⊆ Ioc m M, (∀ n, m ≤ n → n ≤ M → ((n : ℝ) - m) / 2 ≤ #{x ∈ S | x ≤ n}) ∧
      (#{x ∈ Ioc 0 M | ∃ a s, (a = 0 ∨ a ∈ A) ∧ (s ≤ m ∨ s ∈ S) ∧ x = a + s} : ℝ) ≤ (1 / 2 + ε) * M := by
  obtain ⟨L, R, q, hL, hR, hq, c1, c2, c3, c4, c5⟩ := exists_params ε hε
  set K := 2 * L + 1 with hK
  obtain ⟨Λ₀, hΛ₀, hthr⟩ := exists_threshold ε hε (3 * (R * q) + 3 + m + K)
  refine ⟨2 * K + 1, Λ₀, fun Λ hΛ A M hM hA => ?_⟩
  have hthr := hthr Λ hΛ
  have hΛ' : 3 * (R * q) + 3 + m + K ≤ Λ := hΛ₀.trans hΛ
  obtain ⟨e1, e2⟩ := pow_aux (Λ := Λ) (K := K) (by omega) (by omega)
  obtain ⟨d1, d2, d3⟩ := cut_aux e2 hM
  set D := M / 2 ^ Λ with hD
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) d1
  have hDM : D ≤ M := Nat.div_le_self _ _
  have hM0 : 0 < M := by omega
  have hrq : R * q ≤ 2 ^ (R * q) := Nat.lt_two_pow_self.le
  obtain ⟨φ, f0, f1, f2, f3, f4⟩ := exists_freq A hM0 hD0 d3 (by omega) (by omega) hrq (by omega) hA
  have hR' : (4 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hη1 : (2 : ℝ) / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq'
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hD0' : (0 : ℝ) < D := by exact_mod_cast hD0
  have hmono : Monotone φ := monotone_nat_of_le_succ fun k => by
    have := f1 k; have := f2 k; nlinarith
  have hsmall : ∀ k < K, φ k ≤ 1 / R := by
    intro k hk
    refine (f3 k).trans ?_
    rw [div_le_div_iff₀ hM0' hR0, one_mul]
    have h1 : (2 : ℝ) ^ (Λ ^ (2 * (k + 1))) ≤ 2 ^ (Λ ^ (2 * K)) := by
      gcongr
      · norm_num
      · omega
      · omega
    have h2 : (R : ℝ) ≤ 2 ^ Λ := by
      have : R ≤ 2 ^ Λ := by
        calc R ≤ R * q := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ Λ := by omega
          _ ≤ 2 ^ Λ := Nat.lt_two_pow_self.le
      exact_mod_cast this
    calc 2 / (q : ℝ) * 2 ^ (Λ ^ (2 * (k + 1))) * R ≤ 1 * 2 ^ (Λ ^ (2 * K)) * 2 ^ Λ := by gcongr
      _ = 2 ^ (Λ ^ (2 * K) + Λ) := by rw [pow_add]; ring
      _ ≤ 2 ^ (Λ ^ (2 * K + 1)) := by gcongr; norm_num
      _ ≤ M := by exact_mod_cast hM
  have hφ0 : (R : ℝ) / φ 0 = D := by rw [f0]; field_simp
  have hlarge : ∀ k < K, (R : ℝ) / φ k ≤ M := by
    intro k _
    calc (R : ℝ) / φ k ≤ R / φ 0 := by have := f1 0; gcongr; exact hmono (Nat.zero_le k)
      _ = D := hφ0
      _ ≤ M := by exact_mod_cast hDM
  have hP : (0 : ℝ) < 2 ^ K := by positivity
  have hW1 : (W K (L + 1) : ℝ) / 2 ^ K = 1 / 2 := by
    rw [hK, W_half, pow_succ, pow_mul]; push_cast
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; field_simp
  have hcnt : ∀ n t : ℕ, D ≤ n → |(#{x ∈ Ioc 0 n | t ≤ G K φ x} : ℝ) - (W K t : ℝ) / 2 ^ K * n| ≤
      2 ^ K * (8 * (K : ℝ) / R) * n := fun n t hn => by
    have := count_level hR' K φ c2 f1 f2 hsmall n t (by rw [hφ0]; exact_mod_cast hn)
    unfold W; exact this
  have hm2 : (m : ℝ) * 2 ^ K ≤ D := by
    have : m * 2 ^ K ≤ D := by
      calc m * 2 ^ K ≤ 2 ^ m * 2 ^ K := by gcongr; exact Nat.lt_two_pow_self.le
        _ = 2 ^ (m + K) := (pow_add 2 m K).symm
        _ ≤ 2 ^ Λ := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ D := d1
    exact_mod_cast this
  have hmD : m ≤ D := by
    calc m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ Λ := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ D := d1
  have hmM : m < M := by
    calc m < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 2 ^ Λ := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ D := d1
      _ ≤ M := hDM
  refine ⟨hmM, {y ∈ Ioc m M | y ≤ D ∨ L ≤ G K φ y}, filter_subset _ _, ?_, ?_⟩
  · refine fun n hmn hnM => lower_count hm2 (fun n hn => ?_) n hmn hnM
    have h1 := (abs_le.1 (hcnt n L hn)).1
    have h2 : (1 : ℝ) / 2 + 1 / 2 ^ K ≤ (W K L : ℝ) / 2 ^ K := by
      rw [W_succ, Nat.cast_add, add_div, hW1, add_comm]
      gcongr
      exact_mod_cast Nat.choose_pos (by omega)
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have h3 := mul_le_mul_of_nonneg_right h2 hn0
    have h4 := mul_le_mul_of_nonneg_right c3 hn0
    have h5 : (n : ℝ) / (2 * 2 ^ K) = 1 / (2 * 2 ^ K) * n := by ring
    have h6 : (1 / 2 + 1 / 2 ^ K : ℝ) * n = n / 2 + 2 * (1 / (2 * 2 ^ K) * n) := by field_simp
    rw [h5]; rw [h6] at h3
    linarith
  · refine (sumset_card (η := 2 / q) (R := R) (L := L) f1 (by positivity) hη1 (by linarith) hsmall hlarge hL hmD
      (fun a ha haM k _ k' _ => bad_unique f1 (by positivity) hmono f4 ha haM k k')).trans ?_
    have h1 := (abs_le.1 (hcnt M (L - 1) hDM)).2
    have h2 : (W K (L - 1) : ℝ) / 2 ^ K ≤ 1 / 2 + ε / 8 := by
      have e1 : W K (L - 1) = K.choose (L - 1) + (K.choose L + W K (L + 1)) := by
        rw [W_succ, show L - 1 + 1 = L by omega, W_succ]
      have e2 : K.choose (L - 1) ≤ K.choose L := by
        have := Nat.choose_le_middle (L - 1) K
        rwa [show K / 2 = L by omega] at this
      have e3 : (K.choose (L - 1) : ℝ) ≤ K.choose L := by exact_mod_cast e2
      have e4 : ((K.choose (L - 1) : ℝ) + K.choose L) / 2 ^ K ≤ ε / 8 := by
        rw [div_le_iff₀ hP]; linarith
      rw [e1, Nat.cast_add, Nat.cast_add, ← add_assoc, add_div, hW1]
      linarith
    have h3 : (#{a ∈ A | D < a ∧ a ≤ M} : ℝ) ≤ Λ * (Λ + 1) := by exact_mod_cast hA Λ
    have h4 : (2 : ℝ) * D + #{a ∈ A | D < a ∧ a ≤ M} * (D + 1) ≤ ε / 4 * M := by
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
      have d2' : (D : ℝ) * 2 ^ Λ ≤ M := by exact_mod_cast d2
      calc (2 : ℝ) * D + #{a ∈ A | D < a ∧ a ≤ M} * (D + 1) ≤ 2 * D + Λ * (Λ + 1) * (D + D) := by gcongr
        _ = (2 + 2 * Λ * (Λ + 1)) * D := by ring
        _ ≤ ε / 4 * 2 ^ Λ * D := by gcongr
        _ = ε / 4 * (D * 2 ^ Λ) := by ring
        _ ≤ ε / 4 * M := by gcongr
    have h5 : (K : ℝ) * ((2 * (2 / q) + 8 / R) * M) ≤ ε / 4 * M := by
      rw [← mul_assoc]; gcongr
    have h6 := mul_le_mul_of_nonneg_right h2 hM0'.le
    have h7 := mul_le_mul_of_nonneg_right c4 hM0'.le
    have h8 : (1 / 2 + ε) * M = (1 / 2 + ε / 8) * M + ε / 8 * M + ε / 4 * M + ε / 4 * M + ε / 4 * M := by ring
    rw [h8]
    have h9 : 0 ≤ ε / 4 * M := by positivity
    linarith

/-- The part up to `M` of the sumset of `A ∪ {0}` and `[0, m] ∪ S`. -/
noncomputable def reach (A : Set ℕ) (m M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  open scoped Classical in {x ∈ Ioc 0 M | ∃ a s, (a = 0 ∨ a ∈ A) ∧ (s ≤ m ∨ s ∈ S) ∧ x = a + s}

lemma mem_reach {A : Set ℕ} {m M : ℕ} {S : Finset ℕ} {x : ℕ} :
    x ∈ reach A m M S ↔ x ∈ Ioc 0 M ∧ ∃ a s, (a = 0 ∨ a ∈ A) ∧ (s ≤ m ∨ s ∈ S) ∧ x = a + s := by
  simp only [reach, mem_filter]

/-- `S ⊆ (m, M]` has density at least `1 / 2` from `m` on, and adding `A` gives density at most `1 / 2 + ε`. -/
def Stage (A : Set ℕ) (ε : ℝ) (m M : ℕ) (S : Finset ℕ) : Prop :=
  m < M ∧ S ⊆ Ioc m M ∧ (∀ n, m ≤ n → n ≤ M → ((n : ℝ) - m) / 2 ≤ #{x ∈ S | x ≤ n}) ∧
    (#(reach A m M S) : ℝ) ≤ (1 / 2 + ε) * M

theorem not_essential_of_stages (A : Set ℕ) (h : ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ M S, Stage A ε m M S) :
    ¬ A.IsEssentialComponent := by
  classical
  choose! nM nS hS using h
  let ε : ℕ → ℝ := fun r => 1 / ((r : ℝ) + 1)
  have hε : ∀ r, 0 < ε r := fun r => by positivity
  let μ : ℕ → ℕ := fun r => Nat.rec 0 (fun r m => nM (ε r) m) r
  have hμ : ∀ r, μ (r + 1) = nM (ε r) (μ r) := fun r => rfl
  let T : ℕ → Finset ℕ := fun r => nS (ε r) (μ r)
  have hT : ∀ r, Stage A (ε r) (μ r) (μ (r + 1)) (T r) := fun r => hS (ε r) (hε r) (μ r)
  have hmono : StrictMono μ := strictMono_nat_of_lt_succ fun r => (hT r).1
  set B : Set ℕ := {x | ∃ r, x ∈ T r} with hB
  have hlow : ∀ r, ∀ n ≤ μ r, (n : ℝ) / 2 ≤ #{x ∈ Ioc 0 n | x ∈ B} := by
    intro r
    induction r with
    | zero =>
      intro n hn
      have : n = 0 := Nat.le_zero.1 hn
      subst this; simp
    | succ r ih =>
      intro n hn
      rcases le_or_gt n (μ r) with h1 | h1
      · exact ih n h1
      have h2 := (hT r).2.2.1 n h1.le hn
      have h3 := ih (μ r) le_rfl
      have hsub : {x ∈ Ioc 0 (μ r) | x ∈ B} ∪ {x ∈ T r | x ≤ n} ⊆ {x ∈ Ioc 0 n | x ∈ B} := by
        intro x hx
        rw [mem_union, mem_filter, mem_filter, mem_Ioc] at hx
        rw [mem_filter, mem_Ioc]
        rcases hx with ⟨⟨a, b⟩, c⟩ | ⟨a, b⟩
        · exact ⟨⟨a, by omega⟩, c⟩
        · have := mem_Ioc.1 ((hT r).2.1 a)
          exact ⟨⟨by omega, b⟩, r, a⟩
      have h4 := card_le_card hsub
      rw [card_union_of_disjoint] at h4
      · have h5 := (Nat.cast_le (α := ℝ)).2 h4
        push_cast at h5
        linarith
      · rw [disjoint_left]
        intro x hx hx'
        rw [mem_filter, mem_Ioc] at hx
        rw [mem_filter] at hx'
        have := mem_Ioc.1 ((hT r).2.1 hx'.1)
        omega
  have hBlow : 1 / 2 ≤ schnirelmannDensity B := by
    refine le_ciInf fun n => ?_
    have h1 := hlow n n (hmono.le_apply)
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.2
    rw [le_div_iff₀ hn]
    linarith
  have hup : ∀ r, schnirelmannDensity ((A ∪ {0}) + (B ∪ {0})) ≤ 1 / 2 + ε r := by
    intro r
    have hpos : 0 < μ (r + 1) := (Nat.zero_le _).trans_lt (hT r).1
    refine schnirelmannDensity_le_of_le (μ (r + 1)) hpos.ne' ?_
    rw [div_le_iff₀ (by exact_mod_cast hpos)]
    have h5 := (hT r).2.2.2
    refine le_trans (Nat.cast_le.2 (card_le_card ?_)) h5
    intro x hx
    replace hx := mem_filter.1 hx
    apply mem_reach.2
    refine ⟨hx.1, ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 hx.2
    have hxM := (mem_Ioc.1 hx.1).2
    refine ⟨a, b, ?_, ?_, hab.symm⟩
    · rcases ha with ha | ha
      · exact Or.inr ha
      · exact Or.inl ha
    · rcases hb with ⟨j, hj⟩ | hb
      · have h1 := mem_Ioc.1 ((hT j).2.1 hj)
        rcases lt_trichotomy j r with h2 | h2 | h2
        · left; exact h1.2.trans (hmono.monotone h2)
        · right; rw [← h2]; exact hj
        · have := hmono.monotone (show r + 1 ≤ j from h2)
          omega
      · left; rw [Set.mem_singleton_iff.1 hb]; exact Nat.zero_le _
  have hup' : schnirelmannDensity ((A ∪ {0}) + (B ∪ {0})) ≤ 1 / 2 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ
    exact (hup r).trans (by simp only [ε]; linarith)
  have hsub : B ⊆ (A ∪ {0}) + (B ∪ {0}) := fun x hx =>
    Set.mem_add.2 ⟨0, Or.inr rfl, x, Or.inl hx, zero_add x⟩
  have hle := schnirelmannDensity_le_of_subset hsub
  intro hA
  have := hA B (by linarith) (by linarith)
  linarith

/-- The choice of `Λ` in terms of `J = log₂ N`. -/
lemma growth_aux (E Λ₀ : ℕ) : ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ Λ ≥ Λ₀,
    2 * ((J : ℝ) + 1) ^ (1 / (2 * ((E : ℝ) + 1))) ≤ Λ ∧ 0 < Λ ∧ Λ ^ E ≤ J / 2 := by
  set c : ℝ := 1 / (2 * ((E : ℝ) + 1)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge ((4 * (3 + (Λ₀ : ℝ)) ^ E) ^ 2 + 4)
  refine ⟨J₀, fun J hJ => ?_⟩
  have hJ' : (4 * (3 + (Λ₀ : ℝ)) ^ E) ^ 2 + 4 ≤ J := hJ₀.trans (by exact_mod_cast hJ)
  set X : ℝ := (J : ℝ) + 1 with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hX0 : 0 ≤ X := by linarith
  have hXc : 1 ≤ X ^ c := Real.one_le_rpow hX1 hc0.le
  refine ⟨⌈2 * X ^ c⌉₊ + Λ₀, by omega, ?_, ?_, ?_⟩
  · push_cast
    linarith [Nat.le_ceil (2 * X ^ c), (Nat.cast_nonneg Λ₀ : (0 : ℝ) ≤ Λ₀)]
  · have : 0 < ⌈2 * X ^ c⌉₊ := Nat.ceil_pos.2 (by linarith)
    omega
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : ((⌈2 * X ^ c⌉₊ + Λ₀ : ℕ) : ℝ) ≤ (3 + Λ₀) * X ^ c := by
      push_cast
      have := Nat.ceil_lt_add_one (show 0 ≤ 2 * X ^ c by linarith)
      have h2 : (Λ₀ : ℝ) ≤ Λ₀ * X ^ c := le_mul_of_one_le_right (by positivity) hXc
      linarith
    have h2 : (X ^ c) ^ E ≤ X ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
      refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [← Real.sqrt_eq_rpow] at h2
    have h3 : (((⌈2 * X ^ c⌉₊ + Λ₀) ^ E * 2 : ℕ) : ℝ) ≤ J := by
      push_cast at h1 ⊢
      calc ((⌈2 * X ^ c⌉₊ : ℝ) + Λ₀) ^ E * 2 ≤ ((3 + Λ₀) * X ^ c) ^ E * 2 := by gcongr
        _ = (3 + (Λ₀ : ℝ)) ^ E * (X ^ c) ^ E * 2 := by rw [mul_pow]
        _ ≤ (3 + (Λ₀ : ℝ)) ^ E * √X * 2 := by gcongr
        _ ≤ J := by
          have h4 : 4 * (3 + (Λ₀ : ℝ)) ^ E ≤ √X := Real.le_sqrt_of_sq_le (by linarith)
          have h5 : √X * √X = X := Real.mul_self_sqrt hX0
          have h6 : 0 ≤ √X := Real.sqrt_nonneg X
          nlinarith
    exact_mod_cast h3

/-- **Ruzsa (1987).** An essential component has at least `(log N) ^ (1 + c)` elements up to `N`. -/
theorem ruzsa_lower (A : Set ℕ) (hA : A.IsEssentialComponent) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Real.log N ^ (1 + c) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ) := by
  classical
  by_contra hcon
  push Not at hcon
  refine not_essential_of_stages A (fun ε hε m => ?_) hA
  obtain ⟨E, Λ₀, hst⟩ := finite_stage ε hε m
  obtain ⟨J₀, hJ₀⟩ := growth_aux E Λ₀
  obtain ⟨N, hN, hlt⟩ := (frequently_atTop.1 (hcon (1 / (2 * ((E : ℝ) + 1))) (by positivity))) (2 ^ J₀)
  set c : ℝ := 1 / (2 * ((E : ℝ) + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  set J := Nat.log 2 N with hJ
  have hJJ : J₀ ≤ J := Nat.le_log_of_pow_le (by norm_num) hN
  have hJN : 2 ^ J ≤ N := Nat.pow_log_le_self 2 hN0.ne'
  have hNJ : N < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  obtain ⟨Λ, hΛ0, hΛ1, hΛ2, hΛ3⟩ := hJ₀ J hJJ
  set A' : Finset ℕ := {a ∈ range (N + 1) | a ∈ A} with hA'
  have hcard : #{a ∈ A' | 1 ≤ a ∧ a ≤ N} = (A ∩ Set.Icc 1 N).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext a
    simp only [hA', coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, a⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨by omega, a⟩, b⟩
  have hX1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hlog : Real.log N ≤ (J : ℝ) + 1 := by
    have h1 : (N : ℝ) ≤ 2 ^ (J + 1) := by exact_mod_cast hNJ.le
    have h2 : Real.log N ≤ Real.log (2 ^ (J + 1)) := Real.log_le_log (by exact_mod_cast hN0) h1
    rw [Real.log_pow] at h2
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast at h2
    nlinarith
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hfew : #{a ∈ A' | 1 ≤ a ∧ a ≤ N} < Λ * (J / 2 + 1) := by
    rw [hcard]
    have h1 : ((A ∩ Set.Icc 1 N).ncard : ℝ) < ((J : ℝ) + 1) ^ (1 + c) :=
      hlt.trans_le (Real.rpow_le_rpow hlog0 hlog (by positivity))
    rw [Real.rpow_add (by linarith), Real.rpow_one] at h1
    have h2 : ((J : ℝ) + 1) ≤ 2 * ((J / 2 + 1 : ℕ) : ℝ) := by
      have : J + 1 ≤ 2 * (J / 2 + 1) := by omega
      exact_mod_cast this
    have h3 : ((A ∩ Set.Icc 1 N).ncard : ℝ) < Λ * ((J / 2 + 1 : ℕ) : ℝ) := by
      calc ((A ∩ Set.Icc 1 N).ncard : ℝ) < ((J : ℝ) + 1) * ((J : ℝ) + 1) ^ c := h1
        _ ≤ 2 * ((J / 2 + 1 : ℕ) : ℝ) * ((J : ℝ) + 1) ^ c := by gcongr
        _ = 2 * ((J : ℝ) + 1) ^ c * ((J / 2 + 1 : ℕ) : ℝ) := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast h3
  obtain ⟨i, hi, hsc⟩ := exists_scale A' N Λ (J / 2 + 1) hΛ2 hfew
  set M := N / 2 ^ i with hM
  have hM1 : 2 ^ (Λ ^ E) ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le (by positivity), ← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hJN
  obtain ⟨hmM, S, hS, hS1, hS2⟩ := hst Λ hΛ0 A' M hM1 hsc
  refine ⟨M, S, hmM, hS, hS1, le_trans (Nat.cast_le.2 (card_le_card ?_)) hS2⟩
  intro x hx
  obtain ⟨hx1, a, s, ha, hs, rfl⟩ := mem_reach.1 hx
  refine mem_filter.2 ⟨hx1, a, s, ha.imp_right fun h => ?_, hs, rfl⟩
  have h1 := (mem_Ioc.1 hx1).2
  have h2 : M ≤ N := Nat.div_le_self _ _
  rw [hA', mem_filter, mem_range]; exact ⟨by omega, h⟩

/-- A lacunary set has `O(log N)` elements up to `N`. -/
lemma lacunary_count {a : ℕ → ℕ} (ha : StrictMono a) {q : ℝ} (hq : 1 < q)
    (h : ∀ᶠ k in atTop, q * a k < a (k + 1)) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((Set.range a ∩ Set.Icc 1 N).ncard : ℝ) ≤ C + Real.log N / Real.log q := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h
  set k₁ := k₀ + 1 with hk₁
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hpow : ∀ j, q ^ j ≤ a (k₁ + j) := by
    intro j
    induction j with
    | zero =>
      have : 1 ≤ a (k₁ + 0) := (Nat.succ_le_succ (Nat.zero_le _)).trans ha.le_apply
      simpa using (by exact_mod_cast this : (1 : ℝ) ≤ a (k₁ + 0))
    | succ j ih =>
      have := hk₀ (k₁ + j) (by omega)
      rw [pow_succ']
      calc q * q ^ j ≤ q * a (k₁ + j) := by gcongr
        _ ≤ _ := this.le
  refine ⟨k₁ + 1, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlN : 0 ≤ Real.log N / Real.log q := div_nonneg (Real.log_natCast_nonneg N) hlq.le
  have hsub : Set.range a ∩ Set.Icc 1 N ⊆ ↑((range (k₁ + (⌊Real.log N / Real.log q⌋₊ + 1))).image a) := by
    rintro _ ⟨⟨k, rfl⟩, _, hk⟩
    rw [coe_image]
    refine ⟨k, ?_, rfl⟩
    rw [coe_range, Set.mem_Iio]
    by_contra hcon
    obtain ⟨j, rfl⟩ : ∃ j, k = k₁ + j := ⟨k - k₁, by omega⟩
    have h1 : q ^ j ≤ N := (hpow j).trans (by exact_mod_cast hk)
    have h2 : (j : ℝ) * Real.log q ≤ Real.log N := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
    have h3 : j ≤ ⌊Real.log N / Real.log q⌋₊ := Nat.le_floor (by rwa [le_div_iff₀ hlq])
    omega
  have h1 := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
  have h2 := (Nat.cast_le (α := ℝ)).2 (h1.trans (card_image_le.trans_eq (card_range _)))
  push_cast at h2
  linarith [Nat.floor_le hlN]

/-- A lacunary set is not an essential component. -/
theorem not_essential_of_lacunary {a : ℕ → ℕ} (ha : StrictMono a) {q : ℝ} (hq : 1 < q)
    (h : ∀ᶠ k in atTop, q * a k < a (k + 1)) : ¬ (Set.range a).IsEssentialComponent := by
  intro hA
  obtain ⟨c, hc, hev⟩ := ruzsa_lower _ hA
  obtain ⟨C, hC⟩ := lacunary_count ha hq h
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ N : ℕ in atTop, |C| + 1 / Real.log q + 1 ≤ Real.log N ^ c :=
    ((tendsto_rpow_atTop hc).comp hlog).eventually_ge_atTop _
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := (h1.and (hev.and ((hlog.eventually_ge_atTop 1).and (eventually_ge_atTop 1)))).exists
  have h2 := hN2.trans (hC N hN4)
  have hy : 0 < Real.log N := by linarith
  rw [Real.rpow_add hy, Real.rpow_one] at h2
  have h3 : Real.log N * (|C| + 1 / Real.log q + 1) ≤ Real.log N * Real.log N ^ c := by gcongr
  have h4 : Real.log N * (1 / Real.log q) = Real.log N / Real.log q := by ring
  have h5 : |C| ≤ Real.log N * |C| := le_mul_of_one_le_left (abs_nonneg C) hN3
  have h6 := le_abs_self C
  nlinarith

end Ruzsa

namespace Erdos37

/--
We say that $A\subset \mathbb{N}$ is an essential component if $d_s(A+B)>d_s(B)$ for every
$B\subset \mathbb{N}$ with $0<d_s(B)<1$ where $d_s$ is the Schnirelmann density.

Can a lacunary set $A\subset\mathbb{N}$ be an essential component?

The answer is no by Ruzsa [Ru87], who proved that if $A$ is an essential component then there
exists some constant $c>0$ such that $\lvert A\cap \{1,\ldots,N\}\rvert \geq (\log N)^{1+c}$
for all large $N$. Furthermore, Ruzsa proves that this is best possible, in that for any $c>0$
there exists an essential component $A$ for which $\lvert A\cap \{1,\ldots,N\}\rvert \leq
(\log N)^{1+c}$ for all large $N$.

See also [1146](https://www.erdosproblems.com/1146) for whether $\{2^m3^n\}$ is an essential
component.

As in Problem 1146, the sumset convention adjoins zero to both sets; this avoids making
non-essentiality automatic whenever the original set omits zero.
-/
theorem erdos_37 : ¬ ∃ a : ℕ → ℕ, StrictMono a ∧ IsLacunary a ∧ (Set.range a).IsEssentialComponent := by
  rintro ⟨a, ha, ⟨q, hq, h⟩, hess⟩
  exact Ruzsa.not_essential_of_lacunary ha hq h hess

/--
Ruzsa [Ru87] proved that if $A$ is an essential component then there exists some constant $c>0$
such that $\lvert A\cap \{1,\ldots,N\}\rvert \geq (\log N)^{1+c}$ for all large $N$.
-/
theorem erdos_37.variants.ruzsa_lower (A : Set ℕ) (hA : A.IsEssentialComponent) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      Real.log N ^ (1 + c) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ) := by
  exact Ruzsa.ruzsa_lower A hA

end Erdos37
