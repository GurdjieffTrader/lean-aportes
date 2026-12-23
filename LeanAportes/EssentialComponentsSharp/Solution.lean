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

/-! The definition `Set.IsEssentialComponent` and the statement `erdos_37.variants.ruzsa_sharp` are copied
verbatim from google-deepmind/formal-conjectures (commit 0c764cae1), files
FormalConjecturesForMathlib/Combinatorics/Additive/EssentialComponent.lean and
FormalConjectures/ErdosProblems/37.lean, without the `@[category]` attribute.

* [Ru87] I. Z. Ruzsa, *Essential components*, Proc. London Math. Soc. (3) 54 (1987), pp. 38--56.
-/

open Filter
open scoped Pointwise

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

namespace RuzsaSharp

open Finset

/-! ### Few shifts that move every nontrivial root of unity of order dividing `2 ^ L`. -/

section

/-- A weight on the unit circle with mean `3/4` on every nontrivial cyclic group. -/
noncomputable def wt (z : ℂ) : ℝ := (3 + z.re) / 4

lemma re_bounds {m : ℕ} (hm : m ≠ 0) {ψ : ℂ} (h : ψ ^ m = 1) (n : ℕ) :
    -1 ≤ (ψ ^ n).re ∧ (ψ ^ n).re ≤ 1 := by
  have h1 : ‖ψ ^ n‖ = 1 := by rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one h hm, one_pow]
  have h2 := Complex.abs_re_le_norm (ψ ^ n)
  rw [h1] at h2
  exact abs_le.1 h2

lemma wt_nonneg {m : ℕ} (hm : m ≠ 0) {ψ : ℂ} (h : ψ ^ m = 1) (n : ℕ) : 0 ≤ wt (ψ ^ n) := by
  have := re_bounds hm h n
  unfold wt; linarith

lemma sum_wt {m : ℕ} {ψ : ℂ} (h : ψ ^ m = 1) (h1 : ψ ≠ 1) :
    ∑ x ∈ range m, wt (ψ ^ x) = 3 / 4 * m := by
  have h0 : ∑ x ∈ range m, ψ ^ x = 0 := by rw [geom_sum_eq h1, h]; simp
  have h2 : ∑ x ∈ range m, (ψ ^ x).re = 0 := by rw [← Complex.re_sum, h0]; simp
  unfold wt
  rw [← Finset.sum_div, Finset.sum_add_distrib, h2]
  simp; ring

lemma greedy {m : ℕ} (hm : m ≠ 0) (Ψ : Finset ℂ) (hΨ : ∀ ψ ∈ Ψ, ψ ^ m = 1 ∧ ψ ≠ 1) (n : ℕ) :
    ∃ x : ℕ → ℕ, (∀ i, x i < m) ∧
      ∑ ψ ∈ Ψ, ∏ i ∈ range n, wt (ψ ^ x i) ≤ (3 / 4) ^ n * #Ψ := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.pos_of_ne_zero hm, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, hs⟩ := ih
    set W : ℂ → ℝ := fun ψ => ∏ i ∈ range n, wt (ψ ^ x i) with hW
    have hsum : ∑ y ∈ range m, ∑ ψ ∈ Ψ, W ψ * wt (ψ ^ y) ≤
        ∑ y ∈ range m, 3 / 4 * ∑ ψ ∈ Ψ, W ψ := by
      rw [Finset.sum_comm]
      refine le_of_eq ?_
      rw [sum_const, card_range, nsmul_eq_mul, mul_sum, mul_sum]
      refine sum_congr rfl fun ψ hψ => ?_
      rw [← mul_sum, sum_wt (hΨ ψ hψ).1 (hΨ ψ hψ).2]
      ring
    obtain ⟨y, hy, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hm) hsum
    refine ⟨Function.update x n y, fun i => ?_, ?_⟩
    · by_cases hi : i = n
      · subst hi; simpa using hy
      · simpa [Function.update_of_ne hi] using hx i
    · have : ∀ ψ ∈ Ψ, ∏ i ∈ range (n + 1), wt (ψ ^ Function.update x n y i) = W ψ * wt (ψ ^ y) := by
        intro ψ _
        rw [prod_range_succ, Function.update_self, hW]
        congr 1
        refine prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (mem_range.1 hi).ne]
      rw [sum_congr rfl this]
      calc _ ≤ 3 / 4 * ∑ ψ ∈ Ψ, W ψ := hle
        _ ≤ 3 / 4 * ((3 / 4) ^ n * #Ψ) := by gcongr
        _ = _ := by ring

/-- For each `L`, there are `4 * L` shifts that move every nontrivial root on average. -/
lemma exists_shifts (L : ℕ) : ∃ x : ℕ → ℕ, (∀ i, x i < 2 ^ L) ∧
    ∀ ψ : ℂ, ψ ^ 2 ^ L = 1 → ψ ≠ 1 → (L : ℝ) ≤ ∑ i ∈ range (4 * L), (1 - (ψ ^ x i).re) := by
  classical
  have hm : 2 ^ L ≠ 0 := by positivity
  set Ψ := (Polynomial.nthRootsFinset (2 ^ L) (1 : ℂ)).erase 1 with hΨd
  have hmem : ∀ ψ, ψ ∈ Ψ ↔ ψ ^ 2 ^ L = 1 ∧ ψ ≠ 1 := by
    intro ψ
    rw [hΨd, mem_erase, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hm)]
    tauto
  have hcard : (#Ψ : ℝ) ≤ 2 ^ L := by
    have h1 : #Ψ ≤ 2 ^ L := (card_erase_le).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
    exact_mod_cast h1
  obtain ⟨x, hx, hs⟩ := greedy hm Ψ (fun ψ h => (hmem ψ).1 h) (4 * L)
  refine ⟨x, hx, fun ψ hψ hψ1 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hψ; exact hψ1 hψ
  have h1 : ∏ i ∈ range (4 * L), wt (ψ ^ x i) ≤ (81 / 128 : ℝ) ^ L := by
    calc _ ≤ ∑ ψ ∈ Ψ, ∏ i ∈ range (4 * L), wt (ψ ^ x i) :=
          single_le_sum (f := fun ψ => ∏ i ∈ range (4 * L), wt (ψ ^ x i))
            (fun φ hφ => prod_nonneg fun i _ => wt_nonneg hm ((hmem φ).1 hφ).1 _)
            ((hmem ψ).2 ⟨hψ, hψ1⟩)
      _ ≤ (3 / 4) ^ (4 * L) * 2 ^ L := hs.trans (by gcongr)
      _ = _ := by rw [pow_mul, ← mul_pow]; norm_num
  have h2 : ((1 : ℝ) / 2) ^ (∑ i ∈ range (4 * L), (1 - (ψ ^ x i).re) / 2) ≤
      ∏ i ∈ range (4 * L), wt (ψ ^ x i) := by
    rw [Real.rpow_sum_of_pos (by norm_num)]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have hb := re_bounds hm hψ (x i)
    have := rpow_one_add_le_one_add_mul_self (s := -(1 / 2 : ℝ)) (by norm_num)
      (p := (1 - (ψ ^ x i).re) / 2) (by linarith) (by linarith)
    have e : (1 : ℝ) + -(1 / 2) = 1 / 2 := by norm_num
    rw [e] at this
    unfold wt; linarith
  have h3 : ((1 : ℝ) / 2) ^ ((L : ℝ) / 2) ≤ (81 / 128 : ℝ) ^ L := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_).trans (h2.trans h1)
    rw [← sum_div]; linarith
  have h4 : ((1 : ℝ) / 2) ^ L ≤ ((81 / 128 : ℝ) ^ 2) ^ L := by
    calc ((1 : ℝ) / 2) ^ L = (((1 : ℝ) / 2) ^ ((L : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
      _ ≤ ((81 / 128 : ℝ) ^ L) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h5 : ((81 / 128 : ℝ) ^ 2) ^ L < (1 / 2) ^ L := pow_lt_pow_left₀ (by norm_num) (by norm_num) hL
  linarith

end

/-! ### Fourier analysis on `ZMod M` for the indicator function of a set. -/

section

variable {M : ℕ} [NeZero M]

/-- Fourier coefficient of the indicator of `g`. -/
noncomputable def fc (g : Finset (ZMod M)) (j : ZMod M) : ℂ := ∑ z ∈ g, ZMod.stdAddChar (j * z)

lemma corr (g : Finset (ZMod M)) (a : ZMod M) :
    ∑ j, (Complex.normSq (fc g j) : ℂ) * ZMod.stdAddChar (j * a) = M * #{z ∈ g | z + a ∈ g} := by
  have h1 : ∀ j, (Complex.normSq (fc g j) : ℂ) * ZMod.stdAddChar (j * a) =
      ∑ z ∈ g, ∑ y ∈ g, ZMod.stdAddChar (j * (z + a - y)) := by
    intro j
    rw [Complex.normSq_eq_conj_mul_self, mul_comm ((starRingEnd ℂ) _), fc, map_sum, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ z ∈ g, ∑ j : ZMod M, ∑ y ∈ g, (ZMod.stdAddChar (j * (z + a - y)) : ℂ) =
      if z + a ∈ g then (M : ℂ) else 0 := by
    intro z _
    rw [sum_comm]
    have : ∀ y ∈ g, ∑ j : ZMod M, (ZMod.stdAddChar (j * (z + a - y)) : ℂ) =
        if z + a = y then (M : ℂ) else 0 := by
      intro y _
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M)]
      simp [sub_eq_zero, ZMod.card]
    rw [sum_congr rfl this, sum_ite_eq]
  rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma corr_re (g : Finset (ZMod M)) (a : ZMod M) :
    ∑ j, Complex.normSq (fc g j) * (ZMod.stdAddChar (j * a) : ℂ).re = M * #{z ∈ g | z + a ∈ g} := by
  have := congrArg Complex.re (corr g a)
  rw [Complex.re_sum] at this
  simpa using this

lemma parseval (g : Finset (ZMod M)) : ∑ j, Complex.normSq (fc g j) = M * #g := by
  simpa using corr_re g 0

/-- The number of elements that leave `g` under the shift by `a`. -/
lemma leave (g : Finset (ZMod M)) (a : ℕ) :
    ∑ j, Complex.normSq (fc g j) * (1 - ((ZMod.stdAddChar j : ℂ) ^ a).re) =
      M * #{z ∈ g | z + (a : ZMod M) ∉ g} := by
  have h1 : ∀ j : ZMod M, (ZMod.stdAddChar j : ℂ) ^ a = ZMod.stdAddChar (j * (a : ZMod M)) := by
    intro j
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  simp_rw [h1, mul_sub, mul_one, sum_sub_distrib]
  rw [corr_re, parseval, ← mul_sub]
  congr 1
  rw [sub_eq_iff_eq_add]
  have := card_filter_add_card_filter_not (s := g) (fun z => z + (a : ZMod M) ∈ g)
  rw [← this]; push_cast; ring

lemma fc_zero (g : Finset (ZMod M)) : Complex.normSq (fc g 0) = (#g : ℝ) ^ 2 := by
  simp [fc, Complex.normSq_natCast, sq]

end

/-! ### Expansion in `ZMod (2 ^ k)` along a chain of scales. -/

section

lemma expand {k r : ℕ} (K : ℕ → ℕ) (hanti : ∀ s < r, K (s + 1) ≤ K s) (h0 : K 0 = k) (hr : K r = 0)
    (X : ℕ → ℕ → ℕ)
    (hX : ∀ L : ℕ, ∀ ψ : ℂ, ψ ^ 2 ^ L = 1 → ψ ≠ 1 →
      (L : ℝ) ≤ ∑ i ∈ range (4 * L), (1 - (ψ ^ X L i).re))
    (g : Finset (ZMod (2 ^ k))) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ s < r, ∀ i < 4 * (K s - K (s + 1)),
      (#{z ∈ g | z + ((2 ^ K s + 2 ^ K (s + 1) * X (K s - K (s + 1)) i : ℕ) : ZMod (2 ^ k)) ∉ g} : ℝ)
        ≤ E) :
    (#g : ℝ) * (2 ^ k - #g) ≤ 4 * r * 2 ^ k * E := by
  classical
  set χ : ZMod (2 ^ k) → ℂ := fun j => ZMod.stdAddChar j with hχ
  have hχM : ∀ j, χ j ^ 2 ^ k = 1 := by
    intro j
    rw [hχ]; dsimp only
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    have : ((2 ^ k : ℕ) : ZMod (2 ^ k)) = 0 := ZMod.natCast_self _
    rw [this, zero_mul, AddChar.map_zero_eq_one]
  set F : ZMod (2 ^ k) → ℝ := fun j => Complex.normSq (fc g j) with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => Complex.normSq_nonneg _
  let P : ℕ → ZMod (2 ^ k) → Prop := fun s j => χ j ^ 2 ^ K s = 1 ∧ χ j ^ 2 ^ K (s + 1) ≠ 1
  have hex : ∀ j, j ≠ 0 → ∃ s < r, P s j := by
    intro j hj
    by_contra hcon
    push Not at hcon
    have hall : ∀ s ≤ r, χ j ^ 2 ^ K s = 1 := by
      intro s
      induction s with
      | zero => intro _; rw [h0]; exact hχM j
      | succ s ih =>
        intro hs
        by_contra hne
        exact hcon s (by omega) ⟨ih (by omega), hne⟩
    have h1 := hall r le_rfl
    rw [hr, pow_zero, pow_one] at h1
    apply hj
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]; exact h1
  have hs : ∀ s ∈ range r, ∑ j, (if P s j then F j else 0) ≤ 4 * (2 ^ k * E) := by
    intro s hs
    have hsr := mem_range.1 hs
    have hle := hanti s hsr
    set L := K s - K (s + 1) with hL
    rcases Nat.eq_zero_or_pos L with hL0 | hL0
    · have hKK : K s = K (s + 1) := by omega
      have : ∀ j, ¬ P s j := fun j hj => hj.2 (hKK ▸ hj.1)
      simp only [this, ite_false, sum_const_zero]; positivity
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
    set a : ℕ → ℕ := fun i => 2 ^ K s + 2 ^ K (s + 1) * X L i with ha
    have key : L * ∑ j, (if P s j then F j else 0) ≤ L * (4 * (2 ^ k * E)) := by
      calc L * ∑ j, (if P s j then F j else 0)
          ≤ ∑ j, F j * ∑ i ∈ range (4 * L), (1 - (χ j ^ a i).re) := by
            rw [mul_sum]
            refine sum_le_sum fun j _ => ?_
            by_cases hP : P s j
            · rw [ite_eq_left hP, mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (hF0 j)
              have hψ : (χ j ^ 2 ^ K (s + 1)) ^ 2 ^ L = 1 := by
                rw [← pow_mul, ← pow_add, show K (s + 1) + L = K s by omega]; exact hP.1
              refine (hX L _ hψ hP.2).trans (le_of_eq ?_)
              refine sum_congr rfl fun i _ => ?_
              rw [ha]; dsimp only
              rw [pow_add, hP.1, one_mul, pow_mul]
            · rw [ite_eq_right hP, mul_zero]
              refine mul_nonneg (hF0 j) (sum_nonneg fun i _ => ?_)
              have h1 : ‖χ j ^ a i‖ = 1 := by
                rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (hχM j) (by positivity), one_pow]
              have h2 := (Complex.re_le_norm (χ j ^ a i)).trans h1.le
              linarith
        _ = ∑ i ∈ range (4 * L), (2 ^ k * (#{z ∈ g | z + (a i : ZMod (2 ^ k)) ∉ g} : ℝ)) := by
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            have := leave g (a i)
            push_cast at this ⊢
            exact this
        _ ≤ ∑ i ∈ range (4 * L), (2 ^ k * E) := by
            refine sum_le_sum fun i hi => ?_
            exact mul_le_mul_of_nonneg_left (hE s hsr i (mem_range.1 hi)) (by positivity)
        _ = L * (4 * (2 ^ k * E)) := by simp; ring
    exact le_of_mul_le_mul_left key hLr
  have h1 : (#g : ℝ) * (2 ^ k - #g) = ∑ j ∈ univ.erase 0, F j := by
    have h2 := parseval g
    rw [← add_sum_erase univ _ (mem_univ (0 : ZMod (2 ^ k))), fc_zero] at h2
    push_cast at h2
    rw [hF]; linarith
  rw [h1]
  calc ∑ j ∈ univ.erase 0, F j
      ≤ ∑ j ∈ univ.erase 0, ∑ s ∈ range r, (if P s j then F j else 0) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨s, hsr, hP⟩ := hex j (ne_of_mem_erase hj)
        have := single_le_sum (f := fun s => if P s j then F j else 0) (s := range r)
          (fun s _ => by split_ifs; exacts [hF0 j, le_rfl]) (mem_range.2 hsr)
        simpa [hP] using this
    _ ≤ ∑ j, ∑ s ∈ range r, (if P s j then F j else 0) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun j _ _ => sum_nonneg fun s _ => by split_ifs; exacts [hF0 j, le_rfl]
    _ = ∑ s ∈ range r, ∑ j, (if P s j then F j else 0) := sum_comm
    _ ≤ ∑ s ∈ range r, 4 * (2 ^ k * E) := sum_le_sum hs
    _ = _ := by simp; ring

end

/-! ### Growth of the densities in consecutive windows, and counting by windows. -/

section

lemma growth {β ρ η ε : ℝ} {r T W : ℕ} (m : ℕ → ℝ) (hβ : 0 < β) (hρ : 0 < ρ) (hr : 0 < r)
    (hη : η = β * ρ / (4 * r)) (hε : ε ≤ η / 2) (hερ : ε ≤ ρ) (hT : 1 ≤ T * (η / 2)) (hW : 2 * T < W)
    (h0 : β ≤ m 0) (hle : ∀ t < W, m t ≤ 1)
    (hstep : ∀ t, t + 2 < W → m t + m t * (1 - m t) / (4 * r) - ε ≤ m (t + 2))
    (hmono : ∀ t t', t ≤ t' → t' < W → m t - ε ≤ m t') :
    ∀ t, 2 * T ≤ t → t < W → 1 - 2 * ρ ≤ m t := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨n, hn, hmn⟩ : ∃ n ≤ T, 1 - ρ < m (2 * n) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ n ≤ T, β + n * (η / 2) ≤ m (2 * n) := by
      intro n
      induction n with
      | zero => intro _; simpa using h0
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := hcon n (by omega)
        have h3 := hstep (2 * n) (by omega)
        have h4 : β ≤ m (2 * n) := by
          have : 0 ≤ (n : ℝ) * (η / 2) := by positivity
          linarith
        have h5 : η ≤ m (2 * n) * (1 - m (2 * n)) / (4 * r) := by
          rw [hη]
          have : β * ρ ≤ m (2 * n) * (1 - m (2 * n)) :=
            mul_le_mul h4 (by linarith) hρ.le (by linarith)
          gcongr
        rw [show 2 * (n + 1) = 2 * n + 2 by ring]
        push_cast
        linarith
    have h1 := hall T le_rfl
    have h2 := hle (2 * T) hW
    linarith
  intro t ht htW
  have := hmono (2 * n) t (by omega) htW
  linarith

open scoped Classical in
lemma card_window (B : Set ℕ) (M : ℕ) [NeZero M] (t : ℕ) :
    #{z : ZMod M | t * M + z.val ∈ B} = #{x ∈ range M | t * M + x ∈ B} := by
  refine card_bij (fun z _ => z.val) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_range] at hz ⊢
    exact ⟨ZMod.val_lt z, hz⟩
  · intro a _ b _ h
    exact ZMod.val_injective M h
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    exact ⟨(x : ZMod M), by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1] using hx.2,
      by simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]⟩

open scoped Classical in
lemma card_windows (B : Set ℕ) (M : ℕ) [NeZero M] (W : ℕ) :
    #{x ∈ range (W * M) | x ∈ B} = ∑ t ∈ range W, #{z : ZMod M | t * M + z.val ∈ B} := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [sum_range_succ, ← ih, card_window, ← Nat.count_eq_card_filter_range,
      ← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range, add_mul, one_mul,
      Nat.count_add]

end

/-! ### From one window of length `M` to the second one after it. -/

section

open scoped Classical

/-- The residues modulo `M` of the elements of `B` in the `t`-th window. -/
noncomputable def win (B : Set ℕ) (M : ℕ) [NeZero M] (t : ℕ) : Finset (ZMod M) :=
  {z : ZMod M | t * M + z.val ∈ B}

variable {A B : Set ℕ} {M N W : ℕ} [NeZero M] {Bad : Finset ℕ}

lemma win_mono (hM : M ∈ A) (hN : W * M ≤ N)
    (hBad : ∀ a ∈ A, ∀ b ∈ B, a + b ≤ N → a + b ∉ B → a + b ∈ Bad) {z : ZMod M}
    (hz : z ∉ Bad.image (fun y : ℕ => (y : ZMod M))) {t t' : ℕ} (htt : t ≤ t') (ht' : t' < W)
    (h : z ∈ win B M t) : z ∈ win B M t' := by
  induction t', htt using Nat.le_induction with
  | base => exact h
  | succ t' _ ih =>
    have h1 := ih (by omega)
    simp only [win, mem_filter, mem_univ, true_and] at h1 ⊢
    by_contra hcon
    have e : M + (t' * M + z.val) = (t' + 1) * M + z.val := by ring
    have hlt : (t' + 1) * M + z.val ≤ N := by
      have h2 : (t' + 1 + 1) * M ≤ W * M := Nat.mul_le_mul_right _ ht'
      have := ZMod.val_lt z
      nlinarith
    refine hz (mem_image.2 ⟨_, hBad M hM _ h1 (e ▸ hlt) (e ▸ hcon), ?_⟩)
    push_cast
    simp

lemma win_step (hM : M ∈ A) (hN : W * M ≤ N)
    (hBad : ∀ a ∈ A, ∀ b ∈ B, a + b ≤ N → a + b ∉ B → a + b ∈ Bad) {a : ℕ} (ha : a ∈ A)
    (ha2 : a < 2 * M) {t : ℕ} (ht : t + 2 < W) :
    #(win B M t) + #{z ∈ win B M t | z + (a : ZMod M) ∉ win B M t} ≤ #(win B M (t + 2)) + #Bad := by
  set g := win B M t with hg
  set U := Bad.image (fun y : ℕ => (y : ZMod M)) with hU
  set G := ({z ∈ g | z + (a : ZMod M) ∉ g}).image (· + (a : ZMod M)) with hG
  have hGc : #G = #{z ∈ g | z + (a : ZMod M) ∉ g} := card_image_of_injective _ (add_left_injective _)
  have hdis : Disjoint g G := by
    rw [disjoint_right]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    exact (mem_filter.1 hy).2
  have hsub : g ∪ G ⊆ win B M (t + 2) ∪ U := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact mem_union_right _ hzU
    refine mem_union_left _ ?_
    rcases mem_union.1 hz with h | h
    · exact win_mono hM hN hBad hzU (by omega) ht h
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      have hyB := (mem_filter.1 hy).1
      rw [hg] at hyB
      simp only [win, mem_filter, mem_univ, true_and] at hyB
      set y₁ := a + (t * M + y.val) with hy₁
      have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
      have hyl := ZMod.val_lt y
      have hcast : (y₁ : ZMod M) = y + a := by
        rw [hy₁]; push_cast; simp [add_comm]
      have hval : (y + (a : ZMod M)).val = y₁ % M := by rw [← hcast, ZMod.val_natCast]
      have hlt : y₁ < (t + 3) * M := by rw [hy₁]; nlinarith
      have hyN : y₁ ≤ N := by
        have h2 : (t + 3) * M ≤ W * M := Nat.mul_le_mul_right _ (by omega)
        omega
      have hin : y₁ ∈ B := by
        by_contra hcon
        exact hzU (mem_image.2 ⟨y₁, hBad a ha _ hyB hyN hcon, hcast⟩)
      have ht1 : t ≤ y₁ / M := (Nat.le_div_iff_mul_le hMpos).2 (by rw [hy₁]; omega)
      have ht2 : y₁ / M < t + 3 := (Nat.div_lt_iff_lt_mul hMpos).2 hlt
      refine win_mono hM hN hBad hzU (show y₁ / M ≤ t + 2 by omega) ht ?_
      simp only [win, mem_filter, mem_univ, true_and]
      rw [hval, Nat.div_add_mod']
      exact hin
  calc _ = #(g ∪ G) := by rw [card_union_of_disjoint hdis, hGc]
    _ ≤ #(win B M (t + 2) ∪ U) := card_le_card hsub
    _ ≤ #(win B M (t + 2)) + #U := card_union_le _ _
    _ ≤ _ := by gcongr; exact card_image_le

lemma win_le (hM : M ∈ A) (hN : W * M ≤ N)
    (hBad : ∀ a ∈ A, ∀ b ∈ B, a + b ≤ N → a + b ∉ B → a + b ∈ Bad)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' < W) :
    #(win B M t) ≤ #(win B M t') + #Bad := by
  have hsub : win B M t ⊆ win B M t' ∪ Bad.image (fun y : ℕ => (y : ZMod M)) := by
    intro z hz
    by_cases hzU : z ∈ Bad.image (fun y : ℕ => (y : ZMod M))
    · exact mem_union_right _ hzU
    · exact mem_union_left _ (win_mono hM hN hBad hzU htt ht' hz)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by gcongr; exact card_image_le))

end

/-! ### The essential component and its counting function. -/

section

/-- The essential component: the powers of two, and for each admissible triple `(q, s, i)` the numbers
`2 ^ v + 2 ^ u * x` with `v = i * q ^ s`, `u = (i / q) * q ^ (s + 1)` and `x` one of the `4 * (v - u)`
shifts for the group of order `2 ^ (v - u)`. -/
def comp (r : ℕ) (X : ℕ → ℕ → ℕ) : Set ℕ :=
  {a | (∃ k, a = 2 ^ k) ∨ ∃ q s i j, 1 ≤ q ∧ s < r ∧ i < q ^ (r - s) ∧ 0 < i * q ^ s ∧
    (q - 1) ^ r ≤ 2 * (i * q ^ s) ∧ j < 4 * (i % q * q ^ s) ∧
    a = 2 ^ (i * q ^ s) + 2 ^ (i / q * q ^ (s + 1)) * X (i % q * q ^ s) j}

lemma ncard_comp_le (r : ℕ) (X : ℕ → ℕ → ℕ) (N K Q : ℕ) (hN : N < 2 ^ (K + 1))
    (hQ : ∀ q, 1 ≤ q → (q - 1) ^ r ≤ 2 * K → q ≤ Q) :
    (comp r X ∩ Set.Icc 1 N).ncard ≤ (K + 1) + Q * (r * (4 * Q ^ (r + 1))) := by
  classical
  set P : Finset ℕ := (range (K + 1)).image (2 ^ ·)
  set C : Finset ℕ := (Icc 1 Q).biUnion fun q => (range r).biUnion fun s =>
    (range (q ^ (r - s))).biUnion fun i => (range (4 * (i % q * q ^ s))).image fun j =>
      2 ^ (i * q ^ s) + 2 ^ (i / q * q ^ (s + 1)) * X (i % q * q ^ s) j with hC
  have hsub : comp r X ∩ Set.Icc 1 N ⊆ ((P ∪ C : Finset ℕ) : Set ℕ) := by
    rintro a ⟨ha, ha1, haN⟩
    rw [coe_union]
    rcases ha with ⟨k, rfl⟩ | ⟨q, s, i, j, hq, hs, hi, h0, hqv, hj, rfl⟩
    · left
      have : k < K + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (haN.trans_lt hN)
      exact mem_coe.2 (mem_image.2 ⟨k, mem_range.2 this, rfl⟩)
    · right
      have hv : i * q ^ s < K + 1 :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1
          (((Nat.le_add_right _ _).trans haN).trans_lt hN)
      have hqQ : q ≤ Q := hQ q hq (hqv.trans (by omega))
      simp only [hC, coe_biUnion, Set.mem_iUnion, mem_coe, mem_Icc, mem_range, mem_image]
      exact ⟨q, ⟨hq, hqQ⟩, s, hs, i, hi, j, hj, rfl⟩
  have hPc : #P ≤ K + 1 := card_image_le.trans (by simp)
  have hCc : #C ≤ Q * (r * (4 * Q ^ (r + 1))) := by
    refine (card_biUnion_le_card_mul _ _ (r * (4 * Q ^ (r + 1))) fun q hq => ?_).trans (by simp)
    have hq' := mem_Icc.1 hq
    refine (card_biUnion_le_card_mul _ _ (4 * Q ^ (r + 1)) fun s hs => ?_).trans (by simp)
    have hs' := mem_range.1 hs
    refine (card_biUnion_le_card_mul _ _ (4 * q ^ (s + 1)) fun i _ => ?_).trans ?_
    · refine card_image_le.trans ?_
      rw [card_range, pow_succ', ← mul_assoc, ← mul_assoc]
      gcongr
      exact (Nat.mod_lt _ hq'.1).le
    · rw [card_range]
      calc q ^ (r - s) * (4 * q ^ (s + 1)) = 4 * q ^ (r - s + (s + 1)) := by rw [pow_add]; ring
        _ = 4 * q ^ (r + 1) := by congr 2; omega
        _ ≤ 4 * Q ^ (r + 1) := by gcongr; exact hq'.2
  calc _ ≤ ((P ∪ C : Finset ℕ) : Set ℕ).ncard := Set.ncard_le_ncard hsub (finite_toSet _)
    _ = #(P ∪ C) := Set.ncard_coe_finset _
    _ ≤ #P + #C := card_union_le _ _
    _ ≤ _ := by gcongr

lemma eventually_count {r : ℕ} (hr : 0 < r) (X : ℕ → ℕ → ℕ) {c : ℝ} (hc : 2 / (r : ℝ) < c) :
    ∀ᶠ N : ℕ in atTop, ((comp r X ∩ Set.Icc 1 N).ncard : ℝ) ≤ Real.log N ^ (1 + c) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set D : ℝ := 3 + 4 * r * (2 ^ (r + 2) * 4 ^ (1 + 2 / (r : ℝ))) with hD
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hlog.eventually_ge_atTop 1
  have h2 := ((tendsto_rpow_atTop (sub_pos.2 hc)).comp hlog).eventually_ge_atTop D
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hx hDx hN1
  simp only [Function.comp] at hDx
  set x := Real.log N with hxd
  set K := Nat.log 2 N with hK
  have hKx : (K : ℝ) ≤ 2 * x := by
    have h3 : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h4 : (K : ℝ) * Real.log 2 ≤ x := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h3)
    have h5 := Real.log_two_gt_d9
    have h6 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  set y : ℝ := (4 * x) ^ ((r : ℝ)⁻¹) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by positivity)
  set Q := ⌊y⌋₊ + 1 with hQ
  have hcount := ncard_comp_le r X N K Q (Nat.lt_pow_succ_log_self (by norm_num) N) (by
    intro q hq hqK
    have h3 : ((q - 1 : ℕ) : ℝ) ≤ y := by
      rw [← Real.pow_rpow_inv_natCast (Nat.cast_nonneg (q - 1)) hr.ne', hy]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have : (((q - 1 : ℕ) : ℝ)) ^ r ≤ 2 * K := by exact_mod_cast hqK
      linarith
    have := Nat.le_floor h3
    omega)
  have hQy : (Q : ℝ) ≤ 2 * y := by
    rw [hQ]; push_cast
    linarith [Nat.floor_le (show 0 ≤ y by linarith)]
  have hypow : y ^ (r + 2) = (4 * x) ^ (1 + 2 / (r : ℝ)) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; push_cast; field_simp
  have hxp : x ≤ x ^ (1 + 2 / (r : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [div_pos (two_pos) hr'])
  have hx0 : 0 < x := by linarith
  calc ((comp r X ∩ Set.Icc 1 N).ncard : ℝ)
      ≤ ((K + 1) + Q * (r * (4 * Q ^ (r + 1))) : ℕ) := by exact_mod_cast hcount
    _ = K + 1 + 4 * r * (Q : ℝ) ^ (r + 2) := by push_cast; ring
    _ ≤ 3 * x + 4 * r * (2 * y) ^ (r + 2) := by gcongr; linarith
    _ = 3 * x + 4 * r * (2 ^ (r + 2) * 4 ^ (1 + 2 / (r : ℝ))) * x ^ (1 + 2 / (r : ℝ)) := by
        rw [mul_pow, hypow, Real.mul_rpow (by norm_num) hx0.le]; ring
    _ ≤ 3 * x ^ (1 + 2 / (r : ℝ)) +
        4 * r * (2 ^ (r + 2) * 4 ^ (1 + 2 / (r : ℝ))) * x ^ (1 + 2 / (r : ℝ)) := by gcongr
    _ = D * x ^ (1 + 2 / (r : ℝ)) := by rw [hD]; ring
    _ ≤ x ^ (c - 2 / (r : ℝ)) * x ^ (1 + 2 / (r : ℝ)) := by gcongr
    _ = x ^ (1 + c) := by rw [← Real.rpow_add hx0]; congr 1; ring

end

/-! ### The chain of scales of `k`, and expansion by elements of the component. -/

section

lemma comp_expand {r : ℕ} (hr : 0 < r) (X : ℕ → ℕ → ℕ) (hXlt : ∀ L i : ℕ, X L i < 2 ^ L)
    (hX : ∀ L : ℕ, ∀ ψ : ℂ, ψ ^ 2 ^ L = 1 → ψ ≠ 1 →
      (L : ℝ) ≤ ∑ i ∈ range (4 * L), (1 - (ψ ^ X L i).re))
    (k : ℕ) (g : Finset (ZMod (2 ^ k))) :
    ∃ a ∈ comp r X, a < 2 * 2 ^ k ∧
      (#g : ℝ) * (2 ^ k - #g) ≤ 4 * r * 2 ^ k * #{z ∈ g | z + (a : ZMod (2 ^ k)) ∉ g} := by
  classical
  set S : Finset ℕ := {a ∈ range (2 * 2 ^ k) | a ∈ comp r X} with hS
  have h1S : 1 ∈ S := by
    rw [hS, mem_filter, mem_range]
    exact ⟨by have := Nat.one_le_two_pow (n := k); omega, Or.inl ⟨0, rfl⟩⟩
  obtain ⟨a, haS, hmax⟩ := exists_max_image S
    (fun a : ℕ => #{z ∈ g | z + (a : ZMod (2 ^ k)) ∉ g}) ⟨1, h1S⟩
  rw [hS, mem_filter, mem_range] at haS
  refine ⟨a, haS.2, haS.1, ?_⟩
  -- the base `q`
  have hexq : ∃ q, k < q ^ r := ⟨k + 1, (Nat.lt_succ_self k).trans_le (Nat.le_self_pow hr.ne' _)⟩
  set q := Nat.find hexq with hq
  have hkq : k < q ^ r := Nat.find_spec hexq
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_pow hr.ne'] at hkq; omega
    · exact h
  have hqk : (q - 1) ^ r ≤ k := by
    have := Nat.find_min hexq (m := q - 1) (by omega)
    omega
  have hqs : ∀ s, 0 < q ^ s := fun s => pow_pos hq1 s
  have hu : ∀ s, k / q ^ s / q * q ^ (s + 1) = k / q ^ (s + 1) * q ^ (s + 1) := by
    intro s; rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hsplit : ∀ s, k / q ^ s * q ^ s =
      k / q ^ (s + 1) * q ^ (s + 1) + k / q ^ s % q * q ^ s := by
    intro s
    rw [← hu s]
    conv_lhs => rw [← Nat.div_add_mod (k / q ^ s) q]
    ring
  refine expand (fun s => k / q ^ s * q ^ s) (fun s _ => ?_) (by simp)
    (by simp [Nat.div_eq_of_lt hkq]) X hX g _ (Nat.cast_nonneg _) ?_
  · rw [hsplit s]; omega
  · intro s hs i hi
    have hL : k / q ^ s * q ^ s - k / q ^ (s + 1) * q ^ (s + 1) = k / q ^ s % q * q ^ s := by
      rw [hsplit s]; omega
    rw [hL] at hi ⊢
    have hL0 : 0 < k / q ^ s % q * q ^ s := by omega
    have hv0 : 0 < k / q ^ s * q ^ s := by rw [hsplit s]; omega
    have hvk : k / q ^ s * q ^ s ≤ k := Nat.div_mul_le_self _ _
    have hkv : k ≤ 2 * (k / q ^ s * q ^ s) := by
      have h1 : 0 < k / q ^ s := Nat.pos_of_mul_pos_right hv0
      have h2 := Nat.div_add_mod' k (q ^ s)
      have h3 := Nat.mod_lt k (hqs s)
      have h4 : q ^ s ≤ k / q ^ s * q ^ s := Nat.le_mul_of_pos_left _ h1
      omega
    have hx := hXlt (k / q ^ s % q * q ^ s) i
    have hlt : 2 ^ (k / q ^ (s + 1) * q ^ (s + 1)) * X (k / q ^ s % q * q ^ s) i <
        2 ^ (k / q ^ s * q ^ s) := by
      calc _ < 2 ^ (k / q ^ (s + 1) * q ^ (s + 1)) * 2 ^ (k / q ^ s % q * q ^ s) :=
            Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos _)
        _ = 2 ^ (k / q ^ s * q ^ s) := by rw [← Nat.pow_add, ← hsplit s]
    have hle : 2 ^ (k / q ^ s * q ^ s) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hvk
    have hmem : 2 ^ (k / q ^ s * q ^ s) +
        2 ^ (k / q ^ (s + 1) * q ^ (s + 1)) * X (k / q ^ s % q * q ^ s) i ∈ S := by
      rw [hS, mem_filter, mem_range]
      refine ⟨by omega, Or.inr ⟨q, s, k / q ^ s, i, hq1, hs, ?_, hv0, hqk.trans hkv, hi, ?_⟩⟩
      · rw [Nat.div_lt_iff_lt_mul (hqs s), ← pow_add]
        rwa [Nat.sub_add_cancel hs.le]
      · rw [hu s]
    exact_mod_cast hmax _ hmem

end

/-! ### From expansion at every scale to Schnirelmann density. -/

section

open scoped Classical

/-- `cnt A N` counts the elements of `A` in `{1, ..., N}`. -/
noncomputable def cnt (A : Set ℕ) (N : ℕ) : ℕ := #{a ∈ Ioc 0 N | a ∈ A}

lemma cnt_mono {B S : Set ℕ} (h : B ⊆ S) (n : ℕ) : cnt B n ≤ cnt S n := by
  unfold cnt
  refine card_le_card fun a ha => ?_
  rw [mem_filter] at ha ⊢
  exact ⟨ha.1, h ha.2⟩

/-- Any missing element of `B` lets the shift by `1` add a new element. -/
lemma cnt_succ {B S : Set ℕ} (hsub : B ⊆ S) (h0 : 0 ∈ B) (h1 : ∀ b ∈ B, 1 + b ∈ S) (N : ℕ) :
    cnt S N = N ∨ cnt B N + 1 ≤ cnt S N := by
  by_cases hall : ∀ n ≤ N, n ∈ B
  · left
    unfold cnt
    rw [filter_true_of_mem fun n hn => hsub (hall n (mem_Ioc.1 hn).2)]; simp
  · right
    push Not at hall
    have hex : ∃ n, n ≤ N ∧ n ∉ B := hall
    obtain ⟨hnN, hnB⟩ := Nat.find_spec hex
    set n := Nat.find hex
    have hn0 : n ≠ 0 := fun h => hnB (h ▸ h0)
    have hpred : n - 1 ∈ B := by
      by_contra hcon
      exact Nat.find_min hex (m := n - 1) (by omega) ⟨by omega, hcon⟩
    have hnS : n ∈ S := by
      have := h1 _ hpred
      rwa [show 1 + (n - 1) = n by omega] at this
    unfold cnt
    refine Nat.succ_le_of_lt (card_lt_card ⟨fun a ha => ?_, fun h => ?_⟩)
    · rw [mem_filter] at ha ⊢; exact ⟨ha.1, hsub ha.2⟩
    · exact hnB (mem_filter.1 (h (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, hnN⟩, hnS⟩))).2

lemma range_le_cnt (B : Set ℕ) {n N : ℕ} (h : n ≤ N + 1) : #{x ∈ range n | x ∈ B} ≤ cnt B N + 1 := by
  unfold cnt
  rw [← card_singleton 0]
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_range, mem_union, mem_Ioc, mem_singleton] at hx ⊢
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · exact Or.inr h0
  · exact Or.inl ⟨⟨h0, by omega⟩, hx.2⟩

/-- The main estimate for one large `N`. -/
lemma large {A B S : Set ℕ} {r : ℕ} (hr : 0 < r) (h2 : ∀ k, 2 ^ k ∈ A)
    (hexp : ∀ k, ∀ g : Finset (ZMod (2 ^ k)), ∃ a ∈ A, a < 2 * 2 ^ k ∧
      (#g : ℝ) * (2 ^ k - #g) ≤ 4 * r * 2 ^ k * #{z ∈ g | z + (a : ZMod (2 ^ k)) ∉ g})
    (hsub : B ⊆ S) (h0 : 0 ∈ B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ S)
    {β ρ η δ : ℝ} {T R N : ℕ} (hβ : 0 < β) (hβρ : β = 1 - 8 * ρ) (hρ : 0 < ρ)
    (hB : ∀ n, β * n ≤ cnt B n)
    (hη : η = β * ρ / (4 * r)) (hT : 1 ≤ T * (η / 2)) (hR : 2 * T + 3 ≤ R)
    (hRρ : 2 * T + 2 ≤ ρ * R) (hδ : δ = η / (4 * R)) (hN : R ≤ N) :
    (β + δ) * N ≤ cnt S N := by
  by_contra hcon
  push Not at hcon
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : 0 < R := by omega
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR0
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηρ : η ≤ ρ := by
    rw [hη, div_le_iff₀ (by positivity)]
    nlinarith
  -- the scale
  obtain ⟨k, hk1, hk2⟩ : ∃ k, R * 2 ^ k ≤ N ∧ N < 2 * R * 2 ^ k := by
    have hNR : N / R ≠ 0 := (Nat.div_pos hN hR0).ne'
    refine ⟨Nat.log 2 (N / R), ?_, ?_⟩
    · have := (Nat.le_div_iff_mul_le hR0).1 (Nat.pow_log_le_self 2 hNR)
      linarith
    · have := (Nat.div_lt_iff_lt_mul hR0).1 (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N / R))
      rw [pow_succ] at this; linarith
  set M := 2 ^ k with hM
  have hM0 : 0 < M := by positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMr : ((2 : ℝ) ^ k) = M := by rw [hM]; push_cast; rfl
  set W := N / M with hW
  have hRW : R ≤ W := (Nat.le_div_iff_mul_le hM0).2 hk1
  have hWN : W * M ≤ N := Nat.div_mul_le_self _ _
  have hNW : N < (W + 1) * M := by
    have := Nat.lt_div_mul_add (a := N) hM0
    rw [add_mul, one_mul]; exact this
  -- the bad set
  set Bad : Finset ℕ := {y ∈ Ioc 0 N | y ∈ S ∧ y ∉ B} with hBad
  have hBadc : cnt B N + #Bad = cnt S N := by
    unfold cnt
    rw [hBad, ← card_union_of_disjoint]
    · congr 1; ext y
      simp only [mem_union, mem_filter]
      constructor
      · rintro (h | h)
        exacts [⟨h.1, hsub h.2⟩, ⟨h.1, h.2.1⟩]
      · intro h
        by_cases hy : y ∈ B
        exacts [Or.inl ⟨h.1, hy⟩, Or.inr ⟨h.1, h.2, hy⟩]
    · rw [disjoint_left]
      intro y h1 h2
      exact (mem_filter.1 h2).2.2 (mem_filter.1 h1).2
  have hBadlt : (#Bad : ℝ) < δ * N := by
    have h1 := hB N
    have h2 : (cnt B N : ℝ) + #Bad = cnt S N := by exact_mod_cast hBadc
    linarith
  have hBadM : ∀ a ∈ A, ∀ b ∈ B, a + b ≤ N → a + b ∉ B → a + b ∈ Bad := by
    intro a ha b hb hle hnot
    rw [hBad, mem_filter, mem_Ioc]
    refine ⟨⟨Nat.pos_of_ne_zero fun h => hnot (h ▸ h0), hle⟩, hAB a ha b hb, hnot⟩
  have hεb : (#Bad : ℝ) ≤ η / 2 * M := by
    have h1 : (N : ℝ) ≤ 2 * R * M := by exact_mod_cast hk2.le
    have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
    calc (#Bad : ℝ) ≤ δ * (2 * R * M) := hBadlt.le.trans (by gcongr)
      _ = η / 2 * M := by rw [hδ]; field_simp; ring
  set m : ℕ → ℝ := fun t => (#(win B M t) : ℝ) / M with hm
  have hgrow := growth (β := β) (ρ := ρ) (η := η) (ε := η / 2) (r := r) (T := T) (W := W) m hβ hρ hr
    hη le_rfl (by linarith) hT (by omega) ?_ ?_ ?_ ?_
  · -- conclusion
    have hsum : (#{x ∈ range (W * M) | x ∈ B} : ℝ) = ∑ t ∈ range W, (#(win B M t) : ℝ) := by
      rw [card_windows]; push_cast; rfl
    have h1 : ((W : ℝ) - 2 * T) * ((1 - 2 * ρ) * M) ≤ ∑ t ∈ range W, (#(win B M t) : ℝ) := by
      calc ((W : ℝ) - 2 * T) * ((1 - 2 * ρ) * M) = ∑ t ∈ Ico (2 * T) W, (1 - 2 * ρ) * (M : ℝ) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]; push_cast; ring
        _ ≤ ∑ t ∈ Ico (2 * T) W, (#(win B M t) : ℝ) := by
            refine sum_le_sum fun t ht => ?_
            have ht' := mem_Ico.1 ht
            exact (le_div_iff₀ hM').1 (hgrow t ht'.1 ht'.2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
            (fun t ht => mem_range.2 (mem_Ico.1 ht).2) fun _ _ _ => Nat.cast_nonneg _
    have h3 : (#{x ∈ range (W * M) | x ∈ B} : ℝ) ≤ cnt B N + 1 := by
      exact_mod_cast range_le_cnt B (by omega)
    have h4 : (cnt B N : ℝ) ≤ cnt S N := by exact_mod_cast (Nat.le_add_right _ _).trans hBadc.le
    have hδρ : δ ≤ ρ := by
      rw [hδ, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR0
      nlinarith
    have h5 : (β + δ) * N ≤ (β + ρ) * ((W + 1) * M) := by
      have : (N : ℝ) ≤ (W + 1) * M := by exact_mod_cast hNW.le
      have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
      gcongr
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
    have hWR : ρ * R ≤ ρ * W := by gcongr
    have h6 : 1 * (M : ℝ) ≤
        (((W : ℝ) - 2 * T) * (1 - 2 * ρ) - (β + ρ) * (W + 1)) * M := by
      refine mul_le_mul_of_nonneg_right ?_ hM'.le
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      rw [hβρ]
      nlinarith [mul_nonneg hT0 hρ.le]
    have h7 : (((W : ℝ) - 2 * T) * (1 - 2 * ρ) - (β + ρ) * (W + 1)) * M =
      ((W : ℝ) - 2 * T) * ((1 - 2 * ρ) * M) - (β + ρ) * ((W + 1) * M) := by ring
    rw [hsum] at h3
    linarith
  · -- the first window
    have h1 : #(win B M 0) = #{x ∈ range M | x ∈ B} := by
      unfold win; rw [card_window]; simp
    have h3 : cnt B (M - 1) + 1 ≤ #{x ∈ range M | x ∈ B} := by
      unfold cnt
      rw [← card_insert_of_notMem (s := {a ∈ Ioc 0 (M - 1) | a ∈ B}) (a := 0) (by simp)]
      refine card_le_card fun x hx => ?_
      rw [mem_insert, mem_filter, mem_Ioc] at hx
      rw [mem_filter, mem_range]
      rcases hx with rfl | hx
      exacts [⟨hM0, h0⟩, ⟨by omega, hx.2⟩]
    have h4 := hB (M - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ M)] at h4
    push_cast at h4
    have h5 : (cnt B (M - 1) : ℝ) + 1 ≤ #(win B M 0) := by rw [h1]; exact_mod_cast h3
    show β ≤ (#(win B M 0) : ℝ) / M
    rw [le_div_iff₀ hM']
    nlinarith
  · intro t _
    show (#(win B M t) : ℝ) / M ≤ 1
    rw [div_le_one hM']
    have := card_le_univ (win B M t)
    rw [ZMod.card] at this
    exact_mod_cast this
  · intro t ht
    obtain ⟨a, haA, ha2, hexpa⟩ := hexp k (win B M t)
    have h1 := win_step (h2 k) hWN hBadM haA ha2 ht
    have h1' : (#(win B M t) : ℝ) + #{z ∈ win B M t | z + (a : ZMod M) ∉ win B M t} ≤
      #(win B M (t + 2)) + #Bad := by exact_mod_cast h1
    rw [hMr] at hexpa
    show (#(win B M t) : ℝ) / M + (#(win B M t) : ℝ) / M * (1 - (#(win B M t) : ℝ) / M) / (4 * r) -
      η / 2 ≤ (#(win B M (t + 2)) : ℝ) / M
    have h3 : (#(win B M t) : ℝ) / M * (1 - (#(win B M t) : ℝ) / M) / (4 * r) ≤
        (#{z ∈ win B M t | z + (a : ZMod M) ∉ win B M t} : ℝ) / M := by
      rw [div_le_div_iff₀ (by positivity) hM']
      have e : (#(win B M t) : ℝ) / M * (1 - (#(win B M t) : ℝ) / M) * M =
        (#(win B M t) : ℝ) * (M - #(win B M t)) / M := by field_simp
      rw [e, div_le_iff₀ hM']
      linarith
    have h4 : (#Bad : ℝ) / M ≤ η / 2 := (div_le_iff₀ hM').2 hεb
    have h5 := div_le_div_of_nonneg_right h1' hM'.le
    rw [add_div, add_div] at h5
    linarith
  · intro t t' htt ht'
    have h1 := win_le (h2 k) hWN hBadM htt ht'
    have h1' : (#(win B M t) : ℝ) ≤ #(win B M t') + #Bad := by exact_mod_cast h1
    have h4 : (#Bad : ℝ) / M ≤ η / 2 := (div_le_iff₀ hM').2 hεb
    have h5 := div_le_div_of_nonneg_right h1' hM'.le
    rw [add_div] at h5
    show (#(win B M t) : ℝ) / M - η / 2 ≤ (#(win B M t') : ℝ) / M
    linarith

/-- Expansion at every dyadic scale makes `A` an essential component. -/
theorem density_lt {A B : Set ℕ} {r : ℕ} (hr : 0 < r) (h2 : ∀ k, 2 ^ k ∈ A)
    (hexp : ∀ k, ∀ g : Finset (ZMod (2 ^ k)), ∃ a ∈ A, a < 2 * 2 ^ k ∧
      (#g : ℝ) * (2 ^ k - #g) ≤ 4 * r * 2 ^ k * #{z ∈ g | z + (a : ZMod (2 ^ k)) ∉ g})
    (hb0 : 0 < schnirelmannDensity B) (hb1 : schnirelmannDensity B < 1) :
    schnirelmannDensity B < schnirelmannDensity ((A ∪ {0}) + (B ∪ {0})) := by
  set β := schnirelmannDensity B with hβ
  set B₀ : Set ℕ := B ∪ {0} with hB₀
  set S : Set ℕ := (A ∪ {0}) + B₀ with hS
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h0 : 0 ∈ B₀ := Or.inr rfl
  have hsub : B₀ ⊆ S := fun b hb => ⟨0, Or.inr rfl, b, hb, zero_add b⟩
  have hAB : ∀ a ∈ A, ∀ b ∈ B₀, a + b ∈ S := fun a ha b hb => ⟨a, Or.inl ha, b, hb, rfl⟩
  have hB : ∀ n, β * n ≤ cnt B₀ n := by
    intro n
    exact schnirelmannDensity_mul_le_card_filter.trans
      (Nat.cast_le.2 (cnt_mono (fun b hb => Or.inl hb) n))
  set ρ := (1 - β) / 8 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  set η := β * ρ / (4 * r) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨T, hT⟩ := exists_nat_ge (2 / η)
  obtain ⟨R₁, hR₁⟩ := exists_nat_ge ((2 * T + 2) / ρ)
  set R := R₁ + 2 * T + 3 with hR
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  have hlarge : ∀ N, R ≤ N → (β + η / (4 * R)) * N ≤ cnt S N := fun N hN =>
    large (T := T) hr h2 hexp hsub h0 hAB hb0 (by rw [hρ]; ring) hρ0 hB hη
      (by rw [div_le_iff₀ hη0] at hT; linarith) (by omega)
      (by
        rw [div_le_iff₀ hρ0] at hR₁
        rw [hR]; push_cast
        have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
        nlinarith [mul_nonneg this hρ0.le]) rfl hN
  set β' := min (β + η / (4 * R)) (min (β + 1 / R) 1) with hβ'
  have hlt : β < β' := by
    have h1 : 0 < η / (4 * R) := by positivity
    have h3 : (0 : ℝ) < 1 / R := by positivity
    exact lt_min (by linarith) (lt_min (by linarith) hb1)
  refine hlt.trans_le (le_schnirelmannDensity_iff.2 fun n hn => ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  have key : β' * n ≤ cnt S n := by
    rcases le_or_gt R n with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le).trans (hlarge n h)
    · rcases cnt_succ hsub h0 (fun b hb => hAB 1 (h2 0) b hb) n with h1 | h1
      · rw [h1]
        exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hn'.le).trans
          (by rw [one_mul])
      · have h3 : (cnt B₀ n : ℝ) + 1 ≤ cnt S n := by exact_mod_cast h1
        have h4 : (n : ℝ) / R ≤ 1 := (div_le_one hR0).2 (by exact_mod_cast h.le)
        calc β' * n ≤ (β + 1 / R) * n :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hn'.le
          _ = β * n + n / R := by ring
          _ ≤ cnt S n := by linarith [hB n]
  exact key

end

end RuzsaSharp

namespace Erdos37

/--
Ruzsa [Ru87] proved that for any $c>0$ there exists an essential component $A$ for which
$\lvert A\cap \{1,\ldots,N\}\rvert \leq (\log N)^{1+c}$ for all large $N$.
-/
theorem erdos_37.variants.ruzsa_sharp (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, A.IsEssentialComponent ∧ ∀ᶠ N : ℕ in atTop,
      ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ Real.log N ^ (1 + c) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / c)
  have hr' : (0 : ℝ) < r := (div_pos two_pos hc).trans hr
  have hr0 : 0 < r := by exact_mod_cast hr'
  choose X hXlt hX using RuzsaSharp.exists_shifts
  refine ⟨RuzsaSharp.comp r X, fun B => ?_, RuzsaSharp.eventually_count hr0 X ?_⟩
  · dsimp only
    intro h0 h1
    exact RuzsaSharp.density_lt hr0 (fun k => Or.inl ⟨k, rfl⟩) (RuzsaSharp.comp_expand hr0 X hXlt hX) h0 h1
  · rw [div_lt_iff₀ hr']
    rw [div_lt_iff₀ hc] at hr
    linarith

end Erdos37
