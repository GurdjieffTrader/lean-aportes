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

public import LeanAportes.QuadraticMatchings.Indep

@[expose] public section

/-! Down-compression and the choice of five coordinates with small fibers (the argument of
Theorem 3.2 of Dvořák and Fink, after Wiener). -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {n : ℕ}

/-- Set the coordinate `i` to `false`. -/
def down (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i false

/-- The points of `F` that agree with `x` outside `D`. -/
def fib (F : Finset (Fin n → Bool)) (D : Finset (Fin n)) (x : Fin n → Bool) : Finset (Fin n → Bool) :=
  F.filter (fun y => ∀ i ∉ D, y i = x i)

/-- The compression map. -/
def cf (i : Fin n) (F : Finset (Fin n → Bool)) (x : Fin n → Bool) : Fin n → Bool :=
  if x i = true ∧ down i x ∉ F then down i x else x

/-- Compression of `F` in the coordinate `i`. -/
def shift (i : Fin n) (F : Finset (Fin n → Bool)) : Finset (Fin n → Bool) := F.image (cf i F)

/-- The number of `true` coordinates. -/
def w1 (x : Fin n → Bool) : ℕ := #(univ.filter (fun j => x j = true))

def wt (F : Finset (Fin n → Bool)) : ℕ := ∑ x ∈ F, w1 x

/-- `F` has fibers at least as large as those of `G`. -/
def Dom (F G : Finset (Fin n → Bool)) : Prop := ∀ D x, ∃ x', #(fib G D x) ≤ #(fib F D x')

def DownClosed (F : Finset (Fin n → Bool)) : Prop := ∀ x ∈ F, ∀ i, x i = true → down i x ∈ F

lemma down_apply_self (i : Fin n) (x : Fin n → Bool) : down i x i = false := by simp [down]

lemma down_apply_ne {i j : Fin n} (h : j ≠ i) (x : Fin n → Bool) : down i x j = x j := by
  simp [down, Function.update_of_ne h]

lemma down_of_false {i : Fin n} {x : Fin n → Bool} (h : x i = false) : down i x = x := by
  funext j; by_cases hj : j = i
  · subst hj; rw [down_apply_self, h]
  · rw [down_apply_ne hj]

lemma eq_of_down_eq {i : Fin n} {x y : Fin n → Bool} (h : down i x = down i y) (hi : x i = y i) :
    x = y := by
  funext j; by_cases hj : j = i
  · subst hj; exact hi
  · rw [← down_apply_ne hj x, ← down_apply_ne hj y, h]

lemma cf_injOn (i : Fin n) (F : Finset (Fin n → Bool)) : Set.InjOn (cf i F) (↑F : Set _) := by
  intro x hx y hy hxy
  simp only [cf] at hxy
  split_ifs at hxy with h1 h2 h2
  · exact eq_of_down_eq hxy (h1.1.trans h2.1.symm)
  · exfalso; apply h1.2; rw [hxy]; exact hy
  · exfalso; apply h2.2; rw [← hxy]; exact hx
  · exact hxy

lemma card_shift (i : Fin n) (F : Finset (Fin n → Bool)) : #(shift i F) = #F :=
  card_image_of_injOn (cf_injOn i F)

lemma down_mem_shift {i : Fin n} {F : Finset (Fin n → Bool)} {y : Fin n → Bool} (hy : y ∈ F) :
    down i y ∈ shift i F := by
  rw [shift, mem_image]
  by_cases hyi : y i = true
  · by_cases hd : down i y ∈ F
    · refine ⟨down i y, hd, ?_⟩
      simp [cf, down_apply_self]
    · exact ⟨y, hy, by simp [cf, hyi, hd]⟩
  · refine ⟨y, hy, ?_⟩
    rw [down_of_false (by simpa using hyi)]
    simp [cf, hyi]

lemma w1_down {i : Fin n} {x : Fin n → Bool} (h : x i = true) : w1 (down i x) + 1 = w1 x := by
  rw [w1, w1, show univ.filter (fun j => x j = true) =
    insert i (univ.filter (fun j => down i x j = true)) from ?_, card_insert_of_notMem]
  · simp [down_apply_self]
  · ext j
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [down_apply_ne hj, hj]

lemma w1_cf_le (i : Fin n) (F : Finset (Fin n → Bool)) (x : Fin n → Bool) : w1 (cf i F x) ≤ w1 x := by
  simp only [cf]; split_ifs with h
  · have := w1_down h.1; omega
  · exact le_refl _

lemma wt_shift_lt {i : Fin n} {F : Finset (Fin n → Bool)} {x : Fin n → Bool} (hx : x ∈ F)
    (hxi : x i = true) (hd : down i x ∉ F) : wt (shift i F) < wt F := by
  rw [wt, wt, shift, sum_image (cf_injOn i F)]
  apply sum_lt_sum (fun y _ => w1_cf_le i F y)
  refine ⟨x, hx, ?_⟩
  simp only [cf, hxi, hd, true_and, not_false_eq_true, ite_true]
  have := w1_down hxi; omega

lemma dom_refl (F : Finset (Fin n → Bool)) : Dom F F := fun _ x => ⟨x, le_refl _⟩

lemma dom_trans {F G H : Finset (Fin n → Bool)} (h1 : Dom F G) (h2 : Dom G H) : Dom F H := by
  intro D x
  obtain ⟨x', hx'⟩ := h2 D x
  obtain ⟨x'', hx''⟩ := h1 D x'
  exact ⟨x'', hx'.trans hx''⟩

lemma dom_shift (i : Fin n) (F : Finset (Fin n → Bool)) : Dom (shift i F) F := by
  intro D x
  by_cases hiD : i ∈ D
  · refine ⟨x, card_le_card_of_injOn (cf i F) ?_ ?_⟩
    · intro y hy
      obtain ⟨hyF, hyx⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_image_of_mem _ hyF, fun j hj => ?_⟩
      have hji : j ≠ i := fun h => hj (h ▸ hiD)
      simp only [cf]; split_ifs
      · rw [down_apply_ne hji]; exact hyx j hj
      · exact hyx j hj
    · intro y hy z hz h
      exact cf_injOn i F (mem_filter.mp hy).1 (mem_filter.mp hz).1 h
  · refine ⟨down i x, card_le_card_of_injOn (down i) ?_ ?_⟩
    · intro y hy
      obtain ⟨hyF, hyx⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨down_mem_shift hyF, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; rw [down_apply_self, down_apply_self]
      · rw [down_apply_ne hji, down_apply_ne hji]; exact hyx j hj
    · intro y hy z hz h
      exact eq_of_down_eq h (((mem_filter.mp hy).2 i hiD).trans ((mem_filter.mp hz).2 i hiD).symm)

theorem exists_downClosed (S : Finset (Fin n → Bool)) :
    ∃ G, #G = #S ∧ Dom G S ∧ DownClosed G := by
  suffices h : ∀ k, ∀ F : Finset (Fin n → Bool), wt F = k → #F = #S → Dom F S →
      ∃ G, #G = #S ∧ Dom G S ∧ DownClosed G from h _ S rfl rfl (dom_refl S)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro F hk hc hd
  by_cases hdc : DownClosed F
  · exact ⟨F, hc, hd, hdc⟩
  · simp only [DownClosed, not_forall] at hdc
    obtain ⟨x, hx, i, hxi, hdx⟩ := hdc
    exact ih _ (hk ▸ wt_shift_lt hx hxi hdx) (shift i F) rfl (by rw [card_shift, hc])
      (dom_trans (dom_shift i F) hd)

lemma DownClosed.mem_of_le {G : Finset (Fin n → Bool)} (hG : DownClosed G) {x y : Fin n → Bool}
    (hx : x ∈ G) (hyx : ∀ j, y j = true → x j = true) : y ∈ G := by
  suffices h : ∀ T : Finset (Fin n), ∀ x ∈ G, (∀ j, y j = true → x j = true) →
      (∀ j, x j = true → y j = false → j ∈ T) → y ∈ G by
    exact h univ x hx hyx (fun j _ _ => mem_univ j)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro x hx hyx hT
    have : x = y := by
      funext j
      cases hy : y j
      · cases hxj : x j
        · rfl
        · exact absurd (hT j hxj hy) (notMem_empty j)
      · exact hyx j hy
    exact this ▸ hx
  | insert i T _ ih =>
    intro x hx hyx hT
    by_cases hd : x i = true ∧ y i = false
    · apply ih (down i x) (hG x hx i hd.1)
      · intro j hj
        by_cases hji : j = i
        · subst hji; rw [hd.2] at hj; exact absurd hj (by decide)
        · rw [down_apply_ne hji]; exact hyx j hj
      · intro j hj hyj
        by_cases hji : j = i
        · subst hji; rw [down_apply_self] at hj; exact absurd hj (by decide)
        · rw [down_apply_ne hji] at hj
          rcases mem_insert.mp (hT j hj hyj) with h | h
          · exact absurd h hji
          · exact h
    · apply ih x hx hyx
      intro j hj hyj
      rcases mem_insert.mp (hT j hj hyj) with h | h
      · subst h; exact absurd ⟨hj, hyj⟩ hd
      · exact h

/-- The indicator vector of a set of coordinates. -/
def ind (t : Finset (Fin n)) : Fin n → Bool := fun j => decide (j ∈ t)

lemma ind_injective : Function.Injective (ind (n := n)) := by
  intro s t h
  ext j
  have := congrFun h j
  simpa [ind] using this

lemma numeric (hn : 11 ≤ n) (u e : ℕ) (hun : u ≤ n) (hu : n ≤ u + 4)
    (hue : 1 + u + e ≤ 2 * ((n ^ 2 + 4 * n) / 16)) :
    ((5 - (n - u) : ℕ) - 1 : ℤ) * (u + 2 * e) < (u : ℤ) ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = (n ^ 2 + 4 * n) / 16 := ⟨_, rfl⟩
  rw [← hq] at hue
  have hq1 : 16 * q ≤ n ^ 2 + 4 * n := by rw [hq]; exact Nat.mul_div_le _ _
  have hq2 : n ^ 2 + 4 * n < 16 * q + 16 := by
    have := Nat.div_add_mod (n ^ 2 + 4 * n) 16
    have := Nat.mod_lt (n ^ 2 + 4 * n) (show 16 > 0 by norm_num)
    rw [hq]; omega
  have ht1 : 3 * n + 4 ≤ 4 * q - 2 := by
    rcases Nat.lt_or_ge n 12 with h12 | h12
    · obtain rfl : n = 11 := by omega
      norm_num at hq1 hq2
      omega
    · have hsq : 12 * n ≤ n ^ 2 := by nlinarith
      clear hq
      generalize n ^ 2 = N2 at *
      omega
  have ht2 : 4 * (4 * q - 2) < n ^ 2 + 4 * n := by omega
  set t := 4 * q - 2 with ht
  have hk : ((5 - (n - u) : ℕ) : ℤ) - 1 = 4 - n + u := by
    rw [Nat.cast_sub (by omega : n - u ≤ 5), Nat.cast_sub hun]; push_cast; ring
  rw [hk]
  have he : (u : ℤ) + 2 * e ≤ t - u := by
    have : 2 + 2 * u + 2 * e ≤ 4 * q := by omega
    have h' : (t : ℤ) = 4 * q - 2 := by rw [ht]; push_cast [show 2 ≤ 4 * q by omega]; ring
    rw [h']; linarith
  have hk0 : (0 : ℤ) ≤ 4 - n + u := by have : (n : ℤ) ≤ u + 4 := by exact_mod_cast hu
                                       linarith
  have hid : (u : ℤ) ^ 2 - (4 - n + u) * (t - u) =
      ((n : ℤ) ^ 2 + 4 * n - 4 * t) + (n - u) * (t - n - 4 - 2 * u) := by ring
  have h1 : (0 : ℤ) < (n : ℤ) ^ 2 + 4 * n - 4 * t := by
    have : ((4 * t : ℕ) : ℤ) < ((n ^ 2 + 4 * n : ℕ) : ℤ) := by exact_mod_cast ht2
    push_cast at this; linarith
  have h2 : (0 : ℤ) ≤ (n - u) * (t - n - 4 - 2 * u) := by
    apply mul_nonneg
    · have : (u : ℤ) ≤ n := by exact_mod_cast hun
      linarith
    · have : ((3 * n + 4 : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht1
      have : (u : ℤ) ≤ n := by exact_mod_cast hun
      push_cast at *; linarith
  calc (4 - n + u : ℤ) * (u + 2 * e) ≤ (4 - n + u) * (t - u) := mul_le_mul_of_nonneg_left he hk0
    _ < (u : ℤ) ^ 2 := by linarith

end LeanAportes.QuadraticMatchings
