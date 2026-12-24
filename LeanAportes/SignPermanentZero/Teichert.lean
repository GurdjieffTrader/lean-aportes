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

/-! Teichert's matrix and the sign-reversing involution on permutations. -/
open Finset Equiv

namespace LeanAportes.SignPermanentZero

/-- `a mod 2m` once `a` is written as `2m q + s` with `0 ≤ s < 2m`. -/
theorem emod_char (m : ℤ) (a q s : ℤ) (h0 : 0 ≤ s) (h1 : s < 2 * m) (ha : a = 2 * m * q + s) :
    a % (2 * m) = s := by
  rw [ha, Int.add_comm, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt h0 h1

theorem flipA (m : ℤ) (hm : 0 < m) (d : ℤ) : m ≤ (-1 - d) % (2 * m) ↔ ¬ m ≤ d % (2 * m) := by
  have h0 := Int.emod_nonneg d (by omega : (2 * m) ≠ 0)
  have h1 := Int.emod_lt_of_pos d (by omega : 0 < 2 * m)
  have hd := (Int.mul_ediv_add_emod d (2 * m)).symm
  rw [emod_char m (-1 - d) (-(d / (2 * m)) - 1) (2 * m - 1 - d % (2 * m)) (by omega) (by omega)
    (by linear_combination -hd)]
  omega

theorem flipB (m : ℤ) (hm : 0 < m) (d : ℤ) : m ≤ (m - 1 - d) % (2 * m) ↔ m ≤ d % (2 * m) := by
  have h0 := Int.emod_nonneg d (by omega : (2 * m) ≠ 0)
  have h1 := Int.emod_lt_of_pos d (by omega : 0 < 2 * m)
  have hd := (Int.mul_ediv_add_emod d (2 * m)).symm
  by_cases hr : d % (2 * m) ≤ m - 1
  · rw [emod_char m (m - 1 - d) (-(d / (2 * m))) (m - 1 - d % (2 * m)) (by omega) (by omega)
      (by linear_combination -hd)]
    omega
  · rw [emod_char m (m - 1 - d) (-(d / (2 * m)) - 1) (3 * m - 1 - d % (2 * m)) (by omega)
      (by omega) (by linear_combination -hd)]
    omega

/-- Only the class of `c` modulo `2m` matters in `(c - d) mod 2m`. -/
theorem emod_shift (m c q d : ℤ) : (c + 2 * m * q - d) % (2 * m) = (c - d) % (2 * m) := by
  rw [show c + 2 * m * q - d = (c - d) + 2 * m * q by ring, Int.add_mul_emod_self_left]

/-- Entry `(i, j)` of Teichert's matrix, counting from 0: `-1` in the top `m` rows when
`(j - i) mod 2m ≥ m`, and `1` everywhere else. -/
def T (m i j : ℕ) : ℤ := if i < m ∧ (m : ℤ) ≤ ((j : ℤ) - i) % (2 * m) then -1 else 1

/-- The row permutation for `b`, the least value not taken on the top rows. -/
def ρf (m b i : ℕ) : ℕ :=
  if m ≤ i then i else if b = m then (if i = 0 then 0 else m - i) else if i ≤ b then b - i else m + b - i

/-- The column permutation for the same `b`. -/
def κf (n m b x : ℕ) : ℕ :=
  if b = m then (if x < m then m - 1 - x else x) else if x < b then b - 1 - x else if x = b then x else
    n + b - x

theorem entry_top (n m b i x : ℕ) (hm : 0 < m) (Q : ℕ) (hQ : n + 1 = 2 * m * Q + m)
    (hb : b < m) (hi : i < m) (hx : x < n) (hxb : x ≠ b) :
    T m (ρf m b i) (κf n m b x) =
      (if b < i then -1 else 1) * (if x < b then -1 else 1) * T m i x := by
  have hρ : ρf m b i < m := by unfold ρf; split_ifs <;> omega
  have hQz : (n : ℤ) + 1 = 2 * m * Q + m := by exact_mod_cast hQ
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  simp only [T, hi, hρ, true_and]
  rcases Nat.lt_or_ge b i with hbi | hbi <;> rcases Nat.lt_or_ge x b with hxb' | hxb'
  · have e : ((κf n m b x : ℕ) : ℤ) - (ρf m b i : ℕ) = (m - 1 + 2 * m * (-1) - ((x : ℤ) - i)) := by
      have h1 : ((κf n m b x : ℕ) : ℤ) = b - 1 - x := by unfold κf; split_ifs <;> omega
      have h2 : ((ρf m b i : ℕ) : ℤ) = m + b - i := by unfold ρf; split_ifs <;> omega
      rw [h1, h2]; ring
    rw [e, emod_shift]; simp only [flipB _ hmz]
    rw [ite_eq_left hbi, ite_eq_left hxb']
    by_cases hP : (m : ℤ) ≤ ((x : ℤ) - i) % (2 * m) <;> simp [hP]
  · have e : ((κf n m b x : ℕ) : ℤ) - (ρf m b i : ℕ) = (-1 + 2 * m * Q - ((x : ℤ) - i)) := by
      have h1 : ((κf n m b x : ℕ) : ℤ) = n + b - x := by unfold κf; split_ifs <;> omega
      have h2 : ((ρf m b i : ℕ) : ℤ) = m + b - i := by unfold ρf; split_ifs <;> omega
      rw [h1, h2]; linear_combination hQz
    rw [e, emod_shift]; simp only [flipA _ hmz]
    rw [ite_eq_left hbi, ite_eq_right (by omega : ¬ x < b)]
    by_cases hP : (m : ℤ) ≤ ((x : ℤ) - i) % (2 * m) <;> simp [hP]
  · have e : ((κf n m b x : ℕ) : ℤ) - (ρf m b i : ℕ) = (-1 - ((x : ℤ) - i)) := by
      have h1 : ((κf n m b x : ℕ) : ℤ) = b - 1 - x := by unfold κf; split_ifs <;> omega
      have h2 : ((ρf m b i : ℕ) : ℤ) = b - i := by unfold ρf; split_ifs <;> omega
      rw [h1, h2]; ring
    rw [e]; simp only [flipA _ hmz]
    rw [ite_eq_right (by omega : ¬ b < i), ite_eq_left hxb']
    by_cases hP : (m : ℤ) ≤ ((x : ℤ) - i) % (2 * m) <;> simp [hP]
  · have e : ((κf n m b x : ℕ) : ℤ) - (ρf m b i : ℕ) = (m - 1 + 2 * m * Q - ((x : ℤ) - i)) := by
      have h1 : ((κf n m b x : ℕ) : ℤ) = n + b - x := by unfold κf; split_ifs <;> omega
      have h2 : ((ρf m b i : ℕ) : ℤ) = b - i := by unfold ρf; split_ifs <;> omega
      rw [h1, h2]; linear_combination hQz
    rw [e, emod_shift]; simp only [flipB _ hmz]
    rw [ite_eq_right (by omega : ¬ b < i), ite_eq_right (by omega : ¬ x < b)]
    by_cases hP : (m : ℤ) ≤ ((x : ℤ) - i) % (2 * m) <;> simp [hP]

/-- The case where the top rows take exactly the values `0, …, m - 1`. Wanless's involution is not
defined there; the block is the matrix with `-1` strictly below the diagonal. -/
theorem entry_stair (n m i x : ℕ) (hm : 0 < m) (hi : i < m) (hx : x < m) :
    T m (ρf m m i) (κf n m m x) = (if 0 < i then -1 else 1) * T m i x := by
  have hρ : ρf m m i < m := by unfold ρf; split_ifs <;> omega
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  simp only [T, hi, hρ, true_and]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have h1 : ((κf n m m x : ℕ) : ℤ) = m - 1 - x := by unfold κf; split_ifs <;> omega
    have h2 : ((ρf m m 0 : ℕ) : ℤ) = 0 := by unfold ρf; split_ifs <;> omega
    rw [h1, h2, emod_char (m : ℤ) _ 0 (m - 1 - x) (by omega) (by omega) (by ring),
      emod_char (m : ℤ) _ 0 (x : ℤ) (by omega) (by omega) (by ring)]
    rw [ite_eq_right (by omega : ¬ (m : ℤ) ≤ m - 1 - x), ite_eq_right (by omega : ¬ (m : ℤ) ≤ x),
      ite_eq_right (lt_irrefl 0), one_mul]
  · have e : ((κf n m m x : ℕ) : ℤ) - (ρf m m i : ℕ) = (-1 - ((x : ℤ) - i)) := by
      have h1 : ((κf n m m x : ℕ) : ℤ) = m - 1 - x := by unfold κf; split_ifs <;> omega
      have h2 : ((ρf m m i : ℕ) : ℤ) = m - i := by unfold ρf; split_ifs <;> omega
      rw [h1, h2]; ring
    rw [e]; simp only [flipA _ hmz]
    by_cases hP : (m : ℤ) ≤ ((x : ℤ) - i) % (2 * m) <;> simp [hP, hi0]

theorem ρf_lt {n m b i : ℕ} (hmn : m ≤ n) (hb : b ≤ m) (hi : i < n) : ρf m b i < n := by
  unfold ρf; split_ifs <;> omega

theorem ρf_invol {m b i : ℕ} (hb : b ≤ m) : ρf m b (ρf m b i) = i := by
  unfold ρf; split_ifs <;> omega

theorem ρf_top {m b i : ℕ} (hb : b ≤ m) (hi : i < m) : ρf m b i < m := by
  unfold ρf; split_ifs <;> omega

theorem ρf_bot {m b i : ℕ} (hi : m ≤ i) : ρf m b i = i := by
  unfold ρf; simp [hi]

theorem κf_lt {n m b x : ℕ} (hmn : m ≤ n) (hb : b ≤ m) (hx : x < n) : κf n m b x < n := by
  unfold κf; split_ifs <;> omega

theorem κf_invol {n m b x : ℕ} (hx : x < n) :
    κf n m b (κf n m b x) = x := by
  unfold κf; split_ifs <;> omega

theorem κf_self {n m b : ℕ} : κf n m b b = b := by
  unfold κf; split_ifs <;> omega

theorem κf_lt_b {n m b x : ℕ} (hx : x < b) : κf n m b x < b := by
  unfold κf; split_ifs <;> omega

/-- The two permutations, for `b ≤ m ≤ n`. -/
def ρp {n m : ℕ} (hmn : m ≤ n) (b : ℕ) (hb : b ≤ m) : Perm (Fin n) :=
  Function.Involutive.toPerm (fun i => ⟨ρf m b i, ρf_lt hmn hb i.2⟩)
    (fun _ => Fin.ext (ρf_invol hb))

def κp {n m : ℕ} (hmn : m ≤ n) (b : ℕ) (hb : b ≤ m) : Perm (Fin n) :=
  Function.Involutive.toPerm (fun x => ⟨κf n m b x, κf_lt hmn hb x.2⟩)
    (fun x => Fin.ext (κf_invol x.2))

@[simp] theorem ρp_val {n m : ℕ} (hmn : m ≤ n) (b : ℕ) (hb : b ≤ m) (i : Fin n) :
    (ρp hmn b hb i).val = ρf m b i := rfl

@[simp] theorem κp_val {n m : ℕ} (hmn : m ≤ n) (b : ℕ) (hb : b ≤ m) (x : Fin n) :
    (κp hmn b hb x).val = κf n m b x := rfl

/-- `y` is the value of one of the top `m` rows. -/
def Hit {n : ℕ} (m : ℕ) (σ : Perm (Fin n)) (y : ℕ) : Prop := ∃ i : Fin n, i.val < m ∧ (σ i).val = y

theorem exists_not_hit {n : ℕ} (m : ℕ) (σ : Perm (Fin n)) : ∃ y, ¬ Hit m σ y :=
  ⟨n, fun ⟨i, _, h⟩ => by have := (σ i).2; omega⟩

open Classical in
/-- The least value not taken on the top rows. -/
noncomputable def β {n : ℕ} (m : ℕ) (σ : Perm (Fin n)) : ℕ := Nat.find (exists_not_hit m σ)

theorem β_spec {n : ℕ} (m : ℕ) (σ : Perm (Fin n)) : ¬ Hit m σ (β m σ) := by
  classical exact Nat.find_spec (exists_not_hit m σ)

theorem β_min {n : ℕ} (m : ℕ) (σ : Perm (Fin n)) {y : ℕ} (hy : y < β m σ) : Hit m σ y := by
  classical
  by_contra h
  exact absurd (Nat.find_min' (exists_not_hit m σ) h) (by unfold β at hy; omega)

theorem β_eq {n : ℕ} (m : ℕ) (σ : Perm (Fin n)) {b : ℕ} (h1 : ¬ Hit m σ b)
    (h2 : ∀ y < b, Hit m σ y) : β m σ = b := by
  classical
  unfold β
  rw [Nat.find_eq_iff]
  exact ⟨h1, fun y hy hn => hn (h2 y hy)⟩

/-- There are at most `m` top rows. -/
theorem card_top {n : ℕ} (m : ℕ) : (univ.filter (fun i : Fin n => i.val < m)).card ≤ m := by
  calc (univ.filter (fun i : Fin n => i.val < m)).card ≤ (range m).card :=
        Finset.card_le_card_of_injOn (fun i : Fin n => i.val)
          (fun i hi => by simp at hi ⊢; exact hi) (fun i _ j _ h => Fin.ext h)
    _ = m := card_range m

theorem β_le {n : ℕ} (m : ℕ) (σ : Perm (Fin n)) : β m σ ≤ m := by
  by_contra hc
  have hsub : range (m + 1) ⊆ (univ.filter (fun i : Fin n => i.val < m)).image (fun i => (σ i).val) := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := β_min m σ (y := y) (by simp at hy; omega)
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, hiy⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_top (n := n) m))
  simp at this

/-- If `β = m`, the top rows take exactly the values `0, …, m - 1`. -/
theorem stair_lt {n : ℕ} (m : ℕ) (σ : Perm (Fin n)) (h : β m σ = m) (i : Fin n) (hi : i.val < m) :
    (σ i).val < m := by
  by_contra hc
  have hsub : insert (σ i).val (range m) ⊆
      (univ.filter (fun i : Fin n => i.val < m)).image (fun i => (σ i).val) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_range] at hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | hy
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨j, hj, hjy⟩ := β_min m σ (y := y) (by omega)
      exact ⟨j, hj, hjy⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_top (n := n) m))
  rw [Finset.card_insert_of_notMem (by simp; omega)] at this
  simp at this

theorem ρp_invol {n m : ℕ} (hmn : m ≤ n) (b : ℕ) (hb : b ≤ m) (i : Fin n) :
    ρp hmn b hb (ρp hmn b hb i) = i := Fin.ext (ρf_invol hb)

theorem κp_invol {n m : ℕ} (hmn : m ≤ n) (b : ℕ) (hb : b ≤ m) (x : Fin n) :
    κp hmn b hb (κp hmn b hb x) = x := Fin.ext (κf_invol x.2)

theorem ρp_congr {n m : ℕ} (hmn : m ≤ n) {b b' : ℕ} (hb : b ≤ m) (hb' : b' ≤ m) (h : b = b') :
    ρp hmn b hb = ρp hmn b' hb' := by subst h; rfl

theorem κp_congr {n m : ℕ} (hmn : m ≤ n) {b b' : ℕ} (hb : b ≤ m) (hb' : b' ≤ m) (h : b = b') :
    κp hmn b hb = κp hmn b' hb' := by subst h; rfl

/-- Teichert's involution, written on permutations. -/
noncomputable def Ψ {n m : ℕ} (hmn : m ≤ n) (σ : Perm (Fin n)) : Perm (Fin n) :=
  κp hmn (β m σ) (β_le m σ) * σ * ρp hmn (β m σ) (β_le m σ)

theorem β_Ψ {n m : ℕ} (hmn : m ≤ n) (σ : Perm (Fin n)) : β m (Ψ hmn σ) = β m σ := by
  set b := β m σ with hbdef
  have hb : b ≤ m := β_le m σ
  apply β_eq
  · rintro ⟨i, hi, hiv⟩
    apply β_spec m σ
    refine ⟨ρp hmn b hb i, ρf_top hb hi, ?_⟩
    have h1 : κf n m b (σ (ρp hmn b hb i)) = b := hiv
    have h2 := κf_invol (m := m) (b := b) (σ (ρp hmn b hb i)).2
    rw [h1, κf_self] at h2
    exact h2.symm
  · intro y hy
    obtain ⟨j, hj, hjv⟩ := β_min m σ (κf_lt_b (n := n) (m := m) hy)
    refine ⟨ρp hmn b hb j, ρf_top hb hj, ?_⟩
    show κf n m b (σ (ρp hmn b hb (ρp hmn b hb j))) = y
    rw [ρp_invol, hjv, κf_invol (by omega)]

theorem Ψ_invol {n m : ℕ} (hmn : m ≤ n) (σ : Perm (Fin n)) : Ψ hmn (Ψ hmn σ) = σ := by
  have e1 := κp_congr hmn (β_le m (Ψ hmn σ)) (β_le m σ) (β_Ψ hmn σ)
  have e2 := ρp_congr hmn (β_le m (Ψ hmn σ)) (β_le m σ) (β_Ψ hmn σ)
  show κp hmn (β m (Ψ hmn σ)) (β_le m (Ψ hmn σ)) * Ψ hmn σ *
    ρp hmn (β m (Ψ hmn σ)) (β_le m (Ψ hmn σ)) = σ
  rw [e1, e2]
  ext i
  simp only [Ψ, Perm.mul_apply, ρp_invol, κp_invol]

theorem prod_sign {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∏ j, (if p j then (-1 : ℤ) else 1) = (-1) ^ (univ.filter p).card := by
  rw [Finset.prod_ite]; simp

theorem card_filter_val {n : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun j : Fin n => P j.val)).card = ((range n).filter P).card := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, hj⟩
  · rintro ⟨hy, hP⟩; exact ⟨⟨y, hy⟩, hP, rfl⟩

theorem count_rows {n m : ℕ} (hmn : m ≤ n) (b : ℕ) :
    (univ.filter (fun j : Fin n => j.val < m ∧ b < j.val)).card = m - b - 1 := by
  rw [card_filter_val (fun j => j < m ∧ b < j), ← Nat.card_Ioo]
  congr 1
  ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega

theorem count_cols {n m : ℕ} (σ : Perm (Fin n)) :
    (univ.filter (fun j : Fin n => j.val < m ∧ (σ j).val < β m σ)).card = β m σ := by
  have hinj : Function.Injective (fun j : Fin n => (σ j).val) :=
    fun a c h => σ.injective (Fin.ext h)
  have himg : (univ.filter (fun j : Fin n => j.val < m ∧ (σ j).val < β m σ)).image
      (fun j => (σ j).val) = range (β m σ) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact hj
    · intro hy
      obtain ⟨j, hj, hjv⟩ := β_min m σ hy
      exact ⟨j, ⟨hj, by rw [hjv]; exact hy⟩, hjv⟩
  rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_range]

/-- `Ψ` changes the sign of each term of the permanent. -/
theorem g_Ψ {n m : ℕ} (hmn : m ≤ n) (hm : 0 < m) (hme : Even m) (Q : ℕ)
    (hQ : n + 1 = 2 * m * Q + m) (σ : Perm (Fin n)) :
    ∏ i : Fin n, T m i (Ψ hmn σ i) = -∏ i : Fin n, T m i (σ i) := by
  set b := β m σ with hbdef
  have hb : b ≤ m := β_le m σ
  have hodd : (-1 : ℤ) ^ (m - 1) = -1 := by
    obtain ⟨t, ht⟩ := hme
    exact Odd.neg_one_pow ⟨t - 1, by omega⟩
  have hre : ∏ i : Fin n, T m i (Ψ hmn σ i) = ∏ j : Fin n, T m (ρf m b j) (κf n m b (σ j)) := by
    rw [← Equiv.prod_comp (ρp hmn b hb)]
    refine Finset.prod_congr rfl fun j _ => ?_
    show T m (ρf m b j) (κf n m b (σ (ρp hmn b hb (ρp hmn b hb j)))) = _
    rw [ρp_invol]
  have hTbot : ∀ i y : ℕ, m ≤ i → T m i y = 1 := fun i y hi => by
    unfold T; rw [ite_eq_right (by omega)]
  rw [hre]
  rcases Nat.lt_or_ge b m with hbm | hbm
  · have hpt : ∀ j : Fin n, T m (ρf m b j) (κf n m b (σ j)) =
        ((if j.val < m ∧ b < j.val then -1 else 1) *
          (if j.val < m ∧ (σ j).val < b then -1 else 1)) * T m j (σ j) := by
      intro j
      by_cases hj : j.val < m
      · have hne : (σ j).val ≠ b := fun h => β_spec m σ ⟨j, hj, h⟩
        rw [entry_top n m b j (σ j) hm Q hQ hbm hj (σ j).2 hne]
        simp only [hj, true_and]
      · rw [ρf_bot (by omega), hTbot _ _ (by omega), hTbot _ _ (by omega)]
        simp [hj]
    rw [Finset.prod_congr rfl fun j _ => hpt j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_sign, prod_sign, count_rows hmn, count_cols, ← pow_add,
      show m - b - 1 + b = m - 1 by omega, hodd]
    ring
  · have hbm' : b = m := le_antisymm hb hbm
    have hpt : ∀ j : Fin n, T m (ρf m b j) (κf n m b (σ j)) =
        (if j.val < m ∧ 0 < j.val then -1 else 1) * T m j (σ j) := by
      intro j
      rw [hbm']
      by_cases hj : j.val < m
      · rw [entry_stair n m j (σ j) hm hj (stair_lt m σ hbm' j hj)]
        simp only [hj, true_and]
      · rw [ρf_bot (by omega), hTbot _ _ (by omega), hTbot _ _ (by omega)]
        simp [hj]
    rw [Finset.prod_congr rfl fun j _ => hpt j, Finset.prod_mul_distrib, prod_sign,
      count_rows hmn, show m - 0 - 1 = m - 1 by omega, hodd]
    ring

/-- **Teichert.** If `n + 1 = m (2Q + 1)` with `m` even, Teichert's matrix of order `n` has zero
permanent. -/
theorem teichert_sum_zero {n m : ℕ} (hmn : m ≤ n) (hm : 0 < m) (hme : Even m) (Q : ℕ)
    (hQ : n + 1 = 2 * m * Q + m) : ∑ σ : Perm (Fin n), ∏ i : Fin n, T m i (σ i) = 0 := by
  have h : ∑ σ : Perm (Fin n), ∏ i : Fin n, T m i (Ψ hmn σ i) =
      ∑ σ : Perm (Fin n), ∏ i : Fin n, T m i (σ i) :=
    Equiv.sum_comp (Function.Involutive.toPerm (Ψ hmn) (Ψ_invol hmn))
      (fun σ => ∏ i : Fin n, T m i (σ i))
  rw [Finset.sum_congr rfl fun σ _ => g_Ψ hmn hm hme Q hQ σ, Finset.sum_neg_distrib] at h
  linarith

end LeanAportes.SignPermanentZero
