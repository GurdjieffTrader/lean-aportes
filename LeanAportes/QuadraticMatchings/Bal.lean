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

public import LeanAportes.QuadraticMatchings.Greedy

@[expose] public section

/-! Lemma 5.2 of Dvořák and Fink in the form used here: from a matching of `Q_{m+5}` with at most
six matched vertices in every subcube, add twins of the edges between subcubes and a pair of
parallel edges across every box, and glue with Theorem 5.3. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {m : ℕ}

/-- Flip the outer coordinate `j`. -/
def flipAt (q : Fin m → Bool) (j : Fin m) : Fin m → Bool := Function.update q j (!q j)

lemma adj_flipAt (q : Fin m → Bool) (j : Fin m) : (hypercube m).Adj q (flipAt q j) := by
  change #{k | q k ≠ flipAt q j k} = 1
  rw [card_eq_one]
  refine ⟨j, ?_⟩
  ext k
  constructor
  · intro hk
    rw [mem_singleton]
    by_contra hne
    exact (mem_filter.mp hk).2 (by simp [flipAt, Function.update_of_ne hne])
  · intro hk
    rw [mem_singleton] at hk
    subst hk
    exact mem_filter.mpr ⟨mem_univ _, by simp [flipAt]⟩

/-- The outer part of the subcube where the link of the box at depth `j` starts. -/
def qpat (j : Fin m) (q : Fin m → Bool) : Fin m → Bool :=
  fun k => if k.val < j.val then q k else decide (k.val = j.val + 1)

/-- Indices of the links: a depth, the start of the link and a sign. -/
def links : Finset (Fin m × (Fin m → Bool) × Bool) :=
  univ.filter (fun t => t.2.1 = qpat t.1 t.2.1)

/-- Some element of a finite set. -/
noncomputable def pt (e : Finset (Fin (m + 5) → Bool)) : Fin (m + 5) → Bool :=
  if h : e.Nonempty then h.choose else fun _ => false

lemma pt_mem {e : Finset (Fin (m + 5) → Bool)} (h : e.Nonempty) : pt e ∈ e := by
  rw [pt, dite_eq_left h]; exact h.choose_spec

/-- An edge between two subcubes. -/
def Crossing (e : Finset (Fin (m + 5) → Bool)) : Prop := ∃ x ∈ e, ∃ y ∈ e, lft x ≠ lft y

instance : DecidablePred (Crossing (m := m)) := by
  intro e; unfold Crossing; infer_instance

/-- The two subcubes of a request. -/
def SS : Finset (Fin (m + 5) → Bool) ⊕ (Fin m × (Fin m → Bool) × Bool) → Finset (Fin m → Bool)
  | .inl e => e.image lft
  | .inr t => {t.2.1, flipAt t.2.1 t.1}

/-- The sign of the position of a request. -/
noncomputable def TT : Finset (Fin (m + 5) → Bool) ⊕ (Fin m × (Fin m → Bool) × Bool) → ℤ
  | .inl e => - sgn (rgt (pt e))
  | .inr t => if t.2.2 then 1 else -1

lemma sgn_cases {k : ℕ} (v : Fin k → Bool) : sgn v = 1 ∨ sgn v = -1 := sgn_eq_one_or v

lemma card_filter_pair {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) (P : α → Prop)
    [DecidablePred P] : #(({x, y} : Finset α).filter P) = (if P x then 1 else 0) + (if P y then 1 else 0) := by
  rw [filter_insert, filter_singleton]
  split_ifs with h1 h2 h2
  · rw [card_insert_of_notMem (by simp [h]), card_singleton]
  · simp
  · simp
  · simp

/-- The structure of an edge of `Q_{m+5}`. -/
lemma edge_cases {x y : Fin (m + 5) → Bool} (h : (hypercube (m + 5)).Adj x y) :
    (lft x = lft y ∧ sgn y = - sgn x) ∨
      (lft x ≠ lft y ∧ rgt x = rgt y ∧ sgn (lft y) = - sgn (lft x)) := by
  have hd : #{i | ap (lft x) (rgt x) i ≠ ap (lft y) (rgt y) i} = 1 := by
    rw [ap_lft_rgt, ap_lft_rgt]; exact h
  rw [card_diff_ap] at hd
  by_cases hl : lft x = lft y
  · left
    refine ⟨hl, ?_⟩
    have hr : (hypercube 5).Adj (rgt x) (rgt y) := by
      change #{a | _} = 1
      have : #{k | lft x k ≠ lft y k} = 0 := by rw [hl]; simp
      omega
    rw [← ap_lft_rgt x, ← ap_lft_rgt y, sgn_ap, sgn_ap, hl, sgn_of_adj hr]; ring
  · right
    have h1 : 0 < #{k | lft x k ≠ lft y k} := by
      rw [card_pos]
      by_contra hne
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
      exact hl (funext fun k => by simpa using hne (mem_univ k))
    have h2 : #{a | rgt x a ≠ rgt y a} = 0 := by omega
    refine ⟨hl, ?_, ?_⟩
    · rw [card_eq_zero, filter_eq_empty_iff] at h2
      funext a; simpa using h2 (mem_univ a)
    · have : (hypercube m).Adj (lft x) (lft y) := by change #{k | _} = 1; omega
      exact sgn_of_adj this

lemma ite_and_le (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then 1 else 0) ≤ (if P then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

section edge

variable {e : Finset (Fin (m + 5) → Bool)} {x y : Fin (m + 5) → Bool}

/-- Matched points of an edge in a subcube, with a sign. -/
def ce (e : Finset (Fin (m + 5) → Bool)) (q : Fin m → Bool) (s : ℤ) : ℕ :=
  #(e.filter (fun x => lft x = q ∧ sgn x = s))

/-- Points of the twin of an edge in a subcube, with a sign. -/
noncomputable def tw (e : Finset (Fin (m + 5) → Bool)) (q : Fin m → Bool) (s : ℤ) : ℕ :=
  if Crossing e ∧ Touch SS TT q s (.inl e) then 1 else 0

lemma touch_inl (q : Fin m → Bool) (s : ℤ) :
    Touch SS TT q s (.inl e) ↔ q ∈ e.image lft ∧ sgn q * (- sgn (rgt (pt e))) = s := Iff.rfl

lemma ce_tw (he : e = {x, y}) (h : (hypercube (m + 5)).Adj x y) (q : Fin m → Bool) (s : ℤ) :
    ce e q s + tw e q s =
      (if lft x = q ∧ sgn x = s then 1 else 0) + (if lft y = q ∧ sgn y = s then 1 else 0) +
      (if lft x ≠ lft y ∧ (lft x = q ∨ lft y = q) ∧
        sgn q * (- sgn (rgt x)) = s then 1 else 0) := by
  have hxy : x ≠ y := (hypercube (m + 5)).ne_of_adj h
  subst he
  rw [ce, card_filter_pair hxy, tw]
  congr 1
  apply if_congr _ rfl rfl
  have hpt : pt ({x, y} : Finset _) = x ∨ pt ({x, y} : Finset _) = y := by
    have := pt_mem (e := ({x, y} : Finset _)) ⟨x, by simp⟩; simpa using this
  have hc : Crossing ({x, y} : Finset (Fin (m + 5) → Bool)) ↔ lft x ≠ lft y := by
    simp only [Crossing, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hab
      · exact fun h => hab h.symm
      · exact absurd rfl hab
    · intro h; exact ⟨x, Or.inl rfl, y, Or.inr rfl, h⟩
  rw [hc, touch_inl]
  by_cases hl : lft x = lft y
  · simp [hl]
  · have hr : rgt x = rgt y := by
      rcases edge_cases h with ⟨h1, -⟩ | ⟨-, h2, -⟩
      · exact absurd h1 hl
      · exact h2
    have hrp : rgt (pt ({x, y} : Finset _)) = rgt x := by
      rcases hpt with h | h <;> rw [h]; exact hr.symm
    rw [hrp]
    simp only [image_insert, image_singleton, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.imp Eq.symm Eq.symm, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.imp Eq.symm Eq.symm, h3⟩

lemma edge_bal (he : e = {x, y}) (h : (hypercube (m + 5)).Adj x y) (q : Fin m → Bool) :
    ce e q 1 + tw e q 1 = ce e q (-1) + tw e q (-1) := by
  rw [ce_tw he h, ce_tw he h]
  rcases edge_cases h with ⟨hl, hs⟩ | ⟨hl, hr, hs⟩
  · rw [← hl, hs]
    rcases sgn_cases x with h1 | h1 <;> rw [h1] <;> by_cases hq : lft x = q <;> simp [hq]
  · rw [← ap_lft_rgt x, ← ap_lft_rgt y, sgn_ap, sgn_ap, hs, ← hr]
    simp only [lft_ap, rgt_ap]
    rcases sgn_cases (lft x) with h1 | h1 <;> rcases sgn_cases (rgt x) with h2 | h2 <;>
      rw [h1, h2] <;> by_cases hq : lft x = q <;> by_cases hq' : lft y = q <;>
      simp_all

lemma edge_load (he : e = {x, y}) (h : (hypercube (m + 5)).Adj x y) (q : Fin m → Bool) (s : ℤ) :
    ce e q s + tw e q s ≤ #(e.filter (fun z => lft z = q)) := by
  have hxy : x ≠ y := (hypercube (m + 5)).ne_of_adj h
  rw [ce_tw he h]
  rw [he, card_filter_pair hxy]
  rcases edge_cases h with ⟨hl, hs⟩ | ⟨hl, hr, hs⟩
  · simp only [hl, ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
    apply add_le_add <;> exact ite_and_le _ _
  · rw [← ap_lft_rgt x, ← ap_lft_rgt y, sgn_ap, sgn_ap, hs, ← hr]
    simp only [lft_ap, rgt_ap]
    rcases sgn_cases (lft x) with h1 | h1 <;> rcases sgn_cases (rgt x) with h2 | h2 <;>
      rw [h1, h2] <;> by_cases hq : lft x = q <;> by_cases hq' : lft y = q <;>
      simp_all <;> (try subst hq) <;> (try subst hq') <;> split_ifs <;> simp_all <;> omega

end edge

lemma card_filter_verts {M : Finset (Finset (Fin (m + 5) → Bool))} (hM : IsMatching M)
    (P : (Fin (m + 5) → Bool) → Prop) [DecidablePred P] :
    #((verts M).filter P) = ∑ e ∈ M, #(e.filter P) := by
  rw [verts, filter_biUnion, card_biUnion]
  · rfl
  · intro e he f hf hef
    exact disjoint_filter_filter (hM.2 e he f hf hef)

lemma cnt_eq_sum {M : Finset (Finset (Fin (m + 5) → Bool))} (hM : IsMatching M) (q : Fin m → Bool)
    (s : ℤ) : cnt (verts M) q s = ∑ e ∈ M, ce e q s :=
  card_filter_verts hM _

lemma inter_sub_eq (X : Finset (Fin (m + 5) → Bool)) (q : Fin m → Bool) :
    X ∩ sub q = X.filter (fun x => lft x = q) := by
  ext x; simp [mem_sub]

lemma card_inter_sub (X : Finset (Fin (m + 5) → Bool)) (q : Fin m → Bool) :
    #(X ∩ sub q) = cnt X q 1 + cnt X q (-1) := by
  rw [card_split_sgn (X ∩ sub q) (Or.inl rfl), cnt, cnt, inter_sub_eq, filter_filter, filter_filter]

lemma sum_inter_sub (X : Finset (Fin (m + 5) → Bool)) (q : Fin m → Bool) :
    ∑ x ∈ X ∩ sub q, sgn x = cnt X q 1 - cnt X q (-1) := by
  rw [sum_split_sgn (X ∩ sub q) (Or.inl rfl), cnt, cnt, inter_sub_eq, filter_filter, filter_filter]
  ring

noncomputable instance instDecTouchInr (q : Fin m → Bool) (s : ℤ) :
    DecidablePred (fun t : Fin m × (Fin m → Bool) × Bool =>
      Touch (SS (m := m)) TT q s (.inr t)) :=
  fun t => inferInstanceAs (Decidable (Touch SS TT q s (.inr t)))

/-- The links through a subcube: at most two. -/
lemma links_le (q : Fin m → Bool) (s : ℤ) :
    #((links (m := m)).filter (fun t => Touch SS TT q s (.inr t))) ≤ 2 := by
  set J := (univ : Finset (Fin m)).filter (fun j => ∀ k, k ≠ j → q k = qpat j q k) with hJ
  have h1 : #((links (m := m)).filter (fun t => Touch SS TT q s (.inr t))) ≤ #J := by
    apply card_le_card_of_injOn (fun t => t.1)
    · intro t ht
      obtain ⟨htl, hq, -⟩ := mem_filter.mp ht
      have hfix : t.2.1 = qpat t.1 t.2.1 := (mem_filter.mp htl).2
      refine mem_filter.mpr ⟨mem_univ _, fun k hk => ?_⟩
      have hagree : q k = t.2.1 k := by
        simp only [SS, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · rfl
        · simp [flipAt, Function.update_of_ne hk]
      have hsame : qpat t.1 q = qpat t.1 t.2.1 := by
        funext k'
        simp only [qpat]
        split_ifs with hk'
        · simp only [SS, mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · rfl
          · have : k' ≠ t.1 := fun h => by rw [h] at hk'; exact lt_irrefl _ hk'
            simp [flipAt, Function.update_of_ne this]
        · rfl
      rw [hagree, hsame, ← hfix]
    · intro t ht t' ht' htt
      obtain ⟨htl, hq, hs⟩ := mem_filter.mp ht
      obtain ⟨htl', hq', hs'⟩ := mem_filter.mp ht'
      have hfix : t.2.1 = qpat t.1 t.2.1 := (mem_filter.mp htl).2
      have hfix' : t'.2.1 = qpat t'.1 t'.2.1 := (mem_filter.mp htl').2
      have hj : t.1 = t'.1 := htt
      have hsame : ∀ u : Fin m × (Fin m → Bool) × Bool, q ∈ SS (.inr u) →
          qpat u.1 q = qpat u.1 u.2.1 := by
        intro u hu
        funext k'
        simp only [qpat]
        split_ifs with hk'
        · simp only [SS, mem_insert, mem_singleton] at hu
          rcases hu with h | h
          · rw [h]
          · have : k' ≠ u.1 := fun h => by rw [h] at hk'; exact lt_irrefl _ hk'
            rw [h]; simp [flipAt, Function.update_of_ne this]
        · rfl
      have h2 : t.2.1 = t'.2.1 := by
        rw [hfix, hfix', ← hsame t hq, ← hsame t' hq', hj]
      have h3 : t.2.2 = t'.2.2 := by
        have hs1 : sgn q * TT (.inr t) = sgn q * TT (.inr t') := hs.trans hs'.symm
        rcases sgn_cases q with hq0 | hq0 <;> rw [hq0] at hs1 <;>
          cases h4 : t.2.2 <;> cases h5 : t'.2.2 <;> simp [TT, h4, h5] at hs1 <;> rfl
      obtain ⟨a, b, c⟩ := t
      obtain ⟨a', b', c'⟩ := t'
      simp only at hj h2 h3
      rw [hj, h2, h3]
  refine h1.trans ?_
  -- at most one depth below the last
  have hlast : ∀ j ∈ J, ∀ j' ∈ J, j.val < j'.val → j'.val + 1 = m := by
    intro j hj j' hj' hlt
    by_contra hne
    have hlt' : j'.val + 1 < m := by have := j'.2; omega
    have a1 := (mem_filter.mp hj').2 ⟨j'.val + 1, hlt'⟩ (fun h => by
      have := congrArg Fin.val h; simp at this)
    have a2 := (mem_filter.mp hj).2 ⟨j'.val + 1, hlt'⟩ (fun h => by
      have := congrArg Fin.val h; simp at this; omega)
    simp only [qpat] at a1 a2
    rw [ite_eq_right (by simp), decide_eq_true (by simp)] at a1
    rw [ite_eq_right (by simp; omega), a1] at a2
    simp at a2; omega
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.mp hc
  have hv : ∀ u v : Fin m, u ≠ v → u.val ≠ v.val := fun u v h h' => h (Fin.ext h')
  rcases Nat.lt_or_gt_of_ne (hv a b hab) with h1 | h1 <;>
    rcases Nat.lt_or_gt_of_ne (hv a c hac) with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne (hv b c hbc) with h3 | h3
  all_goals first
    | (have := hlast _ ha _ hb (by omega); have := hlast _ ha _ hc' (by omega); omega)
    | (have := hlast _ hb _ ha (by omega); have := hlast _ hb _ hc' (by omega); omega)
    | (have := hlast _ hc' _ ha (by omega); have := hlast _ hc' _ hb (by omega); omega)

/-- Each link through a subcube gives one point of each sign. -/
lemma TT_flip (t : Fin m × (Fin m → Bool) × Bool) :
    TT (m := m) (.inr (t.1, t.2.1, !t.2.2)) = - TT (.inr t) := by
  simp only [TT]; cases t.2.2 <;> simp

lemma links_sym (q : Fin m → Bool) :
    #((links (m := m)).filter (fun t => Touch SS TT q 1 (.inr t))) =
      #((links (m := m)).filter (fun t => Touch SS TT q (-1) (.inr t))) := by
  apply card_nbij' (fun t => (t.1, t.2.1, !t.2.2)) (fun t => (t.1, t.2.1, !t.2.2))
  · intro t ht
    obtain ⟨htl, hq, hs⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨by simpa [links] using htl, ?_, ?_⟩
    · simpa [SS] using hq
    · change sgn q * TT (.inr (t.1, t.2.1, !t.2.2)) = -1
      rw [TT_flip]; change sgn q * TT (.inr t) = 1 at hs; linarith
  · intro t ht
    obtain ⟨htl, hq, hs⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨by simpa [links] using htl, ?_, ?_⟩
    · simpa [SS] using hq
    · change sgn q * TT (.inr (t.1, t.2.1, !t.2.2)) = 1
      rw [TT_flip]; change sgn q * TT (.inr t) = -1 at hs; linarith
  · intro t _; simp
  · intro t _; simp

end LeanAportes.QuadraticMatchings
