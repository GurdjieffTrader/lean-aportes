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

public import LeanAportes.QuadraticMatchings.Sub

@[expose] public section

/-! Greedy choice of positions for parallel edges between adjacent subcubes. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {m : ℕ}

/-- The number of points of `X` in the subcube `q` with sign `s`. -/
def cnt (X : Finset (Fin (m + 5) → Bool)) (q : Fin m → Bool) (s : ℤ) : ℕ :=
  #(X.filter (fun x => lft x = q ∧ sgn x = s))

lemma cnt_union {X Y : Finset (Fin (m + 5) → Bool)} (h : Disjoint X Y) (q : Fin m → Bool) (s : ℤ) :
    cnt (X ∪ Y) q s = cnt X q s + cnt Y q s := by
  rw [cnt, cnt, cnt, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma cnt_ap_image (X : Finset (Fin (m + 5) → Bool)) (q : Fin m → Bool) (τ : ℤ) :
    #((univ : Finset (Fin 5 → Bool)).filter (fun w => sgn w = τ ∧ ap q w ∈ X)) ≤
      cnt X q (sgn q * τ) := by
  rw [cnt]
  apply card_le_card_of_injOn (ap q)
  · intro w hw
    obtain ⟨-, hτ, hX⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hX, lft_ap q w, by rw [sgn_ap, hτ]⟩
  · intro w _ w' _ h; exact ap_injective q h

variable {ι : Type*} (S : ι → Finset (Fin m → Bool)) (τ : ι → ℤ)

/-- The request `i` puts a point of sign `s` into the subcube `q`. -/
def Touch (q : Fin m → Bool) (s : ℤ) (i : ι) : Prop := q ∈ S i ∧ sgn q * τ i = s

instance [DecidableEq ι] (q : Fin m → Bool) (s : ℤ) : DecidablePred (Touch S τ q s) := by
  intro i; unfold Touch; infer_instance

/-- The points of the edge of request `i` at position `w`. -/
def edgeAt (i : ι) (w : Fin 5 → Bool) : Finset (Fin (m + 5) → Bool) := (S i).image (fun q => ap q w)

lemma mem_edgeAt {i : ι} {w : Fin 5 → Bool} {x : Fin (m + 5) → Bool} :
    x ∈ edgeAt S i w ↔ ∃ q ∈ S i, x = ap q w := by
  simp [edgeAt, eq_comm]

theorem greedy [DecidableEq ι] (U0 : Finset (Fin (m + 5) → Bool)) :
    ∀ I : Finset ι, (∀ i ∈ I, (τ i = 1 ∨ τ i = -1) ∧
      ∃ q q', S i = {q, q'} ∧ (hypercube m).Adj q q') →
    (∀ q s, cnt U0 q s + #(I.filter (Touch S τ q s)) ≤ 8) →
    ∃ Aux : Finset (Finset (Fin (m + 5) → Bool)), IsMatching Aux ∧ Disjoint (verts Aux) U0 ∧
      (∀ e ∈ Aux, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → (hypercube (m + 5)).Adj x y) ∧
      (∀ q s, cnt (verts Aux) q s = #(I.filter (Touch S τ q s))) ∧
      (∀ i ∈ I, ∃ w, sgn w = τ i ∧ edgeAt S i w ∈ Aux) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨∅, ⟨fun e he => absurd he (notMem_empty e), fun e he => absurd he (notMem_empty e)⟩,
      by simp [verts], by simp, ?_, by simp⟩
    intro q s; simp [cnt, verts]
  | insert i I hiI ih =>
    intro hval hload
    obtain ⟨Aux, hAm, hAU, hAs, hAc, hAi⟩ := ih (fun j hj => hval j (mem_insert_of_mem hj))
      (fun q s => (Nat.add_le_add_left (card_le_card (filter_subset_filter _
        (subset_insert i I))) _).trans (hload q s))
    obtain ⟨hτ, q, q', hS, hqq⟩ := hval i (mem_insert_self i I)
    have hne : q ≠ q' := (hypercube m).ne_of_adj hqq
    set U := U0 ∪ verts Aux with hU
    have hdisj : Disjoint U0 (verts Aux) := hAU.symm
    -- the load at `q` and at `q'`
    have hfilter : ∀ q0 s, (insert i I).filter (Touch S τ q0 s) =
        if Touch S τ q0 s i then insert i (I.filter (Touch S τ q0 s)) else I.filter (Touch S τ q0 s) :=
      fun q0 s => filter_insert _ _ _
    have hbad : ∀ q0 ∈ S i, cnt U q0 (sgn q0 * τ i) ≤ 7 := by
      intro q0 hq0
      have h := hload q0 (sgn q0 * τ i)
      have ht : Touch S τ q0 (sgn q0 * τ i) i := ⟨hq0, rfl⟩
      rw [hfilter, ite_eq_left ht, card_insert_of_notMem (fun h => hiI (mem_filter.mp h).1)] at h
      rw [hU, cnt_union hdisj, hAc]
      omega
    set W := (univ : Finset (Fin 5 → Bool)).filter (fun w => sgn w = τ i) with hW
    have hWc : #W = 16 := by
      have := card_sgn_univ (k := 5) (by norm_num) hτ; simpa [hW] using this
    set B1 := (univ : Finset (Fin 5 → Bool)).filter (fun w => sgn w = τ i ∧ ap q w ∈ U)
    set B2 := (univ : Finset (Fin 5 → Bool)).filter (fun w => sgn w = τ i ∧ ap q' w ∈ U)
    have hB1 : #B1 ≤ 7 := (cnt_ap_image U q (τ i)).trans (hbad q (by rw [hS]; simp))
    have hB2 : #B2 ≤ 7 := (cnt_ap_image U q' (τ i)).trans (hbad q' (by rw [hS]; simp))
    obtain ⟨w, hwW, hwB⟩ : ∃ w ∈ W, w ∉ B1 ∪ B2 := by
      by_contra hno
      push Not at hno
      have := card_le_card (show W ⊆ B1 ∪ B2 from hno)
      have := card_union_le B1 B2
      omega
    have hwτ : sgn w = τ i := (mem_filter.mp hwW).2
    have hw1 : ap q w ∉ U := fun h => hwB (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hwτ, h⟩))
    have hw2 : ap q' w ∉ U := fun h => hwB (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hwτ, h⟩))
    have hedge : edgeAt S i w = {ap q w, ap q' w} := by
      rw [edgeAt, hS, image_insert, image_singleton]
    have hapne : ap q w ≠ ap q' w := fun h => hne (ap_eq_iff.mp h).1
    have hnotA : ∀ x ∈ edgeAt S i w, x ∉ verts Aux := by
      intro x hx
      rw [hedge, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact fun h => hw1 (mem_union_right _ h)
      · exact fun h => hw2 (mem_union_right _ h)
    have hnotU0 : ∀ x ∈ edgeAt S i w, x ∉ U0 := by
      intro x hx
      rw [hedge, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact fun h => hw1 (mem_union_left _ h)
      · exact fun h => hw2 (mem_union_left _ h)
    have hnew : edgeAt S i w ∉ Aux := by
      intro h
      exact hnotA (ap q w) (by rw [hedge]; simp) (mem_verts.mpr ⟨_, h, by rw [hedge]; simp⟩)
    refine ⟨insert (edgeAt S i w) Aux, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · rw [hedge]; exact card_pair hapne
        · exact hAm.1 e he
      · intro e he f hf hef
        rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
        · exact absurd rfl hef
        · rw [Finset.disjoint_left]
          intro x hx hxf
          exact hnotA x hx (mem_verts.mpr ⟨f, hf, hxf⟩)
        · rw [Finset.disjoint_left]
          intro x hxe hx
          exact hnotA x hx (mem_verts.mpr ⟨e, he, hxe⟩)
        · exact hAm.2 e he f hf hef
    · rw [verts_insert]
      rw [Finset.disjoint_left]
      intro x hx hxU
      rcases mem_union.mp hx with h | h
      · exact hnotU0 x h hxU
      · exact Finset.disjoint_left.mp hAU h hxU
    · intro e he x hx y hy hxy
      rcases mem_insert.mp he with rfl | he
      · rw [hedge, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact (adj_ap_left q q' w).mpr hqq
        · exact (adj_ap_left q q' w).mpr hqq |>.symm
        · exact absurd rfl hxy
      · exact hAs e he x hx y hy hxy
    · intro q0 s
      rw [verts_insert, cnt_union (Finset.disjoint_left.mpr hnotA), hAc, hfilter]
      have hc : cnt (edgeAt S i w) q0 s = if Touch S τ q0 s i then 1 else 0 := by
        rw [cnt, hedge]
        by_cases hq0 : q0 = q
        · subst hq0
          have : ({ap q0 w, ap q' w} : Finset _).filter (fun x => lft x = q0 ∧ sgn x = s) =
              if sgn q0 * τ i = s then {ap q0 w} else ∅ := by
            ext x
            simp only [mem_filter, mem_insert, mem_singleton]
            split_ifs with h
            · simp only [mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, h1, -⟩
                · rfl
                · rw [lft_ap] at h1; exact absurd h1.symm hne
              · rintro rfl; exact ⟨Or.inl rfl, lft_ap _ _, by rw [sgn_ap, hwτ, h]⟩
            · simp only [notMem_empty, iff_false, not_and]
              rintro (rfl | rfl) h1 h2
              · rw [sgn_ap, hwτ] at h2; exact h h2
              · rw [lft_ap] at h1; exact hne h1.symm
          rw [this]
          have hT : Touch S τ q0 s i ↔ sgn q0 * τ i = s := by
            simp only [Touch, hS, mem_insert, mem_singleton, true_or, true_and]
          split_ifs with h1 h2 h2 <;> simp_all
        · by_cases hq0' : q0 = q'
          · subst hq0'
            have : ({ap q w, ap q0 w} : Finset _).filter (fun x => lft x = q0 ∧ sgn x = s) =
                if sgn q0 * τ i = s then {ap q0 w} else ∅ := by
              ext x
              simp only [mem_filter, mem_insert, mem_singleton]
              split_ifs with h
              · simp only [mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h1, -⟩
                  · rw [lft_ap] at h1; exact absurd h1 hne
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, lft_ap _ _, by rw [sgn_ap, hwτ, h]⟩
              · simp only [notMem_empty, iff_false, not_and]
                rintro (rfl | rfl) h1 h2
                · rw [lft_ap] at h1; exact hne h1
                · rw [sgn_ap, hwτ] at h2; exact h h2
            rw [this]
            have hT : Touch S τ q0 s i ↔ sgn q0 * τ i = s := by
              simp only [Touch, hS, mem_insert, mem_singleton, or_true, true_and]
            split_ifs with h1 h2 h2 <;> simp_all
          · have hT : ¬ Touch S τ q0 s i := by
              simp only [Touch, hS, mem_insert, mem_singleton, not_and]
              rintro (h | h) <;> contradiction
            rw [ite_eq_right hT, card_eq_zero, filter_eq_empty_iff]
            intro x hx
            rw [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · rw [lft_ap]; exact fun h => hq0 h.1.symm
            · rw [lft_ap]; exact fun h => hq0' h.1.symm
      rw [hc]
      split_ifs with h
      · rw [card_insert_of_notMem (fun h => hiI (mem_filter.mp h).1)]; ring
      · simp
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨w, hwτ, mem_insert_self _ _⟩
      · obtain ⟨w', hw', h⟩ := hAi j hj
        exact ⟨w', hw', mem_insert_of_mem h⟩

end LeanAportes.QuadraticMatchings
