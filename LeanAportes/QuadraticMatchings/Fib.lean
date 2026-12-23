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

public import LeanAportes.QuadraticMatchings.Bal

@[expose] public section

/-! A matching of `Q_{m+5}` with at most six matched vertices in every subcube of the last five
coordinates extends to a Hamilton cycle. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {m : ℕ}

lemma crossing_adj {x y : Fin (m + 5) → Bool} (h : (hypercube (m + 5)).Adj x y) (hl : lft x ≠ lft y) :
    (hypercube m).Adj (lft x) (lft y) ∧ rgt x = rgt y := by
  have hd : #{i | ap (lft x) (rgt x) i ≠ ap (lft y) (rgt y) i} = 1 := by
    rw [ap_lft_rgt, ap_lft_rgt]; exact h
  rw [card_diff_ap] at hd
  have h1 : 0 < #{k | lft x k ≠ lft y k} := by
    rw [card_pos]
    by_contra hne
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
    exact hl (funext fun k => by simpa using hne (mem_univ k))
  have h2 : #{a | rgt x a ≠ rgt y a} = 0 := by omega
  refine ⟨by change #{k | _} = 1; omega, ?_⟩
  rw [card_eq_zero, filter_eq_empty_iff] at h2
  funext a; simpa using h2 (mem_univ a)

lemma ap_castAdd (q : Fin m → Bool) (w : Fin 5 → Bool) (k : Fin m) :
    ap q w (Fin.castAdd 5 k) = q k := by simp [ap]

lemma qpat_idem (j : Fin m) (p : Fin m → Bool) : qpat j (qpat j p) = qpat j p := by
  funext k; simp only [qpat]; split_ifs <;> rfl

set_option synthInstance.maxSize 1000 in
theorem ext_of_fibers (M : Finset (Finset (Fin (m + 5) → Bool))) (hM : IsMatching M)
    (hMs : ∀ e ∈ M, ∃ x y, e = {x, y} ∧ (hypercube (m + 5)).Adj x y)
    (hfib : ∀ q, #(verts M ∩ sub q) ≤ 6) : Ext (hypercube (m + 5)) univ M := by
  set crossM := M.filter Crossing with hcross
  set I : Finset (Finset (Fin (m + 5) → Bool) ⊕ (Fin m × (Fin m → Bool) × Bool)) :=
    crossM.map Function.Embedding.inl ∪ (links (m := m)).map Function.Embedding.inr with hI
  have hIdisj : Disjoint (crossM.map Function.Embedding.inl)
      ((links (m := m)).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨e, -, rfl⟩ := mem_map.mp ha
    obtain ⟨t, -, ht⟩ := mem_map.mp hb
    cases ht
  set Lc := fun q s => #((links (m := m)).filter (fun t => Touch SS TT q s (.inr t))) with hLc
  have hfilterI : ∀ q s, #(I.filter (Touch SS TT q s)) = ∑ e ∈ M, tw e q s + Lc q s := by
    intro q s
    rw [hI, filter_union, card_union_of_disjoint (disjoint_filter_filter hIdisj), filter_map,
      filter_map, card_map, card_map]
    congr 1
    · rw [card_filter, hcross, sum_filter]
      apply sum_congr rfl
      intro e _
      simp only [tw, Function.comp]
      split_ifs <;> simp_all
  have hsum : ∀ q s, cnt (verts M) q s + #(I.filter (Touch SS TT q s)) =
      ∑ e ∈ M, (ce e q s + tw e q s) + Lc q s := by
    intro q s
    rw [cnt_eq_sum hM, hfilterI, sum_add_distrib]; ring
  have hsumle : ∀ q s, ∑ e ∈ M, (ce e q s + tw e q s) ≤ 6 := by
    intro q s
    calc ∑ e ∈ M, (ce e q s + tw e q s) ≤ ∑ e ∈ M, #(e.filter (fun z => lft z = q)) := by
          apply sum_le_sum
          intro e he
          obtain ⟨x, y, hxy, hadj⟩ := hMs e he
          exact edge_load hxy hadj q s
      _ = #(verts M ∩ sub q) := by rw [inter_sub_eq, card_filter_verts hM]
      _ ≤ 6 := hfib q
  -- the requests are valid
  have hval : ∀ i ∈ I, (TT i = 1 ∨ TT i = -1) ∧
      ∃ q q', SS i = {q, q'} ∧ (hypercube m).Adj q q' := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨e, he, rfl⟩ := mem_map.mp h
      obtain ⟨heM, hec⟩ := mem_filter.mp he
      obtain ⟨x, y, rfl, hadj⟩ := hMs e heM
      have hl : lft x ≠ lft y := by
        obtain ⟨a, ha, b, hb, hab⟩ := hec
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hab
        · exact fun h => hab h.symm
        · exact absurd rfl hab
      refine ⟨?_, lft x, lft y, by simp [SS, image_insert], (crossing_adj hadj hl).1⟩
      simp only [Function.Embedding.inl_apply, TT]
      rcases sgn_cases (rgt (pt ({x, y} : Finset _))) with h | h <;> rw [h] <;> norm_num
    · obtain ⟨t, -, rfl⟩ := mem_map.mp h
      refine ⟨?_, t.2.1, flipAt t.2.1 t.1, rfl, adj_flipAt _ _⟩
      simp only [Function.Embedding.inr_apply, TT]
      split_ifs <;> norm_num
  have hload : ∀ q s, cnt (verts M) q s + #(I.filter (Touch SS TT q s)) ≤ 8 := by
    intro q s
    rw [hsum]
    have := hsumle q s
    have := links_le (m := m) q s
    simp only [hLc]
    omega
  obtain ⟨Aux, hAm, hAU, hAs, hAc, hAi⟩ := greedy SS TT (verts M) I hval hload
  set R0 := M ∪ Aux with hR0
  have hR0m : IsMatching R0 := hM.union_of_disjoint hAm hAU.symm
  set T := verts R0 with hT
  have hcntT : ∀ q s, cnt T q s = ∑ e ∈ M, (ce e q s + tw e q s) + Lc q s := by
    intro q s
    rw [hT, hR0, verts_union, cnt_union hAU.symm, hAc, hsum]
  have hTsub : ∀ q, Balanced (T ∩ sub q) ∧ #(T ∩ sub q) ≤ 16 := by
    intro q
    have hbal : cnt T q 1 = cnt T q (-1) := by
      rw [hcntT, hcntT]
      congr 1
      · apply sum_congr rfl
        intro e he
        obtain ⟨x, y, hxy, hadj⟩ := hMs e he
        exact edge_bal hxy hadj q
      · exact links_sym q
    refine ⟨?_, ?_⟩
    · rw [Balanced, sum_inter_sub, hbal, sub_self]
    · rw [card_inter_sub]
      have h1 := hcntT q 1
      have h2 := hcntT q (-1)
      have := hsumle q 1
      have := hsumle q (-1)
      have := links_le (m := m) q 1
      have := links_le (m := m) q (-1)
      simp only [hLc] at h1 h2
      omega
  have hH : ∀ j (hj : j < m), ∀ p, ∃ e ∈ R0, e ⊆ box j p ∧
      ¬ e ⊆ box (j + 1) (Function.update p ⟨j, hj⟩ false) ∧
      ¬ e ⊆ box (j + 1) (Function.update p ⟨j, hj⟩ true) := by
    intro j hj p
    set jj : Fin m := ⟨j, hj⟩
    set q := qpat jj p with hq
    set t : Fin m × (Fin m → Bool) × Bool := (jj, q, true)
    have htI : Sum.inr t ∈ I := by
      rw [hI]; apply mem_union_right
      exact mem_map.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by simp [t, hq, qpat_idem]⟩, rfl⟩
    obtain ⟨w, -, hw⟩ := hAi _ htI
    have hedge : edgeAt SS (.inr t) w = {ap q w, ap (flipAt q jj) w} := by
      simp [edgeAt, SS, t, image_insert]
    have hqj : q jj = false := by simp [hq, qpat, jj]
    have hbox : ∀ v ∈ ({ap q w, ap (flipAt q jj) w} : Finset _), v ∈ box j p := by
      intro v hv
      rw [mem_box]
      intro k hk
      have hkj : k ≠ jj := fun h => by rw [h] at hk; exact lt_irrefl _ hk
      have hqk : q k = p k := by simp [hq, qpat, jj, hk]
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [ap_castAdd, hqk]
      · rw [ap_castAdd, flipAt, Function.update_of_ne hkj, hqk]
    refine ⟨_, mem_union_right _ hw, ?_, ?_, ?_⟩
    · rw [hedge]; exact hbox
    · rw [hedge]
      intro hsub
      have h1 := (mem_box_succ hj).mp (hsub (by simp : ap (flipAt q jj) w ∈ _))
      rw [ap_castAdd, flipAt, Function.update_self, hqj] at h1
      exact absurd h1.2 (by decide)
    · rw [hedge]
      intro hsub
      have h1 := (mem_box_succ hj).mp (hsub (by simp : ap q w ∈ _))
      rw [ap_castAdd, hqj] at h1
      exact absurd h1.2 (by decide)
  have hext := t53 T R0 hTsub hH m 0 (by simp) (fun _ => false) R0 hR0m
    (by rw [box_zero, inter_univ]) (fun e he _ => he)
  rw [box_zero] at hext
  apply hext.drop subset_union_left
  intro e he heM
  rcases mem_union.mp he with h | h
  · exact absurd h heM
  · exact hAs e h

end LeanAportes.QuadraticMatchings
