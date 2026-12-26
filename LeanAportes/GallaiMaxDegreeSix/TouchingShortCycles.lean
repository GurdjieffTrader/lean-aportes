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

public import LeanAportes.GallaiMaxDegreeSix.ClassOkSix

@[expose] public section

/-! # Two short cycles that meet; a K5 − e and a short cycle -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma cyc_nodiag {c : List V} (hc : c.Nodup) (h3 : 3 ≤ c.length) {f : Sym2 V} (hf : f ∈ cyc c) : ¬ f.IsDiag := by
  obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil (show c ≠ [] by rintro rfl; simp at h3)
  obtain ⟨M, y, rfl⟩ : ∃ M y, l = M ++ [y] := by
    rcases l.eq_nil_or_concat with rfl | ⟨M, y, rfl⟩
    · simp at h3
    · exact ⟨M, y, by simp⟩
  rw [show z :: (M ++ [y]) = z :: M ++ [y] by simp, cyc_snoc] at hf
  rcases List.mem_append.mp hf with hf | hf
  · exact not_isDiag_of_mem_pedges (by simpa using hc) hf
  · rw [List.mem_singleton] at hf; subst hf
    intro h; rw [Sym2.mk_isDiag_iff] at h; subst h; simp at hc

/-- If each vertex of `c₁` is in `c₂` and vice versa, two short cycles cannot be edge-disjoint. -/
lemma short_same_false {c₁ c₂ : List V} (h1 : c₁.Nodup) (h13 : 3 ≤ c₁.length) (h14 : c₁.length ≤ 4)
    (h2 : c₂.Nodup) (h23 : 3 ≤ c₂.length) (hE : (cyc c₁ ++ cyc c₂).Nodup) (h21 : ∀ x ∈ c₂, x ∈ c₁)
    {x : V} (hx1 : x ∈ c₁) (hx2 : x ∈ c₂) : False := by
  set L := cyc c₁ ++ cyc c₂
  have hd : dg L x = 4 := by
    simp only [L, dg_append, cyc_deg h1 h13, cyc_deg h2 h23, if_pos hx1, if_pos hx2]
  have hsub : ∀ f ∈ L.filter (fun f => decide (x ∈ f)), f ∈ (c₁.erase x).map (fun y => s(x, y)) := by
    intro f hf
    obtain ⟨hfL, hxf⟩ := List.mem_filter.mp hf
    have hxf : x ∈ f := by simpa using hxf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    have hyc : y ∈ c₁ := by
      rcases List.mem_append.mp hfL with h | h
      · exact mem_of_mem_cyc h (Sym2.mem_mk_right _ _)
      · exact h21 y (mem_of_mem_cyc h (Sym2.mem_mk_right _ _))
    have hyx : y ≠ x := by
      intro h; subst h
      rcases List.mem_append.mp hfL with h | h
      · exact cyc_nodiag h1 h13 h (Sym2.mk_isDiag_iff.mpr rfl)
      · exact cyc_nodiag h2 h23 h (Sym2.mk_isDiag_iff.mpr rfl)
    exact List.mem_map.mpr ⟨y, (List.mem_erase_of_ne hyx).mpr hyc, rfl⟩
  have := length_le_of_subset (hE.filter _) hsub
  rw [List.length_map, List.length_erase_of_mem hx1] at this
  have hdl : dg L x = (L.filter (fun f => decide (x ∈ f))).length := by
    unfold dg; rw [List.countP_eq_length_filter]
  omega

theorem two_short {c₁ c₂ : List V} (h1 : c₁.Nodup) (h13 : 3 ≤ c₁.length) (h14 : c₁.length ≤ 4)
    (h2 : c₂.Nodup) (h23 : 3 ≤ c₂.length) (h24 : c₂.length ≤ 4) (hE : (cyc c₁ ++ cyc c₂).Nodup)
    (hmeet : ∃ x ∈ c₁, x ∈ c₂) :
    ∃ P₁ P₂, IsP P₁ ∧ IsP P₂ ∧ (pedges P₁ ++ pedges P₂).Perm (cyc c₁ ++ cyc c₂) := by
  -- general case: `u ∈ c₁` outside `c₂`
  have key : ∀ {a b : List V}, a.Nodup → 3 ≤ a.length → b.Nodup → 3 ≤ b.length → b.length ≤ 4 →
      (cyc a ++ cyc b).Nodup → (∃ x ∈ a, x ∈ b) → (∃ u ∈ a, u ∉ b) →
      ∃ P₁ P₂, IsP P₁ ∧ IsP P₂ ∧ (pedges P₁ ++ pedges P₂).Perm (cyc a ++ cyc b) := by
    intro a b ha ha3 hb hb3 hb4 hab ⟨x, hxa, hxb⟩ ⟨u, hua, hub⟩
    obtain ⟨R, hcy, hpe⟩ := exists_rotate hua
    have hR : (u :: R).Nodup := hpe.nodup_iff.mp ha
    have hRl : 2 ≤ R.length := by have := hpe.length_eq; simp at this; omega
    have hE' : (cyc (u :: R) ++ cyc b).Nodup := (hcy.append_right _).nodup_iff.mp hab
    have hxR : x ∈ R := by
      rcases List.mem_cons.mp (hpe.mem_iff.mp hxa) with h | h
      · exact absurd (h ▸ hxb) hub
      · exact h
    rcases lemma22 hR hRl hb hb3 hub hE' ⟨x, hxR, hxb⟩
        (le_trans (length_filter_le hR.of_cons) (by omega)) with ⟨P₁, P₂, hD⟩ | ⟨h5, -⟩
    · exact ⟨P₁, P₂, hD.1 _ (by simp), hD.1 _ (by simp), (perm_of_isDec2 hE' hD).trans (hcy.symm.append_right _)⟩
    · omega
  by_cases hu : ∃ u ∈ c₁, u ∉ c₂
  · exact key h1 h13 h2 h23 h24 hE hmeet hu
  · push_neg at hu
    by_cases hu' : ∃ u ∈ c₂, u ∉ c₁
    · obtain ⟨P₁, P₂, hP1, hP2, hp⟩ := key h2 h23 h1 h13 h14 (List.perm_append_comm.nodup_iff.mp hE)
        (by obtain ⟨x, h1x, h2x⟩ := hmeet; exact ⟨x, h2x, h1x⟩) hu'
      exact ⟨P₁, P₂, hP1, hP2, hp.trans List.perm_append_comm⟩
    · push_neg at hu'
      obtain ⟨x, hx1, hx2⟩ := hmeet
      exact (short_same_false h1 h13 h14 h2 h23 hE hu' hx1 hx2).elim

end LeanAportes.GallaiTwoDegenerate
