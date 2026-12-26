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

public import LeanAportes.GallaiMaxDegreeSix.ExceptionalWindow

@[expose] public section

/-! # Claim 4 of Chu, Fan and Liu: the case of the ends at `v` -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma G1_swap (F : Finset (Sym2 V)) (u v : V) (P : List V) : G1 F v u P.reverse = G1 F u v P := by
  ext e
  simp only [mem_G1, pedges_reverse, List.mem_reverse]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, b, d, c⟩

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

/-- Degree after removing the edges at `u` and those of `P ++ B`, for a vertex outside `P` and `B`. -/
lemma deg_E0' (c : Cfg F u v P Su Tv) {B : List V} {a : V} (haP : a ∉ P) (haB : a ∉ B) :
    deg (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)) a = deg (G1 F u v P) a +
      (if s(v, a) ∈ F ∧ s(v, a) ∉ pedges (v :: B) then 1 else 0) := by
  have hav : a ≠ v := fun e => haP (e ▸ c.v_mem)
  have hau : a ≠ u := fun e => haP (e ▸ c.u_mem)
  have mB : ∀ e, e ∈ pedges (P ++ B) ↔ _ := fun e => mem_pedges_APC (e := e) c.hd c.hl [] B
  set S2 : Finset (Sym2 V) := if s(v, a) ∈ F ∧ s(v, a) ∉ pedges (v :: B) then {s(v, a)} else ∅ with hS2
  have hsplit : (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)).filter (fun e => a ∈ e) =
      (G1 F u v P).filter (fun e => a ∈ e) ∪ S2 := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, mem_G1]
    constructor
    · rintro ⟨⟨hfF, hfE⟩, haf⟩
      have hfu : u ∉ f := fun h => hfE (Or.inl ⟨hfF, h⟩)
      have hfPB : f ∉ pedges (P ++ B) := fun h => hfE (Or.inr h)
      by_cases hfv : v ∈ f
      · obtain ⟨y, rfl⟩ := eq_mk_of_mem hfv
        have : y = a := by rcases Sym2.mem_iff.mp haf with h | h; exacts [absurd h hav, h.symm]
        subst this
        right
        rw [hS2, if_pos ⟨hfF, fun h => hfPB ((mB _).mpr (Or.inr (Or.inr h)))⟩]
        exact Finset.mem_singleton_self _
      · exact Or.inl ⟨⟨hfF, fun h => hfPB ((mB _).mpr (Or.inr (Or.inl h))), hfu, hfv⟩, haf⟩
    · rintro (⟨⟨hfF, hfP, hfu, hfv⟩, haf⟩ | hf)
      · refine ⟨⟨hfF, ?_⟩, haf⟩
        rintro (⟨-, h⟩ | h)
        · exact hfu h
        · rcases (mB _).mp h with h' | h' | h'
          · simp [pedges] at h'
          · exact hfP h'
          · rcases List.mem_cons.mp (mem_of_mem_pedges h' haf) with e | e
            exacts [hav e, haB e]
      · rw [hS2] at hf
        split_ifs at hf with hc
        · rw [Finset.mem_singleton.mp hf]
          refine ⟨⟨hc.1, ?_⟩, Sym2.mem_mk_right _ _⟩
          rintro (⟨-, h⟩ | h)
          · rcases Sym2.mem_iff.mp h with e | e; exacts [c.huv e, hau e.symm]
          · rcases (mB _).mp h with h' | h' | h'
            · simp [pedges] at h'
            · exact c.not_pedges_of' haP h'
            · exact hc.2 h'
        · simp at hf
  have hdis : Disjoint ((G1 F u v P).filter (fun e => a ∈ e)) S2 := by
    rw [Finset.disjoint_left]
    intro f hf hf2
    rw [hS2] at hf2
    split_ifs at hf2
    · rw [Finset.mem_singleton.mp hf2] at hf
      exact (mem_G1.mp (Finset.mem_filter.mp hf).1).2.2.2 (Sym2.mem_mk_left _ _)
    · simp at hf2
  unfold deg
  rw [hsplit, Finset.card_union_of_disjoint hdis, hS2]
  split_ifs <;> simp

/-- Claim 4, first part: if `u1 u2` is not an edge, `u1` has degree at most 4 in `G1` and every neighbor of `v`
has degree 5 in `G1 + u1 u2`, two paths are extended to `v` and `u` is lifted. -/
theorem claim4a (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) (hT3 : Tv.length = 3) {u1 u2 u3 : V}
    (hu1 : u1 ∈ Su) (hu2 : u2 ∈ Su) (hu3 : u3 ∈ Su) (hu12 : u1 ≠ u2) (hu31 : u3 ≠ u1) (hu32 : u3 ≠ u2)
    (hSu : ∀ t ∈ Su, t = u1 ∨ t = u2 ∨ t = u3) (hu : s(u1, u2) ∉ F) (h1 : deg (G1 F u v P) u1 ≤ 4)
    (hT5 : ∀ a ∈ Tv, deg (G1 F u v P) a + (if a = u1 ∨ a = u2 then 1 else 0) = 5) : False := by
  have cs := c.swap
  have hu3T : u3 ∉ Tv := fun h => by
    have := hT5 u3 h
    rw [if_neg (by rintro (e | e); exacts [hu31 e, hu32 e])] at this
    have := c.deg_G1 (c.Su_out u3 hu3); have := c.h.ok.2.1 u3
    simp only [hu3, h, if_true] at *; omega
  have hu1P := c.Su_out u1 hu1; have hu2P := c.Su_out u2 hu2; have hu3P := c.Su_out u3 hu3
  have mB : ∀ e, e ∈ pedges (P.reverse ++ [u3]) ↔ _ := fun e => mem_pedges_APC (e := e) cs.hd cs.hl [] [u3]
  have mR : ∀ e, e ∈ pedges P.reverse ↔ e ∈ pedges P := fun e => by rw [pedges_reverse, List.mem_reverse]
  have hdegE : ∀ a, a ∉ P → a ≠ u3 → deg (F \ (F.filter (v ∈ ·) ∪ (pedges (P.reverse ++ [u3])).toFinset)) a =
      deg (G1 F u v P) a + (if a = u1 ∨ a = u2 then 1 else 0) := fun a haP ha3 => by
    rw [cs.deg_E0' (fun h => haP (List.mem_reverse.mp h)) (by simpa using ha3), G1_swap]
    congr 1
    by_cases hS : a ∈ Su
    · rw [if_pos ⟨c.Su_F hS, by simp [pedges]; exact ⟨ha3, fun _ e => haP (by rw [e]; exact c.u_mem)⟩⟩]
      rcases hSu a hS with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd rfl ha3
    · rw [if_neg (fun h => hS (c.su_of_edge haP h.1)), if_neg]
      rintro (rfl | rfl); exacts [hS hu1, hS hu2]
  refine cs.closeUL hT3 (B := [u3]) (x := u1) (y := u2)
    (fun a ha => cs.okT_path ha hu3 fun e => hu3T (e ▸ ha)) (fun e he => ?_)
    (by rw [Sym2.eq_swap]; exact c.Su_F hu1) (c.Su_F hu2) hu12 (c.su_ne_v hu1) (c.su_ne_v hu2) (c.su_ne_u hu1)
    (c.su_ne_u hu2) ?_ ?_ (fun h => absurd h hu) (fun f hf huf => ?_) (fun a ha => ?_)
    (Or.inr (Or.inl ?_)) (fun a ha => ?_)
  · rcases (mB e).mp he with h | h | h
    · simp [pedges] at h
    · exact c.hPF e ((mR e).mp h)
    · simp [pedges] at h; subst h; exact c.Su_F hu3
  · rw [mB]; rintro (h | h | h)
    · simp [pedges] at h
    · exact c.not_pedges_of hu1P ((mR _).mp h)
    · simp only [pedges, List.mem_singleton] at h; exact ne_of_left (c.su_ne_u hu1) (Ne.symm hu31) h
  · rw [mB]; rintro (h | h | h)
    · simp [pedges] at h
    · exact c.not_pedges_of' hu2P ((mR _).mp h)
    · simp only [pedges, List.mem_singleton] at h; exact ne_of_right (c.su_ne_u hu2) (Ne.symm hu32) h
  · rcases c.edge_u hf huf with h | ⟨a, ha, rfl⟩
    · exact Or.inl ((mB _).mpr (Or.inr (Or.inl ((mR _).mpr h))))
    · rcases hSu a ha with rfl | rfl | rfl
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ((mB _).mpr (Or.inr (Or.inr (by simp [pedges]))))
  · rw [mB]; rintro (h | h | h)
    · simp [pedges] at h
    · exact c.not_pedges_of' (c.Tv_out a ha) ((mR _).mp h)
    · simp only [pedges, List.mem_singleton] at h
      exact ne_of_left (Ne.symm c.huv) (fun e => hu3P (by rw [← e]; exact c.v_mem)) h
  · rw [hdegE u1 hu1P (Ne.symm hu31), if_pos (Or.inl rfl)]; omega
  · rw [hdegE a (c.Tv_out a ha) (fun e => hu3T (e ▸ ha))]; exact hT5 a ha

end Cfg

end LeanAportes.GallaiTwoDegenerate
