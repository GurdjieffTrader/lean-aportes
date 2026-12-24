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

public import LeanAportes.GallaiTwoDegenerate.ClaimTwoSetup

@[expose] public section

/-! # Claim 2, Case 1: `w` and `z` connected without passing through `x` -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace C2

variable {F : Finset (Sym2 V)} {v x w z : V}

theorem case1 (h : C2 F v x w z) (hdw : deg F w = 3)
    (hr : (gr (delv F {v, x})).Reachable w z) : False := by
  have hc := h.hc
  have hxv := h.xv
  have hxw' := h.xw'
  have hxz' := h.xz'
  obtain ⟨p, hnd, hpw, hpz, hpF, -⟩ := exists_shortest hr
  have hp2 := two_le_length hpw hpz h.wz
  have hpK : ∀ e ∈ pedges p, v ∉ e ∧ x ∉ e := fun e he => ((h.mem_K).mp (hpF e he)).2
  have hxp : x ∉ p := not_mem_path_of hp2 hpF h.x_not_K
  have hvp : v ∉ p := not_mem_path_of hp2 hpF h.v_not_K
  obtain ⟨c, r, hpe⟩ := head_form hpw hpz h.wz
  have hPe : ∀ e, e ∈ pedges (p ++ [x]) ↔ e ∈ pedges p ∨ e = s(z, x) :=
    fun e => mem_pedges_snoc hpz
  have hPP : IsP (p ++ [x]) := by
    refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb hab => ?_⟩, ?_⟩
    · rw [List.mem_singleton] at hb; rw [hab, hb] at ha; exact hxp ha
    · simp only [List.length_append, List.length_singleton]; omega
  have hPF : ∀ e ∈ pedges (p ++ [x]), e ∈ F := fun e he => by
    rcases (hPe e).mp he with h1 | h1
    · exact h.K_sub (hpF e h1)
    · rw [h1, Sym2.eq_swap]; exact h.xz
  have hXe : ∀ e, e ∈ pedges (w :: [x, v]) ↔ e = s(w, x) ∨ e = s(x, v) := by
    intro e; simp [pedges_cons_cons, pedges_single]
  have hXF : ∀ e ∈ pedges (w :: [x, v]), e ∈ F := fun e he => by
    rcases (hXe e).mp he with rfl | rfl
    · rw [Sym2.eq_swap]; exact h.xw
    · rw [Sym2.eq_swap]; exact h.vx
  have hXP : ∀ e ∈ pedges (w :: [x, v]), e ∉ pedges (p ++ [x]) := by
    intro e he heP
    rcases (hPe e).mp heP with h1 | h1
    · rcases (hXe e).mp he with rfl | rfl
      · exact (hpK _ h1).2 (Sym2.mem_mk_right _ _)
      · exact (hpK _ h1).2 (Sym2.mem_mk_left _ _)
    · rcases (hXe e).mp he with rfl | rfl
      · rcases Sym2.eq_iff.mp h1 with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact h.wz h2
        · exact hxw' h2.symm
      · rcases Sym2.eq_iff.mp h1 with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact hxz' h2
        · exact h.zv h2.symm
  have hq : (w :: [x, v]).Nodup := by simp [hxw'.symm, h.wv, hxv]
  set R := F \ ((pedges (p ++ [x])).toFinset ∪ (pedges (w :: [x, v])).toFinset) with hR
  have hvR : v ∉ vs R := iso_of fun e he hve => by
    right; rw [List.mem_toFinset, hXe, h.edges_v e he hve, Sym2.eq_swap]; simp
  have hxR : x ∉ vs R := iso_of fun e he hxe => by
    rcases h.edges_x e he hxe with rfl | rfl | rfl
    · right; rw [List.mem_toFinset, hXe]; simp
    · right; rw [List.mem_toFinset, hXe, Sym2.eq_swap]; simp
    · left; rw [List.mem_toFinset, hPe, Sym2.eq_swap]; simp
  have hdR : deg R w = 1 := by
    have := deg_rest (toFinset_sub hPF) (toFinset_sub hXF) (disj_of hXP) w
    rw [← hR] at this
    have heq : p ++ [x] = w :: c :: (r ++ [x]) := by rw [hpe]; simp
    have h1 : deg (pedges (p ++ [x])).toFinset w = 1 := by
      rw [heq]; exact pdeg_head (heq ▸ hPP.1)
    have h2 : deg (pedges (w :: [x, v])).toFinset w = 1 := pdeg_head hq
    omega
  refine hc.bad (template hc.ih hc.nt hPP hPF w [x, v] hXF hXP hq ?_ ?_ (Or.inr ⟨hdR, ?_⟩))
  · intro t ht htP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact absurd (List.mem_append_left _ (List.mem_of_mem_head? hpw)) htP
    · exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) htP
    · rw [deg_eq_zero_iff.mpr hvR]; omega
  · exact card_vs_add_two Finset.sdiff_subset hxv (mem_vs.mpr ⟨_, h.vx, Sym2.mem_mk_right _ _⟩)
      (mem_vs.mpr ⟨_, h.vx, Sym2.mem_mk_left _ _⟩) hxR hvR
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact not_reachable_of_not_mem_vs hxR hxw'.symm
    · exact not_reachable_of_not_mem_vs hvR h.wv

end C2

end LeanAportes.GallaiTwoDegenerate

end
