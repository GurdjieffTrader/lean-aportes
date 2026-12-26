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

public import LeanAportes.GallaiMaxDegreeSix.KFiveCycles

@[expose] public section

/-! # Absorbing a K₅ with a path that meets it

`step2`: two paths that decompose a path and a cycle combine with a 5-cycle `c₁` into three paths, if every pair
of vertices of `c₁` is an edge of `c₁` or lies in a set `M` of which the two paths carry at most seven. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

theorem step2 {L M : List (Sym2 V)} {P₁ P₂ c₁ c₂ : List V} (hLn : L.Nodup) (h1 : IsP P₁) (h2 : IsP P₂)
    (hL : (pedges P₁ ++ pedges P₂).Perm L) (hc2 : c₂.Nodup) (h23 : 3 ≤ c₂.length) (hc2L : ∀ e ∈ cyc c₂, e ∈ L)
    (hmeet2 : ∀ e ∈ cyc c₂, ∃ x ∈ e, x ∈ c₁) (hc1 : c₁.Nodup) (h15 : c₁.length = 5)
    (hdis : ∀ e ∈ L, e ∉ cyc c₁) (hpair : ∀ x ∈ c₁, ∀ y ∈ c₁, x ≠ y → s(x, y) ∈ M ∨ s(x, y) ∈ cyc c₁)
    (hM : (L.filter (· ∈ M)).length ≤ 7) :
    ∃ Q₁ Q₂ Q₃, IsDec (L ++ cyc c₁).toFinset [Q₁, Q₂, Q₃] := by
  have hmemL : ∀ e, e ∈ L ↔ e ∈ pedges P₁ ∨ e ∈ pedges P₂ := fun e => by
    rw [← hL.mem_iff]; simp
  -- both paths meet `c₁`
  have meet : ∀ {A B : List V}, IsP B → (∀ e, e ∈ L ↔ e ∈ pedges A ∨ e ∈ pedges B) → ∃ x ∈ A, x ∈ c₁ := by
    intro A B hB hm
    by_contra hno; push_neg at hno
    refine cycle_not_in_path hB.1 hc2 h23 fun e he => ?_
    rcases (hm e).mp (hc2L e he) with h | h
    · obtain ⟨x, hxe, hx⟩ := hmeet2 e he
      exact absurd hx (hno x (mem_of_mem_pedges h hxe))
    · exact h
  have hm1 := meet h2 hmemL
  have hm2 := meet h1 fun e => (hmemL e).trans or_comm
  have hd1 : ∀ e ∈ pedges P₁, e ∉ cyc c₁ := fun e he => hdis e ((hmemL e).mpr (Or.inl he))
  have hd2 : ∀ e ∈ pedges P₂, e ∉ cyc c₁ := fun e he => hdis e ((hmemL e).mpr (Or.inr he))
  have hcnt : ((pedges P₁).filter (· ∈ M)).length + ((pedges P₂).filter (· ∈ M)).length ≤ 7 := by
    rw [← List.length_append, ← List.filter_append, (hL.filter _).length_eq]; exact hM
  have hnd1 : (pedges P₁ ++ cyc c₁).Nodup :=
    List.nodup_append.mpr ⟨pedges_nodup h1.1, cyc_nodup hc1 (by omega), fun a ha b hb hab => by
      subst hab; exact hd1 a ha hb⟩
  have hnd2 : (pedges P₂ ++ cyc c₁).Nodup :=
    List.nodup_append.mpr ⟨pedges_nodup h2.1, cyc_nodup hc1 (by omega), fun a ha b hb hab => by
      subst hab; exact hd2 a ha hb⟩
  have hLc : (L ++ cyc c₁).Nodup :=
    List.nodup_append.mpr ⟨hLn, cyc_nodup hc1 (by omega), fun a ha b hb hab => by subst hab; exact hdis a ha hb⟩
  have fin : ∀ {A B : List V}, IsP A → IsP B → (pedges A ++ pedges B).Perm L → A.Nodup →
      (pedges A ++ cyc c₁).Nodup → (∃ x ∈ A, x ∈ c₁) → Two2 A c₁ →
      ∃ Q₁ Q₂ Q₃, IsDec (L ++ cyc c₁).toFinset [Q₁, Q₂, Q₃] := by
    intro A B hA hB hAB _ hnd' _ ⟨R₁, R₂, hR⟩
    refine ⟨R₁, R₂, B, isDec_of_perm hLc ?_ ?_⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hR.1 _ (by simp)
      · exact hR.1 _ (by simp)
      · exact hB
    · have hp := perm_of_isDec2 hnd' hR
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← List.append_assoc]
      refine ((hp.append_right _).trans ?_)
      rw [List.perm_iff_count]; intro e
      have := (List.perm_iff_count.mp hAB) e
      simp only [List.count_append] at this ⊢; omega
  have hc13 : 3 ≤ c₁.length := by omega
  have hf1 : (P₁.filter (· ∈ c₁)).length ≤ 5 := h15 ▸ length_filter_le h1.1
  have hf2 : (P₂.filter (· ∈ c₁)).length ≤ 5 := h15 ▸ length_filter_le h2.1
  rcases lemma21 _ P₁ c₁ rfl h1.1 hc1 hc13 hnd1 hm1 hf1 with ht | hx1
  · exact fin h1 h2 hL h1.1 hnd1 hm1 ht
  rcases lemma21 _ P₂ c₁ rfl h2.1 hc1 hc13 hnd2 hm2 hf2 with ht | hx2
  · exact fin h2 h1 (List.perm_append_comm.trans hL) h2.1 hnd2 hm2 ht
  have := exc_four h1.1 hx1 hpair hd1
  have := exc_four h2.1 hx2 hpair hd2
  omega

end LeanAportes.GallaiTwoDegenerate
