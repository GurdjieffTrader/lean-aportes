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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoOneStart

@[expose] public section

/-! # Lemma 2.1 of Chu, Fan and Liu, part 2: cases A and B -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma not_both {P c : List V} (hE : (pedges P ++ cyc c).Nodup) {e : Sym2 V} (h1 : e ∈ pedges P)
    (h2 : e ∈ cyc c) : False :=
  (List.nodup_append.mp hE).2.2 e h1 e h2 rfl

/-- Usable induction hypothesis: cycles of length six or more, where the exceptional configuration does not fit. -/
def IH21 (n : ℕ) : Prop := ∀ P' c' : List V, P'.length < n → P'.Nodup → c'.Nodup → 6 ≤ c'.length →
  (pedges P' ++ cyc c').Nodup → (∃ v ∈ P', v ∈ c') → (P'.filter (· ∈ c')).length ≤ 5 → Two2 P' c'

/-- The exchange, with all its hypotheses: the stretch `x M y` of the path (with `M` nonempty and outside the
cycle) and the edge `xy` of the cycle. -/
theorem swap_step {X M K Y : List V} {x y w : V} (ih : IH21 (V := V) (X ++ x :: (M ++ y :: w :: Y)).length)
    (hM : M ≠ []) (hP : (X ++ x :: (M ++ y :: w :: Y)).Nodup) (hc : (x :: (K ++ [y])).Nodup)
    (hc5 : 5 ≤ (x :: (K ++ [y])).length)
    (hMc : ∀ v ∈ M, v ∉ x :: (K ++ [y]))
    (hE : (pedges (X ++ x :: (M ++ y :: w :: Y)) ++ cyc (x :: (K ++ [y]))).Nodup)
    (hB : ((X ++ x :: (M ++ y :: w :: Y)).filter (· ∈ x :: (K ++ [y]))).length ≤ 5) :
    Two2 (X ++ x :: (M ++ y :: w :: Y)) (x :: (K ++ [y])) := by
  have hperm := swap_perm X M K Y x y w
  refine two2_of_perm hperm (ih _ _ ?_ ?_ ?_ ?_ (hperm.nodup_iff.mp hE) ⟨x, by simp, by simp⟩ ?_)
  · obtain ⟨m, M', rfl⟩ := List.exists_cons_of_ne_nil hM
    simp
  · exact nodup_of_count_le hP fun v => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
  · have hMn : M.Nodup := (List.nodup_append.mp (List.nodup_cons.mp
      (List.nodup_append.mp hP).2.1).2).1
    have hU := nodup_app_of hc hMn (fun v hv h => hMc v hv h)
    exact nodup_of_count_le hU fun v => by
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  · obtain ⟨m, M', rfl⟩ := List.exists_cons_of_ne_nil hM
    simp at hc5 ⊢; omega
  · refine le_trans ?_ hB
    have hP' : (X ++ x :: y :: w :: Y).Nodup := nodup_of_count_le hP fun v => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
    refine (List.Nodup.filter _ hP').subperm (fun v hv => ?_) |>.length_le
    · simp only [List.mem_filter, decide_eq_true_eq] at hv ⊢
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨by simp at hv1 ⊢; tauto, ?_⟩
      simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at hv2 ⊢
      rcases hv2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso
        apply false_of_count hP (x := v)
        have h1 : 1 ≤ M.count v := List.count_pos_iff.mpr h
        have h2 : 1 ≤ (X ++ [x, y, w] ++ Y).count v := List.count_pos_iff.mpr (by simpa using hv1)
        simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 ⊢; omega

end LeanAportes.GallaiTwoDegenerate
