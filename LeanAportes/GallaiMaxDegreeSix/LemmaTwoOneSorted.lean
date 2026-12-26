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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoOneCases

@[expose] public section

/-! # Lemma 2.1 of Chu, Fan and Liu, part 3: cases A and B already ordered -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- Counts of occurrences in explicit lists. -/
syntax "cnt" : tactic
syntax "cntat " ident : tactic
macro_rules
  | `(tactic| cnt) => `(tactic| (simp only [List.count_append, List.count_cons, List.count_nil, List.count_reverse, beq_self_eq_true, ite_true, List.cons_append, List.nil_append, List.append_assoc, List.singleton_append]; omega))
macro_rules
  | `(tactic| cntat $h:ident) => `(tactic| (simp only [List.count_append, List.count_cons, List.count_nil, List.count_reverse, beq_self_eq_true, ite_true, List.cons_append, List.nil_append, List.append_assoc, List.singleton_append] at $h:ident ⊢; omega))

/-- Ordered Case B: `u1 … a' a b … u6` on the path and cycle `u1 b Q0 a' u6 a`. -/
theorem caseB {A M1 M3 Q0 : List V} {u1 a b a' u6 : V}
    (ih : IH21 (V := V) (A ++ u1 :: (M1 ++ a' :: a :: b :: M3)).length)
    (hP : (A ++ u1 :: (M1 ++ a' :: a :: b :: M3)).Nodup)
    (hc : (u1 :: b :: (Q0 ++ [a', u6, a])).Nodup)
    (hA : ∀ x ∈ A, x ∉ u1 :: b :: (Q0 ++ [a', u6, a]))
    (hE : (pedges (A ++ u1 :: (M1 ++ a' :: a :: b :: M3)) ++ cyc (u1 :: b :: (Q0 ++ [a', u6, a]))).Nodup)
    (hB : ((A ++ u1 :: (M1 ++ a' :: a :: b :: M3)).filter (· ∈ u1 :: b :: (Q0 ++ [a', u6, a]))).length ≤ 5)
    (h6 : u6 ∈ A ++ u1 :: (M1 ++ a' :: a :: b :: M3)) :
    Two2 (A ++ u1 :: (M1 ++ a' :: a :: b :: M3)) (u1 :: b :: (Q0 ++ [a', u6, a])) ∨
      Exc (A ++ u1 :: (M1 ++ a' :: a :: b :: M3)) (u1 :: b :: (Q0 ++ [a', u6, a])) := by
  have hd : [u1, a', a, b, u6].Nodup := nodup_of_count_le hc fun x => by cnt
  have hm : ∀ x ∈ [u1, a', a, b, u6], x ∈ A ++ u1 :: (M1 ++ a' :: a :: b :: M3) ∧
      x ∈ u1 :: b :: (Q0 ++ [a', u6, a]) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨h6, by simp⟩ | exact ⟨by simp, by simp⟩
  have five : ∀ w, w ∈ A ++ u1 :: (M1 ++ a' :: a :: b :: M3) → w ∈ u1 :: b :: (Q0 ++ [a', u6, a]) →
      w = u1 ∨ w = a' ∨ w = a ∨ w = b ∨ w = u6 := fun w hw hwc => among_five hB hd hm hw hwc
  have hQ0 : ∀ q ∈ Q0, q ∉ A ++ u1 :: (M1 ++ a' :: a :: b :: M3) := by
    intro q hq hqP
    have h1 := List.count_pos_iff.mpr hq
    rcases five q hqP (by simp [hq]) with h | h | h | h | h <;>
      exact false_of_count hc (x := q) (by rw [h] at h1 ⊢; cnt)
  have h6' : u6 ∈ M1 ∨ u6 ∈ M3 := by
    simp only [List.mem_append, List.mem_cons] at h6
    rcases h6 with h | h | h | h | h | h | h
    · exact absurd (by simp) (hA u6 h)
    · exact absurd (by rw [h] at hc; exact false_of_count hc (x := u1) (by cnt)) id
    · exact Or.inl h
    · exact absurd (by rw [h] at hc; exact false_of_count hc (x := a') (by cnt)) id
    · exact absurd (by rw [h] at hc; exact false_of_count hc (x := a) (by cnt)) id
    · exact absurd (by rw [h] at hc; exact false_of_count hc (x := b) (by cnt)) id
    · exact Or.inr h
  rcases h6' with h | h
  · -- `u6` before `a'`: exchange of the stretch `u6 … a'` for the edge `u6 a'`.
    obtain ⟨N1, N2, rfl⟩ := List.append_of_mem h
    left
    by_cases hN2 : N2 = []
    · subst hN2
      exfalso
      refine not_both hE (e := s(u6, a')) ?_ ?_
      · convert mem_pedges_mid (A ++ u1 :: N1) u6 a' (a :: b :: M3) using 2; simp
      · rw [cyc_cons, Sym2.eq_swap]
        convert mem_pedges_mid (u1 :: b :: Q0) a' u6 [a, u1] using 2; simp
    · have hrot : (cyc (u1 :: b :: (Q0 ++ [a', u6, a]))).Perm (cyc (u6 :: (a :: u1 :: b :: Q0 ++ [a']))) := by
        have := cyc_rotate (u1 :: b :: (Q0 ++ [a'])) [u6, a] (by simp) (by simp)
        convert this using 2 <;> simp
      have eP : A ++ u1 :: (N1 ++ u6 :: N2 ++ a' :: a :: b :: M3) =
          (A ++ u1 :: N1) ++ u6 :: (N2 ++ a' :: a :: b :: M3) := by simp
      have hMc : ∀ v ∈ N2, v ∉ u6 :: (a :: u1 :: b :: Q0 ++ [a']) := by
        intro v hv hvc
        have h1 := List.count_pos_iff.mpr hv
        have hvC : v ∈ u1 :: b :: (Q0 ++ [a', u6, a]) := by simp at hvc ⊢; tauto
        rcases five v (by simp [hv]) hvC with h | h | h | h | h <;>
          exact false_of_count hP (x := v) (by rw [h] at h1 ⊢; cnt)
      have hBr : (((A ++ u1 :: N1) ++ u6 :: (N2 ++ a' :: a :: b :: M3)).filter
          (· ∈ u6 :: (a :: u1 :: b :: Q0 ++ [a']))).length ≤ 5 := by
        rw [← eP]
        refine le_of_eq_of_le ?_ hB
        congr 1
        exact List.filter_congr fun x _ => decide_eq_decide.mpr (by simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.cons_append, List.nil_append, List.not_mem_nil, or_false]; tauto)
      rw [eP] at ih hP hE ⊢
      refine two2_of_perm (List.Perm.append_left _ hrot) (swap_step ih hN2 hP ?_ (by simp) hMc
        ((List.Perm.append_left _ hrot).nodup_iff.mp hE) hBr)
      exact nodup_of_count_le hc fun x => by cnt
  · -- `u6` after `b`.
    obtain ⟨N3, N4, rfl⟩ := List.append_of_mem h
    rcases Q0 with _ | ⟨z, Z2⟩
    · rcases M1 with _ | ⟨z, M1'⟩
      · rcases N3.eq_nil_or_concat with rfl | ⟨M2', z, rfl⟩
        · right
          refine ⟨rfl, A, N4, u1, a', a, b, u6, by simp, ?_⟩
          exact List.Perm.refl _
        · left
          have hP' : (A ++ u1 :: a' :: a :: b :: (M2' ++ z :: u6 :: N4)).Nodup := by simpa using hP
          have hE' : (pedges (A ++ u1 :: a' :: a :: b :: (M2' ++ z :: u6 :: N4)) ++
              cyc [u1, b, a', u6, a]).Nodup := by simpa using hE
          have := con_eb3 hP' hE'
          simpa using this
      · left
        exact con_eb2 hP hE
    · left
      exact con_eb1 hP hc (fun x hx => hQ0 x hx) hE

/-- Ordered Case A: `u1 … a' a … b' b` on the path and cycle `u1 b Z1 a' b' Z2 a`. -/
theorem caseA {A M1 M2 M3 Z1 Z2 : List V} {u1 a b a' b' : V}
    (ih : IH21 (V := V) (A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3))).length)
    (hP : (A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3))).Nodup)
    (hc : (u1 :: b :: (Z1 ++ a' :: b' :: (Z2 ++ [a]))).Nodup)
    (hE : (pedges (A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3))) ++
      cyc (u1 :: b :: (Z1 ++ a' :: b' :: (Z2 ++ [a])))).Nodup)
    (hB : ((A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3))).filter
      (· ∈ u1 :: b :: (Z1 ++ a' :: b' :: (Z2 ++ [a])))).length ≤ 5) :
    Two2 (A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3))) (u1 :: b :: (Z1 ++ a' :: b' :: (Z2 ++ [a]))) := by
  have hd : [u1, a', a, b', b].Nodup := nodup_of_count_le hc fun x => by cnt
  have hm : ∀ x ∈ [u1, a', a, b', b], x ∈ A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3)) ∧
      x ∈ u1 :: b :: (Z1 ++ a' :: b' :: (Z2 ++ [a])) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
  have five : ∀ w, w ∈ A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3)) →
      w ∈ u1 :: b :: (Z1 ++ a' :: b' :: (Z2 ++ [a])) →
      w = u1 ∨ w = a' ∨ w = a ∨ w = b' ∨ w = b := fun w hw hwc => among_five hB hd hm hw hwc
  have hZ : ∀ q ∈ Z1 ++ Z2, q ∉ A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3)) := by
    intro q hq hqP
    have h1 : 0 < (Z1 ++ Z2).count q := List.count_pos_iff.mpr hq
    rcases five q hqP (by simp at hq ⊢; tauto) with h | h | h | h | h <;>
      exact false_of_count hc (x := q) (by rw [h] at h1 ⊢; simp only [List.count_append] at h1; cnt)
  rcases Z2 with _ | ⟨z, Q''⟩
  · -- `b' a` is an edge of the cycle: exchange of the stretch `a … b'`.
    by_cases hM2 : M2 = []
    · subst hM2
      exfalso
      refine not_both hE (e := s(a, b')) ?_ ?_
      · convert mem_pedges_mid (A ++ u1 :: (M1 ++ [a'])) a b' (b :: M3) using 2; simp
      · rw [cyc_cons, Sym2.eq_swap]
        convert mem_pedges_mid (u1 :: b :: (Z1 ++ [a'])) b' a [u1] using 2; simp
    · have hrot : (cyc (u1 :: b :: (Z1 ++ a' :: b' :: ([] ++ [a])))).Perm
          (cyc (a :: (u1 :: b :: (Z1 ++ [a']) ++ [b']))) := by
        have := cyc_rotate (u1 :: b :: (Z1 ++ [a', b'])) [a] (by simp) (by simp)
        convert this using 2 <;> simp
      have eP : A ++ u1 :: (M1 ++ a' :: a :: (M2 ++ b' :: b :: M3)) =
          (A ++ u1 :: (M1 ++ [a'])) ++ a :: (M2 ++ b' :: b :: M3) := by simp
      have hMc : ∀ v ∈ M2, v ∉ a :: (u1 :: b :: (Z1 ++ [a']) ++ [b']) := by
        intro v hv hvc
        have h1 := List.count_pos_iff.mpr hv
        have hvC : v ∈ u1 :: b :: (Z1 ++ a' :: b' :: ([] ++ [a])) := by simp at hvc ⊢; tauto
        rcases five v (by simp [hv]) hvC with h | h | h | h | h <;>
          exact false_of_count hP (x := v) (by rw [h] at h1 ⊢; cnt)
      have hBr : (((A ++ u1 :: (M1 ++ [a'])) ++ a :: (M2 ++ b' :: b :: M3)).filter
          (· ∈ a :: (u1 :: b :: (Z1 ++ [a']) ++ [b']))).length ≤ 5 := by
        rw [← eP]
        refine le_of_eq_of_le ?_ hB
        congr 1
        exact List.filter_congr fun x _ => decide_eq_decide.mpr (by simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.cons_append, List.nil_append, List.not_mem_nil, or_false]; tauto)
      rw [eP] at ih hP hE ⊢
      refine two2_of_perm (List.Perm.append_left _ hrot) (swap_step ih hM2 hP ?_ (by simp) hMc
        ((List.Perm.append_left _ hrot).nodup_iff.mp hE) hBr)
      exact nodup_of_count_le hc fun x => by cnt
  · exact con_ea hP hc (fun x hx => hZ x (by simp at hx ⊢; tauto)) hE

end LeanAportes.GallaiTwoDegenerate
