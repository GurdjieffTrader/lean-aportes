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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoOneSorted

@[expose] public section

/-! # Lemma 2.1 of Chu, Fan and Liu, part 4: the assembly -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma order2 {l L R L2 R2 : List V} {x y : V} (h1 : l = L ++ x :: R) (h2 : l = L2 ++ y :: R2)
    (hxy : x ≠ y) : y ∈ R ∨ x ∈ R2 := by
  subst h1
  rcases List.append_eq_append_iff.mp h2 with ⟨a', rfl, h⟩ | ⟨c', rfl, h⟩
  · rcases a' with _ | ⟨z, a''⟩
    · simp at h; exact absurd h.1 hxy
    · simp only [List.cons_append, List.cons.injEq] at h
      left; rw [h.2]; simp
  · rcases c' with _ | ⟨z, c''⟩
    · simp at h; exact absurd h.1.symm hxy
    · simp only [List.cons_append, List.cons.injEq] at h
      right; rw [h.2]; simp

/-- The neighbor of `a'` in the cycle, on the side opposite to `u1`, exists. -/
lemma next_split {P L R' S : List V} {u1 a' t : V} (hP : P.Nodup) (hPeq : P = L ++ a' :: t :: R')
    (hc : (u1 :: (S ++ [t])).Nodup) (hE : (pedges P ++ cyc (u1 :: (S ++ [t]))).Nodup)
    (hmem : a' ∈ u1 :: (S ++ [t])) : ∃ Q a'' Q', S = Q ++ a' :: a'' :: Q' := by
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | hS | rfl
  · exfalso
    refine not_both hE (e := s(a', t)) (by rw [hPeq]; exact mem_pedges_mid _ _ _ _) ?_
    rw [cyc_cons, Sym2.eq_swap]
    convert mem_pedges_mid (a' :: S) t a' [] using 2; simp
  · obtain ⟨Q, T, rfl⟩ := List.append_of_mem hS
    rcases T with _ | ⟨a'', Q'⟩
    · exfalso
      refine not_both hE (e := s(a', t)) (by rw [hPeq]; exact mem_pedges_mid _ _ _ _) ?_
      rw [cyc_cons]
      convert mem_pedges_mid (u1 :: Q) a' t [u1] using 2; simp
    · exact ⟨Q, a'', Q', rfl⟩
  · exfalso
    rw [hPeq] at hP
    exact false_of_count hP (x := a') (by cnt)

/-- Construction E1 in general form. -/
theorem e1_full {A R L R' Q Q' S : List V} {u1 a a' a'' : V}
    (hP : (A ++ u1 :: R).Nodup) (ha : u1 :: R = L ++ a' :: a :: R')
    (hc : (u1 :: (S ++ [a])).Nodup) (hS : S = Q ++ a' :: a'' :: Q')
    (hA : ∀ x ∈ A, x ∉ u1 :: (S ++ [a])) (h6 : a'' ∉ A ++ u1 :: R)
    (hE : (pedges (A ++ u1 :: R) ++ cyc (u1 :: (S ++ [a]))).Nodup) :
    Two2 (A ++ u1 :: R) (u1 :: (S ++ [a])) := by
  subst hS
  rcases L with _ | ⟨l, M1⟩
  · simp only [List.nil_append, List.cons.injEq] at ha
    rw [← ha.1] at hc
    exact absurd hc (fun h => false_of_count h (x := u1) (by cnt))
  · simp only [List.cons_append, List.cons.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    have e : u1 :: (Q ++ a' :: a'' :: Q' ++ [a]) = u1 :: (Q ++ a' :: a'' :: (Q' ++ [a])) := by simp
    rw [e] at hc hA hE ⊢
    exact con_e1 hP hc hA h6 hE

/-- Cases A and B of Lemma 2.1, with `a` before `b` on the path. -/
theorem case_core {A R K L R' L2 R2 Q Q' Q2 Q2' : List V} {u1 a b a' b' a'' b'' : V}
    (ih : IH21 (V := V) (A ++ u1 :: R).length)
    (hP : (A ++ u1 :: R).Nodup)
    (hA : ∀ x ∈ A, x ∉ u1 :: b :: (K ++ [a]))
    (hc : (u1 :: b :: (K ++ [a])).Nodup)
    (hE : (pedges (A ++ u1 :: R) ++ cyc (u1 :: b :: (K ++ [a]))).Nodup)
    (hB : ((A ++ u1 :: R).filter (· ∈ u1 :: b :: (K ++ [a]))).length ≤ 5)
    (ha : u1 :: R = L ++ a' :: a :: R') (hb : u1 :: R = L2 ++ b' :: b :: R2) (hbR : b ∈ R')
    (hQ : b :: K = Q ++ a' :: a'' :: Q') (ha'' : a'' ∈ A ++ u1 :: R)
    (hQ2 : a :: K.reverse = Q2 ++ b' :: b'' :: Q2') (hb'' : b'' ∈ A ++ u1 :: R) :
    Two2 (A ++ u1 :: R) (u1 :: b :: (K ++ [a])) ∨ Exc (A ++ u1 :: R) (u1 :: b :: (K ++ [a])) := by
  have hR : (u1 :: R).Nodup := (List.nodup_append.mp hP).2.1
  obtain ⟨Q0, rfl⟩ : ∃ Q0, Q = b :: Q0 := by
    rcases Q with _ | ⟨q, Q0⟩
    · exfalso
      simp only [List.nil_append, List.cons.injEq] at hQ
      obtain ⟨rfl, -⟩ := hQ
      obtain ⟨X, Y, rfl⟩ := List.append_of_mem hbR
      rw [ha] at hR
      exact false_of_count hR (x := b) (by cnt)
    · simp only [List.cons_append, List.cons.injEq] at hQ
      exact ⟨Q0, by rw [hQ.1]⟩
  simp only [List.cons_append, List.cons.injEq, true_and] at hQ
  subst hQ
  obtain ⟨M1, rfl⟩ : ∃ M1, L = u1 :: M1 := by
    rcases L with _ | ⟨l, M1⟩
    · exfalso
      simp only [List.nil_append, List.cons.injEq] at ha
      rw [← ha.1] at hc
      exact false_of_count hc (x := u1) (by cnt)
    · simp only [List.cons_append, List.cons.injEq] at ha
      exact ⟨M1, by rw [ha.1]⟩
  simp only [List.cons_append, List.cons.injEq, true_and] at ha
  subst ha
  obtain ⟨X, M3, rfl⟩ := List.append_of_mem hbR
  rcases X.eq_nil_or_concat with rfl | ⟨X0, x, hX⟩
  · -- Case B: `b' = a`.
    have hba : a = b' := pred_unique hR (L1 := u1 :: M1 ++ [a']) (R1 := M3) (by simp) hb
    rw [← hba] at hQ2
    rcases Q2 with _ | ⟨q, Q2r⟩
    swap
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at hQ2
      obtain ⟨-, h2⟩ := hQ2
      have h3 : a ∈ (Q0 ++ a' :: a'' :: Q').reverse := by rw [h2]; simp
      have h1 := List.count_pos_iff.mpr (List.mem_reverse.mp h3)
      exact false_of_count hc (x := a) (by cntat h1)
    simp only [List.nil_append, List.cons.injEq, true_and] at hQ2
    rcases Q'.eq_nil_or_concat with rfl | ⟨Q'', l, hQ'⟩
    · have e : u1 :: b :: (Q0 ++ [a', a''] ++ [a]) = u1 :: b :: (Q0 ++ [a', a'', a]) := by simp
      rw [e] at hc hA hE hB ⊢
      exact caseB ih hP hc hA hE hB ha''
    · have e : Q' = Q'' ++ [l] := by simpa using hQ'
      subst e
      exfalso
      have hl : l = b'' := by
        have := congrArg List.head? hQ2
        simpa using this
      rw [← hl] at hb''
      have h6 : [u1, a', a, b, a'', l].Nodup := nodup_of_count_le hc fun y => by cnt
      have := six_le h6 (P := A ++ u1 :: (M1 ++ a' :: a :: ([] ++ b :: M3)))
        (c := u1 :: b :: (Q0 ++ a' :: a'' :: (Q'' ++ [l]) ++ [a])) (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | exact ⟨ha'', by simp⟩ | exact ⟨hb'', by simp⟩ | exact ⟨by simp, by simp⟩)
      exact absurd (le_trans this hB) (by simp)
  · -- Case A: `b'` is the last one of `X`.
    have e : X = X0 ++ [x] := by simpa using hX
    subst e
    have hxb : x = b' := pred_unique hR (L1 := u1 :: M1 ++ a' :: a :: X0) (R1 := M3) (by simp) hb
    rw [← hxb] at hQ2
    have hxC : x ∈ u1 :: b :: (Q0 ++ a' :: a'' :: Q' ++ [a]) := by
      have : x ∈ a :: (Q0 ++ a' :: a'' :: Q').reverse := by rw [hQ2]; simp
      simp at this ⊢; tauto
    have hd : [u1, a', a, x, b].Nodup := nodup_of_count_le hP fun y => by cnt
    have hm : ∀ y ∈ [u1, a', a, x, b], y ∈ A ++ u1 :: (M1 ++ a' :: a :: (X0 ++ [x] ++ b :: M3)) ∧
        y ∈ u1 :: b :: (Q0 ++ a' :: a'' :: Q' ++ [a]) := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact ⟨by simp, hxC⟩ | exact ⟨by simp, by simp⟩
    have h5 := among_five hB hd hm ha'' (by simp)
    have hax : a'' = x := by
      rcases h5 with h | h | h | h | h
      · exact absurd (by rw [h] at hc; exact false_of_count hc (x := u1) (by cnt)) id
      · exact absurd (by rw [h] at hc; exact false_of_count hc (x := a') (by cnt)) id
      · exact absurd (by rw [h] at hc; exact false_of_count hc (x := a) (by cnt)) id
      · exact h
      · exact absurd (by rw [h] at hc; exact false_of_count hc (x := b) (by cnt)) id
    rw [hax] at hc hE hB
    have eP : A ++ u1 :: (M1 ++ a' :: a :: (X0 ++ [x] ++ b :: M3)) =
        A ++ u1 :: (M1 ++ a' :: a :: (X0 ++ x :: b :: M3)) := by simp
    have eC : u1 :: b :: (Q0 ++ a' :: x :: Q' ++ [a]) = u1 :: b :: (Q0 ++ a' :: x :: (Q' ++ [a])) := by simp
    rw [hax, eP, eC]
    rw [eP] at ih hP hE hB
    rw [eC] at hc hE hB
    exact Or.inl (caseA ih hP hc hE hB)

theorem transfer {P c C : List V} (hl : c.Perm C) (hcy : (cyc c).Perm (cyc C))
    (h : Two2 P C ∨ Exc P C) : Two2 P c ∨ Exc P c := by
  rcases h with h | ⟨h5, A, B, p1, p2, p3, p4, p5, hPe, hcp⟩
  · exact Or.inl (two2_of_perm (List.Perm.append_left _ hcy) h)
  · exact Or.inr ⟨by rw [hl.length_eq]; exact h5, A, B, p1, p2, p3, p4, p5, hPe, hcy.trans hcp⟩

/-- **Lemma 2.1** (Chu, Fan and Liu): a path and a cycle with no common edges, which meet and share at most five
vertices, decompose into two paths, except for the exceptional configuration. -/
theorem lemma21 (n : ℕ) : ∀ (P c : List V), P.length = n → P.Nodup → c.Nodup → 3 ≤ c.length →
    (pedges P ++ cyc c).Nodup → (∃ v ∈ P, v ∈ c) → (P.filter (· ∈ c)).length ≤ 5 → Two2 P c ∨ Exc P c := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro P c hn hP hc hc3 hE hmeet hB
  have ih : IH21 (V := V) P.length := by
    intro P' c' hlt hP' hc' h6 hE' hm' hB'
    rcases IH P'.length (hn ▸ hlt) P' c' rfl hP' hc' (by omega) hE' hm' hB' with h | h
    · exact h
    · exact absurd h.1 (by omega)
  by_cases h4 : c.length ≤ 4
  · obtain ⟨e, -, P₁, P₂, hD, -⟩ := lemma23_short hP hc hc3 h4 hE hmeet
    exact Or.inl ⟨P₁, P₂, hD⟩
  rcases core_split hP hc hc3 hE hmeet with h |
    ⟨A, R, K, L, R', L2, R2, u1, a, b, a', b', rfl, hA, hcp, hcyc, ha, ha'c, hb, hb'c⟩
  · exact Or.inl h
  have hC : (u1 :: b :: (K ++ [a])).Nodup := hcp.nodup_iff.mp hc
  have hEC : (pedges (A ++ u1 :: R) ++ cyc (u1 :: b :: (K ++ [a]))).Nodup :=
    (List.Perm.append_left _ hcyc).nodup_iff.mp hE
  have hBC : ((A ++ u1 :: R).filter (· ∈ u1 :: b :: (K ++ [a]))).length ≤ 5 := by
    refine le_of_eq_of_le ?_ hB
    congr 1
    exact List.filter_congr fun x _ => decide_eq_decide.mpr hcp.mem_iff.symm
  have hAC : ∀ x ∈ A, x ∉ u1 :: b :: (K ++ [a]) := fun x hx h => hA x hx (hcp.mem_iff.mpr h)
  refine transfer hcp hcyc ?_
  have hrev : (cyc (u1 :: b :: (K ++ [a]))).Perm (cyc (u1 :: a :: (K.reverse ++ [b]))) := by
    have := cyc_reverse u1 (b :: (K ++ [a]))
    convert this.symm using 2; simp
  have hlp : (u1 :: b :: (K ++ [a])).Perm (u1 :: a :: (K.reverse ++ [b])) :=
    List.perm_iff_count.mpr fun x => by cnt
  have hC' : (u1 :: a :: (K.reverse ++ [b])).Nodup := hlp.nodup_iff.mp hC
  have hEC' : (pedges (A ++ u1 :: R) ++ cyc (u1 :: a :: (K.reverse ++ [b]))).Nodup :=
    (List.Perm.append_left _ hrev).nodup_iff.mp hEC
  have hBC' : ((A ++ u1 :: R).filter (· ∈ u1 :: a :: (K.reverse ++ [b]))).length ≤ 5 := by
    refine le_of_eq_of_le ?_ hBC
    congr 1
    exact List.filter_congr fun x _ => decide_eq_decide.mpr hlp.mem_iff.symm
  have hAC' : ∀ x ∈ A, x ∉ u1 :: a :: (K.reverse ++ [b]) := fun x hx h => hAC x hx (hlp.mem_iff.mpr h)
  obtain ⟨Q, a'', Q', hS⟩ := next_split (L := A ++ L) (R' := R') (S := b :: K) (u1 := u1) (a' := a') (t := a) hP
    (by rw [ha]; simp) hC hEC (by simpa using hcp.mem_iff.mp ha'c)
  obtain ⟨Q2, b'', Q2', hS2⟩ := next_split (L := A ++ L2) (R' := R2) (S := a :: K.reverse) (u1 := u1)
    (a' := b') (t := b) hP (by rw [hb]; simp) hC' hEC' (by simpa using hlp.mem_iff.mp (hcp.mem_iff.mp hb'c))
  by_cases ha'' : a'' ∈ A ++ u1 :: R
  swap
  · exact Or.inl (e1_full (S := b :: K) hP ha hC hS hAC ha'' hEC)
  by_cases hb'' : b'' ∈ A ++ u1 :: R
  swap
  · exact Or.inl (two2_of_perm (List.Perm.append_left _ hrev)
      (e1_full (S := a :: K.reverse) hP hb hC' hS2 hAC' hb'' hEC'))
  have hab : a ≠ b := fun h => by rw [h] at hC; exact false_of_count hC (x := b) (by cnt)
  rcases order2 (l := u1 :: R) (L := L ++ [a']) (R := R') (L2 := L2 ++ [b']) (R2 := R2)
      (by rw [ha]; simp) (by rw [hb]; simp) hab with hbR | haR
  · exact case_core ih hP hAC hC hEC hBC ha hb hbR hS ha'' hS2 hb''
  · have hS' : b :: K.reverse.reverse = Q ++ a' :: a'' :: Q' := by rw [List.reverse_reverse]; exact hS
    exact transfer hlp hrev (case_core ih hP hAC' hC' hEC' hBC' hb ha haR hS2 hb'' hS' ha'')

end LeanAportes.GallaiTwoDegenerate
