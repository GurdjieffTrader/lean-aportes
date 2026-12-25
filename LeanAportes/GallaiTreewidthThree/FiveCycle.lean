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

public import LeanAportes.GallaiTreewidthThree.ClaimFour

@[expose] public section

/-! # A path with ends on a cycle of length 5

Triangle case in Lemma 2.11: the path `P` goes from `u` to `v`, and the cycle is `u q v p r`. If the final edge of
`P` is not `rv`, `P` plus the cycle decomposes into two paths. This is the part of Lemma 2.3(ii) used by
Lemma 2.11. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma glast (l : List V) (a : V) : (l ++ [a]).getLast? = some a := by
  first | exact List.getLast?_concat .. | simp [List.getLast?_append]

lemma glast' (b : V) (l : List V) (a : V) : (b :: (l ++ [a])).getLast? = some a := by
  rw [← List.cons_append]; exact glast _ _

lemma pedges_app {A B : List V} {a b : V} (hA : A.getLast? = some a) (hB : B.head? = some b) :
    pedges (A ++ B) = pedges A ++ s(a, b) :: pedges B := by
  rcases A.eq_nil_or_concat with rfl | ⟨A0, x, rfl⟩
  · simp at hA
  · simp only [List.concat_eq_append] at hA ⊢
    rw [glast, Option.some.injEq] at hA
    subst hA
    cases B with
    | nil => simp at hB
    | cons b' B0 =>
      rw [List.head?_cons, Option.some.injEq] at hB
      subst hB
      rw [List.append_assoc, List.singleton_append, pedges_append_cons]

/-- A neighbour `t` of `u` on the cycle is not in `P`: `t :: P` and the rest of the cycle. -/
theorem end_out {P K : List V} {u t : V} (hP : P.Nodup) (hPu : P.head? = some u) (hc : (u :: K ++ [t]).Nodup)
    (ht : t ∉ P) (hE : (pedges P ++ cyc (u :: K ++ [t])).Nodup) :
    ∃ D, IsDec (pedges P ++ cyc (u :: K ++ [t])).toFinset D ∧ D.length = 2 := by
  have hPne : P ≠ [] := by rintro rfl; simp at hPu
  have hut : u ≠ t := by
    intro h'; subst h'
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton, or_true,
      not_true_eq_false, false_and] at hc
  refine ⟨[t :: P, u :: K ++ [t]], IsDec.of_perm ?_ ?_ hE, rfl⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨List.nodup_cons.mpr ⟨ht, hP⟩, ?_⟩
      cases P with
      | nil => exact absurd rfl hPne
      | cons a P => simp
    · exact ⟨hc, by simp⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [pedges_cons_head hPu, cyc_snoc]
    exact List.perm_iff_count.mpr fun x => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- The neighbour `t` of `u` on the cycle has in `P` a predecessor `w` outside the cycle (Claim 1 of
Lemma 2.3). -/
theorem pred_out {L1 R K : List V} {u w t : V} (hP : ((u :: L1 ++ [w]) ++ t :: R).Nodup)
    (hc : (u :: t :: K).Nodup) (hw : w ∉ u :: t :: K)
    (hE : (pedges ((u :: L1 ++ [w]) ++ t :: R) ++ cyc (u :: t :: K)).Nodup) :
    ∃ D, IsDec (pedges ((u :: L1 ++ [w]) ++ t :: R) ++ cyc (u :: t :: K)).toFinset D ∧ D.length = 2 := by
  have hperm1 : ((u :: L1 ++ [w]).reverse ++ t :: R).Perm ((u :: L1 ++ [w]) ++ t :: R) :=
    (List.reverse_perm _).append_right _
  have hrot : (t :: K ++ [u]).Perm (u :: t :: K) := List.perm_append_singleton _ _
  refine ⟨[(u :: L1 ++ [w]).reverse ++ t :: R, w :: (t :: K ++ [u])], IsDec.of_perm ?_ ?_ hE, rfl⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hperm1.nodup_iff.mpr hP, by simp; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h' => hw (hrot.mem_iff.mp h'), hrot.nodup_iff.mpr hc⟩, by simp⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 : pedges ((u :: L1 ++ [w]).reverse ++ t :: R) =
        (pedges (u :: L1 ++ [w])).reverse ++ s(u, t) :: pedges (t :: R) := by
      rw [pedges_app (a := u) (b := t) (by rw [List.getLast?_reverse]; rfl) rfl,
        pedges_reverse]
    have h2 : pedges ((u :: L1 ++ [w]) ++ t :: R) = pedges (u :: L1 ++ [w]) ++ s(w, t) :: pedges (t :: R) :=
      pedges_app (glast' _ _ _) rfl
    have h3 : pedges (w :: (t :: K ++ [u])) = s(w, t) :: pedges (t :: K ++ [u]) := rfl
    have h4 : cyc (u :: t :: K) = s(u, t) :: pedges (t :: K ++ [u]) := rfl
    rw [h1, h2, h3, h4]
    exact List.perm_iff_count.mpr fun x => by
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega

/-- The case `p q r` consecutive in `P` (case (c) of Lemma 2.3(ii)). -/
theorem pqr_case {L2 M3 : List V} {u q v p r z : V}
    (hP : (u :: (L2 ++ p :: q :: r :: (M3 ++ [z, v]))).Nodup)
    (hE : (pedges (u :: (L2 ++ p :: q :: r :: (M3 ++ [z, v]))) ++ cyc [u, q, v, p, r]).Nodup) :
    ∃ D, IsDec (pedges (u :: (L2 ++ p :: q :: r :: (M3 ++ [z, v]))) ++ cyc [u, q, v, p, r]).toFinset D ∧
      D.length = 2 := by
  have hsub : List.Sublist [u, p, q, r, z, v] (u :: (L2 ++ p :: q :: r :: (M3 ++ [z, v]))) := by
    apply List.Sublist.cons₂
    exact ((((List.sublist_append_right M3 [z, v]).cons₂ r).cons₂ q).cons₂ p).trans
      (List.sublist_append_right L2 _)
  have hn1 : [u, r, q, p, v, z].Nodup := by
    refine (List.perm_iff_count.mpr fun x => ?_).nodup_iff.mp (hP.sublist hsub)
    simp only [List.count_cons, List.count_nil]; omega
  have hperm2 : ((r :: M3 ++ [z]).reverse ++ ((u :: L2 ++ [p]).reverse ++ [q, v])).Perm
      (u :: (L2 ++ p :: q :: r :: (M3 ++ [z, v]))) :=
    List.perm_iff_count.mpr fun x => by
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil, List.cons_append,
        List.nil_append]; omega
  refine ⟨[[u, r, q, p, v, z], (r :: M3 ++ [z]).reverse ++ ((u :: L2 ++ [p]).reverse ++ [q, v])],
    IsDec.of_perm ?_ ?_ hE, rfl⟩
  · intro P hP'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
    rcases hP' with rfl | rfl
    · exact ⟨hn1, by simp⟩
    · exact ⟨hperm2.nodup_iff.mpr hP, by simp; omega⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 : pedges [u, r, q, p, v, z] = [s(r, u), s(q, r), s(p, q), s(v, p), s(z, v)] := by
      show [s(u, r), s(r, q), s(q, p), s(p, v), s(v, z)] = _
      rw [Sym2.eq_swap (a := u) (b := r), Sym2.eq_swap (a := r) (b := q), Sym2.eq_swap (a := q) (b := p),
        Sym2.eq_swap (a := p) (b := v), Sym2.eq_swap (a := v) (b := z)]
    have h2 : pedges ((r :: M3 ++ [z]).reverse ++ ((u :: L2 ++ [p]).reverse ++ [q, v])) =
        (pedges (r :: M3 ++ [z])).reverse ++ s(p, r) :: ((pedges (u :: L2 ++ [p])).reverse ++ [s(u, q), s(q, v)]) := by
      rw [pedges_app (a := r) (b := p) (by rw [List.getLast?_reverse]; rfl) (by simp),
        pedges_app (a := u) (b := q) (by rw [List.getLast?_reverse]; rfl) rfl,
        pedges_reverse, pedges_reverse, Sym2.eq_swap (a := r) (b := p)]
      rfl
    have h3 : pedges (u :: (L2 ++ p :: q :: r :: (M3 ++ [z, v]))) =
        pedges (u :: L2 ++ [p]) ++ s(p, q) :: s(q, r) :: (pedges (r :: M3 ++ [z]) ++ [s(z, v)]) := by
      rw [show u :: (L2 ++ p :: q :: r :: (M3 ++ [z, v])) = (u :: L2) ++ p :: q :: (r :: M3 ++ [z, v]) by simp,
        pedges_append_cons, pedges_cons_head (a := r) (by simp), pedges_snoc2]
    have h4 : cyc [u, q, v, p, r] = [s(u, q), s(q, v), s(v, p), s(p, r), s(r, u)] := rfl
    rw [h1, h2, h3, h4]
    exact List.perm_iff_count.mpr fun x => by
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega

/-- A path from `u` to `v` plus the cycle `u q v p r`, if the last edge of the path is not `rv`, decomposes into
two paths. -/
theorem c5_ends {P : List V} {u q v p r : V} (hP : P.Nodup) (hPu : P.head? = some u) (hPv : P.getLast? = some v)
    (hd : [u, q, v, p, r].Nodup) (hE : (pedges P ++ cyc [u, q, v, p, r]).Nodup) (hrv : s(r, v) ∉ pedges P) :
    ∃ D, IsDec (pedges P ++ cyc [u, q, v, p, r]).toFinset D ∧ D.length = 2 := by
  have hcE : ∀ e ∈ cyc [u, q, v, p, r], e ∉ pedges P := fun e he heP =>
    (List.nodup_append.mp hE).2.2 e heP e he rfl
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hd'
  obtain ⟨⟨huq, huv, hup, hur⟩, ⟨hqv, hqp, hqr⟩, ⟨hvp, hvr⟩, hpr⟩ := hd'
  by_cases hr : r ∈ P
  swap
  · exact end_out (K := [q, v, p]) hP hPu hd hr hE
  by_cases hq : q ∈ P
  swap
  · have hrot : (cyc [v, p, r, u, q]).Perm (cyc [u, q, v, p, r]) := cyc_rotate [v, p, r] [u, q] (by simp) (by simp)
    have hperm : (pedges P.reverse ++ cyc [v, p, r, u, q]).Perm (pedges P ++ cyc [u, q, v, p, r]) := by
      rw [pedges_reverse]; exact (List.reverse_perm _).append hrot
    have hd2 : [v, p, r, u, q].Nodup := (List.perm_append_comm (l₁ := [v, p, r]) (l₂ := [u, q])).nodup_iff.mpr hd
    obtain ⟨D, hD, hl⟩ := end_out (K := [p, r, u]) (List.nodup_reverse.mpr hP)
      (by rw [List.head?_reverse]; exact hPv) hd2 (by rwa [List.mem_reverse]) (hperm.nodup_iff.mpr hE)
    have hD' : IsDec (pedges P.reverse ++ cyc [v, p, r, u, q]).toFinset D := hD
    refine ⟨D, ?_, hl⟩
    rwa [List.toFinset_eq_of_perm _ _ hperm] at hD'
  -- `P = u :: M ++ [v]`
  obtain ⟨P', rfl⟩ : ∃ P', P = u :: P' := by
    cases P with
    | nil => simp at hPu
    | cons a P' => rw [List.head?_cons, Option.some.injEq] at hPu; exact ⟨P', by rw [hPu]⟩
  obtain ⟨M, rfl⟩ : ∃ M, P' = M ++ [v] := by
    rcases P'.eq_nil_or_concat with rfl | ⟨M, z, rfl⟩
    · simp at hPv; exact absurd hPv huv
    · rw [List.concat_eq_append, glast', Option.some.injEq] at hPv; exact ⟨M, by rw [hPv, List.concat_eq_append]⟩
  have hrM : r ∈ M := by
    rcases List.mem_cons.mp hr with h' | h'
    · exact absurd h'.symm hur
    rcases List.mem_append.mp h' with h'' | h''
    · exact h''
    · exact absurd (List.mem_singleton.mp h'').symm hvr
  obtain ⟨M1, M2, rfl⟩ := List.append_of_mem hrM
  rcases M1.eq_nil_or_concat with rfl | ⟨L1, w, rfl⟩
  · exact (hcE s(r, u) (by simp [cyc_cons]) (by rw [Sym2.eq_swap]; simp)).elim
  simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.singleton_append,
    List.nil_append] at hP hE hrv hcE ⊢
  by_cases hw : w ∈ [u, r, p, v, q]
  swap
  · have hrev : (cyc [u, r, p, v, q]).Perm (cyc [u, q, v, p, r]) := cyc_reverse u [q, v, p, r]
    have hshape : u :: (L1 ++ w :: r :: (M2 ++ [v])) = (u :: L1 ++ [w]) ++ r :: (M2 ++ [v]) := by simp
    have hd3 : [u, r, p, v, q].Nodup := (List.perm_iff_count.mpr fun x => by
      simp only [List.count_cons, List.count_nil]; omega).nodup_iff.mp hd
    rw [hshape] at hP hE ⊢
    have hE' := ((List.Perm.append_left (pedges ((u :: L1 ++ [w]) ++ r :: (M2 ++ [v]))) hrev).nodup_iff).mpr hE
    obtain ⟨D, hD, hl⟩ := pred_out (K := [p, v, q]) hP hd3 hw hE'
    refine ⟨D, ?_, hl⟩
    rwa [List.toFinset_eq_of_perm _ _ (List.Perm.append_left _ hrev)] at hD
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · simp [List.nodup_append] at hP
  · simp [List.nodup_append] at hP
  · exact (hcE s(w, r) (by simp [cyc_cons]) (by
      rw [show u :: (L1 ++ w :: r :: (M2 ++ [v])) = (u :: L1) ++ w :: r :: (M2 ++ [v]) from rfl]
      exact mem_pedges_mid _ _ _ _)).elim
  · simp [List.nodup_append] at hP
  -- `w = q`
  rcases L1.eq_nil_or_concat with rfl | ⟨L2, w', rfl⟩
  · exact (hcE s(u, w) (by simp [cyc_cons]) (by simp)).elim
  simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.singleton_append,
    List.nil_append] at hP hE hrv hcE ⊢
  by_cases hw' : w' ∈ [u, w, v, p, r]
  swap
  · have hshape : u :: (L2 ++ w' :: w :: r :: (M2 ++ [v])) = (u :: L2 ++ [w']) ++ w :: r :: (M2 ++ [v]) := by
      simp
    rw [hshape] at hP hE ⊢
    exact pred_out (K := [v, p, r]) hP hd hw' hE
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl
  · simp [List.nodup_append] at hP
  · simp [List.nodup_append] at hP
  · simp [List.nodup_append] at hP
  swap
  · simp [List.nodup_append] at hP
  -- `w' = p`
  rcases M2.eq_nil_or_concat with rfl | ⟨M3, z, rfl⟩
  · exact (hrv (by
      rw [show u :: (L2 ++ w' :: w :: r :: ([] ++ [v])) = (u :: L2 ++ [w', w]) ++ r :: v :: [] by simp]
      exact mem_pedges_mid _ _ _ _)).elim
  simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.singleton_append,
    List.nil_append] at hP hE hrv hcE ⊢
  exact pqr_case hP hE

end LeanAportes.GallaiTwoDegenerate
