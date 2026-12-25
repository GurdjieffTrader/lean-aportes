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

public import LeanAportes.GallaiTreewidthThree.KFiveMinus

@[expose] public section

/-! # Ends of paths and the two operations of Fan's Lemma 3.4

`ends D v` counts how many paths of `D` end at `v`. The two operations of a chain of changes: extending a path that
ends at `t` with the edge `s(t, u)`, and reversing the initial segment of a path `x :: A ++ w :: u :: B`, which
exchanges the edge `s(u, w)` for `s(u, x)` and moves an end from `x` to `w`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- The ends of a list: its first and its last element. -/
def endsL (l : List V) : List V := l.head?.toList ++ l.getLast?.toList

/-- How many times `v` is an end of a path of `D`. -/
def ends (D : List (List V)) (v : V) : ℕ := (D.flatMap endsL).count v

lemma ends_cons (p : List V) (D : List (List V)) (v : V) :
    ends (p :: D) v = (endsL p).count v + ends D v := by
  simp [ends, List.count_append]

lemma ends_perm {D D' : List (List V)} (h : D.Perm D') (v : V) : ends D v = ends D' v := by
  unfold ends; exact (h.flatMap_right endsL).count_eq v

lemma count_endsL_reverse (l : List V) (v : V) : (endsL l.reverse).count v = (endsL l).count v := by
  unfold endsL
  rw [List.head?_reverse, List.getLast?_reverse]
  exact List.perm_append_comm.count_eq v

lemma getLast?_append_cons (M : List V) (u : V) (B : List V) :
    (M ++ u :: B).getLast? = (u :: B).getLast? := by
  simp [List.getLast?_append, List.getLast?_cons]

lemma IsDec.toFront [Fintype V] {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {P : List V} (hP : P ∈ D) :
    IsDec F (P :: D.erase P) :=
  h.perm (List.perm_cons_erase hP)

/-- Replace the first path by another: the edge `g` leaves and `f`, which was not there, enters. -/
lemma IsDec.exchange {F : Finset (Sym2 V)} {P Q : List V} {D : List (List V)} (h : IsDec F (P :: D))
    (hQ : IsP Q) {f g : Sym2 V} {R : List (Sym2 V)} (hP : (pedges P).Perm (g :: R))
    (hQR : (pedges Q).Perm (f :: R)) (hf : f ∉ F) : IsDec (insert f (F.erase g)) (Q :: D) := by
  have hperm0 : ((P :: D).flatMap pedges).Perm (g :: (R ++ D.flatMap pedges)) := by
    simp only [List.flatMap_cons]; exact hP.append_right _
  have hnd0 : (g :: (R ++ D.flatMap pedges)).Nodup := hperm0.nodup_iff.mp h.2.1
  have hmemF : ∀ e, e ∈ F ↔ e = g ∨ e ∈ R ++ D.flatMap pedges := by
    intro e; rw [← h.2.2 e, hperm0.mem_iff, List.mem_cons]
  have hfR : f ∉ R ++ D.flatMap pedges := fun hm => hf ((hmemF f).mpr (Or.inr hm))
  have hperm1 : ((Q :: D).flatMap pedges).Perm (f :: (R ++ D.flatMap pedges)) := by
    simp only [List.flatMap_cons]; exact hQR.append_right _
  have hnd1 : (f :: (R ++ D.flatMap pedges)).Nodup :=
    List.nodup_cons.mpr ⟨hfR, (List.nodup_cons.mp hnd0).2⟩
  have hQD : ∀ p ∈ Q :: D, IsP p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hQ
    · exact h.1 p (List.mem_cons_of_mem _ hp)
  have key := IsDec.of_perm hQD hperm1 hnd1
  convert key using 1
  ext e
  simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset, List.mem_cons, hmemF]
  constructor
  · rintro (rfl | ⟨hne, rfl | hm⟩)
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr hm
  · rintro (rfl | hm)
    · exact Or.inl rfl
    · exact Or.inr ⟨fun he => (List.nodup_cons.mp hnd0).1 (he ▸ hm), Or.inr hm⟩

/-- Replace the first path by another with one more edge, `f`, which was not there. -/
lemma IsDec.grow {F : Finset (Sym2 V)} {P Q : List V} {D : List (List V)} (h : IsDec F (P :: D))
    (hQ : IsP Q) {f : Sym2 V} (hQP : (pedges Q).Perm (f :: pedges P)) (hf : f ∉ F) :
    IsDec (insert f F) (Q :: D) := by
  have hmemF : ∀ e, e ∈ F ↔ e ∈ pedges P ++ D.flatMap pedges := by
    intro e; rw [← h.2.2 e, List.flatMap_cons]
  have hperm1 : ((Q :: D).flatMap pedges).Perm (f :: (pedges P ++ D.flatMap pedges)) := by
    simp only [List.flatMap_cons]; exact hQP.append_right _
  have hnd1 : (f :: (pedges P ++ D.flatMap pedges)).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => hf ((hmemF f).mpr hm), by simpa [List.flatMap_cons] using h.2.1⟩
  have hQD : ∀ p ∈ Q :: D, IsP p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hQ
    · exact h.1 p (List.mem_cons_of_mem _ hp)
  have key := IsDec.of_perm hQD hperm1 hnd1
  convert key using 1
  ext e
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, hmemF]

/-- Reverse the segment from `x` to `w`: the path `x :: A ++ w :: u :: B` becomes
`w :: A.reverse ++ x :: u :: B`; the edge `s(u, w)` leaves and `s(u, x)` enters. -/
lemma IsDec.switch {F : Finset (Sym2 V)} {D : List (List V)} {x w u : V} {A B : List V}
    (h : IsDec F ((x :: A ++ w :: u :: B) :: D)) (hx : s(u, x) ∉ F) :
    IsDec (insert s(u, x) (F.erase s(u, w))) ((w :: A.reverse ++ x :: u :: B) :: D) := by
  have hP := h.1 _ List.mem_cons_self
  have hperm : (x :: A ++ w :: u :: B).Perm (w :: A.reverse ++ x :: u :: B) :=
    List.perm_iff_count.mpr fun t => by
      simp only [List.cons_append, List.count_cons, List.count_append, List.count_reverse]; omega
  have e1 : pedges (x :: A ++ w :: u :: B) = pedges ((x :: A) ++ [w]) ++ s(u, w) :: pedges (u :: B) := by
    rw [show x :: A ++ w :: u :: B = (x :: A) ++ w :: u :: B from rfl, pedges_append_cons, Sym2.eq_swap]
  have e2 : pedges (w :: A.reverse ++ x :: u :: B) =
      (pedges ((x :: A) ++ [w])).reverse ++ s(u, x) :: pedges (u :: B) := by
    rw [show w :: A.reverse ++ x :: u :: B = (w :: A.reverse) ++ x :: u :: B from rfl, pedges_append_cons,
      Sym2.eq_swap, ← pedges_reverse]
    congr 3
    simp
  refine h.exchange ⟨hperm.nodup_iff.mp hP.1, by rw [← hperm.length_eq]; exact hP.2⟩
    (R := pedges ((x :: A) ++ [w]) ++ pedges (u :: B)) ?_ ?_ hx
  · rw [e1]; exact List.perm_middle
  · rw [e2]; exact List.perm_middle.trans (((List.reverse_perm _).append_right _).cons _)

lemma ends_switch (D : List (List V)) (x w u : V) (A B : List V) (v : V) :
    ends ((w :: A.reverse ++ x :: u :: B) :: D) v + (if v = x then 1 else 0) =
      ends ((x :: A ++ w :: u :: B) :: D) v + (if v = w then 1 else 0) := by
  rw [ends_cons, ends_cons]
  have h1 : (w :: A.reverse ++ x :: u :: B).getLast? = (u :: B).getLast? := by
    rw [show w :: A.reverse ++ x :: u :: B = (w :: A.reverse ++ [x]) ++ u :: B by simp, getLast?_append_cons]
  have h2 : (x :: A ++ w :: u :: B).getLast? = (u :: B).getLast? := by
    rw [show x :: A ++ w :: u :: B = (x :: A ++ [w]) ++ u :: B by simp, getLast?_append_cons]
  have k1 : endsL (w :: A.reverse ++ x :: u :: B) = w :: (u :: B).getLast?.toList := by
    simp only [endsL, h1]; rfl
  have k2 : endsL (x :: A ++ w :: u :: B) = x :: (u :: B).getLast?.toList := by
    simp only [endsL, h2]; rfl
  rw [k1, k2]
  simp only [List.count_cons, beq_iff_eq, eq_comm (a := w) (b := v), eq_comm (a := x) (b := v)]
  split_ifs <;> subst_vars <;> omega

/-- Extend the first path `q :: Q ++ [t]` with a vertex `u` that is not on it. -/
lemma IsDec.snoc {F : Finset (Sym2 V)} {D : List (List V)} {q t u : V} {Q : List V}
    (h : IsDec F ((q :: Q ++ [t]) :: D)) (hu : u ∉ q :: Q ++ [t]) (hF : s(u, t) ∉ F) :
    IsDec (insert s(u, t) F) ((q :: Q ++ [t, u]) :: D) := by
  have hP := h.1 _ List.mem_cons_self
  refine h.grow ⟨?_, by simp⟩ ?_ hF
  · rw [show q :: Q ++ [t, u] = (q :: Q ++ [t]) ++ [u] by simp]
    exact List.nodup_append.mpr ⟨hP.1, by simp, fun a ha b hb hab => by
      simp at hb; subst hb; subst hab; exact hu ha⟩
  · rw [show q :: Q ++ [t, u] = (q :: Q) ++ [t, u] from rfl, pedges_snoc2, Sym2.eq_swap]
    exact List.perm_append_singleton _ _

lemma ends_snoc (D : List (List V)) (q t u : V) (Q : List V) (v : V) :
    ends ((q :: Q ++ [t, u]) :: D) v + (if v = t then 1 else 0) =
      ends ((q :: Q ++ [t]) :: D) v + (if v = u then 1 else 0) := by
  rw [ends_cons, ends_cons]
  have h1 : (q :: Q ++ [t, u]).getLast? = some u := by
    rw [show q :: Q ++ [t, u] = (q :: Q ++ [t]) ++ u :: [] by simp, getLast?_append_cons]; rfl
  have h2 : (q :: Q ++ [t]).getLast? = some t := by
    rw [show q :: Q ++ [t] = (q :: Q) ++ t :: [] by simp, getLast?_append_cons]; rfl
  have k1 : endsL (q :: Q ++ [t, u]) = [q, u] := by simp only [endsL, h1]; rfl
  have k2 : endsL (q :: Q ++ [t]) = [q, t] := by simp only [endsL, h2]; rfl
  rw [k1, k2]
  simp only [List.count_cons, List.count_nil, beq_iff_eq, eq_comm (a := q) (b := v), eq_comm (a := t) (b := v), eq_comm (a := u) (b := v)]
  split_ifs <;> subst_vars <;> omega

end LeanAportes.GallaiTwoDegenerate
