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

public import LeanAportes.GallaiTreewidthThree.ShortCycles

@[expose] public section

/-! # Subdividing an edge of a decomposition with a new vertex does not change the number of paths -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- Substitute `a, w, b` for the edge `s(a, b)` of the first path. -/
lemma IsDec.subdiv_head {F : Finset (Sym2 V)} {L R : List V} {D : List (List V)} {a b w : V}
    (h : IsDec F ((L ++ a :: b :: R) :: D)) (hw : (L ++ a :: w :: b :: R).Nodup)
    (haw : s(a, w) ∉ F) (hwb : s(w, b) ∉ F) (hab : a ≠ b) :
    IsDec ((F.erase s(a, b)) ∪ {s(a, w), s(w, b)}) ((L ++ a :: w :: b :: R) :: D) := by
  set X := pedges (L ++ [a]) with hX
  set Y := pedges (b :: R) ++ D.flatMap pedges with hY
  have hold : (D.flatMap pedges |> fun t => pedges (L ++ a :: b :: R) ++ t) = X ++ s(a, b) :: Y := by
    simp only [hX, hY]; rw [pedges_append_cons]; simp
  have hnew : pedges (L ++ a :: w :: b :: R) ++ D.flatMap pedges = X ++ s(a, w) :: s(w, b) :: Y := by
    simp only [hX, hY]; rw [pedges_append_cons]; simp
  have hnd : (X ++ s(a, b) :: Y).Nodup := by rw [← hold]; simpa [List.flatMap_cons] using h.2.1
  have hmem : ∀ e, e ∈ X ++ s(a, b) :: Y ↔ e ∈ F := fun e => by
    rw [← hold]; simpa [List.flatMap_cons] using h.2.2 e
  have hXY : ∀ e ∈ X ++ Y, e ∈ F := fun e he => (hmem e).mp (by
    rcases List.mem_append.mp he with he | he <;> simp [he])
  have hab' : s(a, b) ∉ X ++ Y := by
    have := List.nodup_middle.mp hnd
    exact (List.nodup_cons.mp this).1
  have hne : s(a, w) ≠ s(w, b) := by
    intro h'; rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact hab rfl
    · exact hab rfl
  refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hw, by simp; omega⟩
    · exact h.1 p (List.mem_cons_of_mem _ hp)
  · rw [List.flatMap_cons, hnew]
    have h1 : (X ++ Y).Nodup := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).2
    refine List.nodup_middle.mpr (List.nodup_cons.mpr ⟨?_, List.nodup_middle.mpr
      (List.nodup_cons.mpr ⟨fun h' => hwb (hXY _ h'), h1⟩)⟩)
    intro h'
    rcases List.mem_append.mp h' with h' | h'
    · exact haw (hXY _ (List.mem_append_left _ h'))
    · rcases List.mem_cons.mp h' with h' | h'
      · exact hne h'
      · exact haw (hXY _ (List.mem_append_right _ h'))
  · rw [List.flatMap_cons, hnew]
    simp only [List.mem_append, List.mem_cons, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h' | rfl | rfl | h')
      · exact Or.inl ⟨fun h'' => hab' (h'' ▸ List.mem_append_left _ h'), hXY _ (List.mem_append_left _ h')⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨fun h'' => hab' (h'' ▸ List.mem_append_right _ h'), hXY _ (List.mem_append_right _ h')⟩
    · rintro (⟨hne', heF⟩ | rfl | rfl)
      · have := (hmem e).mpr heF
        simp only [List.mem_append, List.mem_cons] at this
        rcases this with h' | h' | h'
        · exact Or.inl h'
        · exact absurd h' hne'
        · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))

lemma not_mem_of_not_vs [Fintype V] {F : Finset (Sym2 V)} {w : V} (hw : w ∉ vs F) {a : V} :
    s(a, w) ∉ F := fun h => hw (mem_vs.mpr ⟨_, h, Sym2.mem_mk_right a w⟩)

lemma mem_vs_of_mem_path [Fintype V] {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {p : List V}
    (hp : p ∈ D) {v : V} (hv : v ∈ p) : v ∈ vs F := by
  have hP := h.1 p hp
  -- `v` touches an edge of the path.
  obtain ⟨e, he, hve⟩ : ∃ e ∈ pedges p, v ∈ e := by
    obtain ⟨L, R, rfl⟩ := List.append_of_mem hv
    rcases R with _ | ⟨b, R⟩
    · rcases L.eq_nil_or_concat with hL | ⟨L', a, hL⟩
      · subst hL; have := hP.2; simp at this
      · subst hL
        refine ⟨s(a, v), ?_, Sym2.mem_mk_right a v⟩
        rw [List.concat_eq_append, List.append_assoc, show [a] ++ [v] = a :: v :: [] by rfl]
        exact mem_pedges_mid _ _ _ _
    · exact ⟨s(v, b), mem_pedges_mid _ _ _ _, Sym2.mem_mk_left v b⟩
  exact mem_vs.mpr ⟨e, h.mem hp he, hve⟩

lemma exists_split_of_mem_pedges {p : List V} {e : Sym2 V} (he : e ∈ pedges p) :
    ∃ x y L R, e = s(x, y) ∧ p = L ++ x :: y :: R := by
  induction p with
  | nil => simp at he
  | cons c l ih =>
    cases l with
    | nil => simp at he
    | cons d l =>
      simp only [pedges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨c, d, [], l, rfl, by simp⟩
      · obtain ⟨x, y, L, R, h1, h2⟩ := ih he
        exact ⟨x, y, c :: L, R, h1, by simp [h2]⟩

/-- Subdivide an edge of `F` with a vertex that `F` does not touch. -/
theorem IsDec.subdivide [Fintype V] {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {a b w : V}
    (hab : s(a, b) ∈ F) (hne : a ≠ b) (hw : w ∉ vs F) :
    ∃ D', IsDec ((F.erase s(a, b)) ∪ {s(a, w), s(w, b)}) D' ∧ D'.length = D.length := by
  obtain ⟨p, hpD, hep⟩ := List.mem_flatMap.mp ((h.2.2 _).mpr hab)
  have h1 : IsDec F (p :: D.erase p) := h.perm (List.perm_cons_erase hpD)
  have hlen : (D.erase p).length + 1 = D.length := by
    have := List.length_erase_of_mem hpD; have := List.length_pos_of_mem hpD; omega
  have hwp : w ∉ p := fun h' => hw (mem_vs_of_mem_path h hpD h')
  -- Bring the edge to the form `L ++ a :: b :: R` in the first path, reversing it if necessary.
  obtain ⟨L, R, h2, hwq⟩ : ∃ L R, IsDec F ((L ++ a :: b :: R) :: D.erase p) ∧ w ∉ L ++ a :: b :: R := by
    obtain ⟨x, y, L, R, hxy, rfl⟩ := exists_split_of_mem_pedges hep
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨L, R, h1, hwp⟩
    · refine ⟨R.reverse, L.reverse, ?_, ?_⟩
      · have := h1.reverse_head; simpa using this
      · simp at hwp ⊢; tauto
  have hqn : (L ++ a :: b :: R).Nodup := (h2.1 _ List.mem_cons_self).1
  have hw' : (L ++ a :: w :: b :: R).Nodup := by
    have hperm : (L ++ a :: w :: b :: R).Perm (w :: (L ++ a :: b :: R)) :=
      List.perm_iff_count.mpr fun t => by simp only [List.count_append, List.count_cons]; omega
    rw [hperm.nodup_iff]; exact List.nodup_cons.mpr ⟨hwq, hqn⟩
  refine ⟨_, h2.subdiv_head hw' (not_mem_of_not_vs hw)
    (by rw [Sym2.eq_swap]; exact not_mem_of_not_vs hw) hne, ?_⟩
  simp only [List.length_cons]; omega

end LeanAportes.GallaiTwoDegenerate
