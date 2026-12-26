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

public import LeanAportes.GallaiMaxDegreeSix.CasesOneToThree

@[expose] public section

/-! # Lemma 3.1 of Chu, Fan and Liu, Case 4: a triangle and two vertices of degree 4 -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Subdivide an edge with a new vertex, knowing where each path comes from. -/
theorem IsDec.subdivT {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {a b w : V}
    (hab : s(a, b) ∈ F) (hne : a ≠ b) (hw : w ∉ vs F) :
    ∃ D', IsDec ((F.erase s(a, b)) ∪ {s(a, w), s(w, b)}) D' ∧ D'.length = D.length ∧
      (∀ q ∈ D', w ∈ q → s(a, w) ∈ pedges q ∧ s(w, b) ∈ pedges q) ∧
      (∀ q ∈ D', ∃ p ∈ D, (∀ e ∈ pedges p, e ≠ s(a, b) → e ∈ pedges q) ∧ ∀ z ∈ q, z = w ∨ z ∈ p) := by
  obtain ⟨p, hpD, hep⟩ := List.mem_flatMap.mp ((h.2.2 _).mpr hab)
  have h1 : IsDec F (p :: D.erase p) := h.perm (List.perm_cons_erase hpD)
  have hlen : (D.erase p).length + 1 = D.length := by
    have := List.length_erase_of_mem hpD; have := List.length_pos_of_mem hpD; omega
  have hwp : w ∉ p := fun h' => hw (mem_vs_of_mem_path h hpD h')
  obtain ⟨L, R, h2, hwq, hE, hZ⟩ : ∃ L R, IsDec F ((L ++ a :: b :: R) :: D.erase p) ∧ w ∉ L ++ a :: b :: R ∧
      (∀ e, e ∈ pedges (L ++ a :: b :: R) ↔ e ∈ pedges p) ∧ (∀ z, z ∈ L ++ a :: b :: R ↔ z ∈ p) := by
    obtain ⟨x, y, L, R, hxy, rfl⟩ := exists_split_of_mem_pedges hep
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨L, R, h1, hwp, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · refine ⟨R.reverse, L.reverse, ?_, ?_, fun e => ?_, fun z => ?_⟩
      · have := h1.reverse_head; simpa using this
      · simp at hwp ⊢; tauto
      · have := pedges_reverse (L ++ b :: a :: R)
        simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] at this
        rw [this, List.mem_reverse]
      · simp; tauto
  have hqn : (L ++ a :: b :: R).Nodup := (h2.1 _ List.mem_cons_self).1
  have hw' : (L ++ a :: w :: b :: R).Nodup := by
    have hperm : (L ++ a :: w :: b :: R).Perm (w :: (L ++ a :: b :: R)) :=
      List.perm_iff_count.mpr fun t => by simp only [List.count_append, List.count_cons]; omega
    rw [hperm.nodup_iff]; exact List.nodup_cons.mpr ⟨hwq, hqn⟩
  refine ⟨_, h2.subdiv_head hw' (not_mem_of_not_vs hw)
    (by rw [Sym2.eq_swap]; exact not_mem_of_not_vs hw) hne, by simp only [List.length_cons]; omega,
    fun q hq hwq' => ?_, fun q hq => ?_⟩
  · rcases List.mem_cons.mp hq with rfl | hq
    · rw [pedges_append_cons, pedges_cons_cons]
      simp
    · exact absurd (mem_vs_of_mem_path h (List.mem_of_mem_erase hq) hwq') hw
  · rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨p, hpD, fun e he hne' => ?_, fun z hz => ?_⟩
      · have he' := (hE e).mpr he
        rw [pedges_append_cons] at he'
        rw [pedges_append_cons, show (w :: b :: R) = w :: b :: R from rfl, pedges_cons_cons]
        simp only [List.mem_append, List.mem_cons] at he' ⊢
        rcases he' with he' | he' | he'
        · exact Or.inl he'
        · exact absurd he' hne'
        · exact Or.inr (Or.inr (Or.inr he'))
      · simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | hz | hz | hz | hz
        · exact Or.inr ((hZ z).mp (List.mem_append_left _ hz))
        · exact Or.inr ((hZ z).mp (by simp [hz]))
        · exact Or.inl hz
        · exact Or.inr ((hZ z).mp (by simp [hz]))
        · exact Or.inr ((hZ z).mp (by simp [hz]))
    · exact ⟨q, List.mem_of_mem_erase hq, fun e he _ => he, fun z hz => Or.inr hz⟩

macro "sne" : tactic => `(tactic| (intro e; rcases Sym2.eq_iff.mp e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  first | exact absurd h1 ‹_› | exact absurd h2 ‹_› | exact absurd h1.symm ‹_› | exact absurd h2.symm ‹_›))

lemma idx_adj {m : List V} (hm : m.Nodup) {x y : V} (h : s(x, y) ∈ pedges m) :
    m.idxOf y = m.idxOf x + 1 ∨ m.idxOf x = m.idxOf y + 1 := by
  obtain ⟨p, q, L, R, hpq, hmL⟩ := exists_split_of_mem_pedges h
  obtain ⟨i1, i2⟩ := idx_split hm (L := L) (a := p) (M := []) (b := q) (R := R) (by rw [hmL]; simp)
  simp only [List.length_nil] at i2
  rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

lemma vs_sub2 {Y : Finset (Sym2 V)} {a b w t : V} (ht : t ∈ vs ((Y.erase s(a, b)) ∪ {s(a, w), s(w, b)})) :
    t ∈ vs Y ∨ t = a ∨ t = w ∨ t = b := by
  obtain ⟨e, he, hte⟩ := mem_vs.mp ht
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨-, he⟩ | rfl | rfl
  · exact Or.inl (mem_vs.mpr ⟨e, he, hte⟩)
  · rcases Sym2.mem_iff.mp hte with rfl | rfl <;> simp
  · rcases Sym2.mem_iff.mp hte with rfl | rfl <;> simp

set_option maxHeartbeats 1000000 in
/-- A triangle `abc` of a decomposition absorbs two new vertices `u` and `v`, joined to all three and to each other
by the path `Q`, with only one more path. -/
theorem tri_absorb {Y : Finset (Sym2 V)} {D : List (List V)} (hD : IsDec Y D) {a b c u v : V} {Q : List V}
    (hab : s(a, b) ∈ Y) (hbc : s(b, c) ∈ Y) (hca : s(c, a) ∈ Y)
    (hu : u ∉ vs Y) (hv : v ∉ vs Y) (huv : u ≠ v)
    (hC : (a :: b :: c :: Q).Nodup) (hQu : Q.head? = some u) (hQv : Q.getLast? = some v) (hQ3 : Q.length ≤ 3)
    (hCY : ∀ e ∈ cyc (a :: b :: c :: Q), e ≠ s(a, b) → e ≠ s(b, c) →
      e ∉ Y ∧ e ≠ s(a, u) ∧ e ≠ s(u, b) ∧ e ≠ s(b, v) ∧ e ≠ s(v, c)) :
    ∃ H D', IsDec H D' ∧ D'.length = D.length + 1 ∧
      ∀ e, e ∈ H ↔ e ∈ Y ∨ e = s(a, u) ∨ e = s(u, b) ∨ e = s(b, v) ∨ e = s(v, c) ∨
        e ∈ cyc (a :: b :: c :: Q) := by
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = u :: Q' := by
    rcases Q with _ | ⟨x, Q'⟩
    · simp at hQu
    · simp only [List.head?_cons, Option.some.injEq] at hQu; exact ⟨Q', by rw [hQu]⟩
  have hQ' : Q' ≠ [] := by rintro rfl; simp at hQv; exact huv hQv
  have hvQ : v ∈ u :: Q' := List.mem_of_getLast? hQv
  have hCn := hC
  simp only [List.nodup_cons, List.mem_cons, not_or] at hCn
  obtain ⟨⟨hab', hac', hau, haQ⟩, ⟨hbc', hbu, hbQ⟩, ⟨hcu, hcQ⟩, huQ', hQ'n⟩ := hCn
  have hav : a ≠ v := fun e => by
    rcases List.mem_cons.mp hvQ with h' | h'
    · exact hau (e.trans h')
    · exact haQ (e ▸ h')
  have hbv : b ≠ v := fun e => by
    rcases List.mem_cons.mp hvQ with h' | h'
    · exact hbu (e.trans h')
    · exact hbQ (e ▸ h')
  have hcv : c ≠ v := fun e => by
    rcases List.mem_cons.mp hvQ with h' | h'
    · exact hcu (e.trans h')
    · exact hcQ (e ▸ h')
  set C := a :: b :: c :: u :: Q' with hCdef
  have hClen : 5 ≤ C.length := by
    have : Q'.length ≠ 0 := fun h' => hQ' (List.eq_nil_of_length_eq_zero h')
    simp [hCdef]; omega
  -- first subdivision
  obtain ⟨D1, hD1, hl1, hT1, -⟩ := hD.subdivT hab hab' hu
  set Y1 := (Y.erase s(a, b)) ∪ {s(a, u), s(u, b)} with hY1
  have hbc1 : s(b, c) ∈ Y1 := by
    simp only [hY1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl ⟨by sne, hbc⟩
  have hv1 : v ∉ vs Y1 := fun h' => by
    rcases vs_sub2 h' with h' | h' | h' | h'
    exacts [hv h', hav h'.symm, huv h'.symm, hbv h'.symm]
  -- second subdivision
  obtain ⟨D2, hD2, hl2, hT2, hR2⟩ := hD1.subdivT hbc1 hbc' hv1
  set Y2 := (Y1.erase s(b, c)) ∪ {s(b, v), s(v, c)} with hY2
  have hmemY2 : ∀ e, e ∈ Y2 ↔ (e ≠ s(b, c) ∧ ((e ≠ s(a, b) ∧ e ∈ Y) ∨ e = s(a, u) ∨ e = s(u, b))) ∨
      e = s(b, v) ∨ e = s(v, c) := by
    intro e; simp only [hY2, hY1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  have hca2 : s(c, a) ∈ Y2 := (hmemY2 _).mpr (Or.inl ⟨by sne, Or.inl ⟨by sne, hca⟩⟩)
  have hNF : ∀ e ∈ cyc C, e ∉ Y2 := fun e he heY2 => by
    rw [hmemY2] at heY2
    by_cases h1 : e = s(a, b)
    · subst h1
      rcases heY2 with ⟨-, ⟨hn, -⟩ | h | h⟩ | h | h
      · exact hn rfl
      all_goals exact absurd h (by sne)
    by_cases h2 : e = s(b, c)
    · subst h2
      rcases heY2 with ⟨hn, -⟩ | h | h
      · exact hn rfl
      all_goals exact absurd h (by sne)
    obtain ⟨hY, h3, h4, h5, h6⟩ := hCY e he h1 h2
    rcases heY2 with ⟨-, ⟨-, h⟩ | h | h⟩ | h | h
    exacts [hY h, h3 h, h4 h, h5 h, h6 h]
  -- the path that carries the edge ca
  obtain ⟨m, hmD, hcam⟩ := List.mem_flatMap.mp ((hD2.2.2 _).mpr hca2)
  have hmP := hD2.1 m hmD
  have huvm : ¬ (u ∈ m ∧ v ∈ m) := by
    rintro ⟨hum, hvm⟩
    obtain ⟨hbvm, hvcm⟩ := hT2 m hmD hvm
    obtain ⟨p, hpD1, hpE, hpZ⟩ := hR2 m hmD
    have hup : u ∈ p := by
      rcases hpZ u hum with h' | h'
      exacts [absurd h' huv, h']
    obtain ⟨haup, hubp⟩ := hT1 p hpD1 hup
    have haum := hpE _ haup (by sne)
    have hubm := hpE _ hubp (by sne)
    have i1 := idx_adj hmP.1 haum
    have i2 := idx_adj hmP.1 hubm
    have i3 := idx_adj hmP.1 hbvm
    have i4 := idx_adj hmP.1 hvcm
    have i5 := idx_adj hmP.1 hcam
    omega
  have hCnd : C.Nodup := hC
  have hE : (Ed false m ++ cyc C).Nodup := by
    rw [Ed_false, List.nodup_append]
    refine ⟨pedges_nodup hmP.1, cyc_nodup hCnd (by omega), fun e he e' he' hee => ?_⟩
    subst hee
    exact hNF e he' (hD2.mem hmD he)
  have hsCu : s(c, u) ∈ cyc C := by simp [hCdef, cyc_cons, pedges_cons_cons]
  have hsva : s(v, a) ∈ cyc C :=
    (mem_cyc_wrap (P := b :: c :: u :: Q') rfl (by simp only [List.getLast?_cons_cons]; exact hQv)).mpr
      (Or.inr (Or.inr rfl))
  have hpath : false = false → (m.filter (· ∈ C)).length ≤ 5 ∧ ¬ Exc m C := fun _ => by
    have hnot : u ∉ m ∨ v ∉ m := by tauto
    have hQ'2 : Q'.length ≤ 2 := by simp at hQ3; omega
    constructor
    · rcases hnot with hn | hn
      · have := length_le_of_subset (hmP.1.filter (fun x => decide (x ∈ C))) (m := C.erase u) (fun x hx => by
          rw [List.mem_filter] at hx
          rw [hCnd.mem_erase_iff]; exact ⟨fun e => hn (e ▸ hx.1), by simpa using hx.2⟩)
        have hl : (C.erase u).length ≤ 5 := by
          rw [List.length_erase_of_mem (by simp [hCdef])]; simp only [hCdef, List.length_cons]; omega
        exact this.trans hl
      · have := length_le_of_subset (hmP.1.filter (fun x => decide (x ∈ C))) (m := C.erase v) (fun x hx => by
          rw [List.mem_filter] at hx
          rw [hCnd.mem_erase_iff]; exact ⟨fun e => hn (e ▸ hx.1), by simpa using hx.2⟩)
        have hl : (C.erase v).length ≤ 5 := by
          rw [List.length_erase_of_mem (by simp only [hCdef, List.mem_cons]; exact Or.inr (Or.inr (Or.inr
            (List.mem_cons.mp hvQ))))]
          simp only [hCdef, List.length_cons]; omega
        exact this.trans hl
    · rintro ⟨-, A, B, p1, p2, p3, p4, p5, hmeq, hperm⟩
      have hu5 : u ∈ [p1, p4, p2, p5, p3] := mem_of_mem_cyc (hperm.mem_iff.mp hsCu) (Sym2.mem_mk_right c u)
      have hv5 : v ∈ [p1, p4, p2, p5, p3] := mem_of_mem_cyc (hperm.mem_iff.mp hsva) (Sym2.mem_mk_left v a)
      have hsub : ∀ x ∈ [p1, p4, p2, p5, p3], x ∈ m := fun x hx => by
        rw [hmeq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
      rcases hnot with hn | hn
      exacts [hn (hsub u hu5), hn (hsub v hv5)]
  obtain ⟨P₁, P₂, hP₁, hP₂, hperm⟩ := step1 (k := false) (T := m) (c := C) (OkT_false.mpr hmP) hCnd hClen hE
    ⟨a, mem_of_mem_pedges hcam (Sym2.mem_mk_right c a), by simp [hCdef]⟩ hpath
  have hD2' : IsDec Y2 (m :: D2.erase m) := hD2.perm (List.perm_cons_erase hmD)
  have hrep := hD2'.replaceN (Qs := [P₁, P₂])
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [hP₁, hP₂]) (N := cyc C) (by simpa [Ed_false] using hperm) (cyc_nodup hCnd (by omega)) hNF
  refine ⟨_, _, hrep, ?_, fun e => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    have := List.length_erase_of_mem hmD; have := List.length_pos_of_mem hmD; omega
  · rw [Finset.mem_union, hmemY2, List.mem_toFinset]
    have hab_c : s(a, b) ∈ cyc C := by simp [hCdef, cyc_cons, pedges_cons_cons]
    have hbc_c : s(b, c) ∈ cyc C := by simp [hCdef, cyc_cons, pedges_cons_cons]
    constructor
    · rintro (⟨⟨-, ⟨-, h⟩ | h | h⟩ | h | h⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rintro (h | h | h | h | h | h)
      · by_cases h1 : e = s(b, c)
        · exact Or.inr (h1 ▸ hbc_c)
        by_cases h2 : e = s(a, b)
        · exact Or.inr (h2 ▸ hab_c)
        exact Or.inl (Or.inl ⟨h1, Or.inl ⟨h2, h⟩⟩)
      · subst h; exact Or.inl (Or.inl ⟨by sne, Or.inr (Or.inl rfl)⟩)
      · subst h; exact Or.inl (Or.inl ⟨by sne, Or.inr (Or.inr rfl)⟩)
      · subst h; exact Or.inl (Or.inr (Or.inl rfl))
      · subst h; exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr h

end LeanAportes.GallaiTwoDegenerate
