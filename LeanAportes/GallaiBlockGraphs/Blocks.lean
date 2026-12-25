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

public import LeanAportes.GallaiBlockGraphs.CutVertex

@[expose] public section

/-! # The block case

If removing the root `y` leaves `U` connected, then in a block graph `y` and its neighbours form a
clique `K`, and the rest of `U` falls into pieces, one hanging from each neighbour `w`: the vertices
reached from `w` without touching another vertex of `K`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Block graphs, in the form used here: for a path `P` from `a` to `b` closed into a cycle
through `y`, every two vertices of the cycle are adjacent. -/
def BlkL (F : Finset (Sym2 V)) : Prop :=
  ∀ (y : V) (P : List V) (a b : V), (y :: P).Nodup → P.head? = some a → P.getLast? = some b →
    s(y, a) ∈ F → s(y, b) ∈ F → (∀ e ∈ pedges P, e ∈ F) → 2 ≤ P.length →
    ∀ u ∈ y :: P, ∀ v ∈ y :: P, u ≠ v → s(u, v) ∈ F

variable {F : Finset (Sym2 V)}

lemma two_le_length {p : List V} {a b : V} (ha : p.head? = some a) (hb : p.getLast? = some b)
    (hab : a ≠ b) : 2 ≤ p.length := by
  match p with
  | [] => simp at ha
  | [c] => simp at ha hb; exact absurd (ha.symm.trans hb) hab
  | _ :: _ :: _ => simp

lemma vertices_in {A : Finset V} {E : Finset (Sym2 V)} (hE : vs E ⊆ A) {p : List V}
    (hp : 2 ≤ p.length) (hpE : ∀ e ∈ pedges p, e ∈ E) {z : V} (hz : z ∈ p) : z ∈ A := by
  obtain ⟨e, he, hze⟩ := exists_edge_of_mem hp hz
  exact hE (mem_vs.mpr ⟨e, hpE e he, hze⟩)

/-- The neighbours of the root, when it does not cut, are pairwise adjacent. -/
lemma nbr_adj (hB : BlkL F) {U : Finset V} {y : V} (hC' : Conn F (U.erase y)) {v w : V}
    (hv : v ∈ U.erase y) (hw : w ∈ U.erase y) (hvw : v ≠ w) (hyv : s(y, v) ∈ F)
    (hyw : s(y, w) ∈ F) : s(v, w) ∈ F := by
  obtain ⟨p, hnd, hpv, hpw, hpE, -⟩ := exists_shortest (hC' v hv w hw)
  have hlen := two_le_length hpv hpw hvw
  have hyp : y ∉ p := fun h => Finset.notMem_erase y U (vertices_in (vs_EU _) hlen hpE h)
  exact hB y p v w (List.nodup_cons.mpr ⟨hyp, hnd⟩) hpv hpw hyv hyw
    (fun e he => EU_subset _ (hpE e he)) hlen v
    (List.mem_cons_of_mem _ (List.mem_of_mem_head? hpv)) w
    (List.mem_cons_of_mem _ (List.mem_of_getLast? hpw)) hvw

lemma isDec_empty_eq {D : List (List V)} (h : IsDec (∅ : Finset (Sym2 V)) D) : D = [] := by
  cases D with
  | nil => rfl
  | cons p D =>
    exfalso
    obtain ⟨-, hl⟩ := h.1 p List.mem_cons_self
    obtain ⟨a, l, rfl⟩ : ∃ a l, p = a :: l := by
      cases p with
      | nil => simp at hl
      | cons a l => exact ⟨a, l, rfl⟩
    obtain ⟨e, he, -⟩ := exists_edge_of_mem hl List.mem_cons_self
    simpa using h.mem List.mem_cons_self he

lemma EU_singleton (hF : ∀ e ∈ F, ¬ e.IsDiag) (w : V) : EU F {w} = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨hab, ha, hb⟩ := mk_mem_EU.mp he
    rw [Finset.mem_singleton] at ha hb
    exact hF _ hab (by rw [ha, hb]; exact Sym2.mk_isDiag_iff.mpr rfl)

/-- The pieces of the block case. -/
structure Blocks (F : Finset (Sym2 V)) (U : Finset V) (y : V) where
  K : Finset V
  W : V → Finset V
  yK : y ∈ K
  KU : K ⊆ U
  clique : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → s(a, b) ∈ F
  K2 : 2 ≤ K.card
  root : ∀ w ∈ K.erase y, w ∈ W w
  WU : ∀ w ∈ K.erase y, W w ⊆ U
  yW : ∀ w ∈ K.erase y, y ∉ W w
  onK : ∀ w ∈ K.erase y, ∀ v ∈ W w, v ∈ K → v = w
  disj : ∀ w ∈ K.erase y, ∀ w' ∈ K.erase y, w ≠ w' → Disjoint (W w) (W w')
  conn : ∀ w ∈ K.erase y, Conn F (W w)
  cover : U = K ∪ (K.erase y).biUnion W
  edges : EU F U = clq K ∪ (K.erase y).biUnion (fun w => EU F (W w))

theorem blocks (hB : BlkL F) (hF : ∀ e ∈ F, ¬ e.IsDiag) {U : Finset V} {y : V} (hy : y ∈ U)
    (hC : Conn F U) (hC' : Conn F (U.erase y)) (h2 : 2 ≤ U.card) : Nonempty (Blocks F U y) := by
  set N := U.filter fun v => v ≠ y ∧ s(y, v) ∈ F with hN
  have mem_N : ∀ {v}, v ∈ N ↔ v ∈ U ∧ v ≠ y ∧ s(y, v) ∈ F := by intro v; rw [hN, Finset.mem_filter]
  have hyN : y ∉ N := fun h => (mem_N.mp h).2.1 rfl
  set K := insert y N with hK
  have hKe : K.erase y = N := Finset.erase_insert hyN
  have hKU : K ⊆ U := Finset.insert_subset hy (Finset.filter_subset _ _)
  have hcl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → s(a, b) ∈ F := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (mem_N.mp (Finset.mem_of_mem_insert_of_ne hb (Ne.symm hab))).2.2
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [Sym2.eq_swap]; exact (mem_N.mp ha).2.2
    obtain ⟨haU, hay, hya⟩ := mem_N.mp ha
    obtain ⟨hbU, hby, hyb⟩ := mem_N.mp hb
    exact nbr_adj hB hC' (Finset.mem_erase.mpr ⟨hay, haU⟩) (Finset.mem_erase.mpr ⟨hby, hbU⟩) hab
      hya hyb
  have hK2 : 2 ≤ K.card := by
    obtain ⟨w, hw⟩ : (U.erase y).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hy]; omega
    obtain ⟨c, hrc, hyc⟩ := exists_nbr hC hy hw
    have hcU := reach_in hrc hw
    have hcN : c ∈ N := mem_N.mpr ⟨Finset.mem_of_mem_erase hcU, Finset.ne_of_mem_erase hcU, hyc⟩
    rw [hK, Finset.card_insert_of_notMem hyN]
    have := Finset.card_pos.mpr ⟨c, hcN⟩
    omega
  set H := U \ K with hH
  have mem_H : ∀ {v}, v ∈ H ↔ v ∈ U ∧ v ∉ K := by intro v; rw [hH, Finset.mem_sdiff]
  let W : V → Finset V := fun w => (insert w H).filter fun z => (gr (EU F (insert w H))).Reachable w z
  have mem_W : ∀ {w z}, z ∈ W w ↔ z ∈ insert w H ∧ (gr (EU F (insert w H))).Reachable w z := by
    intro w z; simp only [W, Finset.mem_filter]
  have hroot : ∀ w, w ∈ W w := fun w => mem_W.mpr ⟨Finset.mem_insert_self _ _, by rfl⟩
  have hWU : ∀ w ∈ N, W w ⊆ U := by
    intro w hw z hz
    rcases Finset.mem_insert.mp (mem_W.mp hz).1 with rfl | hz
    · exact (mem_N.mp hw).1
    · exact (mem_H.mp hz).1
  have honK : ∀ w, ∀ v ∈ W w, v ∈ K → v = w := by
    intro w v hv hvK
    rcases Finset.mem_insert.mp (mem_W.mp hv).1 with h | h
    · exact h
    · exact absurd hvK (mem_H.mp h).2
  have hyW : ∀ w ∈ N, y ∉ W w := fun w hw h =>
    hyN (honK w y h (Finset.mem_insert_self _ _) ▸ hw)
  -- an edge from a vertex of `K` other than `y` into `H` stays in its piece
  have hstep : ∀ w ∈ N, ∀ z, z ∈ W w → ∀ q, s(z, q) ∈ F → q ∈ H → q ∈ W w := by
    intro w hw z hz q hzq hq
    have hz' := (mem_W.mp hz).1
    refine mem_W.mpr ⟨Finset.mem_insert_of_mem hq, (mem_W.mp hz).2.trans (reachable_edge
      (mk_mem_EU.mpr ⟨hzq, hz', Finset.mem_insert_of_mem hq⟩))⟩
  have hdisj : ∀ w ∈ N, ∀ w' ∈ N, w ≠ w' → Disjoint (W w) (W w') := by
    intro w hw w' hw' hne
    rw [Finset.disjoint_left]
    intro z hz hz'
    have hwK : w ∈ K := Finset.mem_insert_of_mem hw
    have hw'K : w' ∈ K := Finset.mem_insert_of_mem hw'
    -- `z` lies in `H`
    have hzH : z ∈ H := by
      rcases Finset.mem_insert.mp (mem_W.mp hz).1 with rfl | h
      · exact absurd (honK w' z hz' hwK) hne
      · exact h
    set E' := EU F (insert w H) ∪ EU F (insert w' H)
    have hr : (gr E').Reachable w w' :=
      ((mem_W.mp hz).2.mono (gr_mono Finset.subset_union_left)).trans
        ((mem_W.mp hz').2.mono (gr_mono Finset.subset_union_right)).symm
    obtain ⟨p, hnd, hpw, hpw', hpE, -⟩ := exists_shortest hr
    have hlen := two_le_length hpw hpw' hne
    have hE'F : ∀ e ∈ E', e ∈ F := by
      intro e he; rcases Finset.mem_union.mp he with h | h <;> exact EU_subset _ h
    have hvsE' : vs E' ⊆ insert w (insert w' H) := by
      rw [vs_union]
      refine Finset.union_subset ((vs_EU _).trans ?_) ((vs_EU _).trans ?_)
      · exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)
      · exact Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    have hyp : y ∉ p := by
      intro h
      have := vertices_in hvsE' hlen hpE h
      rcases Finset.mem_insert.mp this with h1 | h1
      · exact hyN (h1 ▸ hw)
      rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact hyN (h2 ▸ hw')
      · exact (mem_H.mp h2).2 (Finset.mem_insert_self _ _)
    -- the second vertex of the path lies in `H`
    match p, hlen, hpw with
    | a :: u :: l, hlen, hpw =>
      simp only [List.head?_cons, Option.some.injEq] at hpw
      subst hpw
      have hau : s(a, u) ∈ E' := hpE _ (by simp)
      have hne' : a ≠ u := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      have huH : u ∈ H := by
        rcases Finset.mem_union.mp hau with h | h
        · obtain ⟨-, -, hu⟩ := mk_mem_EU.mp h
          rcases Finset.mem_insert.mp hu with h' | h'
          · exact absurd h'.symm hne'
          · exact h'
        · obtain ⟨-, ha, -⟩ := mk_mem_EU.mp h
          rcases Finset.mem_insert.mp ha with h' | h'
          · exact absurd h' hne
          · exact absurd hwK (mem_H.mp h').2
      have hyu := hB y (a :: u :: l) a w' (List.nodup_cons.mpr ⟨hyp, hnd⟩) rfl hpw'
        (mem_N.mp hw).2.2 (mem_N.mp hw').2.2 (fun e he => hE'F e (hpE e he)) hlen y
        List.mem_cons_self u (by simp) (fun h => hyp (h ▸ by simp))
      exact (mem_H.mp huH).2 (Finset.mem_insert_of_mem (mem_N.mpr ⟨(mem_H.mp huH).1,
        fun h => hyp (h ▸ by simp), hyu⟩))
  have hconn : ∀ w ∈ N, Conn F (W w) := by
    intro w hw
    refine conn_of_root (hroot w) (fun z hz => ?_)
    refine (reach_sub (mem_W.mp hz).2 (fun z' hz' => mem_W.mpr ⟨reach_in hz'
      (Finset.mem_insert_self _ _), hz'⟩)).symm
  -- every vertex of `U` is in `K` or in a piece
  have hcover : ∀ z ∈ U, z ∈ K ∨ ∃ w ∈ N, z ∈ W w := by
    intro z hz
    refine reach_closed (F := EU F U) (R := fun z => z ∈ K ∨ ∃ w ∈ N, z ∈ W w)
      (Or.inl (Finset.mem_insert_self _ _)) (fun p q hpq hne hp => ?_) (hC y hy z hz)
    obtain ⟨hF', hpU, hqU⟩ := mk_mem_EU.mp hpq
    by_cases hqK : q ∈ K
    · exact Or.inl hqK
    have hqH : q ∈ H := mem_H.mpr ⟨hqU, hqK⟩
    rcases hp with hpK | ⟨w, hw, hpW⟩
    · rcases Finset.mem_insert.mp hpK with rfl | hpN
      · exact absurd (Finset.mem_insert_of_mem (mem_N.mpr ⟨hqU, fun h => hne h.symm, hF'⟩)) hqK
      · exact Or.inr ⟨p, hpN, hstep p hpN p (hroot p) q hF' hqH⟩
    · exact Or.inr ⟨w, hw, hstep w hw p hpW q hF' hqH⟩
  refine ⟨⟨K, W, Finset.mem_insert_self _ _, hKU, hcl, hK2, fun w _ => hroot w, ?_, ?_,
    fun w _ => honK w, ?_, ?_, ?_, ?_⟩⟩
  · rw [hKe]; exact hWU
  · rw [hKe]; exact hyW
  · rw [hKe]; exact hdisj
  · rw [hKe]; exact hconn
  · rw [hKe]
    ext z
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hz; exact hcover z hz
    · rintro (h | ⟨w, hw, hz⟩)
      exacts [hKU h, hWU w hw hz]
  · rw [hKe]
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ p q =>
        obtain ⟨hF', hpU, hqU⟩ := mk_mem_EU.mp he
        have hpq : p ≠ q := fun h => hF _ hF' (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        by_cases hpK : p ∈ K
        · by_cases hqK : q ∈ K
          · exact Or.inl (mk_mem_clq.mpr ⟨hpK, hqK, hpq⟩)
          · have hqH : q ∈ H := mem_H.mpr ⟨hqU, hqK⟩
            rcases Finset.mem_insert.mp hpK with rfl | hpN
            · exact absurd (Finset.mem_insert_of_mem (mem_N.mpr ⟨hqU, hpq.symm, hF'⟩)) hqK
            · exact Or.inr ⟨p, hpN, mk_mem_EU.mpr ⟨hF', hroot p, hstep p hpN p (hroot p) q hF' hqH⟩⟩
        · have hpH : p ∈ H := mem_H.mpr ⟨hpU, hpK⟩
          by_cases hqK : q ∈ K
          · rcases Finset.mem_insert.mp hqK with rfl | hqN
            · exact absurd (Finset.mem_insert_of_mem (mem_N.mpr ⟨hpU, hpq, by
                rw [Sym2.eq_swap]; exact hF'⟩)) hpK
            · have hsw : s(q, p) ∈ F := by rw [Sym2.eq_swap]; exact hF'
              exact Or.inr ⟨q, hqN, mk_mem_EU.mpr ⟨hF', hstep q hqN q (hroot q) p hsw hpH, hroot q⟩⟩
          · have hqH : q ∈ H := mem_H.mpr ⟨hqU, hqK⟩
            rcases hcover p hpU with h | ⟨w, hw, hpW⟩
            · exact absurd h hpK
            · exact Or.inr ⟨w, hw, mk_mem_EU.mpr ⟨hF', hpW, hstep w hw p hpW q hF' hqH⟩⟩
    · rintro (h | ⟨w, hw, h⟩)
      · induction e using Sym2.ind with
        | _ p q =>
          obtain ⟨hp, hq, hpq⟩ := mk_mem_clq.mp h
          exact mk_mem_EU.mpr ⟨hcl p hp q hq hpq, hKU hp, hKU hq⟩
      · exact EU_mono (hWU w hw) h

end LeanAportes.GallaiTwoDegenerate

end
