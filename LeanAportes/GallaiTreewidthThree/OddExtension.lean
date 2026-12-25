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

public import LeanAportes.GallaiTreewidthThree.PropertyOne

@[expose] public section

/-! # Parity: extending at a vertex of odd degree

In every decomposition, a vertex of odd degree is an end of some path. With this, a component with an edge
subdivided by `z1` and a path extended to `z2` at an odd vertex gives a reducing subgraph. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma not_reach_out {C : Finset (Sym2 V)} {w z : V} (hz : z ∉ vs C) (hr : (gr C).Reachable w z) : w = z := by
  by_contra hwz
  exact reach_inv (X := (· ≠ z)) (fun p q he _ hq => hz (hq ▸ mem_vs.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩)) hr hwz rfl

lemma vs_of_deg_ne {C : Finset (Sym2 V)} {a : V} (h : deg C a ≠ 0) : a ∈ vs C := by
  by_contra ha
  exact h (deg_zero_of_not_mem fun e he hae => ha (mem_vs.mpr ⟨e, he, hae⟩))

theorem ext_odd {C : Finset (Sym2 V)} {D : List (List V)} (h : IsDec C D) {a z : V} (hodd : deg C a % 2 = 1)
    (hz : z ∉ vs C) : ∃ D', IsDec (insert s(a, z) C) D' ∧ D'.length = D.length := by
  have hends := h.ends_parity a
  have hpos : 0 < ends D a := by omega
  obtain ⟨P, hPD, haP⟩ : ∃ P ∈ D, a ∈ endsL P := by
    unfold ends at hpos
    exact List.mem_flatMap.mp (List.count_pos_iff.mp hpos)
  have h1 : IsDec C (P :: D.erase P) := h.perm (List.perm_cons_erase hPD)
  have hlen : (D.erase P).length + 1 = D.length := by
    rw [List.length_erase_of_mem hPD]
    have := List.length_pos_of_mem hPD
    omega
  obtain ⟨P', h2, hP'l⟩ : ∃ P', IsDec C (P' :: D.erase P) ∧ P'.getLast? = some a := by
    simp only [endsL, List.mem_append, Option.mem_toList] at haP
    rcases haP with h' | h'
    · exact ⟨P.reverse, h1.reverse_head, by rw [List.getLast?_reverse]; exact h'⟩
    · exact ⟨P, h1, h'⟩
  obtain ⟨p0, rfl⟩ : ∃ p0, P' = p0 ++ [a] := by
    rcases P'.eq_nil_or_concat with rfl | ⟨p0, y, rfl⟩
    · simp at hP'l
    · simp only [List.concat_eq_append] at hP'l ⊢
      rw [glast, Option.some.injEq] at hP'l
      exact ⟨p0, by rw [hP'l]⟩
  have ha : a ∈ vs C := vs_of_deg_ne (by omega)
  have haz : a ≠ z := fun h' => hz (h' ▸ ha)
  have h3 := h2.extend_last [z] (by simp [haz]) (fun y hy hr => by
      rw [List.mem_singleton] at hy; subst hy; exact haz (not_reach_out hz hr))
    (fun e he heC => by
      simp only [pedges, List.mem_singleton] at he
      subst he; exact hz (mem_vs.mpr ⟨_, heC, Sym2.mem_mk_right _ _⟩))
  refine ⟨(p0 ++ a :: [z]) :: D.erase P, ?_, by simp only [List.length_cons]; exact hlen⟩
  have hE : C ∪ (pedges [a, z]).toFinset = insert s(a, z) C := by
    ext e; simp [pedges, or_comm]
  rw [hE] at h3
  exact h3

lemma deg_cc {G : Finset (Sym2 V)} (a : V) : deg (cc G a) a = deg G a := by
  unfold deg
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hae⟩; exact ⟨comp_subset G a he, hae⟩
  · rintro ⟨he, hae⟩; exact ⟨edge_mem_comp he hae SimpleGraph.Reachable.rfl, hae⟩

lemma deg_tri_even {a b c w : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : deg (tri a b c) w % 2 = 0 := by
  unfold deg tri
  by_cases hwa : w = a
  · subst hwa
    have : ({s(w, b), s(b, c), s(w, c)} : Finset (Sym2 V)).filter (fun e => w ∈ e) = {s(w, b), s(w, c)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, he⟩
        · exact Or.inl rfl
        · rcases Sym2.mem_iff.mp he with h | h
          · exact absurd h hab
          · exact absurd h hac
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_left _ _⟩
    rw [this, Finset.card_pair]
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hbc h
    · exact hac h
  by_cases hwb : w = b
  · subst hwb
    have : ({s(a, w), s(w, c), s(a, c)} : Finset (Sym2 V)).filter (fun e => w ∈ e) = {s(a, w), s(w, c)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, he⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases Sym2.mem_iff.mp he with h | h
          · exact absurd h.symm hab
          · exact absurd h hbc
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩
        · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left _ _⟩
    rw [this, Finset.card_pair]
    intro h; rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab h
    · exact hac h
  by_cases hwc : w = c
  · subst hwc
    have : ({s(a, b), s(b, w), s(a, w)} : Finset (Sym2 V)).filter (fun e => w ∈ e) = {s(b, w), s(a, w)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, he⟩
        · rcases Sym2.mem_iff.mp he with h | h
          · exact absurd h.symm hac
          · exact absurd h.symm hbc
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
        · exact ⟨Or.inr (Or.inr rfl), Sym2.mem_mk_right _ _⟩
    rw [this, Finset.card_pair]
    intro h; rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab.symm h
    · exact hbc h
  have : ({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 V)).filter (fun e => w ∈ e) = ∅ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]
    rintro (rfl | rfl | rfl) he <;> rcases Sym2.mem_iff.mp he with h | h <;> tauto
  rw [this]; rfl

lemma IsK3.deg_even {C : Finset (Sym2 V)} (h : IsK3 C) (w : V) : deg C w % 2 = 0 := by
  obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := h
  exact deg_tri_even hab hbc hac

lemma sub1_eq_insert (C : Finset (Sym2 V)) (a w z : V) :
    sub1 C a w z = insert s(a, z) (insert s(z, w) (C.erase s(a, w))) := by
  ext e; simp only [sub1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma deg_sub1 {C : Finset (Sym2 V)} {a w z : V} (haw : s(a, w) ∈ C) (hne : a ≠ w) (hz : z ∉ vs C) :
    deg (sub1 C a w z) a = deg C a := by
  have ha : a ∈ vs C := mem_vs.mpr ⟨_, haw, Sym2.mem_mk_left _ _⟩
  have haz : a ≠ z := fun h' => hz (h' ▸ ha)
  have hzw : s(z, w) ∉ C.erase s(a, w) := fun h' =>
    hz (mem_vs.mpr ⟨_, Finset.mem_of_mem_erase h', Sym2.mem_mk_left _ _⟩)
  have haz' : s(a, z) ∉ insert s(z, w) (C.erase s(a, w)) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h' => ?_, fun h' => hz (mem_vs.mpr ⟨_, Finset.mem_of_mem_erase h', Sym2.mem_mk_right _ _⟩)⟩
    rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact haz h1
    · exact hne h1
  rw [sub1_eq_insert, deg_insert_of_notMem haz', deg_insert_of_notMem hzw]
  have h1 := deg_erase_add haw a
  have h2 : a ∉ s(z, w) := by
    rw [Sym2.mem_iff, not_or]; exact ⟨haz, hne⟩
  simp only [h2, if_false, Sym2.mem_mk_left, if_true] at h1 ⊢
  omega

/-- A good or K5− component with a subdivided edge decomposes into at most half of its vertices. -/
lemma sub_dec {C : Finset (Sym2 V)} (hC : Good C ∨ IsK5m C) {a w z : V} (haw : s(a, w) ∈ C) (hne : a ≠ w)
    (hz : z ∉ vs C) : ∃ D, IsDec (sub1 C a w z) D ∧ 2 * D.length ≤ (vs C).card := by
  rcases hC with ⟨D1, hD1, hl1⟩ | ⟨u', v', x', y', z', h5, hC5⟩
  · obtain ⟨D2, hD2, hl2⟩ := hD1.subdivide haw hne hz
    exact ⟨D2, hD2, by omega⟩
  · have hw : z ∉ ({u', v', x', y', z'} : Finset V) := fun h' => hz (hC5 ▸ k5m_sub_vs h')
    obtain ⟨D1, hD1, hl1⟩ := k5m_sub1 h5 hw (hC5 ▸ haw)
    rw [← hC5] at hD1
    have := card_vs_k5m h5
    rw [← hC5] at this
    exact ⟨D1, hD1, by omega⟩

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Reduction by parity: the component `C'` of `a` in `G`, with `aw` subdivided by `z1`, the path ending at
`a` extended to `z2` and one more path `Q`, isolate the vertices of `C'`, `z1` and `z2`. -/
theorem odd_red (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) {G : Finset (Sym2 V)}
    (hGT : G ⊆ Te) {a w z1 z2 : V} (hodd : deg G a % 2 = 1) (haw : s(a, w) ∈ G) (hne : a ≠ w)
    (hz1 : z1 ∉ vs (cc G a)) (hz2 : z2 ∉ vs (cc G a)) (hz12 : z1 ≠ z2) (hz1F : z1 ∈ vs F) (hz2F : z2 ∈ vs F)
    (hCF : vs (cc G a) ⊆ vs F) {Q : List V} (hQ : IsP Q)
    (hdisj : ∀ e ∈ pedges Q, e ∉ insert s(a, z2) (sub1 (cc G a) a w z1))
    (hHF : insert s(a, z2) (sub1 (cc G a) a w z1) ∪ (pedges Q).toFinset ⊆ F)
    (hout : ∀ f ∈ F \ (insert s(a, z2) (sub1 (cc G a) a w z1) ∪ (pedges Q).toFinset), ∀ x ∈ f,
      x ∉ insert z1 (insert z2 (vs (cc G a)))) : False := by
  have hawC : s(a, w) ∈ cc G a := edge_mem_comp haw (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl
  have hdC : deg (cc G a) a % 2 = 1 := by rw [deg_cc]; exact hodd
  have hlt : (vs (cc G a)).card < (vs F).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hCF).mpr ⟨z1, hz1F, hz1⟩)
  have IH := h.ih _ hlt ⟨Wv, Te, hT, (comp_subset G a).trans hGT⟩ (conn_cc _ _)
  have hC : Good (cc G a) ∨ IsK5m (cc G a) := by
    rcases IH with hg | hk | hk
    · exact Or.inl hg
    · have := hk.deg_even a; omega
    · exact Or.inr hk
  obtain ⟨D1, hD1, hl1⟩ := sub_dec hC hawC hne hz1
  have hz2' : z2 ∉ vs (sub1 (cc G a) a w z1) := by
    intro h'
    rcases mem_vs_sub1 h' with h'' | h'' | h'' | h''
    · exact hz2 h''
    · exact hz2 (by rw [h'']; exact mem_vs.mpr ⟨_, hawC, Sym2.mem_mk_left _ _⟩)
    · exact hz12 h''.symm
    · exact hz2 (by rw [h'']; exact mem_vs.mpr ⟨_, hawC, Sym2.mem_mk_right _ _⟩)
  obtain ⟨D2, hD2, hl2⟩ := ext_odd hD1 (by rw [deg_sub1 hawC hne hz1]; exact hdC) hz2'
  have hD3 := hD2.append (IsDec.single hQ) (by
    rw [Finset.disjoint_right]; intro e he he'; exact hdisj e (List.mem_toFinset.mp he) he')
  have hX : insert z1 (insert z2 (vs (cc G a))) ⊆ vs F :=
    Finset.insert_subset hz1F (Finset.insert_subset hz2F hCF)
  have hXc : (insert z1 (insert z2 (vs (cc G a)))).card = (vs (cc G a)).card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hz2]
    simp only [Finset.mem_insert, not_or]; exact ⟨hz12, hz1⟩
  have hb := iso_bound hX hout
  have hne' : D2 ++ [Q] ≠ [] := by simp
  exact h.no_red hHF hD3 hne' (by simp only [List.length_append, List.length_singleton]; omega)

end MinCE

end LeanAportes.GallaiTwoDegenerate
