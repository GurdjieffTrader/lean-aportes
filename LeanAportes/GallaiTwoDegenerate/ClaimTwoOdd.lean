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

public import LeanAportes.GallaiTwoDegenerate.ClaimTwoConnected

@[expose] public section

/-! # Claim 2, Case 2: tools and the subcase of odd parts -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma deg_delv_le {G : Finset (Sym2 V)} {w t : V} (htw : t ≠ w) :
    deg G t ≤ deg (delv G {w}) t + 1 := by
  have := deg_delv (F := G) (W := {w}) (x := t) (by simpa using htw)
  rw [card_filter_single] at this
  split_ifs at this <;> omega

lemma exists_nbr {G : Finset (Sym2 V)} {u : V} (hu : 0 < deg G u) : ∃ a, s(u, a) ∈ G := by
  obtain ⟨e, he, hue⟩ := mem_vs.mp (deg_pos_iff.mp hu)
  obtain ⟨p, q⟩ := e
  rcases Sym2.mem_iff.mp hue with rfl | rfl
  · exact ⟨q, he⟩
  · exact ⟨p, by rw [Sym2.eq_swap]; exact he⟩

lemma nbrs {G : Finset (Sym2 V)} {u : V} (hd : deg G u = 2) : ∃ a b, a ≠ b ∧ s(u, a) ∈ G ∧
    s(u, b) ∈ G ∧ ∀ e ∈ G, u ∈ e → e = s(u, a) ∨ e = s(u, b) := by
  obtain ⟨a, ha⟩ := exists_nbr (by omega : 0 < deg G u)
  obtain ⟨b, hba, hb⟩ := other_nbr hd ha
  exact ⟨a, b, hba.symm, ha, hb, edges_two hd ha hb hba.symm⟩

lemma card_J {J J1 J2 : Finset (Sym2 V)} {w a b : V}
    (hall : ∀ e ∈ J, w ∈ e → e = s(w, a) ∨ e = s(w, b)) (hwa : s(w, a) ∈ J)
    (hs2 : Split (delv J {w}) J1 J2) (ha : a ∈ vs J1) (hb : b ∈ vs J2) :
    (vs J).card = (vs J1).card + (vs J2).card + 1 := by
  have hwL : w ∉ vs (delv J {w}) :=
    deg_eq_zero_iff.mp (deg_delv_of_mem (Finset.mem_singleton_self _))
  have heq : vs J = insert w (vs (delv J {w})) := by
    ext t
    rw [Finset.mem_insert]
    constructor
    · intro ht
      by_cases htw : t = w
      · left; exact htw
      · right
        obtain ⟨e, he, hte⟩ := mem_vs.mp ht
        by_cases hwe : w ∈ e
        · rcases hall e he hwe with rfl | rfl
          · rcases Sym2.mem_iff.mp hte with h1 | h1
            · exact absurd h1 htw
            · rw [h1]; exact vs_mono hs2.subJ ha
          · rcases Sym2.mem_iff.mp hte with h1 | h1
            · exact absurd h1 htw
            · rw [h1]; exact vs_mono hs2.subI hb
        · exact mem_vs.mpr ⟨e, mem_delv.mpr ⟨he, by simpa using hwe⟩, hte⟩
    · rintro (rfl | ht)
      · exact mem_vs.mpr ⟨_, hwa, Sym2.mem_mk_left _ _⟩
      · exact vs_mono (delv_subset _ _) ht
  rw [heq, Finset.card_insert_eq_ite, if_neg hwL, hs2.card]

lemma noTri_empty : NoTri (∅ : Finset (Sym2 V)) := fun a b c habc => by
  have := habc.2.2.2.1 (show s(a, b) ∈ tri a b c by simp [tri])
  simp at this

lemma vs_empty_card : (vs (∅ : Finset (Sym2 V))).card = 0 := by simp [vs]

namespace C2

variable {F : Finset (Sym2 V)} {v x w z : V} {J I : Finset (Sym2 V)}

lemma deg_split (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hw : w ∈ vs J)
    (hz : z ∈ vs I) : deg F w = 3 ∧ deg J w = 2 := by
  have hJF := h.J_sub hs
  obtain ⟨e, he, -⟩ := mem_vs.mp hw
  obtain ⟨t, ht1, ht2⟩ := h.hc.td J hJF ⟨e, he⟩
  have htJ : t ∈ vs J := deg_pos_iff.mp ht1
  have htK : t ∈ vs (delv F {v, x}) := vs_mono hs.subJ htJ
  have htv : t ≠ v := fun e => h.v_not_K (e ▸ htK)
  have h3 := h.deg3 (vs_mono hJF htJ) htv
  by_cases htw : t = w
  · rw [htw] at ht2 h3
    have := h.degJ_w hs hz hw
    exact ⟨by omega, by omega⟩
  · have := h.degJ_eq hs hz htJ htw
    exfalso; omega

lemma memL (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hz : z ∈ vs I) {a : V}
    (haJ : a ∈ vs J) (haw : a ≠ w) : 2 ≤ deg (delv J {w}) a := by
  have h1 := h.degJ_eq hs hz haJ haw
  have hav : a ≠ v := fun e => h.v_not_K (e ▸ vs_mono hs.subJ haJ)
  have h3 := h.deg3 (vs_mono (h.J_sub hs) haJ) hav
  have h4 := deg_delv_le (G := J) haw
  omega

lemma I_sub (_h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) : I ⊆ F :=
  hs.subI.trans (delv_subset _ _)

lemma vx_not_K (h : C2 F v x w z) : s(v, x) ∉ delv F {v, x} := fun hK =>
  (h.mem_K.mp hK).2.1 (Sym2.mem_mk_left _ _)

theorem case2odd (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hw : w ∈ vs J)
    (hz : z ∈ vs I) (hJo : (vs J).card % 2 = 1) (hIo : (vs I).card % 2 = 1) : False := by
  have hxv := h.xv
  have hxw' := h.xw'
  have hxz' := h.xz'
  have hwz := h.wz
  have hwv := h.wv
  have hzv := h.zv
  have hJF := h.J_sub hs
  have hIF := h.I_sub hs
  have hneJ : J ≠ F := fun e => h.vx_not_K (hs.subJ (e ▸ h.vx))
  have hneI : I ≠ F := fun e => h.vx_not_K (hs.subI (e ▸ h.vx))
  have hP1 : IsP [v, x, w] := ⟨by simp [hxv.symm, hwv.symm, hxw'], by simp⟩
  have hP2 : IsP [x, z] := ⟨by simp [hxz'], by simp⟩
  have hMe : ∀ e, e ∈ (pedges [v, x, w]).toFinset ∪ (pedges [x, z]).toFinset ↔
      e = s(v, x) ∨ e = s(x, w) ∨ e = s(x, z) := by
    intro e; simp [pedges_cons_cons, pedges_single, or_assoc]
  have hd12 : Disjoint (pedges [v, x, w]).toFinset (pedges [x, z]).toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [pedges_cons_cons, pedges_single, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at h1 h2
    rw [h2] at h1
    rcases h1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind
  have hDM := (IsDec.single hP1).append (IsDec.single hP2) hd12
  have hU : J ∪ I ∪ ∅ ∪ ((pedges [v, x, w]).toFinset ∪ (pedges [x, z]).toFinset) = F := by
    rw [Finset.union_empty]
    ext e
    rw [Finset.mem_union, Finset.mem_union, hMe]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact hJF h1
      · exact hIF h1
      · rcases h1 with rfl | rfl | rfl
        exacts [h.vx, h.xw, h.xz]
    · intro he
      by_cases heK : e ∈ delv F {v, x}
      · rw [← hs.union, Finset.mem_union] at heK; left; exact heK
      · right
        rcases h.outK he heK with rfl | rfl | rfl
        · left; exact Sym2.eq_swap
        · right; left; rfl
        · right; right; rfl
  have hABCM : Disjoint (J ∪ I ∪ ∅) ((pedges [v, x, w]).toFinset ∪ (pedges [x, z]).toFinset) := by
    rw [Finset.union_empty, hs.union, Finset.disjoint_left]
    intro e h1 h2
    have hx := (h.mem_K.mp h1).2.2
    rcases (hMe e).mp h2 with rfl | rfl | rfl
    · exact hx (Sym2.mem_mk_right _ _)
    · exact hx (Sym2.mem_mk_left _ _)
    · exact hx (Sym2.mem_mk_left _ _)
  have hcF := h.card_vs
  have hcK := hs.card
  have h0 := vs_empty_card (V := V)
  refine good_of_3 h.hc hJF hIF (Finset.empty_subset _) (h.noTriJ hs hz)
    (h.symm.noTriJ hs.symm hw) noTri_empty hneJ hneI
    (fun e => Finset.ne_empty_of_mem h.vx e.symm) hDM hs.disj
    (Finset.disjoint_empty_right _) hABCM hU ?_
  try simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton]
  omega

end C2

end LeanAportes.GallaiTwoDegenerate

end
