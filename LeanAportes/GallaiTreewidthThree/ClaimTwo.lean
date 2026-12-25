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

public import LeanAportes.GallaiTreewidthThree.ClaimThree

@[expose] public section

/-! # Claim 2: the minimal counterexample has no useful cut edges

A cut edge `v₁v₂` with both sides having at least two vertices splits `F` into `A + v₁v₂` and `B`. By minimality
`A + v₁v₂` is Gallai, and the components of `B` are Gallai, K3 or K5−; absorption gives at most `⌊n/2⌋` paths if
the side is chosen by parity. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma conn_of_root {G : Finset (Sym2 V)} {r : V} (h : ∀ a ∈ vs G, (gr G).Reachable r a) : Conn G :=
  fun a ha b hb => (h a ha).symm.trans (h b hb)

lemma reach_split {F : Finset (Sym2 V)} {v₁ v₂ a : V} (h : (gr F).Reachable v₁ a) :
    (gr (F.erase s(v₁, v₂))).Reachable v₁ a ∨ (gr (F.erase s(v₁, v₂))).Reachable v₂ a := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail s t _ hst ih =>
    obtain ⟨hF, hne⟩ := gr_adj.mp hst
    by_cases he : s(s, t) = s(v₁, v₂)
    · rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr SimpleGraph.Reachable.rfl
      · exact Or.inl SimpleGraph.Reachable.rfl
    · have hadj : (gr (F.erase s(v₁, v₂))).Adj s t := gr_adj.mpr ⟨Finset.mem_erase.mpr ⟨he, hF⟩, hne⟩
      rcases ih with ih | ih
      · exact Or.inl (ih.trans hadj.reachable)
      · exact Or.inr (ih.trans hadj.reachable)

section Cut

variable {F : Finset (Sym2 V)} {v₁ v₂ : V}

/-- The two sides of a cut edge cover the rest of the edges. -/
lemma cut_sides (hc : Conn F) (he : s(v₁, v₂) ∈ F) (hnr : ¬ (gr (F.erase s(v₁, v₂))).Reachable v₁ v₂) :
    F \ insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁) = cc (F.erase s(v₁, v₂)) v₂ := by
  have hv₁ : v₁ ∈ vs F := mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩
  ext f
  simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hf, hne, hnA⟩
    have hR : f ∈ F.erase s(v₁, v₂) := Finset.mem_erase.mpr ⟨hne, hf⟩
    obtain ⟨a, ha⟩ : ∃ a, a ∈ f := by
      induction f using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
    rcases reach_split (v₂ := v₂) (hc v₁ hv₁ a (mem_vs.mpr ⟨f, hf, ha⟩)) with hr | hr
    · exact absurd (edge_mem_comp hR ha hr) hnA
    · exact edge_mem_comp hR ha hr
  · intro hf
    obtain ⟨hR, hr⟩ := mem_cc.mp hf
    refine ⟨(Finset.mem_erase.mp hR).2, (Finset.mem_erase.mp hR).1, fun hA => ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, a ∈ f := by
      induction f using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
    exact hnr (((mem_cc.mp hA).2 a ha).trans (hr a ha).symm)

lemma not_mem_vs_cc (hnr : ¬ (gr (F.erase s(v₁, v₂))).Reachable v₁ v₂) :
    v₂ ∉ vs (cc (F.erase s(v₁, v₂)) v₁) := by
  intro h
  obtain ⟨f, hf, hvf⟩ := mem_vs.mp h
  exact hnr ((mem_cc.mp hf).2 v₂ hvf)

lemma vs_cc_disj (hnr : ¬ (gr (F.erase s(v₁, v₂))).Reachable v₁ v₂) :
    Disjoint (vs (cc (F.erase s(v₁, v₂)) v₁)) (vs (cc (F.erase s(v₁, v₂)) v₂)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨f, hf, haf⟩ := mem_vs.mp ha
  obtain ⟨f', hf', haf'⟩ := mem_vs.mp hb
  exact hnr (((mem_cc.mp hf).2 a haf).trans ((mem_cc.mp hf').2 a haf').symm)

/-- An end of degree at least 2 has another edge, and it falls on its side. -/
lemma other_edge (hll : Loopless F) (he : s(v₁, v₂) ∈ F) (h1 : 2 ≤ deg F v₁) :
    ∃ w, w ≠ v₁ ∧ s(v₁, w) ∈ cc (F.erase s(v₁, v₂)) v₁ := by
  have hc : 1 < (F.filter fun e => v₁ ∈ e).card := by unfold deg at h1; omega
  obtain ⟨f, hf, hne⟩ := Finset.exists_mem_ne hc s(v₁, v₂)
  obtain ⟨hfF, hvf⟩ := Finset.mem_filter.mp hf
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
  have hw : w ≠ v₁ := fun h' => hll _ hfF (Sym2.mk_isDiag_iff.mpr h'.symm)
  exact ⟨w, hw, edge_mem_comp (Finset.mem_erase.mpr ⟨hne, hfF⟩) (Sym2.mem_mk_left _ _)
    SimpleGraph.Reachable.rfl⟩

lemma other_edge' (hll : Loopless F) (he : s(v₁, v₂) ∈ F) (h2 : 2 ≤ deg F v₂) :
    ∃ w, w ≠ v₂ ∧ s(v₂, w) ∈ cc (F.erase s(v₁, v₂)) v₂ := by
  have := other_edge (v₁ := v₂) (v₂ := v₁) hll (by rw [Sym2.eq_swap]; exact he) h2
  rwa [Sym2.eq_swap (a := v₂)] at this

lemma card_sides (hc : Conn F) (hll : Loopless F) (he : s(v₁, v₂) ∈ F)
    (hnr : ¬ (gr (F.erase s(v₁, v₂))).Reachable v₁ v₂) (h1 : 2 ≤ deg F v₁) (h2 : 2 ≤ deg F v₂) :
    (vs (cc (F.erase s(v₁, v₂)) v₁)).card + (vs (cc (F.erase s(v₁, v₂)) v₂)).card = (vs F).card := by
  have hsplit : F = insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁) ∪ cc (F.erase s(v₁, v₂)) v₂ := by
    rw [← cut_sides hc he hnr, Finset.union_sdiff_of_subset]
    exact Finset.insert_subset he ((comp_subset _ _).trans (Finset.erase_subset _ _))
  obtain ⟨w, -, hw⟩ := other_edge hll he h1
  obtain ⟨w', -, hw'⟩ := other_edge' hll he h2
  have hvs : vs F = vs (cc (F.erase s(v₁, v₂)) v₁) ∪ vs (cc (F.erase s(v₁, v₂)) v₂) := by
    conv_lhs => rw [hsplit]
    ext a
    simp only [mem_vs, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨f, (hf | hf) | hf, haf⟩
      · subst hf
        rcases Sym2.mem_iff.mp haf with rfl | rfl
        · exact Or.inl ⟨_, hw, Sym2.mem_mk_left _ _⟩
        · exact Or.inr ⟨_, hw', Sym2.mem_mk_left _ _⟩
      · exact Or.inl ⟨f, hf, haf⟩
      · exact Or.inr ⟨f, hf, haf⟩
    · rintro (⟨f, hf, haf⟩ | ⟨f, hf, haf⟩)
      · exact ⟨f, Or.inl (Or.inr hf), haf⟩
      · exact ⟨f, Or.inr hf, haf⟩
  rw [hvs, Finset.card_union_of_disjoint (vs_cc_disj hnr)]

lemma vs_insert_cut (hnr : ¬ (gr (F.erase s(v₁, v₂))).Reachable v₁ v₂) {w : V}
    (hw : s(v₁, w) ∈ cc (F.erase s(v₁, v₂)) v₁) :
    (vs (insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁))).card = (vs (cc (F.erase s(v₁, v₂)) v₁)).card + 1 := by
  have : vs (insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)) = insert v₂ (vs (cc (F.erase s(v₁, v₂)) v₁)) := by
    ext a
    simp only [mem_vs, Finset.mem_insert]
    constructor
    · rintro ⟨f, hf | hf, haf⟩
      · subst hf
        rcases Sym2.mem_iff.mp haf with rfl | rfl
        · exact Or.inr ⟨_, hw, Sym2.mem_mk_left _ _⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨f, hf, haf⟩
    · rintro (rfl | ⟨f, hf, haf⟩)
      · exact ⟨_, Or.inl rfl, Sym2.mem_mk_right _ _⟩
      · exact ⟨f, Or.inr hf, haf⟩
  rw [this, Finset.card_insert_of_notMem (not_mem_vs_cc hnr)]

lemma deg_insert_cut (hnr : ¬ (gr (F.erase s(v₁, v₂))).Reachable v₁ v₂) :
    deg (insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)) v₂ = 1 := by
  unfold deg
  rw [Finset.card_eq_one]
  refine ⟨s(v₁, v₂), ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hf | hf, hvf⟩
    · exact hf
    · exact absurd (mem_vs.mpr ⟨f, hf, hvf⟩) (not_mem_vs_cc hnr)
  · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩

lemma conn_insert_cut : Conn (insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)) := by
  apply conn_of_root (r := v₁)
  intro a ha
  obtain ⟨f, hf, haf⟩ := mem_vs.mp ha
  rcases Finset.mem_insert.mp hf with rfl | hf
  · rcases Sym2.mem_iff.mp haf with rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact reach_of_edge (Finset.mem_insert_self _ _)
  · exact (reach_cc ((mem_cc.mp hf).2 a haf)).mono (gr_mono (Finset.subset_insert _ _))

end Cut

namespace MinCE

variable {F : Finset (Sym2 V)} {v₁ v₂ : V}

lemma claim2_aux (h : MinCE F) (he : s(v₁, v₂) ∈ F) (hnr : ¬ (gr (F.erase s(v₁, v₂))).Reachable v₁ v₂)
    (h1 : 2 ≤ deg F v₁) (h2 : 2 ≤ deg F v₂)
    (hpar : (vs (cc (F.erase s(v₁, v₂)) v₁)).card % 2 = 0 ∨ (vs F).card % 2 = 0) : False := by
  have hll := h.loopless
  have hsides := cut_sides h.conn he hnr
  have hcard := card_sides h.conn hll he hnr h1 h2
  obtain ⟨w, -, hw⟩ := other_edge hll he h1
  obtain ⟨w', hw'2, hw'⟩ := other_edge' hll he h2
  have hA1 : 1 ≤ (vs (cc (F.erase s(v₁, v₂)) v₁)).card :=
    Finset.card_pos.mpr ⟨v₁, mem_vs.mpr ⟨_, hw, Sym2.mem_mk_left _ _⟩⟩
  have hB2 : 2 ≤ (vs (cc (F.erase s(v₁, v₂)) v₂)).card := by
    have hsub : ({v₂, w'} : Finset V) ⊆ vs (cc (F.erase s(v₁, v₂)) v₂) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_vs.mpr ⟨_, hw', Sym2.mem_mk_left _ _⟩
      · exact mem_vs.mpr ⟨_, hw', Sym2.mem_mk_right _ _⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm hw'2)] at this
  have hXF : insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁) ⊆ F :=
    Finset.insert_subset he ((comp_subset _ _).trans (Finset.erase_subset _ _))
  have hvsX := vs_insert_cut hnr hw
  obtain ⟨D₁, hD₁, hlen₁⟩ : Good (insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)) := by
    rcases h.ih _ (by omega) (pkt_mono h.pkt hXF) conn_insert_cut with hg | hk | hk
    · exact hg
    · exact absurd hk (not_exc_of_deg1 (deg_insert_cut hnr)).1
    · exact absurd hk (not_exc_of_deg1 (deg_insert_cut hnr)).2
  have hRcard : (vs (F \ insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁))).card =
      (vs (cc (F.erase s(v₁, v₂)) v₂)).card := by rw [hsides]
  obtain ⟨D', hD', hb⟩ := absorb (F \ insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)).card.succ
    (F \ insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)) _ D₁ (Nat.lt_succ_self _) hD₁ Finset.disjoint_sdiff
    (fun v hv => by
      have hsub : cc (F \ insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)) v ⊆ F :=
        (comp_subset _ _).trans Finset.sdiff_subset
      have hlt : (vs (cc (F \ insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)) v)).card < (vs F).card := by
        have := Finset.card_le_card (vs_mono (comp_subset (F \ insert s(v₁, v₂) (cc (F.erase s(v₁, v₂)) v₁)) v))
        omega
      have ht := touch h.conn hXF ⟨_, Finset.mem_insert_self _ _⟩ hv
      rcases h.ih _ hlt (pkt_mono h.pkt hsub) (conn_cc _ _) with hg | hk | hk
      · exact Or.inl hg
      · exact Or.inr ⟨Or.inl hk, ht⟩
      · exact Or.inr ⟨Or.inr hk, ht⟩)
  rw [Finset.union_sdiff_of_subset hXF] at hD'
  apply h.bad
  refine ⟨D', hD', ?_⟩
  omega

/-- Claim 2. -/
theorem claim2 (h : MinCE F) (he : s(v₁, v₂) ∈ F) (hnr : ¬ (gr (F.erase s(v₁, v₂))).Reachable v₁ v₂)
    (h1 : 2 ≤ deg F v₁) (h2 : 2 ≤ deg F v₂) : False := by
  have hc := card_sides h.conn h.loopless he hnr h1 h2
  by_cases hA : (vs (cc (F.erase s(v₁, v₂)) v₁)).card % 2 = 0 ∨ (vs F).card % 2 = 0
  · exact h.claim2_aux he hnr h1 h2 hA
  · have hB : (vs (cc (F.erase s(v₁, v₂)) v₂)).card % 2 = 0 := by omega
    have := h.claim2_aux (v₁ := v₂) (v₂ := v₁) (by rw [Sym2.eq_swap]; exact he)
      (by rw [Sym2.eq_swap]; exact fun h' => hnr h'.symm) h2 h1
    rw [Sym2.eq_swap (a := v₂)] at this
    exact this (Or.inl hB)

end MinCE

end LeanAportes.GallaiTwoDegenerate
