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

public import LeanAportes.GallaiTreewidthThree.MinimalCounterexample

@[expose] public section

/-! # Claim 3: the neighbours of a vertex of degree 2 are adjacent

If they were not, suppressing the vertex would give a partial 3-tree with one vertex fewer; by minimality it is
Gallai or K5−, and subdividing back (Corollary 2.9 in the K5− case) decomposes the counterexample into few paths. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma reach_contr {F : Finset (Sym2 V)} {v x a b : V} (h : (gr F).Reachable a b) :
    (gr (contr F v x)).Reachable (ctr v x a) (ctr v x b) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail s t _ hst ih =>
    obtain ⟨hF, -⟩ := gr_adj.mp hst
    by_cases heq : ctr v x s = ctr v x t
    · rwa [← heq]
    · refine ih.trans (gr_adj.mpr ⟨mem_contr.mpr ⟨⟨s(s, t), hF, rfl⟩, ?_⟩, heq⟩).reachable
      change ¬ s(ctr v x s, ctr v x t).IsDiag
      rwa [Sym2.mk_isDiag_iff]

/-- Suppress a vertex of degree 2. -/
lemma contr_deg2 {F : Finset (Sym2 V)} (hll : Loopless F) {v x y : V} (hd : deg F v = 2) (hx : s(v, x) ∈ F)
    (hy : s(v, y) ∈ F) (hxy : x ≠ y) : contr F v x = F.filter (v ∉ ·) ∪ {s(x, y)} := by
  have hvx : v ≠ x := fun h => hll _ hx (Sym2.mk_isDiag_iff.mpr h)
  have hvy : v ≠ y := fun h => hll _ hy (Sym2.mk_isDiag_iff.mpr h)
  ext e
  constructor
  · intro he
    obtain ⟨⟨e', he', rfl⟩, hd'⟩ := mem_contr.mp he
    by_cases hve : v ∈ e'
    · rcases edge_deg2 hd hx hy hxy he' hve with rfl | rfl
      · exfalso; apply hd'
        change s(ctr v x v, ctr v x x).IsDiag
        rw [ctr_self, ctr_of_ne (Ne.symm hvx)]; exact Sym2.mk_isDiag_iff.mpr rfl
      · apply Finset.mem_union_right
        change s(ctr v x v, ctr v x y) ∈ _
        rw [ctr_self, ctr_of_ne (Ne.symm hvy)]; simp
    · rw [map_ctr_of_not_mem hve]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he', hve⟩)
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨he', hve⟩ := Finset.mem_filter.mp he
      exact mem_contr.mpr ⟨⟨e, he', map_ctr_of_not_mem hve⟩, hll e he'⟩
    · rw [Finset.mem_singleton] at he; subst he
      refine mem_contr.mpr ⟨⟨s(v, y), hy, ?_⟩, ?_⟩
      · change s(ctr v x v, ctr v x y) = _; rw [ctr_self, ctr_of_ne (Ne.symm hvy)]
      · rw [Sym2.mk_isDiag_iff]; exact hxy

lemma IsK3.card_le {G : Finset (Sym2 V)} (h : IsK3 G) : (vs G).card ≤ 3 := by
  obtain ⟨a, b, c, -, -, -, rfl⟩ := h
  have : vs (tri a b c) ⊆ {a, b, c} := fun w hw => by have := mem_vs_tri hw; simpa using this
  exact (Finset.card_le_card this).trans Finset.card_le_three

lemma k5m_sub_vs {u v x y z : V} : ({u, v, x, y, z} : Finset V) ⊆ vs (k5m u v x y z) := by
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact mem_vs.mpr ⟨s(w, x), by simp [k5m], Sym2.mem_mk_left _ _⟩
  · exact mem_vs.mpr ⟨s(w, x), by simp [k5m], Sym2.mem_mk_left _ _⟩
  · exact mem_vs.mpr ⟨s(u, w), by simp [k5m], Sym2.mem_mk_right _ _⟩
  · exact mem_vs.mpr ⟨s(u, w), by simp [k5m], Sym2.mem_mk_right _ _⟩
  · exact mem_vs.mpr ⟨s(u, w), by simp [k5m], Sym2.mem_mk_right _ _⟩

/-- Suppress a vertex `v` of degree 2 whose neighbours `x`, `y` are not adjacent: what remains is a connected
partial 3-tree with one vertex fewer, and `F` is recovered by subdividing `xy`. -/
structure Supp (F : Finset (Sym2 V)) (v x y : V) (G : Finset (Sym2 V)) : Prop where
  pkt : PKT 3 G
  conn : Conn G
  card : (vs G).card + 1 = (vs F).card
  hvG : v ∉ vs G
  hxy : s(x, y) ∈ G
  ne : x ≠ y
  eq : F = sub1 G x y v

lemma supp {F : Finset (Sym2 V)} (hp : PKT 3 F) (hc : Conn F) {v x y : V} (hd : deg F v = 2) (hx : s(v, x) ∈ F)
    (hy : s(v, y) ∈ F) (hxy : x ≠ y) (hn : s(x, y) ∉ F) : Supp F v x y (contr F v x) := by
  have hll := pkt_loopless hp
  have hvx : v ≠ x := fun h => hll _ hx (Sym2.mk_isDiag_iff.mpr h)
  have hvy : v ≠ y := fun h => hll _ hy (Sym2.mk_isDiag_iff.mpr h)
  have hGe := contr_deg2 hll hd hx hy hxy
  have hvG : v ∉ vs (contr F v x) := by
    intro hv; obtain ⟨e, he, hve⟩ := mem_vs.mp hv
    rw [hGe] at he
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_filter.mp he).2 hve
    · rw [Finset.mem_singleton] at he; subst he
      rcases Sym2.mem_iff.mp hve with h1 | h1
      · exact hvx h1
      · exact hvy h1
  have hvsG : vs (contr F v x) = (vs F).erase v := by
    ext w; constructor
    · intro hw
      refine Finset.mem_erase.mpr ⟨fun h' => hvG (h' ▸ hw), ?_⟩
      obtain ⟨e, he, hwe⟩ := mem_vs.mp hw
      rw [hGe] at he
      rcases Finset.mem_union.mp he with he | he
      · exact mem_vs.mpr ⟨e, (Finset.mem_filter.mp he).1, hwe⟩
      · rw [Finset.mem_singleton] at he; subst he
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact mem_vs.mpr ⟨_, hx, Sym2.mem_mk_right _ _⟩
        · exact mem_vs.mpr ⟨_, hy, Sym2.mem_mk_right _ _⟩
    · intro hw
      obtain ⟨hwv, hwF⟩ := Finset.mem_erase.mp hw
      obtain ⟨e, he, hwe⟩ := mem_vs.mp hwF
      by_cases hve : v ∈ e
      · rcases edge_deg2 hd hx hy hxy he hve with rfl | rfl
        · have : w = x := by
            rcases Sym2.mem_iff.mp hwe with h' | h'
            · exact absurd h' hwv
            · exact h'
          rw [this, hGe]; exact mem_vs.mpr ⟨s(x, y), by simp, Sym2.mem_mk_left _ _⟩
        · have : w = y := by
            rcases Sym2.mem_iff.mp hwe with h' | h'
            · exact absurd h' hwv
            · exact h'
          rw [this, hGe]; exact mem_vs.mpr ⟨s(x, y), by simp, Sym2.mem_mk_right _ _⟩
      · rw [hGe]; exact mem_vs.mpr ⟨e, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hve⟩), hwe⟩
  have hvF : v ∈ vs F := mem_vs.mpr ⟨_, hx, Sym2.mem_mk_left _ _⟩
  refine ⟨pkt_contr hp hx, ?_, by rw [hvsG, Finset.card_erase_add_one hvF], hvG, by rw [hGe]; simp, hxy, ?_⟩
  · intro a ha b hb
    have ha' := Finset.mem_erase.mp (hvsG ▸ ha)
    have hb' := Finset.mem_erase.mp (hvsG ▸ hb)
    have := reach_contr (v := v) (x := x) (hc a ha'.2 b hb'.2)
    rwa [ctr_of_ne ha'.1, ctr_of_ne hb'.1] at this
  · unfold sub1; rw [hGe]
    ext e
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      by_cases hve : v ∈ e
      · rcases edge_deg2 hd hx hy hxy he hve with rfl | rfl
        · right; left; exact Sym2.eq_swap
        · right; right; rfl
      · left; exact ⟨fun h' => hn (h' ▸ he), Or.inl ⟨he, hve⟩⟩
    · rintro (⟨hne, ⟨he, -⟩ | rfl⟩ | rfl | rfl)
      · exact he
      · exact absurd rfl hne
      · rw [Sym2.eq_swap]; exact hx
      · exact hy

/-- Subdivide: if the suppressed graph is Gallai or K5−, `F` decomposes into at most `⌊(n − 1)/2⌋` paths,
or into 2. -/
lemma Supp.good {F G : Finset (Sym2 V)} {v x y : V} (hs : Supp F v x y G) (hG : Good G ∨ IsK5m G)
    (h6 : 4 ≤ (vs F).card) : Good F := by
  rcases hG with ⟨D, hD, hlen⟩ | ⟨u, v', x', y', z', h5, rfl⟩
  · obtain ⟨D', hD', hlen'⟩ := hD.subdivide hs.hxy hs.ne hs.hvG
    refine ⟨D', hs.eq ▸ hD', ?_⟩
    have := Nat.div_le_div_right (c := 2) (show (vs G).card ≤ (vs F).card by have := hs.card; omega)
    omega
  · have hw : v ∉ ({u, v', x', y', z'} : Finset V) := fun h => hs.hvG (k5m_sub_vs h)
    obtain ⟨D, hD, hlen⟩ := k5m_sub1 h5 hw hs.hxy
    exact ⟨D, hs.eq ▸ hD, by omega⟩

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Claim 3. -/
theorem claim3 (h : MinCE F) {v x y : V} (hd : deg F v = 2) (hx : s(v, x) ∈ F) (hy : s(v, y) ∈ F)
    (hxy : x ≠ y) : s(x, y) ∈ F := by
  by_contra hn
  have hs := supp h.pkt h.conn hd hx hy hxy hn
  have h6 := h.six
  rcases h.ih _ (by have := hs.card; omega) hs.pkt hs.conn with hg | hk | hk
  · exact h.bad (hs.good (Or.inl hg) (by omega))
  · have := hk.card_le; have := hs.card; omega
  · exact h.bad (hs.good (Or.inr hk) (by omega))

end MinCE

end LeanAportes.GallaiTwoDegenerate
