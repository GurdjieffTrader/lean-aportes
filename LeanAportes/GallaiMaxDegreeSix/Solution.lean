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

public import LeanAportes.GallaiMaxDegreeSix.TheoremThreeTwo

@[expose] public section

/-! # Gallai's path decomposition for graphs of maximum degree 6

The definitions `SimpleGraph.IsDecomposition` and `Erdos583.IsPathSubgraph` are copied verbatim
from google-deepmind/formal-conjectures (commit 6537f5643), as in `Challenge.lean`. The edge set of a
connected graph of maximum degree at most 6 whose vertices of degree 6 are pairwise nonadjacent
satisfies the hypotheses of `cfl_gallai` (in `TheoremThreeTwo.lean`). Its decomposition into paths is
transferred to `SimpleGraph`, each path becoming a walk with no repeated vertices (the transfer `bridge`
is the one of `LeanAportes/GallaiTreewidthThree/Solution.lean`), which gives Theorem 3.2 of

* Chu, Yanan; Fan, Genghua and Liu, Qinghai, *On Gallai's conjecture for graphs with maximum degree 6*.
  Discrete Math. 344(2) (2021), 112212. doi:10.1016/j.disc.2020.112212.

for connected graphs, and the bound of Gallai's conjecture (Erdős Problem 583) for these graphs.
-/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SimpleGraph

/--
`D` is a decomposition of `G` into edge-disjoint subgraphs: the edge sets of the members of `D`
are pairwise disjoint and their union is the edge set of `G`.
-/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

end SimpleGraph

open SimpleGraph

namespace Erdos583

/--
A subgraph `H` of `G` is a path subgraph if it is the subgraph traced out by a path in `G`,
i.e. a walk with no repeated vertices.
-/
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph

end Erdos583

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma pw_ne {α : Type*} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha']; exact h.1 b hb'
    · rw [hb']; exact hs _ _ (h.1 a ha')
    · exact ih h.2 a ha' b hb' hab

lemma pedges_support_G {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    pedges w.support = w.edges := by
  induction w with
  | nil => simp
  | @cons a b c hadj w ih =>
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, ← ih]
    cases w with
    | nil => simp
    | cons h w' => simp

lemma walk_of_list {G : SimpleGraph V} : ∀ (p : List V) (u : V), p.head? = some u →
    (∀ e ∈ pedges p, e ∈ G.edgeSet) → ∃ v, ∃ w : G.Walk u v, w.support = p
  | [], _, h, _ => by simp at h
  | [a], u, hu, _ => by
    obtain rfl : a = u := by simpa using hu
    exact ⟨a, .nil, rfl⟩
  | a :: b :: l, u, hu, hF => by
    obtain rfl : a = u := by simpa using hu
    have hab : G.Adj a b := by
      have := hF s(a, b) (by simp)
      simpa using this
    obtain ⟨v, w, hw⟩ := walk_of_list (b :: l) b rfl fun e he =>
      hF e (by rw [pedges_cons_cons]; exact List.mem_cons_of_mem _ he)
    exact ⟨v, .cons hab w, by simp [hw]⟩

/-- A decomposition into lists gives a decomposition into path subgraphs. -/
lemma bridge (G : SimpleGraph V) {F : Finset (Sym2 V)} (hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet)
    {D : List (List V)} (hD : IsDec F D) :
    ∃ D' : Finset G.Subgraph, (∀ H ∈ D', Erdos583.IsPathSubgraph H) ∧ G.IsDecomposition D' ∧
      D'.card ≤ D.length := by
  classical
  have hS : ∀ p ∈ D, ∃ H : G.Subgraph, Erdos583.IsPathSubgraph H ∧
      ∀ e, e ∈ H.edgeSet ↔ e ∈ pedges p := by
    intro p hp
    obtain ⟨hnd, h2⟩ := hD.1 p hp
    obtain ⟨u, hu⟩ : ∃ u, p.head? = some u := by
      rcases p with _ | ⟨u, _⟩
      · simp at h2
      · exact ⟨u, rfl⟩
    obtain ⟨v, w, hw⟩ := walk_of_list p u hu fun e he => (hF e).mp (hD.mem hp he)
    refine ⟨w.toSubgraph, ⟨u, v, w, (SimpleGraph.Walk.isPath_def w).mpr (hw ▸ hnd), rfl⟩,
      fun e => ?_⟩
    rw [SimpleGraph.Walk.mem_edges_toSubgraph, ← pedges_support_G w, hw]
  choose! Hf hHpath hHe using hS
  obtain ⟨-, hnd, hall⟩ := hD
  have hpw := (List.nodup_flatMap.mp hnd).2
  refine ⟨D.toFinset.image Hf, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
    exact hHpath p (List.mem_toFinset.mp hp)
  · intro H1 h1 H2 h2 hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
    have hp' := List.mem_toFinset.mp hp
    have hq' := List.mem_toFinset.mp hq
    have hpq : p ≠ q := fun e => hne (by rw [e])
    have hdis := pw_ne (fun a b h => List.Disjoint.symm h) hpw p hp' q hq' hpq
    show Disjoint (Hf p).edgeSet (Hf q).edgeSet
    rw [Set.disjoint_left]
    intro e he1 he2
    exact hdis ((hHe p hp' e).mp he1) ((hHe q hq' e).mp he2)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, hH, he⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
      have hp' := List.mem_toFinset.mp hp
      exact (hF e).mp ((hall e).mp (List.mem_flatMap.mpr ⟨p, hp', (hHe p hp' e).mp he⟩))
    · intro he
      obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp ((hall e).mpr ((hF e).mpr he))
      exact ⟨Hf p, Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩,
        (hHe p hp e).mpr hep⟩
  · exact Finset.card_image_le.trans (List.toFinset_card_le D)

/-- A triangle is two paths. -/
lemma tri_dec2 {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : IsDec (tri a b c) [[a, b, c], [a, c]] := by
  refine ⟨?_, ?_, fun e => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp [hab, hbc, hac], by simp⟩
    · exact ⟨by simp [hac], by simp⟩
  · simp [Sym2.eq_iff, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
  · simp only [List.flatMap_cons, List.flatMap_nil, pedges_cons_cons, pedges_single, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, tri, Finset.mem_insert,
      Finset.mem_singleton]

/-- `K5` minus an edge is three paths. -/
lemma k5m_dec3 {u v x y z : V} (h : D5 u v x y z) :
    IsDec (k5m u v x y z) [[u, x, y, v], [u, y, z, v], [u, z, x, v]] := by
  obtain ⟨huv, hux, huy, huz, hvx, hvy, hvz, hxy, hxz, hyz⟩ := h
  refine ⟨?_, ?_, fun e => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp [hux, huy, huv, hxy, hvx.symm, hvy.symm], by simp⟩
    · exact ⟨by simp [huy, huz, huv, hyz, hvy.symm, hvz.symm], by simp⟩
    · exact ⟨by simp [huz, hux, huv, hxz.symm, hvz.symm, hvx.symm], by simp⟩
  · simp [Sym2.eq_iff, huv, hux, huy, huz, hvx, hvy, hvz, hxy, hxz, hyz, huv.symm, hux.symm, huy.symm,
      huz.symm, hvx.symm, hvy.symm, hvz.symm, hxy.symm, hxz.symm, hyz.symm]
  · simp only [List.flatMap_cons, List.flatMap_nil, pedges_cons_cons, pedges_single, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, k5m, Finset.mem_insert,
      Finset.mem_singleton]
    rw [show s(y, v) = s(v, y) from Sym2.eq_swap, show s(z, v) = s(v, z) from Sym2.eq_swap,
      show s(z, x) = s(x, z) from Sym2.eq_swap, show s(x, v) = s(v, x) from Sym2.eq_swap]
    constructor
    · rintro (h | h | h | h | h | h | h | h | h) <;> simp [h]
    · rintro (h | h | h | h | h | h | h | h | h) <;> simp [h]

lemma mem_tri_of {a b c p q : V} (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c) (hpq : p ≠ q) :
    s(p, q) ∈ tri a b c := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp_all [tri, Sym2.eq_swap]

lemma not_mem_k5m {u v x y z : V} (h : D5 u v x y z) : s(u, v) ∉ k5m u v x y z := by
  obtain ⟨huv, hux, huy, huz, hvx, hvy, hvz, hxy, hxz, hyz⟩ := h
  simp [k5m, Sym2.eq_iff, huv, hux, huy, huz, hvx, hvy, hvz, huv.symm, hux.symm, huy.symm, huz.symm, hvx.symm,
    hvy.symm, hvz.symm]

/-- `K5` is three paths. -/
lemma k5_dec3 {a b c d e : V} (h : D5 a b c d e) :
    IsDec (k5 a b c d e) [[a, b, c, d, e], [b, d, a, c, e], [a, e, b]] := by
  obtain ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ := h
  refine ⟨?_, ?_, fun f => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde], by simp⟩
    · exact ⟨by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hab.symm, hac.symm, had.symm, hae.symm, hbc.symm, hbd.symm, hbe.symm, hcd.symm, hce.symm, hde.symm], by simp⟩
    · exact ⟨by simp [hae, hab, hbe.symm], by simp⟩
  · simp [Sym2.eq_iff, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hab.symm, hac.symm, had.symm, hae.symm,
      hbc.symm, hbd.symm, hbe.symm, hcd.symm, hce.symm, hde.symm]
  · simp only [List.flatMap_cons, List.flatMap_nil, pedges_cons_cons, pedges_single, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, k5, Finset.mem_insert,
      Finset.mem_singleton]
    rw [show s(d, a) = s(a, d) from Sym2.eq_swap, show s(e, b) = s(b, e) from Sym2.eq_swap]
    constructor
    · rintro (h | h | h | h | h | h | h | h | h | h) <;> simp [h]
    · rintro (h | h | h | h | h | h | h | h | h | h) <;> simp [h]

lemma ncard_nbr (F : Finset (Sym2 V)) (v : V) : {w | s(v, w) ∈ F}.ncard = deg F v := by
  have hs : {w | s(v, w) ∈ F} = ↑(Finset.univ.filter fun w => s(v, w) ∈ F) := by ext; simp
  have hinj : Function.Injective (fun w => s(v, w)) := by
    intro a b h; exact Sym2.congr_right.mp h
  rw [hs, Set.ncard_coe_finset]
  unfold deg
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨hw, Sym2.mem_mk_left _ _⟩
  · rintro ⟨he, hve⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨w, he, rfl⟩


section graph

variable (G : SimpleGraph V) {F : Finset (Sym2 V)} (hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet)
include hF

lemma gr_eq : gr F = G := by
  ext a b
  rw [gr_adj, hF, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩

lemma conn_of (hG : G.Connected) : Conn F := fun a _ b _ => by
  rw [gr_eq G hF]; exact hG.preconnected a b

/-- In a connected graph every vertex is a vertex of the edge set, once one is. -/
lemma all_in_vs (hG : G.Connected) {a : V} (ha : a ∈ vs F) (t : V) : t ∈ vs F := by
  by_cases hat : a = t
  · exact hat ▸ ha
  have hr : (gr F).Reachable a t := by rw [gr_eq G hF]; exact hG.preconnected a t
  exact vs_mono (comp_subset F a) (mem_vs_cc_of_reach hr hat)

lemma deg_eq_degree [DecidableRel G.Adj] (v : V) : deg F v = G.degree v := by
  rw [← ncard_nbr, ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  congr 1
  ext w
  simp [hF]

lemma ok6_of_graph [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 6) (h6 : G.IsIndepSet {v | G.degree v = 6}) : Ok6 F := by
  refine ⟨fun e he => G.not_isDiag_of_mem_edgeSet ((hF e).mp he), fun v => ?_, fun x y hxy hx hy => ?_⟩
  · rw [deg_eq_degree G hF]; exact (G.degree_le_maxDegree v).trans hΔ
  · have hadj : G.Adj x y := (hF _).mp hxy
    rw [deg_eq_degree G hF] at hx hy
    exact h6 (by simpa using hx) (by simpa using hy) (G.ne_of_adj hadj) hadj

end graph

end LeanAportes.GallaiTwoDegenerate

namespace Erdos583

open SimpleGraph LeanAportes.GallaiTwoDegenerate

/-- **Theorem 3.2** of Chu, Fan and Liu, for connected graphs. -/
theorem erdos_583.variants.max_degree_six_floor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree ≤ 6)
    (h6 : G.IsIndepSet {v | G.degree v = 6}) :
    (∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2) ∨
    (Fintype.card V = 3 ∧ G = ⊤) ∨
    (Fintype.card V = 5 ∧ ∃ u v : V, u ≠ v ∧ G = (⊤ : SimpleGraph V).deleteEdges {s(u, v)}) ∨
    (Fintype.card V = 5 ∧ G = ⊤) := by
  classical
  set F : Finset (Sym2 V) := Finset.univ.filter fun e => e ∈ G.edgeSet with hFdef
  have hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet := fun e => by simp [hFdef]
  rcases cfl_gallai _ F rfl (ok6_of_graph G hF hΔ h6) (conn_of G hF hG) with ⟨D, hD, hl⟩ | hk | hk | hk
  · obtain ⟨D', h1, h2, h3⟩ := bridge G hF hD
    refine Or.inl ⟨D', h1, h2, h3.trans (hl.trans (Nat.div_le_div_right (Finset.card_le_univ _)))⟩
  · obtain ⟨a, b, c, hab, hbc, hac, hFe⟩ := hk
    have haF : a ∈ vs F := by rw [hFe]; exact mem_vs.mpr ⟨s(a, b), by simp [tri], Sym2.mem_mk_left _ _⟩
    have hmem : ∀ t, t = a ∨ t = b ∨ t = c := fun t => by
      have := mem_vs_tri (hFe ▸ all_in_vs G hF hG haF t); simpa using this
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [← Finset.card_univ]
      exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, by ext t; simpa using hmem t⟩
    · ext p q
      simp only [SimpleGraph.top_adj]
      refine ⟨G.ne_of_adj, fun hpq => ?_⟩
      exact (hF _).mp (hFe ▸ mem_tri_of (hmem p) (hmem q) hpq)
  · obtain ⟨u, v, x, y, z, h5, hFe⟩ := hk
    have huF : u ∈ vs F := by rw [hFe]; exact k5m_sub_vs (by simp)
    have hmem : ∀ t, t = u ∨ t = v ∨ t = x ∨ t = y ∨ t = z := fun t => by
      have := mem_vs_k5m (hFe ▸ all_in_vs G hF hG huF t); simp at this; tauto
    obtain ⟨huv, hux, huy, huz, hvx, hvy, hvz, hxy, hxz, hyz⟩ := h5
    refine Or.inr (Or.inr (Or.inl ⟨?_, u, v, huv, ?_⟩))
    · rw [← Finset.card_univ]
      have hU : (Finset.univ : Finset V) = {u, v, x, y, z} := by ext t; simpa using hmem t
      rw [hU, Finset.card_insert_of_notMem (by simp [huv, hux, huy, huz]),
        Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]), Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_pair hyz]
    · ext p q
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
      constructor
      · intro hadj
        have hk : s(p, q) ∈ k5m u v x y z := hFe ▸ (hF _).mpr hadj
        exact ⟨G.ne_of_adj hadj, fun h' => not_mem_k5m ⟨huv, hux, huy, huz, hvx, hvy, hvz, hxy, hxz, hyz⟩
          (h' ▸ hk)⟩
      · rintro ⟨hpq, hne⟩
        have hk := mem_k5m_of ⟨huv, hux, huy, huz, hvx, hvy, hvz, hxy, hxz, hyz⟩ (hmem p) (hmem q) hpq hne
        exact (hF _).mp (hFe ▸ hk)
  · obtain ⟨a, b, c, d, e, h5, hFe⟩ := hk
    have haF : a ∈ vs F := by rw [hFe]; exact mem_vs.mpr ⟨s(a, b), by simp [k5], Sym2.mem_mk_left _ _⟩
    have hmem : ∀ t, t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = e := fun t => by
      have := mem_list_of_vs_k5 h5 (hFe ▸ all_in_vs G hF hG haF t); simpa using this
    obtain ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ := h5
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
    · rw [← Finset.card_univ]
      have hU : (Finset.univ : Finset V) = {a, b, c, d, e} := by ext t; simpa using hmem t
      rw [hU, Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]), Finset.card_insert_of_notMem (by simp [hcd, hce]),
        Finset.card_pair hde]
    · ext p q
      simp only [SimpleGraph.top_adj]
      refine ⟨G.ne_of_adj, fun hpq => ?_⟩
      have hk : s(p, q) ∈ k5 a b c d e :=
        (mem_k5_iff ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩).mpr
          ⟨p, by simpa using hmem p, q, by simpa using hmem q, hpq, rfl⟩
      exact (hF _).mp (hFe ▸ hk)

/-- Gallai's conjecture (Erdős Problem 583) for connected graphs of maximum degree at most 6 whose
vertices of degree 6 are pairwise nonadjacent. -/
theorem erdos_583.variants.max_degree_six {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree ≤ 6)
    (h6 : G.IsIndepSet {v | G.degree v = 6}) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  set F : Finset (Sym2 V) := Finset.univ.filter fun e => e ∈ G.edgeSet with hFdef
  have hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet := fun e => by simp [hFdef]
  have hcard := Finset.card_le_univ (vs F)
  rcases cfl_gallai _ F rfl (ok6_of_graph G hF hΔ h6) (conn_of G hF hG) with ⟨D, hD, hl⟩ | hk | hk | hk
  · obtain ⟨D', h1, h2, h3⟩ := bridge G hF hD
    refine ⟨D', h1, h2, h3.trans (hl.trans ?_)⟩
    have : (((vs F).card / 2 : ℕ) : ℚ) ≤ (⌈(Fintype.card V : ℚ) / 2⌉₊ : ℚ) := by
      refine (Nat.cast_div_le).trans ((?_ : ((vs F).card : ℚ) / 2 ≤ (Fintype.card V : ℚ) / 2).trans (Nat.le_ceil _))
      have : ((vs F).card : ℚ) ≤ Fintype.card V := by exact_mod_cast hcard
      linarith
    exact_mod_cast this
  · obtain ⟨a, b, c, hab, hbc, hac, hFe⟩ := hk
    have h3 : 3 ≤ (vs F).card := hFe ▸ card_vs_tri hab hbc hac
    obtain ⟨D', h1, h2, h3'⟩ := bridge G hF (hFe ▸ tri_dec2 hab hbc hac)
    refine ⟨D', h1, h2, ?_⟩
    have h4 : 1 < ⌈(Fintype.card V : ℚ) / 2⌉₊ := Nat.lt_ceil.mpr (by
      have : (3 : ℚ) ≤ Fintype.card V := by exact_mod_cast h3.trans hcard
      push_cast; linarith)
    simp only [List.length_cons, List.length_nil] at h3'
    omega
  · obtain ⟨u, v, x, y, z, h5, hFe⟩ := hk
    have h5' : 5 ≤ (vs F).card := hFe ▸ card_vs_k5m h5
    obtain ⟨D', h1, h2, h3'⟩ := bridge G hF (hFe ▸ k5m_dec3 h5)
    refine ⟨D', h1, h2, ?_⟩
    have h4 : 2 < ⌈(Fintype.card V : ℚ) / 2⌉₊ := Nat.lt_ceil.mpr (by
      have : (5 : ℚ) ≤ Fintype.card V := by exact_mod_cast h5'.trans hcard
      push_cast; linarith)
    simp only [List.length_cons, List.length_nil] at h3'
    omega
  · obtain ⟨a, b, c, d, e, h5, hFe⟩ := hk
    have h5' : 5 ≤ (vs F).card := hFe ▸ card_vs_k5 h5
    obtain ⟨D', h1, h2, h3'⟩ := bridge G hF (hFe ▸ k5_dec3 h5)
    refine ⟨D', h1, h2, ?_⟩
    have h4 : 2 < ⌈(Fintype.card V : ℚ) / 2⌉₊ := Nat.lt_ceil.mpr (by
      have : (5 : ℚ) ≤ Fintype.card V := by exact_mod_cast h5'.trans hcard
      push_cast; linarith)
    simp only [List.length_cons, List.length_nil] at h3'
    omega

end Erdos583
