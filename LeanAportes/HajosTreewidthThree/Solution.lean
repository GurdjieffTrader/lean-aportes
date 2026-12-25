/-
Copyright 2026 The Formal Conjectures Authors.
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

public import LeanAportes.HajosTreewidthThree.TheoremThreeFive

@[expose] public section

/-! # Hajós' cycle decomposition conjecture for graphs of treewidth at most 3

The definitions are those of `Challenge.lean`: `SimpleGraph.IsDecomposition` is copied verbatim from
google-deepmind/formal-conjectures (commit 6537f5643), and `SimpleGraph.IsKTree` and
`SimpleGraph.IsPartialKTree` from `LeanAportes/GallaiTreewidthThree`. The edge set of a connected partial
3-tree with even degrees satisfies the hypotheses of `hajos_tw3` (in `TheoremThreeFive.lean`). Its
decomposition into cycles is transferred to `SimpleGraph`, each cycle becoming a closed walk that is a
cycle, which gives Theorem 3.5 of

* Botler, Fábio; Sambinelli, Maycon; Coelho, Rafael S. and Lee, Orlando, *On Gallai's and Hajós'
  Conjectures for graphs with treewidth at most 3*. arXiv:1706.04334v1 (2017).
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

/-- `H` is a `k`-tree with vertex set `W`: either `H` is the complete graph on a set `W` of `k`
vertices, or `H` is obtained from a `k`-tree with vertex set `W` by adding a new vertex `v` and
joining it to the vertices of a `k`-clique `S`. -/
inductive IsKTree {V : Type*} (k : ℕ) : Finset V → SimpleGraph V → Prop
  | base {W : Finset V} : W.card = k → IsKTree k W (SimpleGraph.fromRel fun a b => a ∈ W ∧ b ∈ W)
  | add {W : Finset V} {H : SimpleGraph V} (v : V) (S : Finset V) (hv : v ∉ W) : IsKTree k W H →
      S ⊆ W → S.card = k → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → H.Adj a b) →
      IsKTree k (W.cons v hv) (H ⊔ SimpleGraph.fromRel fun a b => a = v ∧ b ∈ S)

/-- `G` is a partial `k`-tree: a subgraph of a `k`-tree. The graphs with at least `k` vertices and
treewidth at most `k` are exactly the partial `k`-trees. -/
def IsPartialKTree {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (W : Finset V) (H : SimpleGraph V), IsKTree k W H ∧ G ≤ H

end SimpleGraph

open SimpleGraph

namespace HajosCycleConjecture

/--
A subgraph `H` of `G` is a cycle subgraph if it is the subgraph traced out by a cycle in `G`.
-/
def IsCycleSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ H = p.toSubgraph

end HajosCycleConjecture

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

/-- A cycle given as a list is a cycle of `G` with the same edges. -/
lemma cycle_walk {G : SimpleGraph V} {c : List V} (hc : c.Nodup) (h3 : 3 ≤ c.length)
    (hF : ∀ e ∈ cyc c, e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, HajosCycleConjecture.IsCycleSubgraph H ∧ ∀ e, e ∈ H.edgeSet ↔ e ∈ cyc c := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show c ≠ [] by rintro rfl; simp at h3)
  rw [cyc_cons] at hF ⊢
  obtain ⟨v, w, hw⟩ := walk_of_list (a :: l ++ [a]) a (by simp) hF
  have hva : v = a := by
    have := w.getLast_support
    simp only [hw] at this
    rw [← this, List.getLast_append_singleton]
  subst hva
  refine ⟨w.toSubgraph, ⟨v, w, ?_, rfl⟩, fun e => ?_⟩
  · rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · rw [← pedges_support_G, hw, ← cyc_cons]; exact cyc_nodup hc h3
    · intro h; subst h; simp at hw
    · rw [hw]
      have : (l ++ [v]).Perm (v :: l) := List.perm_append_singleton _ _
      simpa using this.nodup_iff.mpr hc
  · rw [SimpleGraph.Walk.mem_edges_toSubgraph, ← pedges_support_G w, hw]

/-- A decomposition into cycles given as lists gives a decomposition into cycle subgraphs. -/
lemma cbridge (G : SimpleGraph V) {F : Finset (Sym2 V)} (hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet)
    {D : List (List V)} (hD : IsCDec F D) :
    ∃ D' : Finset G.Subgraph, (∀ H ∈ D', HajosCycleConjecture.IsCycleSubgraph H) ∧ G.IsDecomposition D' ∧
      D'.card ≤ D.length := by
  classical
  have hS : ∀ c ∈ D, ∃ H : G.Subgraph, HajosCycleConjecture.IsCycleSubgraph H ∧ ∀ e, e ∈ H.edgeSet ↔ e ∈ cyc c := by
    intro c hc
    obtain ⟨hnd, h3⟩ := hD.1 c hc
    exact cycle_walk hnd h3 fun e he => (hF e).mp ((hD.2.2 e).mp (List.mem_flatMap.mpr ⟨c, hc, he⟩))
  choose! Hf hHc hHe using hS
  obtain ⟨-, hnd, hall⟩ := hD
  have hpw := (List.nodup_flatMap.mp hnd).2
  refine ⟨D.toFinset.image Hf, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hH
    exact hHc c (List.mem_toFinset.mp hc)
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

open scoped Classical in
/-- The edge set of a `k`-tree, as a finite set of edges, is a `KTree`. -/
lemma ktree_of {k : ℕ} {W : Finset V} {H : SimpleGraph V} (h : H.IsKTree k W) :
    KTree k W (Finset.univ.filter fun e => e ∈ H.edgeSet) := by
  induction h with
  | @base W hc =>
    have hE : (Finset.univ.filter fun e => e ∈ (SimpleGraph.fromRel fun a b => a ∈ W ∧ b ∈ W).edgeSet) =
        kclq W := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
          SimpleGraph.fromRel_adj, mk_mem_kclq]
        tauto
    convert KTree.base (k := k) hc using 1
    ext e
    rw [← hE]
    simp only [Finset.mem_filter]
  | @add W H v S hv _ hS hc hcl ih =>
    have hE : (Finset.univ.filter fun e => e ∈ (H ⊔ SimpleGraph.fromRel fun a b => a = v ∧ b ∈ S).edgeSet) =
        (Finset.univ.filter fun e => e ∈ H.edgeSet) ∪ kstar v S := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, SimpleGraph.mem_edgeSet,
          SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, mem_kstar]
        have hvt : ∀ t ∈ S, v ≠ t := fun t ht h' => hv (h' ▸ hS ht)
        constructor
        · rintro (h1 | ⟨-, ⟨h1, hb⟩ | ⟨h1, ha⟩⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨b, hb, by rw [h1]⟩
          · exact Or.inr ⟨a, ha, by rw [h1, Sym2.eq_swap]⟩
        · rintro (h1 | ⟨t, ht, he⟩)
          · exact Or.inl h1
          · right
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2]; exact ⟨hvt t ht, Or.inl ⟨rfl, ht⟩⟩
            · rw [← h1, ← h2]; exact ⟨(hvt t ht).symm, Or.inr ⟨rfl, ht⟩⟩
    convert KTree.add v S ih hv hS hc (fun a ha b hb hab => by simpa using hcl a ha b hb hab) using 1
    · exact Finset.cons_eq_insert _ _ _
    · ext e
      rw [← hE]
      simp only [Finset.mem_filter, Finset.mem_union]

section graph

variable (G : SimpleGraph V) {F : Finset (Sym2 V)} (hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet)
include hF

lemma gr_eq : gr F = G := by
  ext a b
  rw [gr_adj, hF, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj h⟩⟩

lemma pkt_of (hT : G.IsPartialKTree 3) : PKT 3 F := by
  classical
  obtain ⟨W, H, hK, hle⟩ := hT
  refine ⟨W, _, ktree_of hK, fun e he => ?_⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, SimpleGraph.edgeSet_mono hle ((hF e).mp he)⟩

lemma conn_of (hG : G.Connected) : Conn F := fun a _ b _ => by
  rw [gr_eq G hF]; exact hG.preconnected a b

lemma loopless_of : Loopless F := fun e he => G.not_isDiag_of_mem_edgeSet ((hF e).mp he)

lemma deg_of [DecidableRel G.Adj] (v : V) : deg F v = G.degree v := by
  rw [deg_eq_card_nb, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_nb, hF, SimpleGraph.mem_edgeSet, SimpleGraph.mem_neighborFinset]

end graph

end LeanAportes.GallaiTwoDegenerate

namespace HajosCycleConjecture

open SimpleGraph LeanAportes.GallaiTwoDegenerate

/-- **Theorem 3.5** of Botler, Sambinelli, Coelho and Lee: a connected Eulerian partial 3-tree on `n`
vertices has a decomposition into at most `⌊(n - 1)/2⌋` cycles. -/
theorem hajos_cycle_conjecture.variants.partial_three_tree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hE : ∀ v, Even (G.degree v)) (hT : IsPartialKTree 3 G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ (Fintype.card V - 1) / 2 := by
  classical
  set F : Finset (Sym2 V) := Finset.univ.filter fun e => e ∈ G.edgeSet with hFdef
  have hF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet := fun e => by simp [hFdef]
  have hev : EvenDeg F := fun v => by rw [deg_of G hF v]; exact Nat.even_iff.mp (hE v)
  rcases hajos_tw3 _ F rfl (loopless_of G hF) hev (pkt_of G hF hT) (conn_of G hF hG) with h0 | ⟨D, hD, hl⟩
  · refine ⟨∅, by simp, ⟨by simp, ?_⟩, by simp⟩
    ext e
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false,
      false_iff]
    intro he
    have := (hF e).mpr he
    rw [h0] at this; simp at this
  · obtain ⟨D', h1, h2, h3⟩ := cbridge G hF hD
    refine ⟨D', h1, h2, ?_⟩
    have := Finset.card_le_univ (vs F)
    omega

end HajosCycleConjecture

end
