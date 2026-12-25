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

public import Mathlib

@[expose] public section

/-! The definition `SimpleGraph.IsDecomposition` is copied verbatim from google-deepmind/formal-conjectures
(commit 6537f5643), FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean.
`SimpleGraph.IsKTree` and `SimpleGraph.IsPartialKTree` are copied verbatim from
`LeanAportes/GallaiTreewidthThree/Challenge.lean`. `HajosCycleConjecture.IsCycleSubgraph` and the statement
are new: the statement is Theorem 3.5 of [BSCL17], Hajós' cycle decomposition conjecture for partial
3-trees. Hajós' cycle decomposition conjecture is not in formal-conjectures (its `HajosConjecture` is
the colouring conjecture of 1961, a different statement).

* [BSCL17] Botler, Fábio; Sambinelli, Maycon; Coelho, Rafael S. and Lee, Orlando, *On Gallai's and
  Hajós' Conjectures for graphs with treewidth at most 3*. arXiv:1706.04334v1 (2017). -/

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

/--
Theorem 3.5 of [BSCL17]: a connected partial 3-tree on $n$ vertices in which every vertex has even
degree can be partitioned into at most $\lfloor (n-1)/2\rfloor$ edge-disjoint cycles. This is Hajós'
cycle decomposition conjecture for graphs of treewidth at most 3.
-/
theorem hajos_cycle_conjecture.variants.partial_three_tree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hE : ∀ v, Even (G.degree v)) (hT : IsPartialKTree 3 G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ (Fintype.card V - 1) / 2 := by
  sorry

end HajosCycleConjecture

end
