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

/-! The definitions `SimpleGraph.IsDecomposition` and `Erdos583.IsPathSubgraph` are copied verbatim
from google-deepmind/formal-conjectures (commit 6537f5643), from
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean and
FormalConjectures/ErdosProblems/583.lean. `SimpleGraph.IsKTree`, `SimpleGraph.IsPartialKTree` and
the two statements are new: they restrict `erdos_583` to partial 3-trees and state Theorem 3.2 of
[BSCL20].

* [BSCL20] Botler, Fábio; Sambinelli, Maycon; Coelho, Rafael S. and Lee, Orlando, *Gallai's path
  decomposition conjecture for graphs with treewidth at most 3*. J. Graph Theory 93(3) (2020),
  328–349. doi:10.1002/jgt.22489. Preprint: arXiv:1706.04334.
* [erdosproblems.com/583](https://www.erdosproblems.com/583) -/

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

namespace Erdos583

/--
A subgraph `H` of `G` is a path subgraph if it is the subgraph traced out by a path in `G`,
i.e. a walk with no repeated vertices.
-/
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph

end Erdos583

namespace Erdos583

/--
Theorem 3.2 of [BSCL20]: a connected partial 3-tree on $n$ vertices can be partitioned into at most
$\lfloor n/2\rfloor$ edge-disjoint paths, unless it is a triangle or $K_5$ minus an edge.
-/
theorem erdos_583.variants.partial_three_tree_floor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hT : IsPartialKTree 3 G) :
    (∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2) ∨
    (Fintype.card V = 3 ∧ G = ⊤) ∨
    (Fintype.card V = 5 ∧ ∃ u v : V, u ≠ v ∧ G = (⊤ : SimpleGraph V).deleteEdges {s(u, v)}) := by
  sorry

/--
Gallai's conjecture holds for graphs of treewidth at most 3: a connected partial 3-tree on $n$
vertices can be partitioned into at most $\lceil n/2\rceil$ edge-disjoint paths [BSCL20].
-/
theorem erdos_583.variants.partial_three_tree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hT : IsPartialKTree 3 G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  sorry

end Erdos583

end
