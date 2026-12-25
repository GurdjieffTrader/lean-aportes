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
FormalConjectures/ErdosProblems/583.lean. `Erdos583.IsBlockGraph` and the two statements are new:
they restrict `erdos_583` to block graphs and state Theorem 2.4 of [ChWu25].

* [ChWu25] Chen, Xiaohong and Wu, Baoyindureng, *Gallai's path decomposition conjecture for block
  graphs*. AIMS Mathematics 10(1) (2025), 1438–1447. doi:10.3934/math.2025066.
* [erdosproblems.com/583](https://www.erdosproblems.com/583) -/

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

/-- Any two vertices of a cycle of `G` are adjacent. For a connected graph this says that `G` is a
block graph, every block (maximal 2-connected subgraph) being a clique: a cycle lies inside one
block, and by Whitney's theorem any two vertices of a block with at least three vertices lie on a
common cycle. -/
def IsBlockGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∀ v ∈ c.support, ∀ w ∈ c.support, v ≠ w → G.Adj v w

end Erdos583

namespace Erdos583

/--
Gallai's conjecture holds for block graphs: a connected block graph on $n$ vertices can be
partitioned into at most $\lceil n/2\rceil$ edge-disjoint paths [ChWu25].
-/
theorem erdos_583.variants.block_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hB : IsBlockGraph G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  sorry

/--
Theorem 2.4 of [ChWu25]: a non-complete block graph on $n$ vertices can be partitioned into at most
$\lfloor n/2\rfloor$ edge-disjoint paths.
-/
theorem erdos_583.variants.block_graph_noncomplete {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hB : IsBlockGraph G) (hK : G ≠ ⊤) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  sorry

end Erdos583

end
