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
FormalConjectures/ErdosProblems/583.lean. The two statements are new: they restrict `erdos_583` to
graphs of maximum degree at most 6 whose vertices of degree 6 are pairwise nonadjacent, and state
Theorem 3.2 of [CFL21] for connected graphs.

* [CFL21] Chu, Yanan; Fan, Genghua and Liu, Qinghai, *On Gallai's conjecture for graphs with maximum
  degree 6*. Discrete Math. 344(2) (2021), 112212. doi:10.1016/j.disc.2020.112212.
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

/--
Theorem 3.2 of [CFL21], for connected graphs: a connected graph on $n$ vertices with maximum degree
at most 6, whose vertices of degree 6 form an independent set, can be partitioned into at most
$\lfloor n/2\rfloor$ edge-disjoint paths, unless it is $K_3$, $K_5$ minus an edge or $K_5$.
-/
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
  sorry

/--
Gallai's conjecture holds for graphs of maximum degree at most 6 whose vertices of degree 6 form an
independent set: such a connected graph on $n$ vertices can be partitioned into at most
$\lceil n/2\rceil$ edge-disjoint paths [CFL21].
-/
theorem erdos_583.variants.max_degree_six {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree ≤ 6)
    (h6 : G.IsIndepSet {v | G.degree v = 6}) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  sorry

end Erdos583

end
