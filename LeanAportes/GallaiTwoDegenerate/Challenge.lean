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

/-! The definitions are copied verbatim from google-deepmind/formal-conjectures (commit
6537f5643): `SimpleGraph.IsDecomposition` from
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean,
`SimpleGraph.neighborsWithin` and `SimpleGraph.IsDegenerate` from
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degeneracy.lean, and `Erdos583.IsPathSubgraph`
from FormalConjectures/ErdosProblems/583.lean. The three statements are new: they restrict
`erdos_583` to 2-degenerate graphs and state Theorem 1 and Corollary 1 of [AnBa23].

* [AnBa23] Anto, Nevil and Basavaraju, Manu, *Gallai's path decomposition for 2-degenerate graphs*.
  Discrete Math. Theor. Comput. Sci. 25:1 (2023), Paper No. 16. arXiv:2211.07159.
* [erdosproblems.com/583](https://www.erdosproblems.com/583) -/

namespace SimpleGraph

/--
`D` is a decomposition of `G` into edge-disjoint subgraphs: the edge sets of the members of `D`
are pairwise disjoint and their union is the edge set of `G`.
-/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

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
Gallai's conjecture holds for connected 2-degenerate graphs: such a graph on $n$ vertices can be
partitioned into at most $\lceil n/2\rceil$ edge-disjoint paths [AnBa23].
-/
theorem erdos_583.variants.two_degenerate {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (h2 : G.IsDegenerate 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  sorry

/--
Theorem 1 of [AnBa23]: a connected 2-degenerate graph on $n$ vertices that is not a triangle can be
partitioned into at most $\lfloor n/2\rfloor$ edge-disjoint paths.
-/
theorem erdos_583.variants.two_degenerate_floor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (h2 : G.IsDegenerate 2) (hT : ¬ (Fintype.card V = 3 ∧ G = ⊤)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  sorry

/--
Corollary 1 of [AnBa23]: a 2-degenerate graph on $n$ vertices none of whose connected components is
a triangle can be partitioned into at most $\lfloor n/2\rfloor$ edge-disjoint paths.
-/
theorem erdos_583.variants.two_degenerate_no_triangle_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h2 : G.IsDegenerate 2)
    (hT : ∀ C : G.ConnectedComponent,
      ¬ (C.supp.ncard = 3 ∧ ∀ u ∈ C.supp, ∀ w ∈ C.supp, u ≠ w → G.Adj u w)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  sorry

end Erdos583

end
