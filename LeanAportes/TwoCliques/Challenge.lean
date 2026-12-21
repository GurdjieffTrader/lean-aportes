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

/-! The definitions `IsThreeFree`, `IsAcyclic`, `nonEdgeCount` and `deleteArcs` and the statement
`chudnovsky_seymour_sullivan.variants.two_cliques` are copied verbatim from
google-deepmind/formal-conjectures (commit f4da7a28d),
FormalConjectures/Other/ChudnovskySeymourSullivan.lean, without the `@[category]` attribute.

* [CSS08] M. Chudnovsky, P. Seymour and B. Sullivan, *Cycles in dense digraphs*, Combinatorica 28
  (2008), pp. 1--18, arXiv:math/0702147. -/

namespace ChudnovskySeymourSullivan

variable {V : Type*}

/-- `G` is $3$-free: it has no directed cycle of length at most $3$, that is, no loop, no digon
and no directed triangle. -/
def IsThreeFree (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, G.Adj u v → ¬ G.Adj v u) ∧
    ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj w u

/-- `G` has no directed cycle. -/
def IsAcyclic (G : Digraph V) : Prop := ∀ v, ¬ Relation.TransGen G.Adj v v

/-- $\gamma(G)$: the number of unordered pairs of distinct vertices joined by no arc of `G`. -/
noncomputable def nonEdgeCount (G : Digraph V) : ℕ :=
  (G.toSimpleGraphInclusiveᶜ).edgeSet.ncard

/-- `G` with the arcs in `F` deleted. -/
def deleteArcs (G : Digraph V) (F : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ F

/-- The conjecture holds when the vertex set is the union of two sets $M$ and $M^c$ in which every
two distinct vertices are joined by an arc [CSS08, 3.1]. -/
theorem chudnovsky_seymour_sullivan.variants.two_cliques {V : Type} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) (M : Set V) (hM : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → G.Adj u v ∨ G.Adj v u)
    (hMc : ∀ u ∉ M, ∀ v ∉ M, u ≠ v → G.Adj u v ∨ G.Adj v u) :
    ∃ F : Finset (V × V), 2 * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

end ChudnovskySeymourSullivan

end
