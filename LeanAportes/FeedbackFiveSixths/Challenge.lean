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

/-! The definitions `IsThreeFree`, `IsAcyclic`, `nonEdgeCount` and `deleteArcs` and the statements
`chudnovsky_seymour_sullivan.variants.dunkum_hamburger_por` and
`chudnovsky_seymour_sullivan.variants.chen_karson_liu_shen` are copied verbatim from
google-deepmind/formal-conjectures (commit c92e9b90b),
FormalConjectures/Other/ChudnovskySeymourSullivan.lean, without the `@[category]` attribute. Both statements
follow from the theorem `five_sixths`, which is written here: a search of the literature on 2026-12-23, which was not
exhaustive, found no earlier statement of its bound.

* [DHP11] M. Dunkum, P. Hamburger and A. Pór, *Destroying cycles in digraphs*, Combinatorica 31 (2011),
  pp. 55--66.
* [CKLS15] K. Chen, S. Karson, D. Liu and J. Shen, *On the Chudnovsky--Seymour--Sullivan conjecture on
  cycles in triangle-free digraphs*, Electron. J. Linear Algebra 28 (2015), arXiv:0909.2468. -/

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

/-- If $G$ is $3$-free, then $\beta(G) \le \frac{5}{6}\gamma(G)$: some set of at most
$\frac{5}{6}\gamma(G)$ arcs meets every directed cycle of `G`. -/
theorem five_sixths.{u} {V : Type u} [Fintype V] (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), 6 * F.card ≤ 5 * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

/-- If $G$ is $3$-free, then $\beta(G) \le 0.88\,\gamma(G)$ [DHP11]. -/
theorem chudnovsky_seymour_sullivan.variants.dunkum_hamburger_por {V : Type} [Fintype V]
    (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), (F.card : ℝ) ≤ 0.88 * nonEdgeCount G ∧
      IsAcyclic (deleteArcs G F) := by
  sorry

/-- If $G$ is $3$-free, then $\beta(G) \le 0.8616\,\gamma(G)$ [CKLS15]. -/
theorem chudnovsky_seymour_sullivan.variants.chen_karson_liu_shen {V : Type} [Fintype V]
    (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), (F.card : ℝ) ≤ 0.8616 * nonEdgeCount G ∧
      IsAcyclic (deleteArcs G F) := by
  sorry

end ChudnovskySeymourSullivan

end
