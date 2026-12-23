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

/-! The definitions `IsFree`, `IsAcyclic`, `nonEdgeCount` and `deleteArcs` and the statement
`chudnovsky_seymour_sullivan.variants.liang_xu` are copied verbatim from
google-deepmind/formal-conjectures (commit c92e9b90b),
FormalConjectures/Other/ChudnovskySeymourSullivan.lean, without the `@[category]` attribute. The theorems
`two_sevenths`, `three_thirteenths` and `four_twentyfifths` are written here: a search of the literature on
2026-12-23, which was not exhaustive, found no earlier statement of their bounds.

* [LX13] H. Liang and J.-M. Xu, *Minimum feedback arc set of m-free digraphs*, Inform. Process. Lett. 113
  (2013), pp. 260--264, arXiv:1204.4516. -/

namespace ChudnovskySeymourSullivan

variable {V : Type*}

/-- `G` is $m$-free: there is no closed directed walk $p_0 \to \dots \to p_n \to p_0$ of length
$n + 1 \le m$. -/
def IsFree (G : Digraph V) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin (n + 1) → V), n < m → (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) →
    ¬ G.Adj (p (Fin.last n)) (p 0)

/-- `G` has no directed cycle. -/
def IsAcyclic (G : Digraph V) : Prop := ∀ v, ¬ Relation.TransGen G.Adj v v

/-- $\gamma(G)$: the number of unordered pairs of distinct vertices joined by no arc of `G`. -/
noncomputable def nonEdgeCount (G : Digraph V) : ℕ :=
  (G.toSimpleGraphInclusiveᶜ).edgeSet.ncard

/-- `G` with the arcs in `F` deleted. -/
def deleteArcs (G : Digraph V) (F : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ F

/-- If $G$ is $4$-free, then $\beta(G) \le \frac{2}{7}\gamma(G)$: some set of at most
$\frac{2}{7}\gamma(G)$ arcs meets every directed cycle of `G`. -/
theorem two_sevenths.{u} {V : Type u} [Fintype V] (G : Digraph V) (hG : IsFree G 4) :
    ∃ F : Finset (V × V), 7 * F.card ≤ 2 * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

/-- If $G$ is $5$-free, then $\beta(G) \le \frac{3}{13}\gamma(G)$. -/
theorem three_thirteenths.{u} {V : Type u} [Fintype V] (G : Digraph V) (hG : IsFree G 5) :
    ∃ F : Finset (V × V), 13 * F.card ≤ 3 * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

/-- If $G$ is $6$-free, then $\beta(G) \le \frac{4}{25}\gamma(G)$. -/
theorem four_twentyfifths.{u} {V : Type u} [Fintype V] (G : Digraph V) (hG : IsFree G 6) :
    ∃ F : Finset (V × V), 25 * F.card ≤ 4 * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

/-- If $G$ is $m$-free with $m \ge 4$, then $\beta(G) \le \gamma(G)/(m-2)$ [LX13, Theorem 1.4].
Here $m = k + 4$. -/
theorem chudnovsky_seymour_sullivan.variants.liang_xu {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (hG : IsFree G (k + 4)) :
    ∃ F : Finset (V × V), (k + 2) * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

end ChudnovskySeymourSullivan

end
