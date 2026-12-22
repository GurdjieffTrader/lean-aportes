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
`chudnovsky_seymour_sullivan.variants.fox_keevash_sudakov` are copied verbatim from
google-deepmind/formal-conjectures (commit e67fd72ee),
FormalConjectures/Other/ChudnovskySeymourSullivan.lean, without the `@[category]` attribute.

* [FKS10] J. Fox, P. Keevash and B. Sudakov, *Directed graphs without short cycles*, Combin. Probab.
  Comput. 19 (2010), pp. 285--301, arXiv:0809.4690. -/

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

/-- There is a constant $c$ such that $\beta(G) \le c\,\gamma(G)/r^2$ whenever every directed cycle
of $G$ has length at least $r \ge 4$ [FKS10]. -/
theorem chudnovsky_seymour_sullivan.variants.fox_keevash_sudakov :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type} [Fintype V] (G : Digraph V) (r : ℕ), 4 ≤ r →
      IsFree G (r - 1) → ∃ F : Finset (V × V),
        (F.card : ℝ) ≤ c * nonEdgeCount G / r ^ 2 ∧ IsAcyclic (deleteArcs G F) := by
  sorry

end ChudnovskySeymourSullivan

end
