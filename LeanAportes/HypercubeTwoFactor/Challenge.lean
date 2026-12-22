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

/-! `SimpleGraph.hypercube` is copied from google-deepmind/formal-conjectures (commit e67fd72ee),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean. Only the proof that adjacency
is symmetric is different: the original one, `by simp [eq_comm]`, leaves an auxiliary lemma with the
name of the module, which Comparator would read as a difference. The statement
`ruskey_savage.variants.two_factor` is copied verbatim from
FormalConjectures/Other/RuskeySavage.lean at the same commit, without the `@[category]` attribute.

* [Fi19] Fink, J. (2019). "Matchings extend into 2-factors in hypercubes." *Combinatorica* 39,
  pp. 77--84.
-/

namespace SimpleGraph

open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)).trans h
  loopless.irrefl _ := by simp

end SimpleGraph

open SimpleGraph

namespace RuskeySavage

/-- Every matching of $Q_n$, $n \ge 2$, extends to a $2$-factor, that is, a spanning subgraph
in which every vertex has degree $2$ [Fi19]. -/
theorem ruskey_savage.variants.two_factor (n : ℕ) (hn : 2 ≤ n) (M : (hypercube n).Subgraph)
    (hM : M.IsMatching) :
    ∃ F : (hypercube n).Subgraph, F.IsSpanning ∧ (∀ v, (F.neighborSet v).ncard = 2) ∧
      M.edgeSet ⊆ F.edgeSet := by
  sorry

end RuskeySavage
