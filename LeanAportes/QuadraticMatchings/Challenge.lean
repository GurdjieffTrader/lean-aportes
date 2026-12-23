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

/-! `SimpleGraph.hypercube` is copied from google-deepmind/formal-conjectures (commit 92123779a),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean. Only the proof that adjacency
is symmetric is different: the original one, `by simp [eq_comm]`, leaves an auxiliary lemma with the
name of the module, which Comparator would read as a difference. The statement
`ruskey_savage.variants.quadratic` is copied verbatim from
FormalConjectures/Other/RuskeySavage.lean at the same commit, without the `@[category]` attribute.

* [DF19] Dvořák, T., Fink, J. (2019). "Gray codes extending quadratic matchings."
  *J. Graph Theory* 90, pp. 123--136.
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

/-- Every matching of $Q_n$, $n \ge 2$, with at most $n^2/16 + n/4$ edges extends to a
Hamiltonian cycle [DF19]. -/
theorem ruskey_savage.variants.quadratic (n : ℕ) (hn : 2 ≤ n) (M : (hypercube n).Subgraph)
    (hM : M.IsMatching) (hcard : 16 * M.edgeSet.ncard ≤ n ^ 2 + 4 * n) :
    ∃ (a : Fin n → Bool) (p : (hypercube n).Walk a a),
      p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet := by
  sorry

end RuskeySavage
