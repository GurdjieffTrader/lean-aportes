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

/-! The definitions `Finset.ContainsSubgraph`, `Hypergraph.extremalNumber`,
`Hypergraph.configurationExtremalNumber` and `Erdos1076.ex` and the statement
`Erdos1076.erdos_1076.variants.four` are copied verbatim from google-deepmind/formal-conjectures (commit
2413e93db), files FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean and
FormalConjectures/ErdosProblems/1076.lean, without the `@[category]` attribute.

* [BES73] W. G. Brown, P. Erdős and V. T. Sós, *Some extremal problems on r-graphs*, in New Directions
  in the Theory of Graphs (Proc. Third Ann Arbor Conf., 1971), Academic Press, New York, 1973,
  pp. 53--63.
-/

open Filter Asymptotics

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Some `m` vertices span at least `k` edges. -/
def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ k ≤ #{e ∈ H | e ⊆ S}

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding `e` edges on `v` vertices (not necessarily induced). -/
noncomputable def configurationExtremalNumber (n r v e : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsSubgraph v e

end Hypergraph

namespace Erdos1076

/--
$\mathrm{ex}_3(n,\mathcal{F}_k)$, where $\mathcal{F}_k$ is the family of all $3$-uniform
hypergraphs with $k$ vertices and $k-2$ edges: the maximum number of edges of a $3$-uniform
hypergraph on $n$ vertices in which no $k$ vertices span at least $k-2$ edges.
-/
noncomputable abbrev ex (n k : ℕ) : ℕ :=
  Hypergraph.configurationExtremalNumber n 3 k (k - 2)

/--
Brown, Erdős, and Sós [BES73] proved that $\mathrm{ex}_3(n,\mathcal{F}_4)\sim \frac{n^2}{6}$.
-/
theorem erdos_1076.variants.four :
    (fun n : ℕ ↦ (ex n 4 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 6 := by
  sorry

end Erdos1076

end
