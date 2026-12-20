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

/-! The definition `SimpleGraph.IsKConnected` and the statement
`thomassen_line_graph_conjecture.variants.seven_connected` are copied verbatim from
google-deepmind/formal-conjectures (commit eba4bb653),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean and
FormalConjectures/Other/ThomassenLineGraphConjecture.lean, without the `@[category]` attribute.

* [Zh91] S. Zhan, *On hamiltonian line graphs and connectivity*, Discrete Math. 89 (1991),
  pp. 89--95. -/

namespace SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices.

Mathlib has `SimpleGraph.IsEdgeConnected`, but it has no vertex connectivity. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

end SimpleGraph

open SimpleGraph

namespace ThomassenLineGraphConjecture

/-- Every $7$-connected line graph is Hamiltonian [Zh91]. -/
theorem thomassen_line_graph_conjecture.variants.seven_connected :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsKConnected G.lineGraph 7 → G.lineGraph.IsHamiltonian := by
  sorry

end ThomassenLineGraphConjecture

end
