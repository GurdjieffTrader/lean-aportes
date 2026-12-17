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

/-!
# Challenge: the classical Ramsey numbers $R(3,3) = 6$, $R(3,4) = 9$, $R(3,5) = 14$ and $R(4,4) = 18$

The Ramsey number $R(k, l)$ is the least $n$ such that every red/blue colouring of the edges of
the complete graph on $n$ vertices contains a red $K_k$ or a blue $K_l$. A colouring is a simple
graph `C` on `Fin n` (the red edges) together with its complement `Cᶜ` (the blue edges).

The definitions `SimpleGraph.graphRamsey` and `SimpleGraph.classicalRamsey` are copied verbatim
from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`, and the four theorem
statements verbatim (with the local notation `R(k, l)` unfolded) from
`FormalConjectures/Wikipedia/RamseyNumbers.lean`, both in `google-deepmind/formal-conjectures`
at commit `6537f5643b8b94e62f8688947a98c5509bf5a458` (The Formal Conjectures Authors,
Apache-2.0). Both values are due to Greenwood and Gleason (1955).
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace RamseyNumbers

/-- $R(3,3) = 6$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_three_three : SimpleGraph.classicalRamsey 3 3 = 6 := by
  sorry

/-- $R(3,4) = 9$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_three_four : SimpleGraph.classicalRamsey 3 4 = 9 := by
  sorry

/-- $R(3,5) = 14$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_three_five : SimpleGraph.classicalRamsey 3 5 = 14 := by
  sorry

/-- $R(4,4) = 18$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_four_four : SimpleGraph.classicalRamsey 4 4 = 18 := by
  sorry

end RamseyNumbers
