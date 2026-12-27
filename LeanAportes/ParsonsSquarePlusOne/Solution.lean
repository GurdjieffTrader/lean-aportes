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

public import LeanAportes.ParsonsSquarePlusOne.Bounds

@[expose] public section

/-! Parsons: `R(C₄, K_{1,q²+1}) = q² + q + 2` for `q = 1` and for every prime power `q`. The
upper bound holds for every `q ≥ 1` (`ParsonsSqSucc.upper`); the lower bound is the polarity
graph of the projective plane over the field with `q` elements (`ParsonsSqSucc.lower`).

The definition `SimpleGraph.graphRamsey` is copied verbatim from google-deepmind/formal-conjectures
(commit d3dbc6f0a), FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean, and the
statement `erdos_552.variants.parsons_prime_power_sq_succ` from the same commit,
FormalConjectures/ErdosProblems/552.lean, without the `@[category]` attribute.

* T. D. Parsons, *Ramsey graphs and block designs. I*, Trans. Amer. Math. Soc. 209 (1975),
  33-44. -/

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

end SimpleGraph

namespace Erdos552

/--
Parsons [Pa75, Theorem 1] proved that $R(C_4, S_{q^2 + 1}) = q^2 + q + 2$ when $q = 1$ or $q$ is
a prime power. The paper omits the details of the upper bound for $q = 5$.
-/
theorem erdos_552.variants.parsons_prime_power_sq_succ (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))) = q ^ 2 + q + 2 := by
  have hq1 : 1 ≤ q := by
    rcases hq with rfl | hq
    · exact le_rfl
    · exact hq.one_lt.le
  have hmem := ParsonsSqSucc.upper q hq1
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  intro m hm
  by_contra hlt
  obtain ⟨C, hC4, hCs⟩ := ParsonsSqSucc.lower q hq m (by omega)
  rcases hm C with h | h
  · exact hC4 h
  · exact hCs h

end Erdos552
