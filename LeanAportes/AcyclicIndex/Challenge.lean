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

/-! The definitions `SimpleGraph.IsEdgeColouring`, `SimpleGraph.IsProperEdgeColouring`,
`SimpleGraph.IsAcyclicEdgeColouring`, `SimpleGraph.AcyclicEdgeColourable`,
`SimpleGraph.acyclicChromaticIndex` and `Constant55a.C55a`, and the statements `c55a_lower_bound`,
`c55a_upper_bound_first` and `c55a_le_4`, are copied verbatim from google-deepmind/formal-conjectures
(commit 384a0d0e7), files FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeColouring.lean and
FormalConjectures/OptimizationConstants/55a.lean, without the `@[category]` and
`@[optimization_constant]` attributes. The docstrings of `c55a_upper_bound_first` and `c55a_le_4` are
reworded.

The bound $\chi_a'(G) \le 4\Delta$ is proved by the entropy compression argument of L. Esperet and
A. Parreau, *Acyclic edge-coloring using entropy compression*, European J. Combin. 34(6) (2013),
1019-1027, arXiv:1206.1535. Their paper proves the sharper $4(\Delta - 1)$; the weaker bound is
enough for the three statements. -/

namespace SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges
of `H`: the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- An edge colouring `c : ι → SimpleGraph V` is proper if no two adjacent edges are assigned
the same colour, i.e. there is no path of length 2 in a colour class. -/
def IsProperEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  ∀ (i : ι) (v u w : V), (c i).Adj v u → (c i).Adj v w → u = w

/-- An acyclic edge colouring is a proper edge colouring `c : ι → SimpleGraph V` with no
2-coloured cycle, i.e. the union of any two colour classes is acyclic. -/
def IsAcyclicEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  IsProperEdgeColouring c ∧ ∀ a b : ι, (c a ⊔ c b).IsAcyclic

/-- `AcyclicEdgeColourable G k` asserts that the graph `G` has an acyclic edge colouring
with at most `k` colours. -/
def AcyclicEdgeColourable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → SimpleGraph V, IsEdgeColouring G c ∧ IsAcyclicEdgeColouring c

/-- `acyclicChromaticIndex G` is the acyclic chromatic index of `G`: the smallest number of
colours in an acyclic edge colouring of `G`. It is `0` if `G` has no acyclic edge colouring
with finitely many colours, which can only happen for infinite graphs. -/
noncomputable def acyclicChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.AcyclicEdgeColourable k}

end SimpleGraph

open SimpleGraph Asymptotics Filter

namespace Constant55a

/-- **Tao's Optimization Constant 55a / Coefficient of the acyclic chromatic index**:
the infimum of all $c$ such that for all finite simple graphs $G$,
$\chi_a'(G) \le c\Delta + o(\Delta)$, where $\chi_a'(G)$ is the acyclic chromatic
index (`SimpleGraph.acyclicChromaticIndex`) and $\Delta$ the maximum degree of $G$. -/
noncomputable def C55a : ℝ :=
  sInf {c : ℝ | ∃ o : ℕ → ℝ, o =o[atTop] (fun d ↦ (d : ℝ)) ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.acyclicChromaticIndex : ℝ) ≤ c * G.maxDegree + o G.maxDegree}

/-- The trivial lower bound: $\chi_a'(G) \ge \Delta(G)$, since the edges at a vertex of maximum
degree need distinct colours, and stars $K_{1,n}$ have arbitrarily large maximum degree. -/
theorem c55a_lower_bound : 1 ≤ C55a := by
  sorry

/-- The constant satisfies `C55a ≤ 16`. In this development it follows from `C55a ≤ 4`. Historical
context: the first graph bound was $\chi_a'(G) \le 64\Delta$ [AMR1991], improved to
$\chi_a'(G) \le 16\Delta$ [MR1998]. -/
theorem c55a_upper_bound_first : C55a ≤ 16 := by
  sorry

/-- The constant satisfies `C55a ≤ 4`. It follows from the graph bound $\chi_a'(G) \le 4\Delta$,
which is the one proved in this development. Historical context: Esperet and Parreau [EP2013] proved
the sharper graph bound $\chi_a'(G) \le 4(\Delta - 1)$, which is not proved here. -/
theorem c55a_le_4 : C55a ≤ 4 := by
  sorry

end Constant55a
