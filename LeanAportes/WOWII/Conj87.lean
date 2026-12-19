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
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.InducedTreeNeighborhood
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
-- Not used here: it makes lake build these files one at a time, which bounds memory.
import LeanAportes.WOWII.Conj62

@[expose] public section

/-! WOWII 87 es falsa en el grafo de 9 vértices del docstring: b = 8 (quitar el vértice 4 deja el
bipartito {0,1,2,3} | {5,6,7,8}), λ(4) = 2 y el grado máximo del complemento es 4. -/

namespace Aportes.WOWII87

open SimpleGraph

/-- Cota superior de `indepNeighborsCard` por enumeración de los subconjuntos de la vecindad. -/
theorem lam_le {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) (k : ℕ)
    (h : ∀ S ∈ (Finset.univ.filter (G.Adj v)).powerset,
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) → S.card ≤ k) :
    indepNeighborsCard G v ≤ k := by
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_indepSet_finset_neighbors G v
  rw [← hS3]
  exact h S (Finset.mem_powerset.mpr fun x hx => by simpa using hS1 x hx)
    (fun a ha b hb hab => hS2 ha hb hab)

def E : List (ℕ × ℕ) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)]

def G : SimpleGraph (Fin 9) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem b_ge : (8 : ℝ) ≤ G.b := by
  unfold SimpleGraph.b
  rw [largestInducedBipartiteSubgraphSize_eq_computable]
  unfold computableLargestInducedBipartiteSubgraphSize
  have hm : ({0, 1, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)) ∈ (Finset.univ.powerset.filter fun s : Finset (Fin 9) =>
      ∃ c : Fin 9 → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      fun v => if v.val < 4 then 0 else 1, by decide +kernel⟩
  have hk : ({0, 1, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)).card = 8 := by decide +kernel
  have := Finset.le_sup (f := Finset.card) hm
  rw [hk] at this
  exact_mod_cast this

theorem lam4 : indepNeighborsCard G 4 ≤ 2 := lam_le G 4 2 (by decide +kernel)

theorem compl_max : Gᶜ.maxDegree ≤ 4 :=
  maxDegree_le_of_forall_degree_le Gᶜ 4 (by decide +kernel)

end Aportes.WOWII87

namespace WrittenOnTheWallII.GraphConjecture87

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 87](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \le 1 + \lambda_{\min}(G) + \Delta(\overline{G}),$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $\lambda_{\min}(G)$ is the
smallest $\lambda(v)$, where $\lambda(v)$ is the independence number of the subgraph induced by the
neighbours of $v$, and $\Delta(\overline{G})$ is the maximum degree of the complement. Equivalently,
every vertex $v$ satisfies the bound with $\lambda(v)$ in place of $\lambda_{\min}(G)$.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $04, 05, 06, 07, 08, 14, 15, 16,
18, 25, 26, 27, 28, 35, 36, 37, 38, 47, 48$. Here $b = 8$, $\lambda_{\min} = 2$ and
$\Delta(\overline{G}) = 4$, so the right side is $7$ at vertex $4$, where $\lambda(4) = 2$.
-/
theorem conjecture87 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ∀ v, G.b ≤ 1 + indepNeighborsCard G v + Gᶜ.maxDegree := open Aportes.WOWII87 SimpleGraph in by
  intro h
  have hb := h (Fin 9) G conexo 4
  have h1 := b_ge
  have h2 : (indepNeighborsCard G 4 : ℝ) ≤ 2 := by exact_mod_cast lam4
  have h3 : (Gᶜ.maxDegree : ℝ) ≤ 4 := by exact_mod_cast compl_max
  linarith

end WrittenOnTheWallII.GraphConjecture87
