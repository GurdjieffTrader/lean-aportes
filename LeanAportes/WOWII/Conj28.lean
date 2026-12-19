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
import LeanAportes.WOWII.Conj26

@[expose] public section

/-! WOWII 28 es falsa en el grafo de 8 vértices del docstring: todo conjunto de 5 vértices contiene
uno de sus 10 triángulos, así que b = 4; los de grado mínimo 3 son {4,5}, a distancia 3, y los de grado
máximo 5 son {6,7}, a distancia 2, así que la cota pide 3 + 2^(1/4) > 4. -/

namespace Aportes.WOWII28

open SimpleGraph

def E : List (ℕ × ℕ) := [(0, 2), (0, 4), (0, 6), (0, 7), (1, 3), (1, 5), (1, 6), (1, 7), (2, 4), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7)]

def G : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

abbrev tris : Finset (Finset (Fin 8)) := {{0, 2, 4}, {0, 2, 6}, {0, 2, 7}, {0, 4, 6}, {1, 3, 5},
  {1, 3, 6}, {1, 3, 7}, {1, 5, 7}, {2, 4, 6}, {3, 5, 7}}

theorem sin_triangulos : ∀ s : Finset (Fin 8), (∀ t ∈ tris, ¬ t ⊆ s) → s.card ≤ 4 := by
  decide +kernel

theorem bipartito_le : G.largestInducedBipartiteSubgraphSize ≤ 4 := by
  refine csSup_le' fun n ⟨s, hs, hn⟩ => hn ▸ sin_triangulos s ?_
  obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G s).mp hs
  have fin2 : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
  have tri : ∀ a b d : Fin 8, G.Adj a b → G.Adj b d → G.Adj a d → a ∈ s → b ∈ s → d ∈ s → False :=
    fun a b d hab hbd had ha hb hd => fin2 _ _ _ (hc a ha b hb hab) (hc b hb d hd hbd) (hc a ha d hd had)
  intro t ht hts
  simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hts <;>
    exact tri _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) hts.1 hts.2.1 hts.2.2

theorem grado_min : G.minDegree = 3 :=
  le_antisymm ((minDegree_le_degree G 4).trans_eq (by decide +kernel))
    (le_minDegree_of_forall_le_degree G 3 (by decide +kernel))

theorem grado_max : G.maxDegree = 5 :=
  le_antisymm (maxDegree_le_of_forall_degree_le G 5 (by decide +kernel))
    ((show 5 = G.degree 6 by decide +kernel).trans_le (degree_le_maxDegree G 6))

theorem claveA : ∀ u v : Fin 8, G.degree u = 3 → G.degree v = 3 → u ≠ v →
    3 ≤ computable_dist G u v := by decide +kernel

theorem claveM : ∀ u v : Fin 8, G.degree u = 5 → G.degree v = 5 → u ≠ v →
    2 ≤ computable_dist G u v := by decide +kernel

end Aportes.WOWII28

namespace WrittenOnTheWallII.GraphConjecture28

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 28](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \mathrm{dist}_{\min}(A) + \mathrm{dist}_{\min}(M)^{1/4},$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $A$ and $M$ are the sets of
vertices of minimum and maximum degree, and $\mathrm{dist}_{\min}(X)$ is the smallest distance
between two distinct vertices of $X$ ($0$ if $X$ has fewer than two vertices).

The claim is false. Take the vertices $0, \dots, 7$ and the edges $02, 04, 06, 07, 13, 15, 16, 17,
24, 26, 27, 35, 36, 37, 46, 57$. Here $b = 4$, $A = \{4, 5\}$ at distance $3$ and $M = \{6, 7\}$ at
distance $2$, so the right side is $3 + 2^{1/4} > 4$.
-/
theorem conjecture28 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let dA := sInf {d | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.dist u v = d}
      let dM := sInf {d | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.dist u v = d}
      (dA : ℝ) + (dM : ℝ) ^ (1 / 4 : ℝ) ≤ G.b := open Aportes.WOWII28 SimpleGraph in by
  intro h
  have hb := h (Fin 8) G conexo
  simp only [grado_min, grado_max] at hb
  set dA := sInf {d | ∃ u ∈ Finset.univ.filter (fun v => G.degree v = 3), ∃ v ∈ Finset.univ.filter
    (fun v => G.degree v = 3), u ≠ v ∧ G.dist u v = d} with hdA
  set dM := sInf {d | ∃ u ∈ Finset.univ.filter (fun v => G.degree v = 5), ∃ v ∈ Finset.univ.filter
    (fun v => G.degree v = 5), u ≠ v ∧ G.dist u v = d} with hdM
  have hA : 3 ≤ dA := le_csInf ⟨_, 4, by simp; decide +kernel, 5, by simp; decide +kernel,
      by decide, rfl⟩ fun d ⟨u, hu, v, hv, huv, hd⟩ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [← hd, dist_eq_computable]; exact claveA u v hu hv huv
  have hM : 2 ≤ dM := le_csInf ⟨_, 6, by simp; decide +kernel, 7, by simp; decide +kernel,
      by decide, rfl⟩ fun d ⟨u, hu, v, hv, huv, hd⟩ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [← hd, dist_eq_computable]; exact claveM u v hu hv huv
  have hb4 : G.b ≤ 4 := by unfold SimpleGraph.b; exact_mod_cast bipartito_le
  have hA' : (3 : ℝ) ≤ dA := by exact_mod_cast hA
  have hM' : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (dM : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hM) (by norm_num)
  have h1 : (1 : ℝ) < 2 ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

end WrittenOnTheWallII.GraphConjecture28
