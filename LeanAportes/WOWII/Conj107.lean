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
import LeanAportes.WOWII.Conj105

@[expose] public section

/-! WOWII 107 es falsa en el grafo de 10 vértices del docstring: α = 6, todo vértice tiene 5
vértices a distancia par y la distancia media desde la periferia es 144/72 = 2, así que la cota da 5. -/

namespace Aportes.WOWII107

open SimpleGraph

def E : List (ℕ × ℕ) := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9), (6, 7), (6, 8), (6, 9)]

def G : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem alfa_ge : 6 ≤ G.indepNum := by
  have H : ∀ u ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 10)), ∀ v ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 10)), u ≠ v → ¬ G.Adj u v := by
    decide +kernel
  have hk : ({0, 1, 2, 3, 4, 5} : Finset (Fin 10)).card = 6 := by decide +kernel
  exact hk ▸ IsIndepSet.card_le_indepNum fun a ha b hb hab => H a ha b hb hab

theorem diametro : computable_ediam G = 3 := by decide +kernel

open scoped Classical in
theorem periferia :
    (Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices) = {0, 1, 2, 3, 4, 5, 7, 8} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxEccentricityVertices, Set.mem_ofPred_eq,
    eccent_eq_computable G conexo, ediam_eq_computable G conexo, diametro, Nat.cast_inj]
  revert v; decide +kernel

theorem par : Finset.univ.sup (fun v => G.distEven v) ≤ 5 := by
  refine Finset.sup_le fun v _ => ?_
  simp only [distEven, dist_eq_computable]
  revert v; decide +kernel

end Aportes.WOWII107

namespace WrittenOnTheWallII.GraphConjecture107

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 107](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \max_v \mathrm{dist}_{\mathrm{even}}(v) \cdot
\left\lceil \tfrac{1}{2} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $\alpha(G)$ is the independence number, $\mathrm{dist}_{\mathrm{even}}(v)$ is the number of
vertices at even distance from $v$ (including $v$), $B$ is the periphery (the vertices of largest
eccentricity) and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances
$d(b, v)$ over ordered pairs with $b \in B$. The statement assumes two vertices, since $K_1$ gives
$1 \le 0$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}6$, $1\text{-}6$,
$2\text{-}7$, $2\text{-}8$, $2\text{-}9$, $3\text{-}7$, $3\text{-}8$, $3\text{-}9$, $4\text{-}7$,
$4\text{-}8$, $4\text{-}9$, $5\text{-}9$, $6\text{-}7$, $6\text{-}8$ and $6\text{-}9$. Here
$\alpha = 6$, $\max_v \mathrm{dist}_{\mathrm{even}}(v) = 5$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 2$, so the right side is $5$.
-/
theorem conjecture107 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) ≤ Finset.univ.sup (fun v => G.distEven v) * ⌈avgB / 2⌉ := open Aportes.WOWII107 SimpleGraph in by
  intro h
  have hb := h (Fin 10) G conexo
  simp only at hb
  rw [periferia] at hb
  simp only [dist_eq_computable] at hb
  have hcard : (((({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) ×ˢ Finset.univ).filter
      fun p => 0 < computable_dist G p.1 p.2)).card = 72 := by decide +kernel
  have hsum : (∑ p ∈ (({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 10)) ×ˢ Finset.univ).filter
      (fun p => 0 < computable_dist G p.1 p.2), (computable_dist G p.1 p.2 : ℕ)) = 144 := by
    decide +kernel
  rw [hcard, ← Nat.cast_sum, hsum] at hb
  have hc : ⌈((144 : ℕ) : ℝ) / ((72 : ℕ) : ℝ) / 2⌉ = 1 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [hc] at hb
  have h1 := alfa_ge
  have h2 := par
  omega

end WrittenOnTheWallII.GraphConjecture107
