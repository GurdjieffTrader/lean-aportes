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
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated

@[expose] public section

/-! WOWII 21 es falsa: el contraejemplo de 10 vértices del propio docstring de formal-conjectures.
b(G) = 7, la periferia es {1, 3, 5} y la distancia media desde ella es 95/27, así que la cota pide 8. -/

namespace Aportes.WOWII21

open SimpleGraph

abbrev G : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet {s(0, 4), s(0, 7), s(0, 9), s(1, 5), s(1, 8), s(2, 6), s(2, 8), s(3, 7),
    s(4, 7), s(4, 9), s(5, 8), s(6, 9), s(7, 9)}

abbrev K : Finset (Fin 10) := {0, 4, 7, 9}
abbrev T : Finset (Fin 10) := {1, 5, 8}
abbrev R : Finset (Fin 10) := {2, 3, 6}
abbrev tris : Finset (Finset (Fin 10)) := {{0, 4, 7}, {0, 4, 9}, {0, 7, 9}, {4, 7, 9}, {1, 5, 8}}

theorem conexo : G.Connected := by decide

/-- Sin los cinco triángulos caben a lo más 2 vértices de la K4 {0,4,7,9}, 2 de {1,5,8} y 3 más. -/
theorem sin_triangulos (s : Finset (Fin 10)) (h : ∀ t ∈ tris, ¬ t ⊆ s) : s.card ≤ 7 := by
  have hK : ∀ x ∈ K.powerset, (∀ t ∈ tris, ¬ t ⊆ x) → x.card ≤ 2 := by decide +kernel
  have hT : ∀ x ∈ T.powerset, (∀ t ∈ tris, ¬ t ⊆ x) → x.card ≤ 2 := by decide +kernel
  have hs : ∀ t ∈ tris, ∀ y, y ⊆ s → ¬ t ⊆ y := fun t ht y hy hty => h t ht (hty.trans hy)
  have h1 := hK (s ∩ K) (Finset.mem_powerset.mpr Finset.inter_subset_right)
    (hs · · _ Finset.inter_subset_left)
  have h2 := hT (s ∩ T) (Finset.mem_powerset.mpr Finset.inter_subset_right)
    (hs · · _ Finset.inter_subset_left)
  have h3 : (s ∩ R).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have cub : ∀ x : Fin 10, x ∈ K ∨ x ∈ T ∨ x ∈ R := by decide
  calc s.card ≤ ((s ∩ K) ∪ (s ∩ T) ∪ (s ∩ R)).card := by
        apply Finset.card_le_card
        intro x hx
        rcases cub x with hx' | hx' | hx' <;> simp [hx, hx']
    _ ≤ (s ∩ K).card + (s ∩ T).card + (s ∩ R).card :=
        (Finset.card_union_le _ _).trans (by have := Finset.card_union_le (s ∩ K) (s ∩ T); omega)
    _ ≤ 7 := by omega

theorem bipartito_le : G.largestInducedBipartiteSubgraphSize ≤ 7 := by
  refine csSup_le' fun n ⟨s, hs, hn⟩ => hn ▸ sin_triangulos s ?_
  obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G s).mp hs
  have fin2 : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
  have tri : ∀ a b d : Fin 10, G.Adj a b → G.Adj b d → G.Adj a d → a ∈ s → b ∈ s → d ∈ s → False :=
    fun a b d hab hbd had ha hb hd => fin2 _ _ _ (hc a ha b hb hab) (hc b hb d hd hbd) (hc a ha d hd had)
  intro t ht hts
  simp only [tris, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hts <;>
    exact tri _ _ _ (by decide) (by decide) (by decide) hts.1 hts.2.1 hts.2.2

theorem diametro : computable_ediam G = 6 := by decide +kernel

open scoped Classical in
theorem periferia :
    (Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices) = {1, 3, 5} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxEccentricityVertices, Set.mem_ofPred_eq,
    eccent_eq_computable G conexo, ediam_eq_computable G conexo, diametro, Nat.cast_inj]
  revert v; decide +kernel

end Aportes.WOWII21

namespace WrittenOnTheWallII.GraphConjecture21

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 21](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $B$ is the periphery (the
vertices of largest eccentricity) and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the
positive distances $d(b, v)$ over ordered pairs with $b \in B$. The register writes the bound as
$b(G) \ge b(G) \ge \lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \rceil$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}7$,
$0\text{-}9$, $1\text{-}5$, $1\text{-}8$, $2\text{-}6$, $2\text{-}8$, $3\text{-}7$, $4\text{-}7$,
$4\text{-}9$, $5\text{-}8$, $6\text{-}9$ and $7\text{-}9$. Here $b = 7$, $B = \{1, 3, 5\}$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 95/27$, so the right side is $8$.
-/
theorem conjecture21 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * avgB⌉ ≤ (G.largestInducedBipartiteSubgraphSize : ℤ) := open Aportes.WOWII21 SimpleGraph in by
  intro h
  have hb := h (Fin 10) G conexo
  simp only at hb
  rw [periferia] at hb
  simp only [dist_eq_computable] at hb
  have hcard : (((({1, 3, 5} : Finset (Fin 10)) ×ˢ Finset.univ).filter
      fun p => 0 < computable_dist G p.1 p.2)).card = 27 := by decide +kernel
  have hsum : (∑ p ∈ (({1, 3, 5} : Finset (Fin 10)) ×ˢ Finset.univ).filter
      (fun p => 0 < computable_dist G p.1 p.2), (computable_dist G p.1 p.2 : ℕ)) = 95 := by
    decide +kernel
  rw [hcard, ← Nat.cast_sum, hsum] at hb
  have h7 := hb.trans (show (G.largestInducedBipartiteSubgraphSize : ℤ) ≤ 7 by exact_mod_cast bipartito_le)
  rw [Int.ceil_le] at h7
  norm_num at h7

end WrittenOnTheWallII.GraphConjecture21
