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
import LeanAportes.WOWII.Conj104

@[expose] public section

/-! WOWII 105 es falsa en el grafo del docstring: dos vértices adyacentes 0 y 1, cinco hojas en
cada uno y seis vecinos comunes (18 vértices). α = 16, γ ≤ 2 por {0, 1}, y un árbol inducido tiene a lo
más 12 vértices: con 0 y 1 no entra ningún vecino común (triángulo); con uno solo de ellos no entran
las hojas del otro, que quedarían aisladas; sin ninguno no hay aristas. Como 12√2 < 17, el lado
derecho es menor que 16. -/

namespace Aportes.WOWII105

open SimpleGraph

/-- Un ciclo de `G` (dado como inyección de `cycleGraph (k + 3)`) con sus vértices en `s` impide
que `G[s]` sea acíclico. -/
theorem no_aciclico {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) {k : ℕ}
    (g : Fin (k + 3) → α) (hinj : ∀ i j, g i = g j → i = j)
    (hadj : ∀ i j : Fin (k + 3), i - j = 1 ∨ j - i = 1 → G.Adj (g i) (g j))
    (s : Finset α) (hs : ∀ i, g i ∈ s) : ¬ (G.induce (s : Set α)).IsAcyclic := by
  intro h
  let f : cycleGraph (k + 3) →g G.induce (s : Set α) :=
    ⟨fun i => ⟨g i, hs i⟩, fun {i j} hij => by
      simpa [SimpleGraph.induce_adj] using hadj i j ((cycleGraph_adj (n := k + 1)).mp hij)⟩
  have hf : Function.Injective f := fun i j hij => hinj i j (congrArg Subtype.val hij)
  exact SimpleGraph.IsAcyclic.comap f hf h (cycleGraph.cycle k) cycleGraph.isCycle_cycle

/-- La misma cota con el ciclo dado como lista de vértices: sin `![...]`, que el núcleo evalúa con
recursión profunda. -/
theorem no_aciclico_lista {α : Type} [Fintype α] [DecidableEq α] [Inhabited α] (G : SimpleGraph α)
    {k : ℕ} (c : List α)
    (h : c.length = k + 3 ∧ (∀ i j : Fin (k + 3), c.getD i default = c.getD j default → i = j) ∧
      ∀ i j : Fin (k + 3), i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default))
    (s : Finset α) (hs : ∀ x ∈ c, x ∈ s) : ¬ (G.induce (s : Set α)).IsAcyclic :=
  no_aciclico G (fun i => c.getD i default) h.2.1 h.2.2 s fun i => hs _ (by
    have hi := i.isLt
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _)

/-- Un vértice solo induce un árbol. -/
theorem arbol_unit {α : Type} [DecidableEq α] (G : SimpleGraph α) (x : α) :
    (G.induce (({x} : Finset α) : Set α)).IsTree := by
  have hs : (({x} : Finset α) : Set α) = {x} := by simp
  rw [hs]
  have : Nonempty ↥({x} : Set α) := ⟨⟨x, by simp⟩⟩
  have : Subsingleton ↥({x} : Set α) := ⟨fun a b => Subtype.ext
    ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
  exact SimpleGraph.IsTree.of_subsingleton

def E : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17)]

def G : SimpleGraph (Fin 18) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem alfa_ge : 16 ≤ G.indepNum := by
  have H : ∀ u ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset (Fin 18)), ∀ v ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset (Fin 18)), u ≠ v → ¬ G.Adj u v := by
    decide +kernel
  have hk : ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset (Fin 18)).card = 16 := by decide +kernel
  exact hk ▸ IsIndepSet.card_le_indepNum fun a ha b hb hab => H a ha b hb hab

theorem dom_le : G.dominationNumber ≤ 2 := by
  have hd : ∀ v, v ∈ ({0, 1} : Finset (Fin 18)) ∨ ∃ w ∈ ({0, 1} : Finset (Fin 18)), G.Adj v w := by
    decide +kernel
  exact SimpleGraph.dominationNumber_le_of_isDominating G {0, 1}
    (fun v => by simpa only [Finset.mem_coe] using hd v)

/-- En un subgrafo inducido conexo, un vértice con otro vértice al lado tiene un vecino dentro. -/
theorem vecino {α : Type} {G : SimpleGraph α} {s : Set α} (hc : (G.induce s).Connected) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : ∃ z ∈ s, G.Adj x z := by
  obtain ⟨p⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨w, hw, -, -⟩ := p.exists_eq_cons_of_ne (fun h => hxy (congrArg Subtype.val h))
  exact ⟨w.1, w.2, hw⟩

theorem tri_ok : ∀ c ∈ ({12, 13, 14, 15, 16, 17} : Finset (Fin 18)), ([0, 1, c] : List (Fin 18)).length = 3 ∧
    (∀ i j : Fin 3, ([0, 1, c] : List (Fin 18)).getD i default = ([0, 1, c] : List (Fin 18)).getD j default → i = j) ∧
    ∀ i j : Fin 3, i - j = 1 ∨ j - i = 1 →
      G.Adj (([0, 1, c] : List (Fin 18)).getD i default) (([0, 1, c] : List (Fin 18)).getD j default) := by
  decide +kernel

theorem hojas1 : ∀ l ∈ ({7, 8, 9, 10, 11} : Finset (Fin 18)), ∀ z, G.Adj l z → z = 1 := by decide +kernel
theorem hojas0 : ∀ l ∈ ({2, 3, 4, 5, 6} : Finset (Fin 18)), ∀ z, G.Adj l z → z = 0 := by decide +kernel
theorem resto : ∀ x z : Fin 18, x ≠ 0 → x ≠ 1 → G.Adj x z → z = 0 ∨ z = 1 := by decide +kernel

theorem arbol_card (s : Finset (Fin 18)) (hT : (G.induce (s : Set (Fin 18))).IsTree) : s.card ≤ 12 := by
  have vec : ∀ x y, x ∈ s → y ∈ s → x ≠ y → ∃ z ∈ s, G.Adj x z := fun x y hx hy hxy => by
    obtain ⟨z, hz, h⟩ := vecino hT.1 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
    exact ⟨z, Finset.mem_coe.mp hz, h⟩
  by_cases h0 : (0 : Fin 18) ∈ s <;> by_cases h1 : (1 : Fin 18) ∈ s
  · have hsub : s ⊆ Finset.univ \ {12, 13, 14, 15, 16, 17} := fun c hc => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hC => ?_⟩
      refine no_aciclico_lista G (k := 0) [0, 1, c] (tri_ok c hC) s ?_ hT.2
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hsub : s ⊆ Finset.univ \ insert 1 {7, 8, 9, 10, 11} := fun l hl => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hL => ?_⟩
      rcases Finset.mem_insert.mp hL with rfl | hL
      · exact h1 hl
      · obtain ⟨z, hz, h⟩ := vec l 0 hl h0 (by rintro rfl; revert hL; decide)
        exact h1 (hojas1 l hL z h ▸ hz)
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hsub : s ⊆ Finset.univ \ insert 0 {2, 3, 4, 5, 6} := fun l hl => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hL => ?_⟩
      rcases Finset.mem_insert.mp hL with rfl | hL
      · exact h0 hl
      · obtain ⟨z, hz, h⟩ := vec l 1 hl h1 (by rintro rfl; revert hL; decide)
        exact h0 (hojas0 l hL z h ▸ hz)
    exact (Finset.card_le_card hsub).trans (by decide)
  · by_contra hlt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    obtain ⟨z, hz, h⟩ := vec x y hx hy hxy
    rcases resto x z (by rintro rfl; exact h0 hx) (by rintro rfl; exact h1 hx) h with rfl | rfl
    · exact h0 hz
    · exact h1 hz

theorem arbol_le : G.largestInducedTreeSize ≤ 12 := by
  unfold SimpleGraph.largestInducedTreeSize
  refine csSup_le ?_ ?_
  · exact ⟨1, {0}, rfl, arbol_unit G 0⟩
  rintro m ⟨s, rfl, hT⟩
  exact arbol_card s hT

end Aportes.WOWII105

namespace WrittenOnTheWallII.GraphConjecture105

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 105](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \mathrm{tree}(G) \sqrt{\gamma(G)} - 1,$$
where $\alpha(G)$ is the independence number, $\mathrm{tree}(G)$ is the order of a largest induced
tree, and $\gamma(G)$ is the domination number. The statement assumes two vertices, since $K_1$
gives $1 \le 0$.

The claim is false. Take the vertices $0, \dots, 17$ and the edges $0\text{-}1$, $0\text{-}2$,
$0\text{-}3$, $0\text{-}4$, $0\text{-}5$, $0\text{-}6$, $0\text{-}12$, $0\text{-}13$, $0\text{-}14$,
$0\text{-}15$, $0\text{-}16$, $0\text{-}17$, $1\text{-}7$, $1\text{-}8$, $1\text{-}9$,
$1\text{-}10$, $1\text{-}11$, $1\text{-}12$, $1\text{-}13$, $1\text{-}14$, $1\text{-}15$,
$1\text{-}16$ and $1\text{-}17$. This is two adjacent vertices $0, 1$ with five leaves each and six
common neighbours. Here $\alpha = 16$, $\mathrm{tree} = 12$ and $\gamma = 2$, so the right side is
$12 \sqrt{2} - 1 < 16$.
-/
theorem conjecture105 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℝ) ≤ G.largestInducedTreeSize * Real.sqrt G.dominationNumber - 1 := open Aportes.WOWII105 SimpleGraph in by
  intro h
  have hb := h (Fin 18) G conexo
  have ha : (16 : ℝ) ≤ G.indepNum := by exact_mod_cast alfa_ge
  have ht : (G.largestInducedTreeSize : ℝ) ≤ 12 := by exact_mod_cast arbol_le
  have hd : Real.sqrt G.dominationNumber ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by exact_mod_cast dom_le)
  have h2 : Real.sqrt 2 * 12 < 17 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hs0 : 0 ≤ Real.sqrt G.dominationNumber := Real.sqrt_nonneg _
  have ht0 : (0 : ℝ) ≤ G.largestInducedTreeSize := Nat.cast_nonneg _
  nlinarith

end WrittenOnTheWallII.GraphConjecture105
