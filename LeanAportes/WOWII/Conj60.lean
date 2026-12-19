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
import LeanAportes.WOWII.Conj28

@[expose] public section

/-! WOWII 60 es falsa en el grafo de 10 vértices del docstring: el mayor bosque inducido tiene 6
vértices (todo conjunto de 7 contiene un triángulo o un 4-ciclo de una lista verificada), la
dominación es 4 (ningún trío domina) y hay un árbol inducido de 6 vértices, así que 4 + 3 > 6. -/

namespace Aportes.WOWII60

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

def E : List (ℕ × ℕ) := [(0, 4), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 5), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)]

def G : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

def C3 : List (List (Fin 10)) := [[0, 4, 7], [0, 4, 8], [1, 5, 9], [2, 5, 9]]

theorem C3_ok : ∀ c ∈ C3, c.length = 3 ∧
    (∀ i j : Fin 3, c.getD i default = c.getD j default → i = j) ∧
    ∀ i j : Fin 3, i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default) := by
  decide +kernel

def C4 : List (List (Fin 10)) := [[0, 7, 3, 8], [1, 5, 2, 6], [1, 6, 2, 9], [3, 7, 4, 8]]

theorem C4_ok : ∀ c ∈ C4, c.length = 4 ∧
    (∀ i j : Fin 4, c.getD i default = c.getD j default → i = j) ∧
    ∀ i j : Fin 4, i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default) := by
  decide +kernel

theorem cubre : ∀ t ∈ (Finset.univ : Finset (Fin 10)).powersetCard 7,
    (∃ c ∈ C3, ∀ x ∈ c, x ∈ t) ∨ (∃ c ∈ C4, ∀ x ∈ c, x ∈ t) := by decide +kernel

theorem bosque : G.largestInducedForestSize ≤ 6 := by
  unfold SimpleGraph.largestInducedForestSize
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, fun v _ _ => absurd v.2 (by simp), rfl⟩
  rintro m ⟨s, hs, rfl⟩
  by_contra hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 7 ≤ s.card by omega)
  rcases cubre t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩) with ⟨c, hc, hct⟩ | ⟨c, hc, hct⟩
  · exact no_aciclico_lista G (k := 0) c (C3_ok c hc) s
      (fun x hx => hts (hct x hx)) hs
  · exact no_aciclico_lista G (k := 1) c (C4_ok c hc) s
      (fun x hx => hts (hct x hx)) hs

theorem nodom : ∀ u ∈ (Finset.univ : Finset (Fin 10)).powersetCard 3,
    ¬ ∀ v, v ∈ u ∨ ∃ w ∈ u, G.Adj v w := by decide +kernel

theorem dom_ge : 4 ≤ G.dominationNumber := by
  by_contra hlt
  obtain ⟨D, hD⟩ := G.exists_isNDominatingSet_dominationNumber
  obtain ⟨u, hDu, -, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ D)
    (show D.card ≤ 3 by rw [hD.card_eq]; omega) (by simp)
  refine nodom u (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu⟩) fun v => ?_
  rcases hD.isDominating v with h | ⟨w, hw, h⟩
  · exact Or.inl (hDu (Finset.mem_coe.mp h))
  · exact Or.inr ⟨w, hDu (Finset.mem_coe.mp hw), h⟩

theorem arbol_ge : 6 ≤ G.largestInducedTreeSize := by
  have h0 := arbol_unit G (0 : Fin 10)
  have h1 := h0.induce_insert_of_unique_adj (z := 7) (a := 0)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := h1.induce_insert_of_unique_adj (z := 3) (a := 7)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := h2.induce_insert_of_unique_adj (z := 9) (a := 0)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 := h3.induce_insert_of_unique_adj (z := 1) (a := 9)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h5 := h4.induce_insert_of_unique_adj (z := 2) (a := 9)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hc : ((insert (2 : Fin 10) (insert (1 : Fin 10) (insert (9 : Fin 10) (insert (3 : Fin 10) (insert (7 : Fin 10) ({0} : Finset (Fin 10)))))))).card = 6 := by decide
  exact hc ▸ SimpleGraph.card_le_largestInducedTreeSize h5

end Aportes.WOWII60

namespace WrittenOnTheWallII.GraphConjecture60

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 60](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \gamma(G) + \left\lfloor \tfrac{1}{2} \, \mathrm{tree}(G) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest, $\gamma(G)$ is the domination number, and
$\mathrm{tree}(G)$ is the order of a largest induced tree.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}7$,
$0\text{-}8$, $0\text{-}9$, $1\text{-}5$, $1\text{-}6$, $1\text{-}9$, $2\text{-}5$, $2\text{-}6$,
$2\text{-}9$, $3\text{-}7$, $3\text{-}8$, $4\text{-}7$, $4\text{-}8$ and $5\text{-}9$. Here $f = 6$,
$\gamma = 4$ and $\mathrm{tree} = 6$, so the right side is $7$.
-/
theorem conjecture60 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.dominationNumber + G.largestInducedTreeSize / 2 ≤ G.largestInducedForestSize := open Aportes.WOWII60 SimpleGraph in by
  intro h
  have hb := h (Fin 10) G conexo
  have h1 := bosque
  have h2 := dom_ge
  have h3 := arbol_ge
  omega

end WrittenOnTheWallII.GraphConjecture60
