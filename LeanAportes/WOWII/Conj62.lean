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
import LeanAportes.WOWII.Conj60

@[expose] public section

/-! WOWII 62 es falsa en el grafo de 9 vértices del docstring: el mayor bosque inducido tiene 5
vértices (todo conjunto de 6 contiene un ciclo de una lista verificada), la dominación es 3 (ningún
par domina) y λ(1) = 4, así que 3 + 4 - 1 > 5. -/

namespace Aportes.WOWII62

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

/-- Cota inferior de `indepNeighborsCard` con un testigo: un independiente dentro de la vecindad. -/
theorem lam_ge {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) (S : Finset α) (hS : ∀ a ∈ S, G.Adj v a)
    (hI : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) : S.card ≤ indepNeighborsCard G v := by
  classical
  unfold indepNeighborsCard
  let t : Finset (G.neighborSet v) := S.subtype (fun a => a ∈ G.neighborSet v)
  have hcard : t.card = S.card := by
    rw [Finset.card_subtype]
    congr 1
    exact Finset.filter_true_of_mem fun a ha => hS a ha
  have hind : (G.induce (G.neighborSet v)).IsIndepSet (t : Set (G.neighborSet v)) := by
    intro a ha b hb hab hadj
    have ha' : a.1 ∈ S := Finset.mem_subtype.mp (Finset.mem_coe.mp ha)
    have hb' : b.1 ∈ S := Finset.mem_subtype.mp (Finset.mem_coe.mp hb)
    exact hI a.1 ha' b.1 hb' (fun h => hab (Subtype.ext h)) hadj
  rw [← hcard]
  exact hind.card_le_indepNum

def E : List (ℕ × ℕ) := [(0, 3), (0, 4), (0, 6), (0, 7), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (3, 8), (4, 7), (4, 8)]

def G : SimpleGraph (Fin 9) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

def C3 : List (List (Fin 9)) := [[0, 3, 4], [0, 3, 6], [0, 4, 7], [3, 4, 8]]

theorem C3_ok : ∀ c ∈ C3, c.length = 3 ∧
    (∀ i j : Fin 3, c.getD i default = c.getD j default → i = j) ∧
    ∀ i j : Fin 3, i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default) := by
  decide +kernel

def C4 : List (List (Fin 9)) := [[0, 6, 1, 7], [0, 6, 2, 7], [1, 5, 2, 6], [1, 5, 2, 7], [1, 5, 2, 8], [1, 6, 2, 7], [1, 6, 2, 8], [1, 6, 3, 8], [1, 7, 2, 8], [1, 7, 4, 8], [2, 6, 3, 8], [2, 7, 4, 8]]

theorem C4_ok : ∀ c ∈ C4, c.length = 4 ∧
    (∀ i j : Fin 4, c.getD i default = c.getD j default → i = j) ∧
    ∀ i j : Fin 4, i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default) := by
  decide +kernel

def C5 : List (List (Fin 9)) := [[0, 3, 8, 1, 7], [0, 3, 8, 2, 7], [0, 4, 8, 1, 6], [0, 4, 8, 2, 6], [1, 6, 3, 4, 7], [2, 6, 3, 4, 7]]

theorem C5_ok : ∀ c ∈ C5, c.length = 5 ∧
    (∀ i j : Fin 5, c.getD i default = c.getD j default → i = j) ∧
    ∀ i j : Fin 5, i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default) := by
  decide +kernel

theorem cubre : ∀ t ∈ (Finset.univ : Finset (Fin 9)).powersetCard 6,
    (∃ c ∈ C3, ∀ x ∈ c, x ∈ t) ∨ (∃ c ∈ C4, ∀ x ∈ c, x ∈ t) ∨ (∃ c ∈ C5, ∀ x ∈ c, x ∈ t) := by decide +kernel

theorem bosque : G.largestInducedForestSize ≤ 5 := by
  unfold SimpleGraph.largestInducedForestSize
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, fun v _ _ => absurd v.2 (by simp), rfl⟩
  rintro m ⟨s, hs, rfl⟩
  by_contra hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 6 ≤ s.card by omega)
  rcases cubre t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩) with ⟨c, hc, hct⟩ | ⟨c, hc, hct⟩ | ⟨c, hc, hct⟩
  · exact no_aciclico_lista G (k := 0) c (C3_ok c hc) s
      (fun x hx => hts (hct x hx)) hs
  · exact no_aciclico_lista G (k := 1) c (C4_ok c hc) s
      (fun x hx => hts (hct x hx)) hs
  · exact no_aciclico_lista G (k := 2) c (C5_ok c hc) s
      (fun x hx => hts (hct x hx)) hs

theorem nodom : ∀ u ∈ (Finset.univ : Finset (Fin 9)).powersetCard 2,
    ¬ ∀ v, v ∈ u ∨ ∃ w ∈ u, G.Adj v w := by decide +kernel

theorem dom_ge : 3 ≤ G.dominationNumber := by
  by_contra hlt
  obtain ⟨D, hD⟩ := G.exists_isNDominatingSet_dominationNumber
  obtain ⟨u, hDu, -, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ D)
    (show D.card ≤ 2 by rw [hD.card_eq]; omega) (by simp)
  refine nodom u (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu⟩) fun v => ?_
  rcases hD.isDominating v with h | ⟨w, hw, h⟩
  · exact Or.inl (hDu (Finset.mem_coe.mp h))
  · exact Or.inr ⟨w, hDu (Finset.mem_coe.mp hw), h⟩

theorem lo_1 : 4 ≤ indepNeighborsCard G 1 :=
  (show 4 = ({5, 6, 7, 8} : Finset _).card by decide).trans_le
    (lam_ge G 1 ({5, 6, 7, 8} : Finset _) (by decide +kernel) (by decide +kernel))

end Aportes.WOWII62

namespace WrittenOnTheWallII.GraphConjecture62

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 62](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \gamma(G) + \lambda_{\max}(G) - 1,$$
where $f(G)$ is the order of a largest induced forest, $\gamma(G)$ is the domination number, and
$\lambda_{\max}(G)$ is the largest $\lambda(v)$, where $\lambda(v)$ is the independence number of
the subgraph induced by the neighbours of $v$.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $03, 04, 06, 07, 15, 16, 17, 18,
25, 26, 27, 28, 34, 36, 38, 47, 48$. Here $f = 5$, $\gamma = 3$ and $\lambda_{\max} = 4$, so the
right side is $6$.
-/
theorem conjecture62 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) : ℤ) - 1 ≤
        G.largestInducedForestSize := open Aportes.WOWII62 SimpleGraph in by
  intro h
  have hb := h (Fin 9) G conexo
  have h1 := bosque
  have h2 := dom_ge
  have h3 : 4 ≤ Finset.univ.sup (fun v => indepNeighborsCard G v) :=
    lo_1.trans (Finset.le_sup (f := fun v => indepNeighborsCard G v) (Finset.mem_univ 1))
  omega

end WrittenOnTheWallII.GraphConjecture62
