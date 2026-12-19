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
import LeanAportes.WOWII.Conj90

@[expose] public section

/-! WOWII 95 es falsa en el grafo de 11 vértices del docstring: α = 7 por un independiente
explícito, el mayor bosque inducido tiene 8 vértices (todo conjunto de 9 contiene un 4-ciclo de una
lista verificada) y hay un camino inducido de 8 vértices, así que el lado derecho es a lo más
⌈8 - ln 8⌉ = 6 porque e² < 8. -/

namespace Aportes.WOWII95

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

def E : List (ℕ × ℕ) := [(0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10)]

def G : SimpleGraph (Fin 11) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem alfa_ge : 7 ≤ G.indepNum := by
  have H : ∀ u ∈ ({0, 1, 2, 3, 4, 5, 10} : Finset (Fin 11)), ∀ v ∈ ({0, 1, 2, 3, 4, 5, 10} : Finset (Fin 11)), u ≠ v → ¬ G.Adj u v := by
    decide +kernel
  have hk : ({0, 1, 2, 3, 4, 5, 10} : Finset (Fin 11)).card = 7 := by decide +kernel
  exact hk ▸ IsIndepSet.card_le_indepNum fun a ha b hb hab => H a ha b hb hab

def C4 : List (List (Fin 11)) := [[0, 6, 1, 7], [0, 6, 10, 7], [1, 6, 10, 7], [1, 6, 10, 8], [1, 6, 10, 9], [1, 7, 2, 8], [1, 7, 10, 9], [1, 8, 3, 9], [1, 8, 4, 9], [2, 7, 10, 8], [3, 8, 4, 9]]

theorem C4_ok : ∀ c ∈ C4, c.length = 4 ∧
    (∀ i j : Fin 4, c.getD i default = c.getD j default → i = j) ∧
    ∀ i j : Fin 4, i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default) := by
  decide +kernel

theorem cubre : ∀ t ∈ (Finset.univ : Finset (Fin 11)).powersetCard 9,
    (∃ c ∈ C4, ∀ x ∈ c, x ∈ t) := by decide +kernel

theorem bosque : G.largestInducedForestSize ≤ 8 := by
  unfold SimpleGraph.largestInducedForestSize
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, fun v _ _ => absurd v.2 (by simp), rfl⟩
  rintro m ⟨s, hs, rfl⟩
  by_contra hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 9 ≤ s.card by omega)
  rcases cubre t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩) with ⟨c, hc, hct⟩
  · exact no_aciclico_lista G (k := 1) c (C4_ok c hc) s
      (fun x hx => hts (hct x hx)) hs

theorem camino : 8 ≤ G.path :=
  SimpleGraph.length_le_path_of_isInducedPath G [5, 9, 3, 8, 2, 7, 0, 6]
    (by unfold SimpleGraph.isInducedPath; decide +kernel)

theorem log8 : 2 ≤ Real.log 8 := by
  have he : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log 8 := Real.log_le_log (Real.exp_pos 2) he

end Aportes.WOWII95

namespace WrittenOnTheWallII.GraphConjecture95

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 95](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \left\lceil f(G) - \ln \mathrm{path}(G) \right\rceil,$$
where $\alpha(G)$ is the independence number, $f(G)$ is the order of a largest induced forest, and
$\mathrm{path}(G)$ is the order of a largest induced path.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}6$, $0\text{-}7$,
$1\text{-}6$, $1\text{-}7$, $1\text{-}8$, $1\text{-}9$, $2\text{-}7$, $2\text{-}8$, $3\text{-}8$,
$3\text{-}9$, $4\text{-}8$, $4\text{-}9$, $5\text{-}9$, $6\text{-}10$, $7\text{-}10$, $8\text{-}10$
and $9\text{-}10$. Here $\alpha = 7$, $f = 8$ and $\mathrm{path} = 8$, so the right side is
$\lceil 8 - \ln 8 \rceil = 6$.
-/
theorem conjecture95 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := open Aportes.WOWII95 SimpleGraph in by
  intro h
  have hb := h (Fin 11) G conexo
  have h1 : ((G.largestInducedForestSize : ℕ) : ℝ) ≤ 8 := by exact_mod_cast bosque
  have h2 : Real.log 8 ≤ Real.log (G.path : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast camino)
  have h3 : ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ ≤ 6 :=
    Int.ceil_le.mpr (by push_cast; linarith [log8])
  have h4 : (7 : ℤ) ≤ G.indepNum := by exact_mod_cast alfa_ge
  omega

end WrittenOnTheWallII.GraphConjecture95
