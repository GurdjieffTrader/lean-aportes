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
import LeanAportes.WOWII.Conj88

@[expose] public section

/-! WOWII 90 es falsa en el grafo de 9 vértices del docstring: b = 6 por un bipartito inducido
explícito, el mayor bosque inducido tiene 5 vértices (todo conjunto de 6 contiene un ciclo de una
lista verificada) y la suma de λ es a lo más 14, así que 2^(λ medio) ≤ 2^(14/9) < 3 porque
2^14 < 3^9, y el lado derecho es a lo más 5·2/2 = 5. -/

namespace Aportes.WOWII90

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

/-- Cota superior de `indepNeighborsCard` por un cubrimiento de la vecindad con `k` cliques:
dos vecinos del mismo color son adyacentes, así que un independiente toma a lo más uno por color. -/
theorem lam_le_cub {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) {k : ℕ} (c : α → Fin k)
    (hc : ∀ a b, G.Adj v a → G.Adj v b → a ≠ b → c a = c b → G.Adj a b) :
    indepNeighborsCard G v ≤ k := by
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_indepSet_finset_neighbors G v
  rw [← hS3]
  have : S.card ≤ (Finset.univ : Finset (Fin k)).card :=
    Finset.card_le_card_of_injOn c (fun a _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      fun a ha b hb hab => by
        by_contra hne
        exact hS2 ha hb hne (hc a b (hS1 a ha) (hS1 b hb) hne hab)
  simpa using this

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

def E : List (ℕ × ℕ) := [(0, 3), (0, 4), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (7, 8)]

def G : SimpleGraph (Fin 9) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem b_ge : (6 : ℝ) ≤ G.b := by
  unfold SimpleGraph.b
  rw [largestInducedBipartiteSubgraphSize_eq_computable]
  unfold computableLargestInducedBipartiteSubgraphSize
  have hm : ({0, 1, 2, 3, 5, 6} : Finset (Fin 9)) ∈ (Finset.univ.powerset.filter fun s : Finset (Fin 9) =>
      ∃ c : Fin 9 → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      fun v => if v.val < 3 then 0 else 1, by decide +kernel⟩
  have hk : ({0, 1, 2, 3, 5, 6} : Finset (Fin 9)).card = 6 := by decide +kernel
  have := Finset.le_sup (f := Finset.card) hm
  rw [hk] at this
  exact_mod_cast this

def C3 : List (List (Fin 9)) := [[0, 3, 4], [0, 3, 7], [0, 3, 8], [0, 4, 7], [0, 4, 8], [0, 7, 8], [1, 5, 8], [3, 4, 7], [3, 4, 8], [3, 7, 8], [4, 7, 8]]

theorem C3_ok : ∀ c ∈ C3, c.length = 3 ∧
    (∀ i j : Fin 3, c.getD i default = c.getD j default → i = j) ∧
    ∀ i j : Fin 3, i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default) := by
  decide +kernel

def C4 : List (List (Fin 9)) := [[1, 5, 2, 6]]

theorem C4_ok : ∀ c ∈ C4, c.length = 4 ∧
    (∀ i j : Fin 4, c.getD i default = c.getD j default → i = j) ∧
    ∀ i j : Fin 4, i - j = 1 ∨ j - i = 1 → G.Adj (c.getD i default) (c.getD j default) := by
  decide +kernel

theorem cubre : ∀ t ∈ (Finset.univ : Finset (Fin 9)).powersetCard 6,
    (∃ c ∈ C3, ∀ x ∈ c, x ∈ t) ∨ (∃ c ∈ C4, ∀ x ∈ c, x ∈ t) := by decide +kernel

theorem bosque : G.largestInducedForestSize ≤ 5 := by
  unfold SimpleGraph.largestInducedForestSize
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, fun v _ _ => absurd v.2 (by simp), rfl⟩
  rintro m ⟨s, hs, rfl⟩
  by_contra hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 6 ≤ s.card by omega)
  rcases cubre t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩) with ⟨c, hc, hct⟩ | ⟨c, hc, hct⟩
  · exact no_aciclico_lista G (k := 0) c (C3_ok c hc) s
      (fun x hx => hts (hct x hx)) hs
  · exact no_aciclico_lista G (k := 1) c (C4_ok c hc) s
      (fun x hx => hts (hct x hx)) hs

theorem up_0 : indepNeighborsCard G 0 ≤ 1 :=
  lam_le_cub G 0 (k := 1) ![0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_1 : indepNeighborsCard G 1 ≤ 2 :=
  lam_le_cub G 1 (k := 2) ![0, 0, 0, 0, 0, 0, 1, 0, 0] (by decide +kernel)

theorem up_2 : indepNeighborsCard G 2 ≤ 2 :=
  lam_le_cub G 2 (k := 2) ![0, 0, 0, 0, 0, 0, 1, 0, 0] (by decide +kernel)

theorem up_3 : indepNeighborsCard G 3 ≤ 1 :=
  lam_le_cub G 3 (k := 1) ![0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_4 : indepNeighborsCard G 4 ≤ 1 :=
  lam_le_cub G 4 (k := 1) ![0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_5 : indepNeighborsCard G 5 ≤ 2 :=
  lam_le_cub G 5 (k := 2) ![0, 0, 1, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_6 : indepNeighborsCard G 6 ≤ 2 :=
  lam_le_cub G 6 (k := 2) ![0, 0, 1, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_7 : indepNeighborsCard G 7 ≤ 1 :=
  lam_le_cub G 7 (k := 1) ![0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_8 : indepNeighborsCard G 8 ≤ 2 :=
  lam_le_cub G 8 (k := 2) ![0, 1, 0, 0, 0, 1, 0, 0, 0] (by decide +kernel)

def K : Fin 9 → ℕ := ![1, 2, 2, 1, 1, 2, 2, 1, 2]

theorem lam_up : ∀ v : Fin 9, indepNeighborsCard G v ≤ K v := by
  intro v; fin_cases v
  · exact up_0
  · exact up_1
  · exact up_2
  · exact up_3
  · exact up_4
  · exact up_5
  · exact up_6
  · exact up_7
  · exact up_8

theorem suma : ∑ v, (indepNeighborsCard G v : ℝ) ≤ 14 := by
  have h1 : ∑ v, (indepNeighborsCard G v : ℝ) ≤ ∑ v, (K v : ℝ) :=
    Finset.sum_le_sum fun v _ => by exact_mod_cast lam_up v
  have h2 : ∑ v, K v = 14 := by decide
  have h3 : ∑ v, (K v : ℝ) = 14 := by exact_mod_cast h2
  linarith

theorem potencia : (2 : ℝ) ^ ((14 : ℝ) / 9) < 3 := by
  have hx : ((2 : ℝ) ^ ((14 : ℝ) / 9)) ^ (9 : ℕ) = 16384 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (14 : ℝ) / 9 * ((9 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h9 : ((2 : ℝ) ^ ((14 : ℝ) / 9)) ^ (9 : ℕ) < (3 : ℝ) ^ (9 : ℕ) := by rw [hx]; norm_num
  exact lt_of_pow_lt_pow_left₀ 9 (by norm_num) h9

end Aportes.WOWII90

namespace WrittenOnTheWallII.GraphConjecture90

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 90](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n$ vertices,
$$b(G) \le \tfrac{1}{2} f(G) \left\lfloor 2^{\lambda_{\mathrm{avg}}(G)} \right\rfloor,$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $f(G)$ is the order of a largest
induced forest, and $\lambda_{\mathrm{avg}}(G)$ is the average of $\lambda(v)$, where $\lambda(v)$
is the independence number of the subgraph induced by the neighbours of $v$. The statement
assumes $n \ge 2$, since for $K_1$ the right side is $1/2$.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $03, 04, 07, 08, 15, 16, 18, 25,
26, 34, 37, 38, 47, 48, 58, 78$. Here $b = 6$ and $f = 5$, while $\lambda_{\mathrm{avg}} = 14/9$, so
$\lfloor 2^{14/9} \rfloor = 2$ and the right side is $5$.
-/
theorem conjecture90 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      G.b ≤ G.largestInducedForestSize * ⌊(2 : ℝ) ^ lamAvg⌋ / 2 := open Aportes.WOWII90 SimpleGraph in by
  intro h
  have hb := h (Fin 9) G conexo
  simp only at hb
  have hm : (∑ v, (indepNeighborsCard G v : ℝ)) / (Fintype.card (Fin 9) : ℝ) ≤ 14 / 9 := by
    rw [Fintype.card_fin]
    have := suma
    push_cast
    linarith
  have hp : (2 : ℝ) ^ ((∑ v, (indepNeighborsCard G v : ℝ)) / (Fintype.card (Fin 9) : ℝ)) < 3 :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm) potencia
  have hfl : ⌊(2 : ℝ) ^ ((∑ v, (indepNeighborsCard G v : ℝ)) / (Fintype.card (Fin 9) : ℝ))⌋ ≤ 2 := by
    have : ⌊(2 : ℝ) ^ ((∑ v, (indepNeighborsCard G v : ℝ)) / (Fintype.card (Fin 9) : ℝ))⌋ < 3 :=
      Int.floor_lt.mpr (by rw [Int.cast_ofNat]; exact hp)
    omega
  have hf : ((G.largestInducedForestSize : ℕ) : ℝ) ≤ 5 := by exact_mod_cast bosque
  have hfl' : ((⌊(2 : ℝ) ^ ((∑ v, (indepNeighborsCard G v : ℝ)) / (Fintype.card (Fin 9) : ℝ))⌋ : ℤ) : ℝ)
      ≤ 2 := by exact_mod_cast hfl
  have h6 := b_ge
  have hf0 : (0 : ℝ) ≤ ((G.largestInducedForestSize : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end WrittenOnTheWallII.GraphConjecture90
