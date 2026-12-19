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
import LeanAportes.WOWII.Conj110

@[expose] public section

/-! WOWII 128 es falsa en la doble estrella con dos hojas en cada centro (6 vértices), el ejemplo
del docstring: con X = {0, 4, 5}, el mínimo vale 3 (cuatro hojas de grado 1 y Δ(Xᶜ) = 3), mientras
que toda arista toca uno de los dos centros, así que el emparejamiento máximo es 2. -/

namespace Aportes.WOWII128

open SimpleGraph

/-- Ordenar ascendente un multiconjunto da la lista `l` si `l` ya está ordenada y tiene los
mismos elementos. -/
theorem sort_le_eq_of (s : Multiset ℕ) (l : List ℕ) (hp : (l : Multiset ℕ) = s)
    (hs : l.Pairwise (· ≤ ·)) : s.sort (· ≤ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq s _).trans hp.symm)).eq_of_pairwise'
    (Multiset.pairwise_sort s _) hs

def E : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]

def G : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem matching_le : G.matchingNumber ≤ 2 := by
  classical
  have hle : ∀ M : Subgraph G, M.IsMatching → M.edgeSet.toFinset.card ≤ 2 := by
    intro M hM
    have key : ∀ a b : Fin 6, G.Adj a b → (a = 0 ∨ b = 0) ∨ (a = 1 ∨ b = 1) := by decide +kernel
    have hcub : ∀ e ∈ M.edgeSet, (0 : Fin 6) ∈ e ∨ (1 : Fin 6) ∈ e := by
      intro e he
      induction e using Sym2.inductionOn with | _ a b =>
      rw [Subgraph.mem_edgeSet] at he
      have := key a b he.adj_sub
      simp only [Sym2.mem_iff]
      tauto
    have uno : ∀ c : Fin 6, ((M.edgeSet.toFinset).filter (fun e => c ∈ e)).card ≤ 1 := by
      intro c
      rw [Finset.card_le_one]
      intro e he f hf
      simp only [Finset.mem_filter, Set.mem_toFinset] at he hf
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp he.2
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hf.2
      rw [Subgraph.mem_edgeSet] at he hf
      rw [hM.eq_of_adj_left he.1 hf.1]
    have hsub : M.edgeSet.toFinset ⊆ (M.edgeSet.toFinset).filter (fun e => (0 : Fin 6) ∈ e) ∪ (M.edgeSet.toFinset).filter (fun e => (1 : Fin 6) ∈ e) := by
      intro e he
      have := hcub e (Set.mem_toFinset.mp he)
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    
    have := uno 0; have := uno 1;
    omega
  unfold matchingNumber
  apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
  rintro x ⟨M, hM, rfl⟩
  show (M.edgeSet.toFinset.card : ℝ) ≤ 2
  exact_mod_cast hle M hM

theorem secuencia : degreeSequence G = [1, 1, 1, 1, 3, 3] :=
  sort_le_eq_of _ _ (by decide +kernel) (by decide)

end Aportes.WOWII128

namespace WrittenOnTheWallII.GraphConjecture128

open SimpleGraph

/--
WOWII [Conjecture 128](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a connected bipartite graph $G$ with sides $X$ and $Y$, $|X| \le |Y|$,
$$\mu(G) \ge \min\{\mathrm{freq}(\delta(G)), \mathrm{freq}(\sigma(G)), \Delta(Y)\},$$
where $\mu(G)$ is the matching number, $\mathrm{freq}(k)$ is the number of vertices of degree $k$,
$\delta(G)$ and $\sigma(G)$ are the smallest and second smallest entries of the degree sequence,
and $\Delta(Y)$ is the largest degree of a vertex of $Y$.

The claim is false. Take the double star with two adjacent centres and two leaves at each centre
($6$ vertices). Both sides have $3$ vertices and contain a centre, so $\Delta(Y) = 3$ for either
choice of $X$. Here $\mu = 2$, while four vertices have degree $1 = \delta = \sigma$, so the right
side is $3$.
-/
theorem conjecture128 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        G.matchingNumber := open Aportes.WOWII128 SimpleGraph in by
  intro h
  have hb := h (Fin 6) G {0, 4, 5} conexo (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only at hb
  rw [secuencia] at hb
  have hmin : min (min ((Finset.univ.filter fun v => G.degree v = [1, 1, 1, 1, 3, 3].getD 0 0).card)
      ((Finset.univ.filter fun v => G.degree v = [1, 1, 1, 1, 3, 3].getD 1 0).card))
      (({0, 4, 5} : Finset (Fin 6))ᶜ.sup fun v => G.degree v) = 3 := by decide +kernel
  rw [hmin] at hb
  have := matching_le
  push_cast at hb
  linarith

end WrittenOnTheWallII.GraphConjecture128
