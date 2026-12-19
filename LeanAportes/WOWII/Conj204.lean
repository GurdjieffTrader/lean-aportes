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
import LeanAportes.WOWII.Conj202

@[expose] public section

/-! WOWII 204 es falsa en el bipartito del docstring con partes {a, b, c} = {0, 1, 2} y
{x1..x5} = {3..7}: x1, x2 unidos a los tres, x3 a {a, b}, x4 a {a, c} y x5 a {b, c}. El ciclo
a x3 b x5 c x4 es inducido y la mediana de los grados del complemento es 4, así que la hipótesis
2 + 4 ≤ 6 se cumple; las partes difieren en 2 y la búsqueda exhaustiva no encuentra camino hamiltoniano. -/

namespace Aportes.WOWII204

open SimpleGraph

/-- Ordenar ascendente un multiconjunto da la lista `l` si `l` ya está ordenada y tiene los
mismos elementos. -/
theorem sort_le_eq_of (s : Multiset ℕ) (l : List ℕ) (hp : (l : Multiset ℕ) = s)
    (hs : l.Pairwise (· ≤ ·)) : s.sort (· ≤ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq s _).trans hp.symm)).eq_of_pairwise'
    (Multiset.pairwise_sort s _) hs

/-- Búsqueda en profundidad de caminos simples que se extienden por la cabeza. -/
def busca {α : Type} [DecidableEq α] (nb : α → List α) : ℕ → List α → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, v :: path => (nb v).any fun w => !((v :: path).contains w) && busca nb k (w :: v :: path)

/-- La búsqueda es completa: todo camino simple `m ++ path` aparece al extender `path`. -/
theorem busca_completa {α : Type} [DecidableEq α] (G : SimpleGraph α) (nb : α → List α)
    (hnb : ∀ v w, G.Adj v w → w ∈ nb v) (m : List α) : ∀ path : List α, path ≠ [] →
    (m ++ path).IsChain G.Adj → (m ++ path).Nodup → busca nb m.length path = true := by
  induction m using List.reverseRecOn with
  | nil => intro path _ _ _; simp [busca]
  | append_singleton m' w ih =>
    intro path hne hc hn
    obtain ⟨v, path', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc' : (m' ++ w :: v :: path').IsChain G.Adj := by simpa using hc
    have hn' : (m' ++ w :: v :: path').Nodup := by simpa using hn
    have hadj : G.Adj w v := (List.isChain_cons_cons.mp (List.isChain_append.mp hc').2.1).1
    have hnot : w ∉ v :: path' := (List.nodup_cons.mp (List.nodup_append.mp hn').2.1).1
    have hrec := ih (w :: v :: path') (by simp) hc' hn'
    rw [List.length_append, List.length_singleton]
    exact List.any_eq_true.mpr ⟨w, hnb v w hadj.symm, by rw [hrec]; simpa using hnot⟩

/-- Si la búsqueda falla desde cada vértice, no hay camino hamiltoniano. -/
theorem sin_hamiltoniano {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (nb : α → List α) (hnb : ∀ v w, G.Adj v w → w ∈ nb v)
    (h : ∀ v : α, busca nb (Fintype.card α - 1) [v] = false) :
    ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hne := p.support_ne_nil
  have hl := List.dropLast_append_getLast hne
  have hlen : p.support.dropLast.length = Fintype.card α - 1 := by
    rw [List.length_dropLast, hp.length_support]
  have := busca_completa G nb hnb p.support.dropLast [p.support.getLast hne] (by simp)
    (by rw [hl]; exact p.isChain_adj_support) (by rw [hl]; exact hp.isPath.support_nodup)
  rw [hlen, h] at this
  exact Bool.false_ne_true this

def E : List (ℕ × ℕ) := [(3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0), (6, 2), (7, 1), (7, 2)]

def G : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

def NBL : List (List (Fin 8)) :=
  [[3, 4, 5, 6],
  [3, 4, 5, 7],
  [3, 4, 6, 7],
  [0, 1, 2],
  [0, 1, 2],
  [0, 1],
  [0, 2],
  [1, 2]]

def nb (v : Fin 8) : List (Fin 8) := NBL.getD v.val []

theorem vecinos : ∀ v w : Fin 8, G.Adj v w → w ∈ nb v := by decide +kernel

theorem sin_ham : ¬ ∃ a b : Fin 8, ∃ p : G.Walk a b, p.IsHamiltonian :=
  sin_hamiltoniano G nb vecinos (by decide +kernel)

theorem secuencia : degreeSequence Gᶜ = [3, 3, 3, 4, 4, 5, 5, 5] :=
  sort_le_eq_of _ _ (by decide +kernel) (by decide)

def f : Fin 6 → Fin 8 := ![0, 5, 1, 7, 2, 6]

/-- El ciclo a x3 b x5 c x4, inducido. -/
def emb : cycleGraph 6 ↪g G :=
  ⟨⟨f, by decide⟩, by intro a b; revert a b; decide +kernel⟩

theorem ciclo : 6 ≤ sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} := by
  refine le_csSup ⟨8, fun k ⟨_, ⟨e⟩⟩ => ?_⟩ ⟨by norm_num, ⟨emb⟩⟩
  simpa using Fintype.card_le_of_injective e e.injective

end Aportes.WOWII204

namespace WrittenOnTheWallII.GraphConjecture204

open SimpleGraph

/--
WOWII [Conjecture 204](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$\mathrm{circ}_{\mathrm{ind}}(G) \ge 2 + \mathrm{median}(\overline{G}),$$
where $\mathrm{circ}_{\mathrm{ind}}(G)$ is the number of vertices of a largest induced cycle and
$\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement.

The claim is false. Take the bipartite graph with parts $\{a, b, c\}$ and $\{x_1, \dots, x_5\}$,
where $x_1$ and $x_2$ are adjacent to $a$, $b$ and $c$, and $x_3$, $x_4$, $x_5$ are adjacent to
$\{a, b\}$, $\{a, c\}$, $\{b, c\}$ ($8$ vertices). The parts differ in size by $2$, so there is no
Hamiltonian path. The cycle $a x_3 b x_5 c x_4$ is induced, and the median degree of the complement
is $4$.
-/
theorem conjecture204 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := open Aportes.WOWII204 SimpleGraph in by
  intro h
  have hb := h (Fin 8) G conexo (by decide)
  simp only at hb
  refine sin_ham (hb ?_)
  have hodd : ¬ Odd (Fintype.card (Fin 8)) := by decide
  rw [secuencia, if_neg hodd,
    show ([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).getD (Fintype.card (Fin 8) / 2 - 1) 0 = 4 by decide,
    show ([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).getD (Fintype.card (Fin 8) / 2) 0 = 4 by decide]
  have := ciclo
  have h6 : (6 : ℝ) ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) := by exact_mod_cast this
  norm_num
  linarith

end WrittenOnTheWallII.GraphConjecture204
