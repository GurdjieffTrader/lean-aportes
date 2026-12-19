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
import LeanAportes.WOWII.Conj210

@[expose] public section

/-! WOWII 212 es falsa en el grafo de 11 vértices del docstring: la mediana de los grados del
complemento es 4, los de grado mínimo son {1..5} y su vecindad fuera de ellos tiene 6 vértices, así que
la hipótesis 2 · (4 - 1) ≤ 6 se cumple; la búsqueda exhaustiva de caminos simples muestra que no hay
camino hamiltoniano (quitar 9 y 10 deja cuatro componentes). -/

namespace Aportes.WOWII212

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

def E : List (ℕ × ℕ) := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 6), (1, 7), (2, 9), (2, 10), (3, 9), (3, 10), (4, 9), (4, 10), (5, 8), (6, 7), (6, 8), (6, 9), (6, 10), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10)]

def G : SimpleGraph (Fin 11) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

def NBL : List (List (Fin 11)) :=
  [[5, 6, 7, 8, 9, 10],
  [6, 7],
  [9, 10],
  [9, 10],
  [9, 10],
  [0, 8],
  [0, 1, 7, 8, 9, 10],
  [0, 1, 6, 8, 9, 10],
  [0, 5, 6, 7, 9, 10],
  [0, 2, 3, 4, 6, 7, 8],
  [0, 2, 3, 4, 6, 7, 8]]

def nb (v : Fin 11) : List (Fin 11) := NBL.getD v.val []

theorem vecinos : ∀ v w : Fin 11, G.Adj v w → w ∈ nb v := by decide +kernel

theorem sin_ham : ¬ ∃ a b : Fin 11, ∃ p : G.Walk a b, p.IsHamiltonian :=
  sin_hamiltoniano G nb vecinos (by decide +kernel)

theorem secuencia : degreeSequence Gᶜ = [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] :=
  sort_le_eq_of _ _ (by decide +kernel) (by decide)

end Aportes.WOWII212

namespace WrittenOnTheWallII.GraphConjecture212

open SimpleGraph

/--
WOWII [Conjecture 212](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$2 \bigl(\mathrm{median}(\overline{G}) - 1\bigr) \le |N(A) \setminus A|,$$
where $\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement
$\overline{G}$ (the mean of the two middle entries when $n$ is even), $A$ is the set of vertices of
minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex of $A$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}5$, $0\text{-}6$,
$0\text{-}7$, $0\text{-}8$, $0\text{-}9$, $0\text{-}10$, $1\text{-}6$, $1\text{-}7$, $2\text{-}9$,
$2\text{-}10$, $3\text{-}9$, $3\text{-}10$, $4\text{-}9$, $4\text{-}10$, $5\text{-}8$, $6\text{-}7$,
$6\text{-}8$, $6\text{-}9$, $6\text{-}10$, $7\text{-}8$, $7\text{-}9$, $7\text{-}10$, $8\text{-}9$,
$8\text{-}10$. Removing $9$ and $10$ leaves four components, three of them the single vertices $2$,
$3$ and $4$, so there is no Hamiltonian path. The complement has median degree $4$, and
$A = \{1, \dots, 5\}$ with $N(A) \setminus A = \{0, 6, 7, 8, 9, 10\}$, so the condition reads
$6 \le 6$.
-/
theorem conjecture212 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := open Aportes.WOWII212 SimpleGraph in by
  intro h
  have hb := h (Fin 11) G conexo (by decide)
  simp only at hb
  rw [secuencia] at hb
  have hodd : Odd (Fintype.card (Fin 11)) := by decide
  have hmed : ([3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] : List ℕ).getD (Fintype.card (Fin 11) / 2) 0 = 4 := by
    decide
  refine sin_ham (hb (le_trans (le_of_eq ?_) (Nat.cast_le.mpr (show 6 ≤ _ by decide +kernel))))
  rw [if_pos hodd, hmed]
  norm_num

end WrittenOnTheWallII.GraphConjecture212
