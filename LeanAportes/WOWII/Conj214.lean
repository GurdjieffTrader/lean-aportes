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
import LeanAportes.WOWII.Conj212

@[expose] public section

/-! WOWII 214 es falsa en el triángulo con un camino de tres vértices nuevos colgado de cada
vértice (12 vértices), el ejemplo del docstring: λ máximo es 2 y lo alcanzan 9 vértices, el número de
2-dominación del complemento es 3 ({0, 1, 2}) y la búsqueda exhaustiva no encuentra camino hamiltoniano. -/

namespace Aportes.WOWII214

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

def E : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (4, 5), (1, 6), (6, 7), (7, 8), (2, 9), (9, 10), (10, 11)]

def G : SimpleGraph (Fin 12) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

def NBL : List (List (Fin 12)) :=
  [[1, 2, 3],
  [0, 2, 6],
  [0, 1, 9],
  [0, 4],
  [3, 5],
  [4],
  [1, 7],
  [6, 8],
  [7],
  [2, 10],
  [9, 11],
  [10]]

def nb (v : Fin 12) : List (Fin 12) := NBL.getD v.val []

theorem vecinos : ∀ v w : Fin 12, G.Adj v w → w ∈ nb v := by decide +kernel

theorem sin_ham : ¬ ∃ a b : Fin 12, ∃ p : G.Walk a b, p.IsHamiltonian :=
  sin_hamiltoniano G nb vecinos (by decide +kernel)

theorem up_0 : indepNeighborsCard G 0 ≤ 2 :=
  lam_le_cub G 0 (k := 2) ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_1 : indepNeighborsCard G 1 ≤ 2 :=
  lam_le_cub G 1 (k := 2) ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_2 : indepNeighborsCard G 2 ≤ 2 :=
  lam_le_cub G 2 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] (by decide +kernel)

theorem up_3 : indepNeighborsCard G 3 ≤ 2 :=
  lam_le_cub G 3 (k := 2) ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_4 : indepNeighborsCard G 4 ≤ 2 :=
  lam_le_cub G 4 (k := 2) ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_5 : indepNeighborsCard G 5 ≤ 2 :=
  lam_le_cub G 5 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_6 : indepNeighborsCard G 6 ≤ 2 :=
  lam_le_cub G 6 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] (by decide +kernel)

theorem up_7 : indepNeighborsCard G 7 ≤ 2 :=
  lam_le_cub G 7 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] (by decide +kernel)

theorem up_8 : indepNeighborsCard G 8 ≤ 2 :=
  lam_le_cub G 8 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_9 : indepNeighborsCard G 9 ≤ 2 :=
  lam_le_cub G 9 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] (by decide +kernel)

theorem up_10 : indepNeighborsCard G 10 ≤ 2 :=
  lam_le_cub G 10 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] (by decide +kernel)

theorem up_11 : indepNeighborsCard G 11 ≤ 2 :=
  lam_le_cub G 11 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem lam_up : ∀ w : Fin 12, indepNeighborsCard G w ≤ 2 := by
  intro w; fin_cases w
  · exact up_0
  · exact up_1
  · exact up_2
  · exact up_3
  · exact up_4
  · exact up_5
  · exact up_6
  · exact up_7
  · exact up_8
  · exact up_9
  · exact up_10
  · exact up_11

theorem lo_0 : 2 ≤ indepNeighborsCard G 0 :=
  (show 2 = ({1, 3} : Finset _).card by decide).trans_le
    (lam_ge G 0 ({1, 3} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_1 : 2 ≤ indepNeighborsCard G 1 :=
  (show 2 = ({0, 6} : Finset _).card by decide).trans_le
    (lam_ge G 1 ({0, 6} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_2 : 2 ≤ indepNeighborsCard G 2 :=
  (show 2 = ({0, 9} : Finset _).card by decide).trans_le
    (lam_ge G 2 ({0, 9} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_3 : 2 ≤ indepNeighborsCard G 3 :=
  (show 2 = ({0, 4} : Finset _).card by decide).trans_le
    (lam_ge G 3 ({0, 4} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_4 : 2 ≤ indepNeighborsCard G 4 :=
  (show 2 = ({3, 5} : Finset _).card by decide).trans_le
    (lam_ge G 4 ({3, 5} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_6 : 2 ≤ indepNeighborsCard G 6 :=
  (show 2 = ({1, 7} : Finset _).card by decide).trans_le
    (lam_ge G 6 ({1, 7} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_7 : 2 ≤ indepNeighborsCard G 7 :=
  (show 2 = ({6, 8} : Finset _).card by decide).trans_le
    (lam_ge G 7 ({6, 8} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_9 : 2 ≤ indepNeighborsCard G 9 :=
  (show 2 = ({2, 10} : Finset _).card by decide).trans_le
    (lam_ge G 9 ({2, 10} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_10 : 2 ≤ indepNeighborsCard G 10 :=
  (show 2 = ({9, 11} : Finset _).card by decide).trans_le
    (lam_ge G 10 ({9, 11} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lam_lo : ∀ v ∈ ({0, 1, 2, 3, 4, 6, 7, 9, 10} : Finset (Fin 12)), 2 ≤ indepNeighborsCard G v := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lo_0
  · exact lo_1
  · exact lo_2
  · exact lo_3
  · exact lo_4
  · exact lo_6
  · exact lo_7
  · exact lo_9
  · exact lo_10

end Aportes.WOWII214

namespace WrittenOnTheWallII.GraphConjecture214

open SimpleGraph

/--
WOWII [Conjecture 214](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if $3
\gamma_2(\overline{G}) \le |M|$, where $\gamma_2(\overline{G})$ is the $2$-domination number of the
complement, $M = \{v : \lambda(v) = \lambda_{\max}(G)\}$, $\lambda(v)$ is the independence number of
the subgraph induced by the neighbours of $v$, and $\lambda_{\max}(G)$ is its largest value.

The claim is false. Take a triangle and attach a path with three new vertices at each of its
vertices ($12$ vertices). Every Hamiltonian path would have to contain all three attached paths,
which is impossible. Here $\lambda_{\max} = 2$ is attained by $9$ vertices, and
$\gamma_2(\overline{G}) = 3$.
-/
theorem conjecture214 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      3 * Gᶜ.kDominationNumber 2 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := open Aportes.WOWII214 SimpleGraph in by
  intro h
  have hb := h (Fin 12) G conexo (by decide)
  simp only at hb
  have hk : Gᶜ.kDominationNumber 2 ≤ 3 :=
    (kDominationNumber_le_of_isKDominating Gᶜ (D := {0, 1, 2}) (by decide +kernel)).trans (by decide)
  refine sin_ham (hb ((Nat.mul_le_mul_left 3 hk).trans ?_))
  refine le_trans (show 3 * 3 ≤ ({0, 1, 2, 3, 4, 6, 7, 9, 10} : Finset (Fin 12)).card by decide)
    (Finset.card_le_card fun v hv => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun w => (lam_up w).trans (lam_lo v hv)

end WrittenOnTheWallII.GraphConjecture214
