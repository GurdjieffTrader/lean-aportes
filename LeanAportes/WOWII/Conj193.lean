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
import LeanAportes.WOWII.Conj132

@[expose] public section

/-! WOWII 193 es falsa en el grafo del docstring: dos copias del 8-ciclo u0..u7 con las cuerdas u1u7 y u3u5 ({0..7} y {8..15}),
con las copias de u0 unidas por el camino 0-16-8 y las de u4 por 4-17-12 (18 vértices). Todo vértice tiene λ = 2,
así que M es todo el grafo (18), y el penúltimo grado del complemento es 15; la búsqueda exhaustiva no
encuentra camino hamiltoniano. -/

namespace Aportes.WOWII193

open SimpleGraph

/-- Ordenar ascendente un multiconjunto da la lista `l` si `l` ya está ordenada y tiene los
mismos elementos. -/
theorem sort_le_eq_of (s : Multiset ℕ) (l : List ℕ) (hp : (l : Multiset ℕ) = s)
    (hs : l.Pairwise (· ≤ ·)) : s.sort (· ≤ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq s _).trans hp.symm)).eq_of_pairwise'
    (Multiset.pairwise_sort s _) hs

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

def E : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (1, 7), (3, 5), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 8), (9, 15), (11, 13), (0, 16), (16, 8), (4, 17), (17, 12)]

def G : SimpleGraph (Fin 18) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

def NBL : List (List (Fin 18)) :=
  [[1, 7, 16],
  [0, 2, 7],
  [1, 3],
  [2, 4, 5],
  [3, 5, 17],
  [3, 4, 6],
  [5, 7],
  [0, 1, 6],
  [9, 15, 16],
  [8, 10, 15],
  [9, 11],
  [10, 12, 13],
  [11, 13, 17],
  [11, 12, 14],
  [13, 15],
  [8, 9, 14],
  [0, 8],
  [4, 12]]

def nb (v : Fin 18) : List (Fin 18) := NBL.getD v.val []

theorem vecinos : ∀ v w : Fin 18, G.Adj v w → w ∈ nb v := by decide +kernel

theorem sin_ham : ¬ ∃ a b : Fin 18, ∃ p : G.Walk a b, p.IsHamiltonian :=
  sin_hamiltoniano G nb vecinos (by decide +kernel)

theorem up_0 : indepNeighborsCard G 0 ≤ 2 :=
  lam_le_cub G 0 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] (by decide +kernel)

theorem up_1 : indepNeighborsCard G 1 ≤ 2 :=
  lam_le_cub G 1 (k := 2) ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_2 : indepNeighborsCard G 2 ≤ 2 :=
  lam_le_cub G 2 (k := 2) ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_3 : indepNeighborsCard G 3 ≤ 2 :=
  lam_le_cub G 3 (k := 2) ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_4 : indepNeighborsCard G 4 ≤ 2 :=
  lam_le_cub G 4 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] (by decide +kernel)

theorem up_5 : indepNeighborsCard G 5 ≤ 2 :=
  lam_le_cub G 5 (k := 2) ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_6 : indepNeighborsCard G 6 ≤ 2 :=
  lam_le_cub G 6 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_7 : indepNeighborsCard G 7 ≤ 2 :=
  lam_le_cub G 7 (k := 2) ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_8 : indepNeighborsCard G 8 ≤ 2 :=
  lam_le_cub G 8 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] (by decide +kernel)

theorem up_9 : indepNeighborsCard G 9 ≤ 2 :=
  lam_le_cub G 9 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_10 : indepNeighborsCard G 10 ≤ 2 :=
  lam_le_cub G 10 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_11 : indepNeighborsCard G 11 ≤ 2 :=
  lam_le_cub G 11 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] (by decide +kernel)

theorem up_12 : indepNeighborsCard G 12 ≤ 2 :=
  lam_le_cub G 12 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] (by decide +kernel)

theorem up_13 : indepNeighborsCard G 13 ≤ 2 :=
  lam_le_cub G 13 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] (by decide +kernel)

theorem up_14 : indepNeighborsCard G 14 ≤ 2 :=
  lam_le_cub G 14 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] (by decide +kernel)

theorem up_15 : indepNeighborsCard G 15 ≤ 2 :=
  lam_le_cub G 15 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] (by decide +kernel)

theorem up_16 : indepNeighborsCard G 16 ≤ 2 :=
  lam_le_cub G 16 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem up_17 : indepNeighborsCard G 17 ≤ 2 :=
  lam_le_cub G 17 (k := 2) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] (by decide +kernel)

theorem lam_up : ∀ w : Fin 18, indepNeighborsCard G w ≤ 2 := by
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
  · exact up_12
  · exact up_13
  · exact up_14
  · exact up_15
  · exact up_16
  · exact up_17

theorem lo_0 : 2 ≤ indepNeighborsCard G 0 :=
  (show 2 = ({1, 16} : Finset _).card by decide).trans_le
    (lam_ge G 0 ({1, 16} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_1 : 2 ≤ indepNeighborsCard G 1 :=
  (show 2 = ({0, 2} : Finset _).card by decide).trans_le
    (lam_ge G 1 ({0, 2} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_2 : 2 ≤ indepNeighborsCard G 2 :=
  (show 2 = ({1, 3} : Finset _).card by decide).trans_le
    (lam_ge G 2 ({1, 3} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_3 : 2 ≤ indepNeighborsCard G 3 :=
  (show 2 = ({2, 4} : Finset _).card by decide).trans_le
    (lam_ge G 3 ({2, 4} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_4 : 2 ≤ indepNeighborsCard G 4 :=
  (show 2 = ({3, 17} : Finset _).card by decide).trans_le
    (lam_ge G 4 ({3, 17} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_5 : 2 ≤ indepNeighborsCard G 5 :=
  (show 2 = ({3, 6} : Finset _).card by decide).trans_le
    (lam_ge G 5 ({3, 6} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_6 : 2 ≤ indepNeighborsCard G 6 :=
  (show 2 = ({5, 7} : Finset _).card by decide).trans_le
    (lam_ge G 6 ({5, 7} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_7 : 2 ≤ indepNeighborsCard G 7 :=
  (show 2 = ({0, 6} : Finset _).card by decide).trans_le
    (lam_ge G 7 ({0, 6} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_8 : 2 ≤ indepNeighborsCard G 8 :=
  (show 2 = ({9, 16} : Finset _).card by decide).trans_le
    (lam_ge G 8 ({9, 16} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_9 : 2 ≤ indepNeighborsCard G 9 :=
  (show 2 = ({8, 10} : Finset _).card by decide).trans_le
    (lam_ge G 9 ({8, 10} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_10 : 2 ≤ indepNeighborsCard G 10 :=
  (show 2 = ({9, 11} : Finset _).card by decide).trans_le
    (lam_ge G 10 ({9, 11} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_11 : 2 ≤ indepNeighborsCard G 11 :=
  (show 2 = ({10, 12} : Finset _).card by decide).trans_le
    (lam_ge G 11 ({10, 12} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_12 : 2 ≤ indepNeighborsCard G 12 :=
  (show 2 = ({11, 17} : Finset _).card by decide).trans_le
    (lam_ge G 12 ({11, 17} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_13 : 2 ≤ indepNeighborsCard G 13 :=
  (show 2 = ({11, 14} : Finset _).card by decide).trans_le
    (lam_ge G 13 ({11, 14} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_14 : 2 ≤ indepNeighborsCard G 14 :=
  (show 2 = ({13, 15} : Finset _).card by decide).trans_le
    (lam_ge G 14 ({13, 15} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_15 : 2 ≤ indepNeighborsCard G 15 :=
  (show 2 = ({8, 14} : Finset _).card by decide).trans_le
    (lam_ge G 15 ({8, 14} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_16 : 2 ≤ indepNeighborsCard G 16 :=
  (show 2 = ({0, 8} : Finset _).card by decide).trans_le
    (lam_ge G 16 ({0, 8} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_17 : 2 ≤ indepNeighborsCard G 17 :=
  (show 2 = ({4, 12} : Finset _).card by decide).trans_le
    (lam_ge G 17 ({4, 12} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lam_lo : ∀ v : Fin 18, 2 ≤ indepNeighborsCard G v := by
  intro v; fin_cases v
  · exact lo_0
  · exact lo_1
  · exact lo_2
  · exact lo_3
  · exact lo_4
  · exact lo_5
  · exact lo_6
  · exact lo_7
  · exact lo_8
  · exact lo_9
  · exact lo_10
  · exact lo_11
  · exact lo_12
  · exact lo_13
  · exact lo_14
  · exact lo_15
  · exact lo_16
  · exact lo_17

theorem secuencia : degreeSequence Gᶜ = [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15] :=
  sort_le_eq_of _ _ (by decide +kernel) (by decide)

end Aportes.WOWII193

namespace WrittenOnTheWallII.GraphConjecture193

open SimpleGraph

/--
WOWII [Conjecture 193](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$1 + \Sigma(\overline{G}) \le |\{v : \lambda(v) = \lambda_{\max}(G)\}|,$$
where $\Sigma(\overline{G})$ is the second largest entry of the degree sequence of the complement,
$\lambda(v)$ is the independence number of the subgraph induced by the neighbours of $v$, and
$\lambda_{\max}(G)$ is its largest value.

The claim is false. Take two copies of the $8$-cycle $u_0 \dots u_7$ with the chords $u_1 u_7$ and
$u_3 u_5$. Join the two copies of $u_0$ by a path of length $2$, and do the same for the two copies
of $u_4$ ($18$ vertices). This graph has no Hamiltonian path. Every vertex has $\lambda(v) = 2$, so
the right side is $18$, and $\Sigma(\overline{G}) = 15$.
-/
theorem conjecture193 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      1 + (degreeSequence Gᶜ).getD (Fintype.card α - 2) 0 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := open Aportes.WOWII193 SimpleGraph in by
  intro h
  have hb := h (Fin 18) G conexo (by decide)
  simp only at hb
  refine sin_ham (hb ?_)
  rw [secuencia]
  refine le_trans (show 1 + ([14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15] : List ℕ).getD (Fintype.card (Fin 18) - 2) 0
      ≤ (Finset.univ : Finset (Fin 18)).card by decide) (Finset.card_le_card fun v _ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun w => (lam_up w).trans (lam_lo v)

end WrittenOnTheWallII.GraphConjecture193
