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
import LeanAportes.WOWII.Conj204

@[expose] public section

/-! WOWII 210 es falsa en el grafo del docstring: K6 en {0..5}, el vértice 6 unido a cuatro de sus
vértices, una hoja 7 y un camino 6-8-9 (10 vértices). La mediana inferior de los grados del complemento
es 3 y todo vértice tiene λ ≥ 2 en el complemento, así que la hipótesis se cumple; la búsqueda exhaustiva
no encuentra camino hamiltoniano (quitar 6 deja tres ramas). -/

namespace Aportes.WOWII210

open SimpleGraph

/-- Ordenar ascendente un multiconjunto da la lista `l` si `l` ya está ordenada y tiene los
mismos elementos. -/
theorem sort_le_eq_of (s : Multiset ℕ) (l : List ℕ) (hp : (l : Multiset ℕ) = s)
    (hs : l.Pairwise (· ≤ ·)) : s.sort (· ≤ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq s _).trans hp.symm)).eq_of_pairwise'
    (Multiset.pairwise_sort s _) hs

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

def E : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (6, 0), (6, 1), (6, 2), (6, 3), (6, 7), (6, 8), (8, 9)]

def G : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

def NBL : List (List (Fin 10)) :=
  [[1, 2, 3, 4, 5, 6],
  [0, 2, 3, 4, 5, 6],
  [0, 1, 3, 4, 5, 6],
  [0, 1, 2, 4, 5, 6],
  [0, 1, 2, 3, 5],
  [0, 1, 2, 3, 4],
  [0, 1, 2, 3, 7, 8],
  [6],
  [6, 9],
  [8]]

def nb (v : Fin 10) : List (Fin 10) := NBL.getD v.val []

theorem vecinos : ∀ v w : Fin 10, G.Adj v w → w ∈ nb v := by decide +kernel

theorem sin_ham : ¬ ∃ a b : Fin 10, ∃ p : G.Walk a b, p.IsHamiltonian :=
  sin_hamiltoniano G nb vecinos (by decide +kernel)

theorem secuencia : degreeSequence Gᶜ = [3, 3, 3, 3, 3, 4, 4, 7, 8, 8] :=
  sort_le_eq_of _ _ (by decide +kernel) (by decide)

theorem lo_0 : 2 ≤ indepNeighborsCard Gᶜ 0 :=
  (show 2 = ({8, 9} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 0 ({8, 9} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_1 : 2 ≤ indepNeighborsCard Gᶜ 1 :=
  (show 2 = ({8, 9} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 1 ({8, 9} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_2 : 2 ≤ indepNeighborsCard Gᶜ 2 :=
  (show 2 = ({8, 9} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 2 ({8, 9} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_3 : 2 ≤ indepNeighborsCard Gᶜ 3 :=
  (show 2 = ({8, 9} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 3 ({8, 9} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_4 : 2 ≤ indepNeighborsCard Gᶜ 4 :=
  (show 2 = ({6, 7} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 4 ({6, 7} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_5 : 2 ≤ indepNeighborsCard Gᶜ 5 :=
  (show 2 = ({6, 7} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 5 ({6, 7} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_6 : 2 ≤ indepNeighborsCard Gᶜ 6 :=
  (show 2 = ({4, 5} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 6 ({4, 5} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_7 : 2 ≤ indepNeighborsCard Gᶜ 7 :=
  (show 2 = ({0, 1} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 7 ({0, 1} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_8 : 2 ≤ indepNeighborsCard Gᶜ 8 :=
  (show 2 = ({0, 1} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 8 ({0, 1} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lo_9 : 2 ≤ indepNeighborsCard Gᶜ 9 :=
  (show 2 = ({0, 1} : Finset _).card by decide).trans_le
    (lam_ge Gᶜ 9 ({0, 1} : Finset _) (by decide +kernel) (by decide +kernel))

theorem lam_lo : ∀ v : Fin 10, 2 ≤ indepNeighborsCard Gᶜ v := by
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

end Aportes.WOWII210

namespace WrittenOnTheWallII.GraphConjecture210

open SimpleGraph

/--
WOWII [Conjecture 210](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$$\tfrac{2}{3} \, \text{lower median}(\overline{G}) \le \lambda_{\min}(\overline{G}),$$
where the lower median is the entry $d_{\lceil n/2 \rceil}$ of the degree sequence
$d_1 \le \dots \le d_n$ of the complement $\overline{G}$, and $\lambda_{\min}(\overline{G})$ is the
smallest independence number of the subgraph of $\overline{G}$ induced by the neighbours of a
vertex. The statement writes the condition as a bound for every vertex.

The claim is false. Take $K_6$ and a new vertex $c$ adjacent to four of its vertices, and attach to
$c$ a leaf and a path with two new vertices ($10$ vertices). Three branches meet at $c$, so there is
no Hamiltonian path. The lower median degree of the complement is $3$ and
$\lambda_{\min}(\overline{G}) = 2$.
-/
theorem conjecture210 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      (∀ v, (2 / 3 : ℝ) * (degreeSequence Gᶜ).getD ((Fintype.card α - 1) / 2) 0 ≤
          indepNeighborsCard Gᶜ v) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := open Aportes.WOWII210 SimpleGraph in by
  intro h
  have hb := h (Fin 10) G conexo (by decide)
  refine sin_ham (hb fun v => ?_)
  rw [secuencia, show ([3, 3, 3, 3, 3, 4, 4, 7, 8, 8] : List ℕ).getD ((Fintype.card (Fin 10) - 1) / 2) 0 = 3 by decide]
  have := lam_lo v
  have h2 : (2 : ℝ) ≤ indepNeighborsCard Gᶜ v := by exact_mod_cast this
  norm_num
  linarith

end WrittenOnTheWallII.GraphConjecture210
