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
import LeanAportes.WOWII.Conj128

@[expose] public section

/-! WOWII 132 es falsa en el grafo de 11 vértices del docstring: el radio es 3, el único vértice
de grado mínimo es 10 y su único vecino es 7, así que el lado izquierdo vale 6; una búsqueda exhaustiva
de caminos inducidos, verificada (busca_ind_completa), muestra que ninguno tiene 6 vértices. -/

namespace Aportes.WOWII132

open SimpleGraph

/-- Camino inducido escrito como lista: consecutivos adyacentes, sin repetir y sin cuerdas. -/
def Ind {α : Type} (G : SimpleGraph α) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.Adj a b ∧ a ∉ b :: rest ∧ (∀ x ∈ rest, ¬ G.Adj a x) ∧ Ind G (b :: rest)

theorem Ind.cola {α : Type} {G : SimpleGraph α} {a : α} {l : List α} (h : Ind G (a :: l)) :
    Ind G l := by
  cases l with
  | nil => trivial
  | cons b r => exact h.2.2.2

theorem Ind.derecha {α : Type} {G : SimpleGraph α} (l₁ : List α) {l₂ : List α}
    (h : Ind G (l₁ ++ l₂)) : Ind G l₂ := by
  induction l₁ with
  | nil => simpa using h
  | cons a l ih => exact ih (Ind.cola h)

theorem Ind.izquierda {α : Type} {G : SimpleGraph α} {l₂ : List α} :
    ∀ l₁ : List α, Ind G (l₁ ++ l₂) → Ind G l₁
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: r, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, fun hm => h2 ?_, fun x hx => h3 x (List.mem_append_left _ hx),
      Ind.izquierda (b :: r) h4⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)

/-- Búsqueda de caminos inducidos que se extienden por la cabeza. -/
def busca_ind {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (nb : α → List α) : ℕ → List α → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, v :: path => (nb v).any fun w => !((v :: path).contains w) &&
      path.all (fun x => !decide (G.Adj w x)) && busca_ind G nb k (w :: v :: path)

theorem busca_ind_completa {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (nb : α → List α) (hnb : ∀ v w, G.Adj v w → w ∈ nb v) (m : List α) : ∀ path : List α,
    path ≠ [] → Ind G (m ++ path) → busca_ind G nb m.length path = true := by
  induction m using List.reverseRecOn with
  | nil => intro path _ _; simp [busca_ind]
  | append_singleton m' w ih =>
    intro path hne hI
    obtain ⟨v, path', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hI' : Ind G (m' ++ w :: v :: path') := by simpa using hI
    obtain ⟨hadj, hnot, hnon, -⟩ := Ind.derecha m' hI'
    have hrec := ih (w :: v :: path') (by simp) hI'
    rw [List.length_append, List.length_singleton]
    refine List.any_eq_true.mpr ⟨w, hnb v w hadj.symm, ?_⟩
    have e1 : (v :: path').contains w = false := by simpa using hnot
    have e2 : path'.all (fun x => !decide (G.Adj w x)) = true :=
      List.all_eq_true.mpr fun x hx => by simpa using hnon x hx
    rw [e1, e2, hrec]
    rfl

/-- Un camino inducido en el sentido de `isInducedPath` (índices) lo es en el de `Ind`. -/
theorem ind_de_isInducedPath {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∀ l : List α, G.isInducedPath l → Ind G l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: r, ⟨hnd, hadj⟩ => by
    refine ⟨?_, (List.nodup_cons.mp hnd).1, fun x hx => ?_, ?_⟩
    · exact (hadj ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (Or.inl rfl)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      intro h
      have := (hadj ⟨0, by simp⟩ ⟨k + 2, by simp; omega⟩).mp (by simpa using h)
      simp at this
    · refine ind_de_isInducedPath G (b :: r) ⟨(List.nodup_cons.mp hnd).2, fun i j => ?_⟩
      have := hadj i.succ j.succ
      simp only [List.get_eq_getElem, Fin.val_succ, List.length_cons] at this ⊢
      simp only [List.getElem_cons_succ] at this
      rw [this]
      omega

theorem max_getD_le {S : Finset ℕ} {k : ℕ} (h : ∀ a ∈ S, a ≤ k) : S.max.getD 0 ≤ k := by
  match hm : S.max with
  | ⊥ => exact Nat.zero_le _
  | (m : ℕ) => exact h m (Finset.mem_of_max hm)

/-- Si ninguna búsqueda de `k + 1` vértices tiene éxito, todo camino inducido tiene a lo más `k`. -/
theorem path_le {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (nb : α → List α) (hnb : ∀ v w, G.Adj v w → w ∈ nb v) (k : ℕ)
    (h : ∀ v : α, busca_ind G nb k [v] = false) : G.path ≤ k := by
  have largo : ∀ l : List α, G.isInducedPath l → l.length ≤ k := by
    intro l hl
    by_contra hlt
    have hI := ind_de_isInducedPath G l hl
    have hI6 : Ind G (l.take (k + 1)) :=
      Ind.izquierda (l₂ := l.drop (k + 1)) _ (by rw [List.take_append_drop]; exact hI)
    have hl6 : (l.take (k + 1)).length = k + 1 := by simp; omega
    have hne : l.take (k + 1) ≠ [] := fun he => by rw [he] at hl6; simp at hl6
    have hsplit := List.dropLast_append_getLast hne
    have := busca_ind_completa G nb hnb (l.take (k + 1)).dropLast [(l.take (k + 1)).getLast hne]
      (by simp) (by rw [hsplit]; exact hI6)
    rw [List.length_dropLast, hl6, Nat.add_sub_cancel, h] at this
    exact Bool.false_ne_true this
  unfold SimpleGraph.path
  dsimp only
  apply max_getD_le
  intro a ha
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨l, rfl, hl⟩ := hs
  exact (List.toFinset_card_le l).trans (largo l hl)

def E : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 9), (6, 7), (6, 9), (7, 10)]

def G : SimpleGraph (Fin 11) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

def NBL : List (List (Fin 11)) :=
  [[1, 2],
  [0, 2],
  [0, 1, 3, 4, 5, 6],
  [2, 7, 8],
  [2, 7, 8],
  [2, 7, 9],
  [2, 7, 9],
  [3, 4, 5, 6, 10],
  [3, 4],
  [5, 6],
  [7]]

def nb (v : Fin 11) : List (Fin 11) := NBL.getD v.val []

theorem vecinos : ∀ v w : Fin 11, G.Adj v w → w ∈ nb v := by decide +kernel

theorem camino : G.path ≤ 5 := path_le G nb vecinos 5 (by decide +kernel)

theorem radio : G.radius.toNat = 3 := by
  rw [radius_eq_computable G conexo, show computable_radius G = 3 by decide +kernel]
  rfl

theorem grado_min : G.minDegree = 1 :=
  le_antisymm ((G.minDegree_le_degree 10).trans (by decide +kernel))
    (G.le_minDegree_of_forall_le_degree 1 (by decide +kernel))

theorem vecinos_A (i₁ : DecidablePred fun v => G.degree v = G.minDegree)
    (i₂ : DecidablePred fun v =>
      ∃ u ∈ @Finset.filter _ (fun v => G.degree v = G.minDegree) i₁ Finset.univ, G.Adj u v) :
    (@Finset.filter _ _ i₂ Finset.univ).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨7, ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, grado_min]
  revert v
  decide +kernel

end Aportes.WOWII132

namespace WrittenOnTheWallII.GraphConjecture132

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 132](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{path}(G) \ge \frac{2 \, \mathrm{rad}(G)}{|N(A)|},$$
where $\mathrm{path}(G)$ is the order of a largest induced path, $\mathrm{rad}(G)$ is the radius,
$A$ is the set of vertices of minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex
of $A$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}1$, $0\text{-}2$,
$1\text{-}2$, $2\text{-}3$, $2\text{-}4$, $2\text{-}5$, $2\text{-}6$, $3\text{-}7$, $3\text{-}8$,
$4\text{-}7$, $4\text{-}8$, $5\text{-}7$, $5\text{-}9$, $6\text{-}7$, $6\text{-}9$ and
$7\text{-}10$. Here $\mathrm{path} = 5$, $\mathrm{rad} = 3$, $A = \{10\}$ and $N(A) = \{7\}$, so the
right side is $6$.
-/
theorem conjecture132 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (2 * G.radius.toNat : ℝ) / NA.card ≤ G.path := open Aportes.WOWII132 SimpleGraph in by
  intro h
  have hb := h (Fin 11) G conexo
  simp only at hb
  rw [vecinos_A, radio] at hb
  norm_num at hb
  have := camino
  omega

end WrittenOnTheWallII.GraphConjecture132
