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
import LeanAportes.WOWII.Conj21

@[expose] public section

/-! WOWII 22 es falsa en el grafo de 42 vértices del docstring: la periferia es {0, 1}, la distancia
media desde ella es 168/82 y la distancia media del grafo es 4308/1722, así que el lado izquierdo da 6
y el derecho 5. Las distancias salen de una tabla certificada: diagonal 0, un vecino un paso más cerca
y variación de a lo más 1 por arista. -/

namespace Aportes.WOWII22

open SimpleGraph

/-- Si una tabla `T` vale 0 en la diagonal, cada vértice tiene un vecino un paso más cerca y
`T u ·` cambia a lo más en 1 a lo largo de una arista, entonces `T` es la distancia. -/
theorem dist_eq_of_cert {α : Type} (G : SimpleGraph α) (T : α → α → ℕ) (h0 : ∀ u, T u u = 0)
    (hstep : ∀ u v, u ≠ v → ∃ w, G.Adj v w ∧ T u w + 1 = T u v)
    (hlip : ∀ u v w, G.Adj v w → T u w ≤ T u v + 1) (u v : α) : G.dist u v = T u v := by
  have hwalk : ∀ n v, T u v = n → ∃ p : G.Walk u v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases huv : u = v
      · subst huv; exact ⟨Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hstep u v huv; omega
    | succ n ih =>
      intro v hv
      have huv : u ≠ v := by rintro rfl; rw [h0] at hv; omega
      obtain ⟨w, hvw, hw⟩ := hstep u v huv
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by simp [hp]⟩
  have hlow : ∀ x (p : G.Walk x v), T u v ≤ T u x + p.length := by
    intro x p
    induction p with
    | nil => simp
    | cons h p ih => have := hlip u _ _ h; simp only [Walk.length_cons]; omega
  obtain ⟨p, hp⟩ := hwalk _ v rfl
  apply le_antisymm
  · exact (dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := hlow u q
    rw [h0] at this
    omega

/-- La clique {2..6}, el vértice 0 unido a ella, el 1 unido a {7..11} y 12 + j unido a 2 + j % 5
y a 7 + j % 5. -/
def r (a b : Fin 42) : Prop :=
  (2 ≤ a.val ∧ a.val ≤ 6 ∧ 2 ≤ b.val ∧ b.val ≤ 6) ∨ (a.val = 0 ∧ 2 ≤ b.val ∧ b.val ≤ 6) ∨
    (a.val = 1 ∧ 7 ≤ b.val ∧ b.val ≤ 11) ∨
    (12 ≤ a.val ∧ (b.val = 2 + (a.val - 12) % 5 ∨ b.val = 7 + (a.val - 12) % 5))

instance : DecidableRel r := fun a b => by unfold r; infer_instance

def G : SimpleGraph (Fin 42) := SimpleGraph.fromRel r

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (r a b ∨ r b a)))

theorem conexo : G.Connected := by decide +kernel

def TD : List (List ℕ) :=
  [[0, 4, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [4, 0, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [1, 3, 0, 1, 1, 1, 1, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2],
  [1, 3, 1, 0, 1, 1, 1, 3, 2, 3, 3, 3, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2],
  [1, 3, 1, 1, 0, 1, 1, 3, 3, 2, 3, 3, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2],
  [1, 3, 1, 1, 1, 0, 1, 3, 3, 3, 2, 3, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2],
  [1, 3, 1, 1, 1, 1, 0, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1],
  [3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3],
  [3, 1, 3, 2, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3],
  [3, 1, 3, 3, 2, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3],
  [3, 1, 3, 3, 3, 2, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3],
  [3, 1, 3, 3, 3, 3, 2, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1],
  [2, 2, 1, 2, 2, 2, 2, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3],
  [2, 2, 2, 1, 2, 2, 2, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3],
  [2, 2, 2, 2, 1, 2, 2, 3, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3],
  [2, 2, 2, 2, 2, 1, 2, 3, 3, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3],
  [2, 2, 2, 2, 2, 2, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2],
  [2, 2, 1, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3],
  [2, 2, 2, 1, 2, 2, 2, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3],
  [2, 2, 2, 2, 1, 2, 2, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3],
  [2, 2, 2, 2, 2, 1, 2, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3],
  [2, 2, 2, 2, 2, 2, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2],
  [2, 2, 1, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3],
  [2, 2, 2, 1, 2, 2, 2, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3],
  [2, 2, 2, 2, 1, 2, 2, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3],
  [2, 2, 2, 2, 2, 1, 2, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3],
  [2, 2, 2, 2, 2, 2, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2],
  [2, 2, 1, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3],
  [2, 2, 2, 1, 2, 2, 2, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3],
  [2, 2, 2, 2, 1, 2, 2, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3],
  [2, 2, 2, 2, 2, 1, 2, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3],
  [2, 2, 2, 2, 2, 2, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2],
  [2, 2, 1, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3, 3],
  [2, 2, 2, 1, 2, 2, 2, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3, 3],
  [2, 2, 2, 2, 1, 2, 2, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3, 3],
  [2, 2, 2, 2, 2, 1, 2, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2, 3],
  [2, 2, 2, 2, 2, 2, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3, 2],
  [2, 2, 1, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3, 3],
  [2, 2, 2, 1, 2, 2, 2, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3, 3],
  [2, 2, 2, 2, 1, 2, 2, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3, 3],
  [2, 2, 2, 2, 2, 1, 2, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0, 3],
  [2, 2, 2, 2, 2, 2, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 2, 3, 3, 3, 3, 0]]

def PD : List (List (Fin 42)) :=
  [[0, 7, 0, 0, 0, 0, 0, 12, 13, 14, 15, 16, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [2, 1, 12, 13, 14, 15, 16, 1, 1, 1, 1, 1, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11],
  [2, 7, 2, 2, 2, 2, 2, 12, 13, 14, 15, 16, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [3, 8, 3, 3, 3, 3, 3, 12, 13, 14, 15, 16, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [4, 9, 4, 4, 4, 4, 4, 12, 13, 14, 15, 16, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [5, 10, 5, 5, 5, 5, 5, 12, 13, 14, 15, 16, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [6, 11, 6, 6, 6, 6, 6, 12, 13, 14, 15, 16, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [2, 7, 12, 2, 2, 2, 2, 7, 1, 1, 1, 1, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11],
  [3, 8, 3, 13, 3, 3, 3, 1, 8, 1, 1, 1, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11],
  [4, 9, 4, 4, 14, 4, 4, 1, 1, 9, 1, 1, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11],
  [5, 10, 5, 5, 5, 15, 5, 1, 1, 1, 10, 1, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11],
  [6, 11, 6, 6, 6, 6, 16, 1, 1, 1, 1, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11, 7, 8, 9, 10, 11],
  [2, 7, 12, 2, 2, 2, 2, 12, 1, 1, 1, 1, 12, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [3, 8, 3, 13, 3, 3, 3, 1, 13, 1, 1, 1, 2, 13, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [4, 9, 4, 4, 14, 4, 4, 1, 1, 14, 1, 1, 2, 3, 14, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [5, 10, 5, 5, 5, 15, 5, 1, 1, 1, 15, 1, 2, 3, 4, 15, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [6, 11, 6, 6, 6, 6, 16, 1, 1, 1, 1, 16, 2, 3, 4, 5, 16, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [2, 7, 17, 2, 2, 2, 2, 17, 1, 1, 1, 1, 2, 3, 4, 5, 6, 17, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [3, 8, 3, 18, 3, 3, 3, 1, 18, 1, 1, 1, 2, 3, 4, 5, 6, 2, 18, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [4, 9, 4, 4, 19, 4, 4, 1, 1, 19, 1, 1, 2, 3, 4, 5, 6, 2, 3, 19, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [5, 10, 5, 5, 5, 20, 5, 1, 1, 1, 20, 1, 2, 3, 4, 5, 6, 2, 3, 4, 20, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [6, 11, 6, 6, 6, 6, 21, 1, 1, 1, 1, 21, 2, 3, 4, 5, 6, 2, 3, 4, 5, 21, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [2, 7, 22, 2, 2, 2, 2, 22, 1, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 22, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [3, 8, 3, 23, 3, 3, 3, 1, 23, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 23, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [4, 9, 4, 4, 24, 4, 4, 1, 1, 24, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 24, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [5, 10, 5, 5, 5, 25, 5, 1, 1, 1, 25, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 25, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [6, 11, 6, 6, 6, 6, 26, 1, 1, 1, 1, 26, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 26, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [2, 7, 27, 2, 2, 2, 2, 27, 1, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 27, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [3, 8, 3, 28, 3, 3, 3, 1, 28, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 28, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [4, 9, 4, 4, 29, 4, 4, 1, 1, 29, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 29, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [5, 10, 5, 5, 5, 30, 5, 1, 1, 1, 30, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 30, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [6, 11, 6, 6, 6, 6, 31, 1, 1, 1, 1, 31, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 31, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [2, 7, 32, 2, 2, 2, 2, 32, 1, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 32, 3, 4, 5, 6, 2, 3, 4, 5, 6],
  [3, 8, 3, 33, 3, 3, 3, 1, 33, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 33, 4, 5, 6, 2, 3, 4, 5, 6],
  [4, 9, 4, 4, 34, 4, 4, 1, 1, 34, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 34, 5, 6, 2, 3, 4, 5, 6],
  [5, 10, 5, 5, 5, 35, 5, 1, 1, 1, 35, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 35, 6, 2, 3, 4, 5, 6],
  [6, 11, 6, 6, 6, 6, 36, 1, 1, 1, 1, 36, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 36, 2, 3, 4, 5, 6],
  [2, 7, 37, 2, 2, 2, 2, 37, 1, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 37, 3, 4, 5, 6],
  [3, 8, 3, 38, 3, 3, 3, 1, 38, 1, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 38, 4, 5, 6],
  [4, 9, 4, 4, 39, 4, 4, 1, 1, 39, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 39, 5, 6],
  [5, 10, 5, 5, 5, 40, 5, 1, 1, 1, 40, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 40, 6],
  [6, 11, 6, 6, 6, 6, 41, 1, 1, 1, 1, 41, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 2, 3, 4, 5, 41]]

def NB : List (List (Fin 42)) :=
  [[2, 3, 4, 5, 6],
  [7, 8, 9, 10, 11],
  [0, 3, 4, 5, 6, 12, 17, 22, 27, 32, 37],
  [0, 2, 4, 5, 6, 13, 18, 23, 28, 33, 38],
  [0, 2, 3, 5, 6, 14, 19, 24, 29, 34, 39],
  [0, 2, 3, 4, 6, 15, 20, 25, 30, 35, 40],
  [0, 2, 3, 4, 5, 16, 21, 26, 31, 36, 41],
  [1, 12, 17, 22, 27, 32, 37],
  [1, 13, 18, 23, 28, 33, 38],
  [1, 14, 19, 24, 29, 34, 39],
  [1, 15, 20, 25, 30, 35, 40],
  [1, 16, 21, 26, 31, 36, 41],
  [2, 7],
  [3, 8],
  [4, 9],
  [5, 10],
  [6, 11],
  [2, 7],
  [3, 8],
  [4, 9],
  [5, 10],
  [6, 11],
  [2, 7],
  [3, 8],
  [4, 9],
  [5, 10],
  [6, 11],
  [2, 7],
  [3, 8],
  [4, 9],
  [5, 10],
  [6, 11],
  [2, 7],
  [3, 8],
  [4, 9],
  [5, 10],
  [6, 11],
  [2, 7],
  [3, 8],
  [4, 9],
  [5, 10],
  [6, 11]]

def T (u v : Fin 42) : ℕ := (TD.getD u.val []).getD v.val 0

theorem vecinos : ∀ v w : Fin 42, G.Adj v w → w ∈ NB.getD v.val [] := by decide +kernel

theorem distancia (u v : Fin 42) : G.dist u v = T u v := by
  refine dist_eq_of_cert G T (by decide +kernel) (fun u v huv => ⟨(PD.getD u.val []).getD v.val 0, ?_⟩)
    (fun u v w hvw => ?_) u v
  · revert u v; decide +kernel
  · have hl : ∀ u v : Fin 42, ∀ w ∈ NB.getD v.val [], T u w ≤ T u v + 1 := by decide +kernel
    exact hl u v w (vecinos v w hvw)

theorem ecc (v : Fin 42) : computable_eccent G v = Finset.univ.sup (T v) := by
  unfold computable_eccent
  simp only [← dist_eq_computable, distancia]

theorem diametro : computable_ediam G = 4 := by
  unfold computable_ediam
  simp only [← dist_eq_computable, distancia]
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (show ∀ u v : Fin 42, T u v ≤ 4 by decide +kernel) p.1 p.2
  · exact (show 4 = T 0 1 by decide +kernel).trans_le
      (Finset.le_sup (f := fun p : Fin 42 × Fin 42 => T p.1 p.2) (Finset.mem_univ (0, 1)))

open scoped Classical in
theorem periferia :
    (Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices) = {0, 1} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxEccentricityVertices, Set.mem_ofPred_eq,
    eccent_eq_computable G conexo, ediam_eq_computable G conexo, diametro, ecc, Nat.cast_inj]
  revert v; decide +kernel

end Aportes.WOWII22

namespace WrittenOnTheWallII.GraphConjecture22

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 22](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil \ge
\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(V) \right\rceil,$$
where $B$ is the periphery (the vertices of largest eccentricity) and
$\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances $d(b, v)$ over ordered
pairs with $b \in B$, and $\mathrm{dist}_{\mathrm{avg}}(V)$ is the average distance between two
distinct vertices. The register writes the first term as $\mathrm{dist}(B, V)$ and links it to the
definition of $\mathrm{dist}_{\mathrm{avg}}(B, V)$.

The claim is false. Take the vertices $0, \dots, 41$. The vertices $2, \dots, 6$ form a clique, $0$
is adjacent to $2, \dots, 6$, and $1$ is adjacent to $7, \dots, 11$. For $0 \le j \le 29$ and
$i = j \bmod 5$, the vertex $12 + j$ is adjacent to $2 + i$ and $7 + i$. Here $B = \{0, 1\}$,
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 84/41$ and $\mathrm{dist}_{\mathrm{avg}}(V) = 718/287$, so the
left side is $5$ and the right side is $6$. If the pair $\{0, 1\}$ counts once, the average from $B$
is $164/81$ and the left side is still $5$.
-/
theorem conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := open Aportes.WOWII22 SimpleGraph in by
  intro h
  have hb := h (Fin 42) G conexo
  simp only at hb
  rw [periferia] at hb
  simp only [averageDistance, distancia, Fintype.card_fin] at hb
  have hc : ((({0, 1} : Finset (Fin 42)) ×ˢ Finset.univ).filter fun p => 0 < T p.1 p.2).card = 82 := by
    decide +kernel
  have hs : (∑ p ∈ (({0, 1} : Finset (Fin 42)) ×ˢ Finset.univ).filter (fun p => 0 < T p.1 p.2),
      T p.1 p.2) = 168 := by decide +kernel
  have ht : (∑ u : Fin 42, ∑ v : Fin 42, T u v) = 4308 := by decide +kernel
  simp only [← Nat.cast_sum] at hb
  rw [hc, hs, ht, ite_cond_eq_true _ _ (by norm_num), ← not_lt] at hb
  apply hb
  calc ⌈2 * (((168 : ℕ) : ℝ) / ((82 : ℕ) : ℝ))⌉ ≤ 5 := by rw [Int.ceil_le]; norm_num
    _ < _ := by rw [Int.lt_ceil]; norm_num

end WrittenOnTheWallII.GraphConjecture22
