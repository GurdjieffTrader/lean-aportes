/-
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

@[expose] public section

/-! # Uniform hypergraphs, linear and locally sparse

Finite `k`-uniform hypergraphs given by their edge sets, with the notions of Verstraete and Wilson
(arXiv:2409.19908): linear (no 2-cycle), triangle (3-cycle), locally sparse (neither), degree and
independent set. -/

namespace LeanAportes.VerstraeteWilson

/-- A finite `k`-uniform hypergraph on the vertex set `verts`. -/
structure USystem (V : Type*) [DecidableEq V] (k : ℕ) where
  verts : Finset V
  edges : Finset (Finset V)
  card_edge : ∀ e ∈ edges, e.card = k
  edge_sub : ∀ e ∈ edges, e ⊆ verts

namespace USystem

variable {V : Type*} [DecidableEq V] {k : ℕ} (H : USystem V k)

/-- `I` is independent: a set of vertices that contains no edge. -/
def IsIndep (I : Finset V) : Prop := I ⊆ H.verts ∧ ∀ e ∈ H.edges, ¬ e ⊆ I

/-- Two distinct edges share at most one vertex. -/
def IsLinear : Prop := ∀ e ∈ H.edges, ∀ f ∈ H.edges, e ≠ f → (e ∩ f).card ≤ 1

/-- A 3-cycle: three distinct edges `e, f, g` and three distinct vertices `x ∈ e ∩ f`,
`y ∈ f ∩ g`, `z ∈ g ∩ e`. -/
def HasTriangle : Prop :=
  ∃ e ∈ H.edges, ∃ f ∈ H.edges, ∃ g ∈ H.edges, e ≠ f ∧ f ≠ g ∧ e ≠ g ∧
    ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x ∈ e ∧ x ∈ f ∧ y ∈ f ∧ y ∈ g ∧ z ∈ g ∧ z ∈ e

/-- Number of edges through `v`. -/
def degree (v : V) : ℕ := (H.edges.filter (v ∈ ·)).card

end USystem

end LeanAportes.VerstraeteWilson
