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

public import LeanAportes.VerstraeteWilson.Defs

@[expose] public section

/-! # Rank-4 hypergraphs for the proof of Clemen, Führer and Roche-Newton -/

namespace LeanAportes.Erdos1208

open LeanAportes.VerstraeteWilson

/-- A finite hypergraph whose edges have between two and four vertices (rank 4), as in the proof of
Clemen, Führer and Roche-Newton. -/
structure R4System (V : Type*) [DecidableEq V] where
  verts : Finset V
  edges : Finset (Finset V)
  card_edge : ∀ e ∈ edges, 2 ≤ e.card ∧ e.card ≤ 4
  edge_sub : ∀ e ∈ edges, e ⊆ verts

namespace R4System

variable {V : Type*} [DecidableEq V] (H : R4System V)

def IsIndep (I : Finset V) : Prop := I ⊆ H.verts ∧ ∀ e ∈ H.edges, ¬ e ⊆ I

/-- Edges of size `ℓ`. -/
def edgesOf (ℓ : ℕ) : Finset (Finset V) := H.edges.filter (·.card = ℓ)

/-- Ordered pairs of distinct 4-edges sharing at least two vertices. -/
def overlapping : Finset (Finset V × Finset V) :=
  ((H.edgesOf 4) ×ˢ (H.edgesOf 4)).filter fun q => q.1 ≠ q.2 ∧ 2 ≤ (q.1 ∩ q.2).card

/-- Triples of distinct 4-edges, pairwise sharing at most one vertex, forming a 3-cycle, with their
three cycle vertices. -/
def triangles : Finset ((Finset V × Finset V × Finset V) × V × V × V) :=
  ((H.edgesOf 4 ×ˢ H.edgesOf 4 ×ˢ H.edgesOf 4) ×ˢ (H.verts ×ˢ H.verts ×ˢ H.verts)).filter fun t =>
    t.1.1 ≠ t.1.2.1 ∧ t.1.2.1 ≠ t.1.2.2 ∧ t.1.1 ≠ t.1.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.2 ∧
    t.2.1 ∈ t.1.1 ∧ t.2.1 ∈ t.1.2.1 ∧ t.2.2.1 ∈ t.1.2.1 ∧ t.2.2.1 ∈ t.1.2.2 ∧
    t.2.2.2 ∈ t.1.2.2 ∧ t.2.2.2 ∈ t.1.1 ∧
    (t.1.1 ∩ t.1.2.1).card ≤ 1 ∧ (t.1.2.1 ∩ t.1.2.2).card ≤ 1 ∧ (t.1.1 ∩ t.1.2.2).card ≤ 1

/-- The configurations a random sample must avoid: edges of size 2 or 3, pairs of distinct 4-edges
sharing two vertices, and linear triangles of 4-edges, each given by its set of vertices. -/
def badSets : Finset (Finset V) :=
  H.edgesOf 2 ∪ H.edgesOf 3 ∪ H.overlapping.image (fun q => q.1 ∪ q.2) ∪
    H.triangles.image (fun t => t.1.1 ∪ t.1.2.1 ∪ t.1.2.2)

end R4System

end LeanAportes.Erdos1208
