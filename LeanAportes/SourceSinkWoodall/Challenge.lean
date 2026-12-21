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

@[expose] public section

/-! The definitions `IsDicutShore`, `outArcs` and `IsDijoin` and the statement
`woodall_conjecture.variants.source_sink_connected` are copied verbatim from
google-deepmind/formal-conjectures (commit 738549022),
FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [FY87] P. Feofiloff and D. H. Younger, *Directed cut transversal packing for source-sink
  connected graphs*, Combinatorica 7 (1987), pp. 255--263. -/

open Function

namespace WoodallConjecture

variable {V : Type*}

/-- `X` is the shore of a directed cut of `G`: a nonempty proper vertex set that no arc enters.
The dicut itself is `outArcs G X`. -/
def IsDicutShore (G : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ u v, G.Adj u v → v ∈ X → u ∈ X

/-- The arcs of `G` leaving `X`. -/
def outArcs (G : Digraph V) (X : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ X ∧ e.2 ∉ X}

/-- A dijoin of `G`: a set of arcs of `G` meeting every directed cut. -/
def IsDijoin (G : Digraph V) (J : Set (V × V)) : Prop :=
  (∀ e ∈ J, G.Adj e.1 e.2) ∧ ∀ X, IsDicutShore G X → (J ∩ outArcs G X).Nonempty

/-- Woodall's conjecture holds for acyclic digraphs in which every source reaches every sink by a
directed path [Sc82], [FY87]. -/
theorem woodall_conjecture.variants.source_sink_connected {V : Type} [Fintype V]
    (G : Digraph V) (hacyc : ∀ v, ¬ Relation.TransGen G.Adj v v)
    (hst : ∀ s t, (∀ u, ¬ G.Adj u s) → (∀ u, ¬ G.Adj t u) → Relation.ReflTransGen G.Adj s t)
    (k : ℕ) (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J : Fin k → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  sorry

end WoodallConjecture

end
