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

/-! The definitions `WoodallConjecture.IsDicutShore`, `WoodallConjecture.outArcs` and
`WoodallConjecture.IsDijoin` and the statements `woodall_conjecture.variants.div_six` and
`woodall_conjecture.variants.three_dijoins` are copied verbatim from google-deepmind/formal-conjectures
(commit e688457d9), FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [CLR25] G. Cornuéjols, S. Liu and R. Ravi, *Approximately packing dijoins via nowhere-zero flows*,
  Combinatorica 45 (2025), article 32, arXiv:2311.04337. -/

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

/-- If every directed cut has at least $k$ arcs, there are $\lfloor k/6 \rfloor$ pairwise disjoint
dijoins [CLR25, Theorem 1]. -/
theorem woodall_conjecture.variants.div_six {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J : Fin (k / 6) → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  sorry

/-- The weaker conjecture on the Open Problem Garden page: there is a $k$ such that every finite
digraph whose directed cuts all have at least $k$ arcs has three pairwise disjoint dijoins. By
[CLR25, Theorem 1] one can take $k = 18$. -/
theorem woodall_conjecture.variants.three_dijoins :
    ∃ k : ℕ, ∀ {V : Type} [Fintype V] (G : Digraph V),
      (∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) →
      ∃ J : Fin 3 → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  sorry

end WoodallConjecture

end
