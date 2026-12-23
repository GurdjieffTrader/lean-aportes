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
`WoodallConjecture.IsDijoin` and the statements `woodall_conjecture.variants.two` and
`woodall_conjecture.variants.dijoin_and_sub_one` are copied verbatim from
google-deepmind/formal-conjectures (commit 74ceaac19),
FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [ACZ23] A. Abdi, G. Cornuéjols and M. Zlatin, *On packing dijoins in digraphs and weighted
  digraphs*, SIAM J. Discrete Math. 37 (2023), 2417-2461, arXiv:2202.00392.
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

/-- The case $k = 2$: if every directed cut has at least two arcs, there are two disjoint
dijoins [CLR25, Corollary 2]. -/
theorem woodall_conjecture.variants.two {V : Type} [Fintype V] (G : Digraph V)
    (h : ∀ X, IsDicutShore G X → 2 ≤ (outArcs G X).ncard) :
    ∃ J₁ J₂ : Set (V × V), IsDijoin G J₁ ∧ IsDijoin G J₂ ∧ Disjoint J₁ J₂ := by
  sorry

/-- If every directed cut has at least $k \ge 1$ arcs, the arcs contain a dijoin and a disjoint
set of arcs meeting every directed cut in at least $k - 1$ arcs [ACZ23]. -/
theorem woodall_conjecture.variants.dijoin_and_sub_one {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (hk : 1 ≤ k) (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J₁ J₂ : Set (V × V), Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧ (∀ e ∈ J₂, G.Adj e.1 e.2) ∧
      ∀ X, IsDicutShore G X → k - 1 ≤ (J₂ ∩ outArcs G X).ncard := by
  sorry

end WoodallConjecture

end
