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
`WoodallConjecture.IsDijoin` and the statement `woodall_conjecture.variants.edmonds_giles_false` are copied
verbatim from google-deepmind/formal-conjectures (commit e688457d9),
FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [Sc80] A. Schrijver, *A counterexample to a conjecture of Edmonds and Giles*,
  Discrete Math. 32 (1980), 213-214.
* [CEKSS16] M. Chudnovsky, K. Edwards, R. Kim, A. Scott and P. Seymour, *Disjoint dijoins*,
  J. Combin. Theory Ser. B 120 (2016), 18-35, arXiv:1412.1415. -/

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

/-- **The Edmonds–Giles conjecture is false.** There is a digraph with a set $S$ of arcs meeting
every directed cut in at least two arcs such that $S$ does not contain two disjoint dijoins
[Sc80]; see also [CEKSS16]. Schrijver's example has no parallel arcs after subdividing each arc
and putting both halves of each arc of $S$ into the new set. -/
theorem woodall_conjecture.variants.edmonds_giles_false :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (S : Set (V × V)),
      (∀ e ∈ S, G.Adj e.1 e.2) ∧ (∀ X, IsDicutShore G X → 2 ≤ (S ∩ outArcs G X).ncard) ∧
      ¬ ∃ J₁ J₂ : Set (V × V), J₁ ⊆ S ∧ J₂ ⊆ S ∧ Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧
        IsDijoin G J₂ := by
  sorry

end WoodallConjecture

end
