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

/-! The definitions `IsIndep`, `IsTransTournament`, `ErdosRadoProperty` and `dirRamsey` and the
statement are copied verbatim from google-deepmind/formal-conjectures (commit 30829e0ab),
FormalConjectures/ErdosProblems/112.lean, without the `@[category]` attribute. -/

namespace Erdos112

variable {V : Type*}

/-- `s` is independent in the underlying simple graph that records an edge whenever
either orientation is present in `G`. -/
def IsIndep (G : Digraph V) (s : Finset V) : Prop :=
  G.toSimpleGraphInclusive.IsIndepSet (s : Set V)

/-- The list `l` spans a transitive tournament in `G`: its vertices are distinct and every
earlier vertex has an arc to every later vertex. The tournament need not be induced. -/
def IsTransTournament (G : Digraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.Pairwise G.Adj

/-- Every directed graph on `N` vertices contains an independent set of size `n` or a
transitive tournament of size `m`. -/
def ErdosRadoProperty (n m N : ℕ) : Prop :=
  ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧ IsIndep G s) ∨
    (∃ l : List (Fin N), l.length = m ∧ IsTransTournament G l)

/-- $k(n,m)$: the least $N$ such that every directed graph on $N$ vertices contains an
independent set of size $n$ or a transitive tournament of size $m$. -/
noncomputable def dirRamsey (n m : ℕ) : ℕ := sInf {N | ErdosRadoProperty n m N}

/--
Erdős and Rado [ErRa67] proved
$$k(n,m) \leq \frac{2^{m-1}(n-1)^m+n-2}{2n-3}.$$
-/
theorem erdos_112.variants.erdos_rado (n m : ℕ) (hn : 2 ≤ n) :
    (dirRamsey n m : ℝ) ≤ (2 ^ (m - 1) * ((n : ℝ) - 1) ^ m + n - 2) / (2 * n - 3) := by
  sorry

end Erdos112

end
