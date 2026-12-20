/-
Copyright 2025 The Formal Conjectures Authors.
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

/-! The definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`,
`Erdos201.R` and `Erdos201.G` and the statement `Erdos201.erdos_201.variants.comparison` are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean and
FormalConjectures/ErdosProblems/201.lean, without the `@[category]` attribute.

* [KSS75] Komlós, J., Sulyok, M. and Szemerédi, E., *Linear problems in combinatorial number theory*.
  Acta Math. Acad. Sci. Hungar. 26 (1975), 113-121. -/

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ is finite, else $S = \{a, a + d, a + 2d, ...\}.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
This predicate does not assert a specific value for the first term or the difference of the
arithmetic progression.
-/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- We say that a set `s` is free of arithmetic progressions of length `l` if `s` contains no
non-trivial arithmetic progressions of length `l`. Written as `Set.IsAPOfLengthFree s l`. --/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

/--
Define the largest possible size of a subset of a finset `s` that does not contain
any non-trivial `k`-term arithmetic progression.
-/
noncomputable def Finset.maxAPFreeCard (k : ℕ) (s : Finset α) : ℕ :=
  open scoped Classical in
  (s.powerset.filter fun t : Finset α ↦ (t : Set α).IsAPOfLengthFree k).sup Finset.card

namespace Erdos201

open Filter
open scoped Topology

/-- $R_k(N)$ is the largest size of a progression-free subset of $\{1,\ldots,N\}$. -/
noncomputable def R (k N : ℕ) : ℕ :=
  (Finset.Icc (1 : ℤ) N).maxAPFreeCard k

/-- $G_k(N)$ is the sharp progression-free subset-size guarantee for arbitrary
sets of $N$ integers. -/
noncomputable def G (k N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = m}

/-- Komlós, Sulyok, and Szemerédi have shown that $R_k(N)\ll_k G_k(N)$.
-/
theorem erdos_201.variants.comparison :
    ∀ k : ℕ, 2 ≤ k →
      (fun N : ℕ => (R k N : ℝ)) =O[atTop] (fun N : ℕ => (G k N : ℝ)) := by
  sorry

end Erdos201

end
