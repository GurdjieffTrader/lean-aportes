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

/-! The definitions `Erdos531.SubsetSumsMonochromatic`, `Erdos531.Forces` and `Erdos531.F` and the
statement `erdos_531.variants.bentw` are copied verbatim from google-deepmind/formal-conjectures
(commit 74ceaac19), FormalConjectures/ErdosProblems/531.lean, without the `@[category]` attribute.

* [BENTW17] J. Balogh, S. Eberhard, B. Narayanan, A. Treglown and A. Z. Wagner, *An improved lower
  bound for Folkman's theorem*, Bull. Lond. Math. Soc. 49 (2017), 745-747, arXiv:1703.02473. -/

namespace Erdos531

/-- All nonempty subset sums of `A` receive the same colour under `χ`. -/
def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

/-- Every two-colouring of $\{1, \ldots, N\}$ has a set $A$ of $k$ positive integers whose nonempty
subset sums all lie in $\{1, \ldots, N\}$ and have the same colour. A colouring of
$\{1, \ldots, N\}$ is given by any `χ : ℕ → Bool`, since only the colours of $1, \ldots, N$ are
used. -/
def Forces (k N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
    SubsetSumsMonochromatic χ A

/-- The two-colour Folkman number $F(k)$, the least $N$ such that `Forces k N` holds. It is well
defined by Folkman's theorem, `erdos_531.variants.folkman`. -/
noncomputable def F (k : ℕ) : ℕ :=
  sInf {N | Forces k N}

/--
Balogh, Eberhard, Narayanan, Treglown and Wagner [BENTW17] proved $F(k) \ge 2^{2^{k-1}/k}$.
They state the bound for all $k \in \mathbb{N}$. With $A \subseteq \{1, \ldots, N\}$ as here,
$F(1) = 1$ (`F_one`), so we require $k \ge 2$.
-/
theorem erdos_531.variants.bentw (k : ℕ) (hk : 2 ≤ k) :
    (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) - 1) / k) ≤ F k := by
  sorry

end Erdos531

end
