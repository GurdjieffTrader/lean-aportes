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

/-! The definitions `IsLacunary` and `Set.IsEssentialComponent` and the statements `erdos_37` and
`erdos_37.variants.ruzsa_lower` are copied verbatim from google-deepmind/formal-conjectures (commit
0c764cae1), files FormalConjecturesForMathlib/NumberTheory/Lacunary.lean,
FormalConjecturesForMathlib/Combinatorics/Additive/EssentialComponent.lean and
FormalConjectures/ErdosProblems/37.lean, without the `@[category]` attributes.

* [Ru87] I. Z. Ruzsa, *Essential components*, Proc. London Math. Soc. (3) 54 (1987), pp. 38--56.
-/

open Filter
open scoped Pointwise

/-- Say a sequence is lacunary if there exists some $\lambda > 1$ such that
$a_{n+1}/a_n > \lambda$ for all sufficiently large $n$. -/
def IsLacunary (n : ℕ → ℕ) : Prop := ∃ c > (1 : ℝ), ∀ᶠ k in atTop, c * n k < n (k + 1)

/--
We say that $A\subset \mathbb{N}$ is an essential component if $d_s(A \oplus B)>d_s(B)$ for every
$B\subset \mathbb{N}$ with $0<d_s(B)<1$ where $d_s$ is the Schnirelmann density.
Here, the sumset is the appropriate one for Schnirelmann density, $A \oplus B = \{a+b \mid a \in A \cup \{0\}, b \in B \cup \{0\}\}$ (i.e. $(A \cup \{0\}) + (B \cup \{0\})$).
This avoids the trivial case where the sumset misses $1$ simply because neither $A$ nor $B$ contains $0$.
-/
def Set.IsEssentialComponent (A : Set ℕ) : Prop :=
  open scoped Classical in
  ∀ B : Set ℕ,
    let b := schnirelmannDensity B;
    0 < b → b < 1 → schnirelmannDensity ((A ∪ {0}) + (B ∪ {0})) > b

namespace Erdos37

/--
We say that $A\subset \mathbb{N}$ is an essential component if $d_s(A+B)>d_s(B)$ for every
$B\subset \mathbb{N}$ with $0<d_s(B)<1$ where $d_s$ is the Schnirelmann density.

Can a lacunary set $A\subset\mathbb{N}$ be an essential component?

The answer is no by Ruzsa [Ru87], who proved that if $A$ is an essential component then there
exists some constant $c>0$ such that $\lvert A\cap \{1,\ldots,N\}\rvert \geq (\log N)^{1+c}$
for all large $N$. Furthermore, Ruzsa proves that this is best possible, in that for any $c>0$
there exists an essential component $A$ for which $\lvert A\cap \{1,\ldots,N\}\rvert \leq
(\log N)^{1+c}$ for all large $N$.

See also [1146](https://www.erdosproblems.com/1146) for whether $\{2^m3^n\}$ is an essential
component.

As in Problem 1146, the sumset convention adjoins zero to both sets; this avoids making
non-essentiality automatic whenever the original set omits zero.
-/
theorem erdos_37 : ¬ ∃ a : ℕ → ℕ, StrictMono a ∧ IsLacunary a ∧ (Set.range a).IsEssentialComponent := by
  sorry

/--
Ruzsa [Ru87] proved that if $A$ is an essential component then there exists some constant $c>0$
such that $\lvert A\cap \{1,\ldots,N\}\rvert \geq (\log N)^{1+c}$ for all large $N$.
-/
theorem erdos_37.variants.ruzsa_lower (A : Set ℕ) (hA : A.IsEssentialComponent) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      Real.log N ^ (1 + c) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ) := by
  sorry

end Erdos37
