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

/-! The definitions `Set.partialDensity` and `Set.HasDensity`
(FormalConjecturesForMathlib/Data/Set/Density.lean), the definition `veryCloseDivisorSet` and the
statement `erdos_144.variants.erdos_hall` (FormalConjectures/ErdosProblems/144.lean) are copied
verbatim from google-deepmind/formal-conjectures (commit 2a9167609), without the `@[category]`
attribute.

* [ErHa79] P. Erdős and R. R. Hall, *The propinquity of divisors*. Bull. London Math. Soc. 11
  (1979), 304--307.
* [erdosproblems.com/144](https://www.erdosproblems.com/144) -/

open Filter

open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos144

/-- The set of integers `n` having two divisors `d₁ < d₂ < d₁ (1 + (log n)^(-β))`. -/
def veryCloseDivisorSet (β : ℝ) : Set ℕ :=
  {n | ∃ d₁ d₂ : ℕ, d₁ ∣ n ∧ d₂ ∣ n ∧ d₁ < d₂ ∧
    (d₂ : ℝ) < d₁ * (1 + Real.log n ^ (-β))}

/--
Erdős–Hall [ErHa79]: if $\beta > \log 3 - 1$, the set of $n$ with divisors
$d_1 < d_2 < d_1 (1 + (\log n)^{-\beta})$ has density $0$.
-/
theorem erdos_144.variants.erdos_hall (β : ℝ) (hβ : Real.log 3 - 1 < β) :
    (veryCloseDivisorSet β).HasDensity 0 := by
  sorry

end Erdos144
