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

/-! The definitions `IsOneFactorization` and `IsPerfectOneFactorization` and the statement
`perfect_one_factorization_conjecture.variants.two_mul_prime` are copied verbatim from
google-deepmind/formal-conjectures (commit 43e3765f4), FormalConjectures/Wikipedia/OneFactorization.lean,
without the `@[category]` attribute.

The result is due to Anderson and to Nakamura, independently; see W. D. Wallis,
*One-factorizations*, Chapter 16, Springer (1997). The factorization used here was written for this
formalization and is not claimed to be theirs. -/

open SimpleGraph

namespace OneFactorization

/-- A 1-factorization of the complete graph $K_m$: a colouring of its edges with $m - 1$ colours
such that edges with a common end have different colours. Each colour class is then a perfect
matching. -/
def IsOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- A perfect 1-factorization of $K_m$: a 1-factorization in which the union of any two colour
classes is connected. The union of two perfect matchings is a disjoint union of even cycles, so
it is connected exactly when it is a Hamiltonian cycle. -/
def IsPerfectOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  IsOneFactorization c ∧
    ∀ i j, i ≠ j → (SimpleGraph.fromRel fun u v ↦ c s(u, v) = i ∨ c s(u, v) = j).Connected

/--
$K_{2p}$ has a perfect 1-factorization for every odd prime $p$ (Anderson; Nakamura) [Wa97].
-/
theorem perfect_one_factorization_conjecture.variants.two_mul_prime (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (2 * p)) → Fin (2 * p - 1), IsPerfectOneFactorization c := by
  sorry

end OneFactorization
