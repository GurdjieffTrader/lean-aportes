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

/-! The definitions and the three statements are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/ErdosProblems/222.lean,
without the `@[category]` attribute. -/

namespace Erdos222

open Filter Asymptotics

/-- `n` is a sum of two squares of natural numbers (equivalently, of integers). -/
def IsSumTwoSq (n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/-- The `k`-th sum of two squares, indexed from `0` (so `sumTwoSq 0 = 0`, `sumTwoSq 1 = 1`,
`sumTwoSq 2 = 2`, `sumTwoSq 3 = 4`, …). -/
noncomputable def sumTwoSq (k : ℕ) : ℕ := Nat.nth IsSumTwoSq k

/-- An explicit version of the Bambah–Chowla upper bound:
$n_{k+1} - n_k \le 2 + (64(n_k + 1))^{1/4}$. -/
theorem sumTwoSq_gap_le (k : ℕ) :
    ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k) ≤ 2 + (64 * ((sumTwoSq k : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
  sorry

/-- **Bambah–Chowla** (1947): $n_{k+1} - n_k \ll n_k^{1/4}$. -/
theorem sumTwoSq_gap_isBigO :
    (fun k => ((sumTwoSq (k + 1) : ℝ) - sumTwoSq k)) =O[atTop]
      fun k => ((sumTwoSq k : ℝ)) ^ (1 / 4 : ℝ) := by
  sorry

/-- The gaps `n_{k+1} - n_k` between consecutive sums of two squares are unbounded. -/
theorem sumTwoSq_gap_unbounded (L : ℕ) : ∃ k, L ≤ sumTwoSq (k + 1) - sumTwoSq k := by
  sorry

end Erdos222

end
