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

/-! The definition `IsRationalPairSequence` and the statement `erdos_265.variants.kovac_tao` are copied
verbatim from google-deepmind/formal-conjectures (commit eba4bb653),
FormalConjectures/ErdosProblems/265.lean, without the `@[category]` attribute.

* [KoTa24] V. Kovač and T. Tao, *On several irrationality problems for Ahmes series*. Acta Math.
  Hungar. 175 (2025), pp. 572--608. arXiv:2406.17593.
* [erdosproblems.com/265](https://www.erdosproblems.com/265) -/

open Filter
open scoped Topology

namespace Erdos265

/-- A strictly increasing sequence of positive integers for which both reciprocal series
converge to rational numbers. If the sequence begins with $1$, that term is retained in the
first series and omitted from the second, where its denominator would be zero.
Deleting this finite prefix changes the first sum by a rational number. -/
def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

end Erdos265

namespace Erdos265

/-- Kovač and Tao [KoTa24] proved that such a sequence can grow doubly exponentially:
$a_n^{1/\beta^n}\to\infty$ for some $\beta>1$. -/
theorem erdos_265.variants.kovac_tao :
    ∃ β : ℝ, 1 < β ∧ ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (β ^ n))) atTop atTop := by
  sorry

end Erdos265

end
