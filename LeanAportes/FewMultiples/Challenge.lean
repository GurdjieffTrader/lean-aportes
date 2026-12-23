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

/-! The definitions `Erdos1143.multiples`, `Erdos1143.F` and `Erdos1143.extremal` and the statements
`erdos_1143.variants.short` and `erdos_1143.variants.ruzsa` are copied verbatim from
google-deepmind/formal-conjectures (commit 74ceaac19), FormalConjectures/ErdosProblems/1143.lean,
without the `@[category]` attributes.

* [Er78] P. Erdős, *Problems and results in combinatorial analysis and combinatorial number
  theory*, Congressus Numerantium XXI (1978), 29-40.
* [Ru95] I. Z. Ruzsa, *Few multiples of many primes*, Studia Sci. Math. Hungar. 30 (1995), 123-125.
* [Pl26] Plasma AI, *The prime-multiple block extremum between two and three*,
  https://erdosproblems.ai/wiki/theory/number_theory/L37_prime_multiple_block_extremum.
* [GrTa08] B. Green and T. Tao, *The primes contain arbitrarily long arithmetic progressions*,
  Ann. of Math. 167 (2008), 481-547. -/

open Asymptotics Filter

namespace Erdos1143

/-- The distinct multiples of members of `P` among `a + 1, …, a + k`. -/
def multiples (P : Finset ℕ) (a k : ℕ) : Finset ℕ :=
  (Finset.Ioc a (a + k)).filter fun x ↦ ∃ p ∈ P, p ∣ x

/-- The minimum number of distinct multiples over all intervals of `k` positive integers. -/
noncomputable def F (P : Finset ℕ) (k : ℕ) : ℕ :=
  sInf (Set.range fun a ↦ (multiples P a k).card)

/-- The smallest value of `F` over all nonempty sets of `u` primes, for an interval of length
$\lfloor\alpha\max P\rfloor$. Its value is zero at `u = 0`. -/
noncomputable def extremal (α : ℝ) (u : ℕ) : ℕ :=
  sInf {r | ∃ (P : Finset ℕ) (hP : P.Nonempty),
    P.card = u ∧ (∀ p ∈ P, p.Prime) ∧ F P ⌊α * P.max' hP⌋₊ = r}

/--
For $2\leq\alpha<3$, the minimum over all sets of $u$ primes is $\lceil 2\sqrt{u}\rceil$.
Erdős and Selfridge proved the square case in [Er78, Theorem 1]. The same construction uses a
rectangular array of primes for general $u$ [Pl26]. The array can also be obtained from an
arithmetic progression of primes [GrTa08].
-/
theorem erdos_1143.variants.short (α : ℝ) (hα : 2 ≤ α) (hα' : α < 3)
    (u : ℕ) (hu : 0 < u) : extremal α u = ⌈2 * Real.sqrt u⌉₊ := by
  sorry

/--
Ruzsa [Ru95] gives an upper bound of order $(u\log u)^{1-1/r}$ for the minimum over all sets
of `u` primes at any fixed integer ratio $r\ge 3$. This bound is $o(u)$, which answers Erdős's
question about sparse blocks of arbitrarily large fixed ratio [Er78, p. 36].
-/
theorem erdos_1143.variants.ruzsa (r : ℕ) (hr : 3 ≤ r) :
    (fun u ↦ (extremal r u : ℝ)) =O[atTop]
      fun u ↦ ((u : ℝ) * Real.log u) ^ (1 - (r : ℝ)⁻¹) := by
  sorry

end Erdos1143

end
