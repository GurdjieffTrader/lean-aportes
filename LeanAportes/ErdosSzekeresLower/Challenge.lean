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

/-! The definitions `supNorm` and `f` and the statement `erdos_256.variants.sqrt_two_mul_lt_f` are
copied verbatim from google-deepmind/formal-conjectures (commit 5f2098d5a),
FormalConjectures/ErdosProblems/256.lean, without the `@[category]` attribute. The docstring of the
statement is changed: in formal-conjectures it says that Erdős and Szekeres proved the bound.

* [ErSz59] Erdős, P. and Szekeres, G., *On the product $\prod_{k=1}^{n}(1-z^{a_k})$*. Acad. Serbe
  Sci. Publ. Inst. Math. (1959), 29-34.
* [BFHKLPS21] C. Billsborough, M. Freedman, S. Hart, G. Kowalsky, D. S. Lubinsky, A. Pomeranz and
  A. Sammel, *On lower bounds for Erdős–Szekeres products*. Proc. Amer. Math. Soc. 149 (2021),
  4233-4246.
* Q. Tang, *An improved lower bound for Erdős–Szekeres products*, arXiv:2509.14182 (2025).
* [erdosproblems.com/256](https://www.erdosproblems.com/256) -/

namespace Erdos256

open Metric

/-- The supremum of $\lvert\prod_i (1 - z^{a_i})\rvert$ on the unit circle. -/
noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1)

/--
$f(n)$ is the largest constant such that
$\max_{|z|=1} \lvert\prod_i (1 - z^{a_i})\rvert \ge f(n)$
for every integers $1 \le a_1 \le \cdots \le a_n$.
-/
noncomputable def f (n : ℕ) : ℝ :=
  sInf {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a}

end Erdos256

namespace Erdos256

open Real

/--
Erdős and Szekeres [ErSz59] stated that $f(n) > \sqrt{2n}$. Billsborough et al. [BFHKLPS21]
observed that their argument has a gap.
-/
theorem erdos_256.variants.sqrt_two_mul_lt_f (n : ℕ) (hn : 0 < n) :
    √(2 * (n : ℝ)) < f n := by
  sorry

end Erdos256

end
