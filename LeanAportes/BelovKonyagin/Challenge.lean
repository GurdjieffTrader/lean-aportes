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

/-! The definitions `supNorm` and `f`, the notation `≪` and the statements
`erdos_256.variants.belov_konyagin` and `erdos_256.variants.odlyzko` are copied verbatim from
google-deepmind/formal-conjectures (commit eba4bb653), FormalConjectures/ErdosProblems/256.lean and
FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean, without the `@[category]` attributes.

* [BeKo96] Belov, A. S. and Konyagin, S. V., *An estimate for the free term of a nonnegative
  trigonometric polynomial with integer coefficients*. Mat. Zametki 59 (1996), 627-629. English
  translation in Math. Notes 59 (1996), 451-453.
* [Od82] Odlyzko, A. M., *Minima of cosine sums and maxima of polynomials on the unit circle*.
  J. London Math. Soc. (2) 26 (1982), 412-420.
* [erdosproblems.com/256](https://www.erdosproblems.com/256) -/

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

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
Belov and Konyagin [BeKo96] proved that $\log f(n) \ll (\log n)^4$.
-/
theorem erdos_256.variants.belov_konyagin :
    (fun n ↦ log (f n)) ≪ (fun n ↦ (log n) ^ 4) := by
  sorry

/--
Odlyzko [Od82] proved that $\log f(n) \ll n^{1/3} (\log n)^{4/3}$.
-/
theorem erdos_256.variants.odlyzko :
    (fun n ↦ log (f n)) ≪
      (fun n ↦ (n : ℝ) ^ (1 / 3 : ℝ) * (log n) ^ (4 / 3 : ℝ)) := by
  sorry

end Erdos256

end
