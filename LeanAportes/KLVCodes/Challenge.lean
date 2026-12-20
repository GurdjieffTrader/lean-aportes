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

/-! The definitions `OpenQuantumProblem14.Hilb`, `OpenQuantumProblem14.Op` and
`OpenQuantumProblem14.CorrectsErrors` and the statement
`OpenQuantumProblem14.tough_error_models.variants.lower_bound_of_one_mem` are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/OpenQuantumProblems/14.lean,
without the `@[category]` attribute.

* E. Knill, R. Laflamme and L. Viola, *Theory of Quantum Error Correction for General Noise*,
  Phys. Rev. Lett. 84, 2525 (2000), arXiv:quant-ph/9908066. -/

noncomputable section

namespace OpenQuantumProblem14

/-- The $n$-dimensional Hilbert space $\mathbb{C}^n$. -/
abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Operators on $\mathbb{C}^n$. -/
abbrev Op (n : ℕ) := Hilb n →L[ℂ] Hilb n

/-- The code `C` corrects the error model `E` (the Knill–Laflamme condition): for all
$A, B \in E$ there is a scalar $s$ with $P_C A^* B P_C = s P_C$. -/
def CorrectsErrors {n : ℕ} (C : Submodule ℂ (Hilb n)) (E : Submodule ℂ (Op n)) : Prop :=
  ∀ A ∈ E, ∀ B ∈ E, ∃ s : ℂ,
    C.starProjection * (star A * B) * C.starProjection = s • C.starProjection

/-- Knill, Laflamme and Viola, Theorem 4, for an $e$-dimensional error model containing the
identity: the products $A^* B$ span a $*$-closed space of dimension $D \le e^2$ containing the
identity, so some code of dimension at least $\lceil \lceil n/D \rceil / (D + 1) \rceil \ge
n / (e^2(e^2 + 1))$ corrects the error model. -/
theorem tough_error_models.variants.lower_bound_of_one_mem (e n : ℕ) (E : Submodule ℂ (Op n))
    (hE : Module.finrank ℂ E = e) (h1 : (1 : Op n) ∈ E) :
    ∃ C : Submodule ℂ (Hilb n), CorrectsErrors C E ∧
      (n : ℝ) / (e ^ 2 * (e ^ 2 + 1)) ≤ Module.finrank ℂ C := by
  sorry

end OpenQuantumProblem14

end

end
