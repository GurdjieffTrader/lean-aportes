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

/-! The statement `RotaBasisConjecture.rota_basis_conjecture.variants.prime_sub_one` is copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/Wikipedia/RotaBasisConjecture.lean,
without the `@[category]` attribute.

* [HR94] Huang, R. and Rota, G.-C., *On the relations of various conjectures on Latin squares and
  straightening coefficients*. Discrete Math. 128 (1994), 225-236.
* [Gly10] Glynn, D. G., *The conjectures of Alon-Tarsi and Rota in dimension prime minus one*.
  SIAM J. Discrete Math. 24 (2010), 394-399. -/

namespace RotaBasisConjecture

open Function

/--
The vector space version holds in dimension $p - 1$ for every prime $p$, over every field of
characteristic zero [Gly10]. Glynn proves that the numbers of even and odd Latin squares of order
$p - 1$ differ, which implies the conjecture in that dimension by [HR94].
-/
theorem rota_basis_conjecture.variants.prime_sub_one {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {p : ℕ} (hp : p.Prime) (hV : Module.finrank K V = p - 1)
    (B : Fin (p - 1) → Fin (p - 1) → V) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin (p - 1) → Equiv.Perm (Fin (p - 1)),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  sorry

end RotaBasisConjecture

end
