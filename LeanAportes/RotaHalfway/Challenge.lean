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

/-! The statement `RotaBasisConjecture.rota_basis_conjecture.variants.halfway` is copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/Wikipedia/RotaBasisConjecture.lean,
without the `@[category]` attribute.

* [BKPS20] Bucić, M., Kwan, M., Pokrovskiy, A. and Sudakov, B., *Halfway to Rota's basis conjecture*.
  Int. Math. Res. Not. IMRN (2020). [arXiv:1810.07462](https://arxiv.org/abs/1810.07462) -/

namespace RotaBasisConjecture

open Function

/--
For every $\varepsilon > 0$ and every large enough $n$, a matroid of rank $n$ with $n$ disjoint
bases $B_1, \dots, B_n$ has at least $(1/2 - \varepsilon) n$ pairwise disjoint bases that each
meet every $B_j$ in exactly one element [BKPS20]. See also [McG24, Section 1].
-/
theorem rota_basis_conjecture.variants.halfway (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {α : Type} (M : Matroid α), M.eRank = n →
      ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) → Pairwise (Disjoint on B) →
        ∃ k : ℕ, (1 / 2 - ε) * n ≤ k ∧ ∃ C : Fin k → Set α, (∀ i, M.IsBase (C i)) ∧
          Pairwise (Disjoint on C) ∧ ∀ i j, (C i ∩ B j).ncard = 1 := by
  sorry

end RotaBasisConjecture

end
