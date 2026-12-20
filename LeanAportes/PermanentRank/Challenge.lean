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

/-! The statements `kahn_permanent_conjecture.variants.half` and
`kahn_permanent_conjecture.variants.three_quarters` are copied verbatim from
google-deepmind/formal-conjectures (commit cadec7f0d),
FormalConjectures/Other/KahnPermanentConjecture.lean, without the `@[category]` attribute.

* [Yu99] Y. Yu, *The permanent rank of a matrix*, J. Combin. Theory Ser. A 85 (1999),
  pp. 237--242. Theorem numbers refer to the preprint version, DIMACS Technical Report 98-42. -/

open Matrix

namespace KahnPermanentConjecture

/-- A nonsingular $n \times n$ matrix has a $k \times k$ submatrix with nonzero permanent for
some $k \ge n/2$ [Yu99, Theorem 1.3]. -/
theorem kahn_permanent_conjecture.variants.half (F : Type) [Field F] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) :
    ∃ k, n ≤ 2 * k ∧ ∃ r c : Fin k ↪ Fin n, (A.submatrix r c).permanent ≠ 0 := by
  sorry

/-- For nonsingular $n \times n$ matrices $A$ and $B$, the matrix $[A \; B]$ has a $k \times k$
submatrix with nonzero permanent for some $k \ge 3n/4$ [Yu99, Theorem 2.3]. -/
theorem kahn_permanent_conjecture.variants.three_quarters (F : Type) [Field F] (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ∃ k, 3 * n ≤ 4 * k ∧ ∃ (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin n ⊕ Fin n),
      ((fromCols A B).submatrix r c).permanent ≠ 0 := by
  sorry

end KahnPermanentConjecture

end
