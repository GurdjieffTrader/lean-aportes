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

/-! The definitions `LatinSquare`, `rowPerm`, `colPerm`, `sign`, `numEven` and `numOdd`, the instance
`Fintype (LatinSquare n)` and the statement `alon_tarsi.variants.square_root_cancellation` are copied
verbatim from google-deepmind/formal-conjectures (commit eba4bb653),
FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean and
FormalConjectures/Other/EvenOddLatinSquares.lean, without the `@[category]` attribute.

* [Al17] L. Alpoge, *Square-root cancellation for the signs of Latin squares*. Combinatorica 37
  (2017), pp. 137--142. arXiv:1412.7574. -/

variable {n : ℕ}

/--
A latin square of order `n` is an `n × n` matrix with entries in `Fin n` such that each symbol
appears exactly once in every row and exactly once in every column.
-/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  /-- Each row is a permutation of `Fin n`. -/
  row_injective : ∀ i, Function.Injective (mat i)
  /-- Each column is a permutation of `Fin n`. -/
  col_injective : ∀ j, Function.Injective (mat.transpose j)

set_option backward.isDefEq.respectTransparency false in
/--
There are finitely many latin squares of order `n`, since each is determined by a matrix in
the finite type `Matrix (Fin n) (Fin n) (Fin n)`. This is useful for defining the maximum number of
transversals over all latin squares of order `n`.
-/
instance : Fintype (LatinSquare n) :=
  Fintype.ofEquiv
    {mat : Matrix (Fin n) (Fin n) (Fin n) //
      (∀ i, Function.Injective (mat i)) ∧ (∀ j, Function.Injective (mat.transpose j))}
    { toFun     := fun ⟨mat, h⟩ => ⟨mat, h.1, h.2⟩
      invFun    := fun L => ⟨L.mat, L.row_injective, L.col_injective⟩
      left_inv  := fun _ => rfl
      right_inv := fun _ => rfl }

namespace EvenOddLatinSquares

/-- The `i`-th row of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def rowPerm (L : LatinSquare n) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat i) (Finite.injective_iff_bijective.mp (L.row_injective i))

/-- The `j`-th column of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def colPerm (L : LatinSquare n) (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat.transpose j) (Finite.injective_iff_bijective.mp (L.col_injective j))

/-- The sign of a latin square: the product of the signs of all its rows and all its columns. -/
noncomputable def sign (L : LatinSquare n) : ℤˣ :=
  (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)

/-- The number $ELS(n)$ of even latin squares of order $n$. -/
noncomputable def numEven (n : ℕ) : ℕ := Nat.card {L : LatinSquare n // sign L = 1}

/-- The number $OLS(n)$ of odd latin squares of order $n$. -/
noncomputable def numOdd (n : ℕ) : ℕ := Nat.card {L : LatinSquare n // sign L = -1}

end EvenOddLatinSquares

namespace EvenOddLatinSquares

/-- **Square-root cancellation.** $|ELS(n) - OLS(n)| \le L(n)^{1/2 + o(1)}$, where $L(n)$ is the
number of latin squares of order $n$ [Al17]. -/
theorem alon_tarsi.variants.square_root_cancellation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, |(numEven n : ℝ) - numOdd n| ≤
      (Fintype.card (LatinSquare n) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  sorry

end EvenOddLatinSquares

end
