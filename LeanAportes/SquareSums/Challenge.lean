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

/-! The statements `erdos_439` and `erdos_439.variants.pow` are copied verbatim from
google-deepmind/formal-conjectures (commit 51d7a0b5e), FormalConjectures/ErdosProblems/439.lean,
without the `@[category]` attributes. The third one is the theorem of the paper, for every
polynomial and for colourings of all the integers.

* [KhSz06] A. Khalfalah and E. Szemerédi, *On the number of monochromatic solutions of
  $x+y=z^2$*, Combin. Probab. Comput. 15 (2006), pp. 213--227.
* [ESS89] P. Erdős, A. Sárközy and V. T. Sós, *On a conjecture of Roth and some related
  problems. I*, Irregularities of Partitions (1989), pp. 47--59.
-/

namespace Erdos439

/--
Is it true that, in any finite colouring of the integers, there must be two integers $x\neq y$ of
the same colour such that $x+y$ is a square?

Equivalently, the graph on the positive integers joining $m$ and $n$ when $m+n$ is a square has
infinite chromatic number. Erdős, Sárközy, and Sós [ESS89] proved this for $2$ or $3$ colours.
The answer is yes, as proved by Khalfalah and Szemerédi [KhSz06].

We colour the positive integers, as in [ESS89].
-/
theorem erdos_439 :
    ∀ (r : ℕ) (c : ℕ → Fin r), ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧
      IsSquare (x + y) := by
  sorry

/--
What about a $k$th power? In any finite colouring of the positive integers, there are $x\neq y$
of the same colour such that $x+y$ is a $k$th power.

This also follows from Khalfalah and Szemerédi [KhSz06], who prove the result with $x+y=z^2$
replaced by $x+y=f(z)$ for suitable non-constant $f\in\mathbb{Z}[z]$, including $f(z)=z^k$.
-/
theorem erdos_439.variants.pow (k : ℕ) (hk : 1 ≤ k) :
    ∀ (r : ℕ) (c : ℕ → Fin r), ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧
      ∃ z : ℕ, x + y = z ^ k := by
  sorry

/--
The theorem of Khalfalah and Szemerédi [KhSz06]: if $f$ is a non-constant polynomial with integer
coefficients and $f(z)$ is even for some integer $z$, then in any finite colouring of the integers
there are $x\neq y$ of the same colour such that $x+y=f(z)$ for some integer $z$.
-/
theorem khalfalah_szemeredi (f : Polynomial ℤ) (hf : 0 < f.natDegree)
    (heven : ∃ z : ℤ, Even (f.eval z)) :
    ∀ (r : ℕ) (c : ℤ → Fin r), ∃ x y : ℤ, x ≠ y ∧ c x = c y ∧ ∃ z : ℤ, x + y = f.eval z := by
  sorry

end Erdos439
