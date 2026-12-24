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

public import LeanAportes.SignPermanentZero.Final

@[expose] public section

/-! # Sign matrices with zero permanent

The statement `vu_permanent.variants.zero_probability_iff` of `Challenge.lean`, over the same
definitions, copied below: for `n > 0`, no sign matrix of order `n` has zero permanent exactly when
`n + 1` is a power of 2. The proof is in `Valuation.lean` (the orders `2 ^ k - 1`) and in
`Teichert.lean` and `Construction.lean` (a matrix with zero permanent for every other order).

* I. M. Wanless, *Permanents of matrices of signed ones*, Linear Multilinear Algebra 53 (2005),
  427--433, Theorem 1, which gives Teichert's proof.
-/

namespace Arxiv.arXiv_2005_02797

open Filter
open scoped Topology NNRat

/-- The integer permanent of a square sign matrix, with true representing $+1$. -/
def signPermanent {n : ℕ} (a : Fin n → Fin n → Bool) : ℤ :=
  (Matrix.of fun i j ↦ if a i j then (1 : ℤ) else -1).permanent

/-- The exact probability of permanent $x$ under independent uniform signs in every entry. -/
def permanentProbability (n : ℕ) (x : ℤ) : ℚ≥0 :=
  (Finset.univ.filter fun a : Fin n → Fin n → Bool ↦ signPermanent a = x).dens

/-- Teichert's characterization. The zero-permanent probability vanishes exactly when
$n+1$ is a power of two. -/
theorem vu_permanent.variants.zero_probability_iff {n : ℕ} (hn : 0 < n) :
    permanentProbability n 0 = 0 ↔ ∃ k : ℕ, n + 1 = 2 ^ k :=
  LeanAportes.SignPermanentZero.main hn

end Arxiv.arXiv_2005_02797
