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

/-! The statement `borodin_kostochka_conjecture.variants.big_cliques` is copied verbatim from
google-deepmind/formal-conjectures (commit e67fd72ee), FormalConjectures/Other/BorodinKostochkaConjecture.lean,
without the `@[category]` attribute.

* [CR15] D. W. Cranston and L. Rabern, *Graphs with $\chi = \Delta$ have big cliques*, SIAM J. Discrete
  Math. 29 (2015), pp. 1792--1814. [arXiv:1305.3526](https://arxiv.org/abs/1305.3526) -/

open SimpleGraph

namespace BorodinKostochkaConjecture

/-- If $\Delta(G) \ge 13$ and $\omega(G) \le \Delta(G) - 4$, then $\chi(G) \le \Delta(G) - 1$
[CR15]. -/
theorem borodin_kostochka_conjecture.variants.big_cliques :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      13 ≤ G.maxDegree → G.cliqueNum + 4 ≤ G.maxDegree →
      G.chromaticNumber ≤ (G.maxDegree - 1 : ℕ) := by
  sorry

end BorodinKostochkaConjecture

end
