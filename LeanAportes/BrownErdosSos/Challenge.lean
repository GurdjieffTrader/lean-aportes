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

/-! The definitions `Finset.ContainsSubgraph`, `Hypergraph.extremalNumber` and
`Hypergraph.configurationExtremalNumber` and the statement `Erdos1157.erdos_1157.lower_bound` are copied verbatim from
google-deepmind/formal-conjectures (commit c92e9b90b), files
FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean and FormalConjectures/ErdosProblems/1157.lean, without
the `@[category]` attribute. The statement `Erdos1157.integer_exponent` is added here.

* [BES73] W. G. Brown, P. Erdős and V. T. Sós, *Some extremal problems on $r$-graphs*, New Directions in the Theory of
  Graphs (1973), pp. 53--63.
-/

open Filter Asymptotics

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Some `m` vertices span at least `k` edges. -/
def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ k ≤ #{e ∈ H | e ⊆ S}

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding `e` edges on `v` vertices (not necessarily induced). -/
noncomputable def configurationExtremalNumber (n r v e : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsSubgraph v e

end Hypergraph

namespace Erdos1157

/--
Brown, Erdős and Sós [BES73] proved that for $k>r\geq 2$ and $s>1$,
$$\mathrm{ex}_r(n,\mathcal{F})\gg_{k,s} n^{(rs-k)/(s-1)}.$$
-/
theorem erdos_1157.lower_bound (r k s : ℕ) (hr : 2 ≤ r) (hk : r < k) (hs : 1 < s) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (((r : ℝ) * s - k) / (s - 1 : ℝ)) ≤
        (Hypergraph.configurationExtremalNumber n r k s : ℝ) := by
  sorry

/--
The case of a nonnegative integer exponent: if $t < r$, $s > 1$ and $k = s(r-t)+t$, then $(rs-k)/(s-1) = t$ and the
maximum number of edges of an $r$-uniform hypergraph on $n$ vertices in which no $k$ vertices span $s$ or more edges has
order exactly $n^t$. For $k > r$ and $s > 1$, this is the case where $rs-k \ge 0$ and $s-1$ divides $rs-k$. Brown, Erdős
and Sós [BES73, Section 4] remark, without proof, that their bound is best possible there.
-/
theorem integer_exponent (r t s : ℕ) (ht : t < r) (hs : 1 < s) :
    (fun n : ℕ ↦ (Hypergraph.configurationExtremalNumber n r (s * (r - t) + t) s : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ t := by
  sorry

end Erdos1157
