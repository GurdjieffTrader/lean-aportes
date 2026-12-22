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

/-! `SimpleGraph.hypercube` is copied from google-deepmind/formal-conjectures (commit e67fd72ee),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean. Only the proof that adjacency
is symmetric is different: the original one, `by simp [eq_comm]`, leaves an auxiliary lemma with the
name of the module, which Comparator would read as a difference. The statement
`erdos_576.variants.janzer_sudakov` is copied verbatim from FormalConjectures/ErdosProblems/576.lean
at the same commit, without the `@[category]` attribute.

* [JaSu22] O. Janzer and B. Sudakov, *On the Turán number of the hypercube*, Forum Math. Sigma 12
  (2024), e38, arXiv:2211.02015.
-/

namespace SimpleGraph

open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)).trans h
  loopless.irrefl _ := by simp

end SimpleGraph

open Asymptotics Filter SimpleGraph

namespace Erdos576

/--
Janzer and Sudakov [JaSu22] proved that
$\mathrm{ex}(n;Q_k)\ll_k n^{2-1/(k-1)+1/((k-1)2^{k-1})}$ for $k\geq 3$.
-/
theorem erdos_576.variants.janzer_sudakov (k : ℕ) (hk : 3 ≤ k) :
    (fun n : ℕ => (extremalNumber n (hypercube k) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^
        (2 - 1 / ((k : ℝ) - 1) + 1 / (((k : ℝ) - 1) * (2 : ℝ) ^ (k - 1)))) := by
  sorry

end Erdos576
