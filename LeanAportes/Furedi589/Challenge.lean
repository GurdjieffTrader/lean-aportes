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

/-! The notation `ℝ²`, the definition `NonCollinearFor` (FormalConjecturesForMathlib/Geometry/2d.lean),
the definition `g` and the statement `erdos_589.variants.furedi_lower_bound`
(FormalConjectures/ErdosProblems/589.lean) are copied verbatim from google-deepmind/formal-conjectures
(commit e93ae72c2), without the `@[category]` attribute.

* [Fu91b] Z. Füredi, *Maximal independent subsets in Steiner systems and in planar sets*. SIAM J.
  Discrete Math. 4 (1991), 196--199.
* [erdosproblems.com/589](https://www.erdosproblems.com/589) -/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- We say a subset `S` of points is non-collinear for $n$ points
if it contains no $n$ points that lie on the same line. -/
def NonCollinearFor (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

end EuclideanGeometry

open EuclideanGeometry Filter Asymptotics

namespace Erdos589

/-- The largest $m \leq n$ such that every set of $n$ points in $\mathbb{R}^2$ with no
four points on a line contains a subset of $m$ points with no three points on a line. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ ∀ S : Finset ℝ², S.card = n → NonCollinearFor 4 (S : Set ℝ²) →
    ∃ T ⊆ S, T.card = m ∧ NonCollinearFor 3 (T : Set ℝ²)}

/-- Füredi [Fu91b] proved $\sqrt{n\log n}\ll g(n)$. -/
theorem erdos_589.variants.furedi_lower_bound :
    (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) =O[atTop]
      (fun n => (g n : ℝ)) := by
  sorry

end Erdos589
