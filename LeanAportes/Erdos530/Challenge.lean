/-
Copyright 2025 The Formal Conjectures Authors.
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

/-! `IsSidon`, the definitions of `Erdos530` up to `ell` and the statement `Erdos530.erdos_530.parts.i`
are copied verbatim from google-deepmind/formal-conjectures (commit 30829e0ab),
FormalConjecturesForMathlib/Combinatorics/Basic.lean and FormalConjectures/ErdosProblems/530.lean,
without the `@[category]` attribute. -/

variable {α : Type*} [AddCommMonoid α]

/-- A Sidon set is a set, such that such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Erdos530

open Filter Asymptotics

/-- `A` contains a Sidon subset of cardinality exactly `k`. -/
def HasSidonSubsetOfCard (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧ S.card = k

/-- Every $N$-element finite set of reals contains a Sidon subset of cardinality $k$. -/
def UniformSidonSubsetSize (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonSubsetOfCard A k

/-- The largest $k$ such that every $N$-element finite set of reals contains a Sidon subset of
cardinality $k$. -/
noncomputable def ell (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (UniformSidonSubsetSize N) N

local notation "ℓ" => ell

/-- Let $\ell(N)$ be maximal such that every $N$-element finite set of reals contains a Sidon
subset of cardinality $\ell(N)$. Komlós, Sulyok, and Szemerédi proved that
$\ell(N) = \Theta(\sqrt N)$. -/
theorem erdos_530.parts.i :
    (fun N : ℕ => (ℓ N : ℝ)) =Θ[atTop] (fun N : ℕ => (N : ℝ).sqrt) := by
  sorry

end Erdos530

end
