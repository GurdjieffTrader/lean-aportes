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

/-! The definitions `alternatingBraidWord`, `relators` and `ofMatrix` and the statement `spherical_torsion_free` are
copied verbatim from google-deepmind/formal-conjectures (commit 44bd286c5), file
FormalConjectures/Wikipedia/ArtinTitsGroup.lean, without the `@[category]` attribute. `Monoid.IsTorsionFree` comes
from FormalConjecturesForMathlib/GroupTheory/Torsion.lean at the same commit.

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273-302.
* E. Brieskorn and K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245-271.
-/

/-- A predicate on a monoid saying that only `1` has finite order. -/
@[to_additive /-- A predicate on an additive monoid saying that only `0` has finite order. -/]
def Monoid.IsTorsionFree (G : Type*) [Monoid G] : Prop :=
  ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g

namespace ArtinTitsGroup

/-- Alternating word $a b a b \cdots$ of length $m$ on generators $a, b \in B$ inside
`FreeGroup B`. -/
def alternatingBraidWord {B : Type*} (a b : B) : ℕ → FreeGroup B
  | 0 => 1
  | m + 1 => FreeGroup.of a * alternatingBraidWord b a m

/-- Defining relators of the Artin–Tits group attached to `M : CoxeterMatrix B`, where `M i j = 0`
represents $m_{ij} = \infty$ and imposes no braid relation. -/
def relators {B : Type*} (M : CoxeterMatrix B) : Set (FreeGroup B) :=
  {r | ∃ i j : B, 2 ≤ M i j ∧
    r = alternatingBraidWord i j (M i j) * (alternatingBraidWord j i (M i j))⁻¹}

/-- The Artin–Tits group $A(M)$ presented by the braid relations of `M : CoxeterMatrix B`. -/
abbrev ofMatrix {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  PresentedGroup (relators M)

/-- **Deligne–Brieskorn–Saito Theorem** (1972): Every spherical-type Artin–Tits group—one whose
associated Coxeter group `M.Group` is finite—is torsion-free. -/
theorem spherical_torsion_free {B : Type} [Finite B] (M : CoxeterMatrix B)
    (hfin : Finite M.Group) :
    Monoid.IsTorsionFree (ofMatrix M) := by
  sorry

end ArtinTitsGroup
