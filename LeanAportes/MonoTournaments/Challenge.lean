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

/-! `Digraph.IsTournament` is copied verbatim from google-deepmind/formal-conjectures (commit
d0b02dda0), FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean. The definitions
`MonoReachable` and `HasRainbowTriangle` and the statement `sands_sauer_woodrow.variants.shen` are
copied verbatim from FormalConjectures/Other/SandsSauerWoodrow.lean at the same commit, without the
`@[category]` attribute.

* [Sh88] Shen Minggang, *On monochromatic paths in m-coloured tournaments*, J. Combin. Theory
  Ser. B 45 (1988), pp. 108--111. -/

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def Digraph.IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

/-- A rainbow directed triangle: a directed $3$-cycle whose arcs have three distinct colours. -/
def HasRainbowTriangle (G : Digraph V) (c : V → V → C) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    c x y ≠ c y z ∧ c y z ≠ c z x ∧ c z x ≠ c x y

/-- **Shen's theorem.** For any number of colours, if a finite tournament has neither a rainbow
directed triangle nor a rainbow transitive triangle, some vertex reaches every other vertex by a
monochromatic directed path [Sh88]. -/
theorem sands_sauer_woodrow.variants.shen {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (c : V → V → C) (hG : G.IsTournament) (hcyc : ¬ HasRainbowTriangle G c)
    (htrans : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ c x y ≠ c y z ∧ c y z ≠ c x z ∧
      c x z ≠ c x y) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  sorry

end SandsSauerWoodrow

end
