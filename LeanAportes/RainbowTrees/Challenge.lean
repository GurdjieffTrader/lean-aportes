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

/-! The definitions `IsRainbowCopy`, `rainbowEx` and `RainbowTuranDensityAlgebraic` and the statement
`rainbow_turan_density_tree_algebraic` are copied verbatim from google-deepmind/formal-conjectures (commit a5c40c8cb),
file FormalConjectures/Arxiv/2312.15956/RainbowTuranDensity.lean, without the `@[category]` attribute.
The last sentence of the docstring of `rainbowEx` is added here.

* S. Im, J. Kim, H. Lee and H. Seo, *On rainbow Turán Densities of Trees*, arXiv:2312.15956.
-/

open Filter Topology

namespace Arxiv.«2312.15956»

/-- `H` has a rainbow copy in the graph system `G`: there is an injective map `f` of the vertices of
`H` and an injective assignment $\psi$ of indices to the edges of `H` such that each edge $\{a, b\}$
of `H` is sent to an edge of the graph $G_{\psi(\{a, b\})}$. -/
def IsRainbowCopy {W V : Type*} {k : ℕ} (H : SimpleGraph W) (G : Fin k → SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧
    ∃ ψ : H.edgeSet → Fin k, Function.Injective ψ ∧
      ∀ (a b : W) (h : H.Adj a b),
        (G (ψ ⟨s(a, b), h⟩)).Adj (f a) (f b)

/-- The rainbow Turán number $\mathrm{ex}^*_k(n, H)$: the largest `m` such that some graph system of
`k` graphs on `n` vertices, each with at least `m` edges, has no rainbow copy of `H`. If there is no such `m`, as for
the graph `H` with one vertex and `n ≥ 1`, the value is 0, the supremum of the empty set in `ℕ`. -/
noncomputable def rainbowEx {W : Type*} (k n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup {m | ∃ G : Fin k → SimpleGraph (Fin n),
    (∀ i, m ≤ (G i).edgeSet.ncard) ∧ ¬ IsRainbowCopy H G}

/-- The rainbow Turán density $\pi^*_k(H) = \lim \mathrm{ex}^*_k(n, H) / C(n, 2)$ exists and is an
algebraic number. -/
def RainbowTuranDensityAlgebraic {W : Type*} (k : ℕ) (H : SimpleGraph W) : Prop :=
  ∃ π : ℝ, Tendsto (fun n : ℕ => (rainbowEx k n H : ℝ) / (n.choose 2 : ℝ)) atTop (𝓝 π) ∧
    IsAlgebraic ℚ π

/-- The conjecture holds when $H$ is a tree. -/
theorem rainbow_turan_density_tree_algebraic (k : ℕ) (hk : 0 < k) {W : Type} [Finite W]
    (T : SimpleGraph W) (hT : T.IsTree) : RainbowTuranDensityAlgebraic k T := by
  sorry

end Arxiv.«2312.15956»

namespace RainbowTuranDensity

open Arxiv.«2312.15956» in
/-- The statement of `rainbow_turan_density_tree_algebraic` under a name without quoted components, which is the one
that the comparator configuration lists. -/
theorem tree_algebraic (k : ℕ) (hk : 0 < k) {W : Type} [Finite W]
    (T : SimpleGraph W) (hT : T.IsTree) : RainbowTuranDensityAlgebraic k T := by
  sorry

end RainbowTuranDensity
