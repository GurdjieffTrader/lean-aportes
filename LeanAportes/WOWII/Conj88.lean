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
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Eccentricity
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.InducedTreeNeighborhood
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
-- Not used here: it makes lake build these files one at a time, which bounds memory.
import LeanAportes.WOWII.Conj87

@[expose] public section

/-! WOWII 88 es falsa en la mariposa (dos triángulos con un vértice común), el ejemplo del
docstring: b = 4, la suma de λ(v) es 6 y la suma de grados del complemento es 8, así que la cota
da 19/5. -/

namespace Aportes.WOWII88

open SimpleGraph

/-- Cota superior de `indepNeighborsCard` por enumeración de los subconjuntos de la vecindad. -/
theorem lam_le {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) (k : ℕ)
    (h : ∀ S ∈ (Finset.univ.filter (G.Adj v)).powerset,
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) → S.card ≤ k) :
    indepNeighborsCard G v ≤ k := by
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_indepSet_finset_neighbors G v
  rw [← hS3]
  exact h S (Finset.mem_powerset.mpr fun x hx => by simpa using hS1 x hx)
    (fun a ha b hb hab => hS2 ha hb hab)

def E : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]

def G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem b_ge : (4 : ℝ) ≤ G.b := by
  unfold SimpleGraph.b
  rw [largestInducedBipartiteSubgraphSize_eq_computable]
  unfold computableLargestInducedBipartiteSubgraphSize
  have hm : ({1, 2, 3, 4} : Finset (Fin 5)) ∈ (Finset.univ.powerset.filter fun s : Finset (Fin 5) =>
      ∃ c : Fin 5 → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      fun v => if v = 1 ∨ v = 3 then 0 else 1, by decide +kernel⟩
  have hk : ({1, 2, 3, 4} : Finset (Fin 5)).card = 4 := by decide +kernel
  have := Finset.le_sup (f := Finset.card) hm
  rw [hk] at this
  exact_mod_cast this

theorem lam_suma : (∑ v : Fin 5, (indepNeighborsCard G v : ℝ)) ≤ 6 := by
  have key : ∀ v : Fin 5, ∀ S ∈ (Finset.univ.filter (G.Adj v)).powerset,
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) → S.card ≤ ![2, 1, 1, 1, 1] v := by
    decide +kernel
  calc (∑ v : Fin 5, (indepNeighborsCard G v : ℝ)) ≤ ∑ v : Fin 5, ((![2, 1, 1, 1, 1] v : ℕ) : ℝ) :=
        Finset.sum_le_sum fun v _ => by exact_mod_cast lam_le G v _ (key v)
    _ = 6 := by simp [Fin.sum_univ_five]; norm_num

theorem compl_suma : (∑ v : Fin 5, (Gᶜ.degree v : ℝ)) = 8 := by
  have : (∑ v : Fin 5, Gᶜ.degree v) = 8 := by decide +kernel
  exact_mod_cast this

end Aportes.WOWII88

namespace WrittenOnTheWallII.GraphConjecture88

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 88](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n$ vertices,
$$b(G) \le 1 + \lambda_{\mathrm{avg}}(G) + \deg_{\mathrm{avg}}(\overline{G}),$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $\lambda_{\mathrm{avg}}(G)$ is
the average of $\lambda(v)$, where $\lambda(v)$ is the independence number of the subgraph induced
by the neighbours of $v$, and $\deg_{\mathrm{avg}}(\overline{G})$ is the average degree of the
complement.

The claim is false already for the butterfly (two triangles sharing a vertex, $5$ vertices): $b =
4$, while $\lambda_{\mathrm{avg}} = 6/5$ and $\deg_{\mathrm{avg}}(\overline{G}) = 8/5$, so the right
side is $19/5$.
-/
theorem conjecture88 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.b ≤ 1 + (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α +
        (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α := open Aportes.WOWII88 SimpleGraph in by
  intro h
  have hb := h (Fin 5) G conexo
  have h1 := b_ge
  have h2 := lam_suma
  have h3 : (∑ v : Fin 5, (Gᶜ.degree v : ℝ)) = 8 := by convert compl_suma
  rw [h3] at hb
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hb
  have : (∑ v : Fin 5, (indepNeighborsCard G v : ℝ)) / 5 ≤ 6 / 5 := by gcongr
  linarith

end WrittenOnTheWallII.GraphConjecture88
