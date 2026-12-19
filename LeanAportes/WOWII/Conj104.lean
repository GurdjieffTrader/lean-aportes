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
import LeanAportes.WOWII.Conj95

@[expose] public section

/-! WOWII 104 es falsa en el grafo cúbico de 18 vértices del docstring: α = 9, el radio es 4,
λ(v) ≤ 3 por ser cúbico, y como el complemento es regular, N(S) \\ S es vacío; la cota da 6. -/

namespace Aportes.WOWII104

open SimpleGraph

def E : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10), (4, 15), (5, 10), (5, 15), (6, 11), (6, 12), (7, 11), (7, 12), (8, 13), (8, 14), (9, 13), (9, 14), (10, 16), (11, 16), (12, 17), (13, 17), (14, 16), (15, 17)]

def G : SimpleGraph (Fin 18) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem alfa_ge : 9 ≤ G.indepNum := by
  have H : ∀ u ∈ ({0, 4, 5, 6, 7, 8, 9, 16, 17} : Finset (Fin 18)), ∀ v ∈ ({0, 4, 5, 6, 7, 8, 9, 16, 17} : Finset (Fin 18)), u ≠ v → ¬ G.Adj u v := by
    decide +kernel
  have hk : ({0, 4, 5, 6, 7, 8, 9, 16, 17} : Finset (Fin 18)).card = 9 := by decide +kernel
  exact hk ▸ IsIndepSet.card_le_indepNum fun a ha b hb hab => H a ha b hb hab

theorem radio : G.radius.toNat ≤ 4 := by
  rw [radius_eq_computable G conexo, show computable_radius G = 4 by decide +kernel]
  rfl

theorem lam_max : Finset.univ.sup (fun v => indepNeighborsCard G v) ≤ 3 :=
  Finset.sup_le fun v _ => (indepNeighborsCard_le_degree G v).trans
    (le_of_eq (by revert v; decide +kernel))

theorem compl_grado : ∀ v : Fin 18, Gᶜ.degree v = 14 := by decide +kernel

end Aportes.WOWII104

namespace WrittenOnTheWallII.GraphConjecture104

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 104](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \mathrm{rad}(G) + \lambda_{\max}(G) + |N_{\overline{G}}(S) \setminus S| - 1,$$
where $\alpha(G)$ is the independence number, $\mathrm{rad}(G)$ is the radius, $\lambda_{\max}(G)$
is the largest $\lambda(v)$, where $\lambda(v)$ is the independence number of the subgraph induced
by the neighbours of $v$, $S$ is the set of vertices of minimum degree in the complement
$\overline{G}$, and $N_{\overline{G}}(S)$ is the set of vertices adjacent in $\overline{G}$ to a
vertex of $S$. The statement assumes two vertices, since $K_1$ gives $1 \le -1$.

The claim is false. Take the vertices $0, \dots, 17$ and the edges $0\text{-}1$, $0\text{-}2$,
$0\text{-}3$, $1\text{-}4$, $1\text{-}5$, $2\text{-}6$, $2\text{-}7$, $3\text{-}8$, $3\text{-}9$,
$4\text{-}10$, $4\text{-}15$, $5\text{-}10$, $5\text{-}15$, $6\text{-}11$, $6\text{-}12$,
$7\text{-}11$, $7\text{-}12$, $8\text{-}13$, $8\text{-}14$, $9\text{-}13$, $9\text{-}14$,
$10\text{-}16$, $11\text{-}16$, $12\text{-}17$, $13\text{-}17$, $14\text{-}16$ and $15\text{-}17$.
This graph is cubic, so $S$ is the whole vertex set and $N_{\overline{G}}(S) \setminus S$ is empty.
Here $\alpha = 9$, $\mathrm{rad} = 4$ and $\lambda_{\max} = 3$, so the right side is $6$.
-/
theorem conjecture104 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.minDegree
      let NS := Finset.univ.filter fun v => ∃ u ∈ S, Gᶜ.Adj u v
      (G.indepNum : ℤ) ≤
        G.radius.toNat + Finset.univ.sup (fun v => indepNeighborsCard G v) + (NS \ S).card - 1 := open Aportes.WOWII104 SimpleGraph in by
  intro h
  have hb := h (Fin 18) G conexo
  simp only at hb
  have hmin : Gᶜ.minDegree = 14 :=
    le_antisymm ((minDegree_le_degree Gᶜ 0).trans_eq (compl_grado 0))
      (le_minDegree_of_forall_le_degree Gᶜ 14 fun v => (compl_grado v).ge)
  have hS : (Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.minDegree) = Finset.univ :=
    Finset.filter_true_of_mem fun v _ => by rw [compl_grado, hmin]
  rw [hS, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty] at hb
  have h1 := alfa_ge
  have h2 := radio
  have h3 := lam_max
  omega

end WrittenOnTheWallII.GraphConjecture104
