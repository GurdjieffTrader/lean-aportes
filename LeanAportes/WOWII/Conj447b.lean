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
import LeanAportes.WOWII.Conj214

@[expose] public section

/-! WOWII 447b es falsa en la araña con tres patas de longitud 2 (7 vértices), el ejemplo del
docstring: α₂ = 6 (todo salvo el centro), el número de aniquilación es 4 y el residuo es 3. -/

namespace Aportes.WOWII447b

open SimpleGraph

/-- Ordenar descendente un multiconjunto da la lista `l` si `l` ya está ordenada y tiene los
mismos elementos. -/
theorem sort_eq_of (s : Multiset ℕ) (l : List ℕ) (hp : (l : Multiset ℕ) = s)
    (hs : l.Pairwise (· ≥ ·)) : s.sort (· ≥ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq s _).trans hp.symm)).eq_of_pairwise'
    (Multiset.pairwise_sort s _) hs

theorem ms_eq (l l' : List ℕ) (hp : l.Perm l') (hs : l'.Pairwise (· ≥ ·)) :
    l.mergeSort (fun a b => decide (a ≥ b)) = l' :=
  ((List.mergeSort_perm _ _).trans hp).eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) l) hs

theorem ra_paso (d : ℕ) (rest l : List ℕ) (hd : d ≠ 0) (h : havelHakimiStep (d :: rest) = l) :
    residueAux (d :: rest) = residueAux l := by
  rw [← h]
  cases d with
  | zero => exact absurd rfl hd
  | succ d => rw [residueAux]; exact fun h => hd h

theorem ra_cero (s : List ℕ) : residueAux (0 :: s) = 1 + s.length := by rw [residueAux]

def E : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]

def G : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem alfa2 : 6 ≤ G.alphaTwo := by
  classical
  unfold SimpleGraph.alphaTwo
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := Finset.card) (b := ({1, 2, 3, 4, 5, 6} : Finset (Fin 7))) ?_)
  · decide +kernel
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      by unfold SimpleGraph.IsTwoIndependent; decide +kernel⟩

theorem aniquilacion : G.annihilationNumber = 4 := by decide +kernel

theorem residuo : G.residue = 3 := by
  have hs : (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·) = [3, 2, 2, 2, 1, 1, 1] :=
    sort_eq_of _ _ (by decide +kernel) (by decide)
  unfold SimpleGraph.residue
  rw [hs]
  rw [ra_paso _ _ [1, 1, 1, 1, 1, 1] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [1, 1, 1, 1, 0] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [1, 1, 0, 0] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [0, 0, 0] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_cero]
  rfl

end Aportes.WOWII447b

namespace WrittenOnTheWallII.GraphConjecture447b

open SimpleGraph

/--
WOWII [Conjecture 447b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a connected graph $G$ on $n > 3$ vertices,
$$\alpha_2(G) \le A(G) + \left\lfloor \tfrac{1}{2} \mathrm{res}(G) \right\rfloor,$$
where $\alpha_2(G)$ is the $2$-independence number (the order of a largest set inducing maximum
degree at most $1$), $A(G)$ is the annihilation number, and $\mathrm{res}(G)$ is the residue.

The claim is false. Take a vertex with three pendant paths of length $2$ ($7$ vertices). Here
$\alpha_2 = 6$, while $A = 4$ and the residue is $3$, so the right side is $5$.
-/
theorem conjecture447b :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      G.alphaTwo ≤ G.annihilationNumber + G.residue / 2 := open Aportes.WOWII447b SimpleGraph in by
  intro h
  have := h (Fin 7) G conexo (by decide)
  rw [aniquilacion, residuo] at this
  have := alfa2
  omega

end WrittenOnTheWallII.GraphConjecture447b
