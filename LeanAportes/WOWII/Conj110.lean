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
import LeanAportes.WOWII.Conj107

@[expose] public section

/-! WOWII 110 es falsa en el grafo de 10 vértices del docstring: α = 4 ({0,1,2,3}), el residuo es 2
y la suma de λ(v) es 16, así que la cota da ⌊3 · 16/10 - 1⌋ = 3. -/

namespace Aportes.WOWII110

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

def E : List (ℕ × ℕ) := [(0, 4), (0, 6), (0, 9), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (3, 5), (3, 7), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)]

def G : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ E

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)))

theorem conexo : G.Connected := by decide +kernel

theorem alfa_ge : 4 ≤ G.indepNum := by
  have H : ∀ u ∈ ({0, 1, 2, 3} : Finset (Fin 10)), ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 10)), u ≠ v → ¬ G.Adj u v := by
    decide +kernel
  have hk : ({0, 1, 2, 3} : Finset (Fin 10)).card = 4 := by decide +kernel
  exact hk ▸ IsIndepSet.card_le_indepNum fun a ha b hb hab => H a ha b hb hab

theorem residuo : G.residue = 2 := by
  have hs : (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·) = [6, 6, 6, 6, 6, 6, 3, 3, 3, 3] :=
    sort_eq_of _ _ (by decide +kernel) (by decide)
  unfold SimpleGraph.residue
  rw [hs]
  rw [ra_paso _ _ [5, 5, 5, 5, 5, 3, 3, 3, 2] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [4, 4, 4, 4, 3, 3, 2, 2] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [3, 3, 3, 3, 2, 2, 2] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [2, 2, 2, 2, 2, 2] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [2, 2, 2, 1, 1] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [1, 1, 1, 1] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [1, 1, 0] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_paso _ _ [0, 0] (by decide) (by rw [havelHakimiStep]; exact ms_eq _ _ (by decide) (by decide))]
  rw [ra_cero]
  rfl

theorem lam_0 : indepNeighborsCard G 0 ≤ 1 := lam_le G 0 1 (by decide +kernel)
theorem lam_1 : indepNeighborsCard G 1 ≤ 1 := lam_le G 1 1 (by decide +kernel)
theorem lam_2 : indepNeighborsCard G 2 ≤ 1 := lam_le G 2 1 (by decide +kernel)
theorem lam_3 : indepNeighborsCard G 3 ≤ 1 := lam_le G 3 1 (by decide +kernel)
theorem lam_4 : indepNeighborsCard G 4 ≤ 2 := lam_le G 4 2 (by decide +kernel)
theorem lam_5 : indepNeighborsCard G 5 ≤ 2 := lam_le G 5 2 (by decide +kernel)
theorem lam_6 : indepNeighborsCard G 6 ≤ 2 := lam_le G 6 2 (by decide +kernel)
theorem lam_7 : indepNeighborsCard G 7 ≤ 2 := lam_le G 7 2 (by decide +kernel)
theorem lam_8 : indepNeighborsCard G 8 ≤ 2 := lam_le G 8 2 (by decide +kernel)
theorem lam_9 : indepNeighborsCard G 9 ≤ 2 := lam_le G 9 2 (by decide +kernel)

theorem lam_suma : (∑ v : Fin 10, (indepNeighborsCard G v : ℝ)) ≤ 16 := by
  have hv : ∀ v : Fin 10, indepNeighborsCard G v ≤ ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2] v := by
    intro v; fin_cases v
    · exact lam_0
    · exact lam_1
    · exact lam_2
    · exact lam_3
    · exact lam_4
    · exact lam_5
    · exact lam_6
    · exact lam_7
    · exact lam_8
    · exact lam_9
  calc (∑ v : Fin 10, (indepNeighborsCard G v : ℝ)) ≤ ∑ v : Fin 10, ((![1, 1, 1, 1, 2, 2, 2, 2, 2, 2] v : ℕ) : ℝ) :=
        Finset.sum_le_sum fun v _ => by exact_mod_cast hv v
    _ = 16 := by simp [Fin.sum_univ_succ]; norm_num

end Aportes.WOWII110

namespace WrittenOnTheWallII.GraphConjecture110

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 110](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \lfloor (\mathrm{residue}(G) + 1) \, \lambda_{\mathrm{avg}}(G) - 1 \rfloor,$$
where $\alpha(G)$ is the independence number, $\mathrm{residue}(G)$ is the Havel--Hakimi residue,
and $\lambda_{\mathrm{avg}}(G)$ is the average of $\lambda(v)$, where $\lambda(v)$ is the
independence number of the subgraph induced by the neighbours of $v$. The statement assumes two
vertices, since $K_1$ gives $1 \le -1$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}6$,
$0\text{-}9$, $1\text{-}4$, $1\text{-}7$, $1\text{-}8$, $2\text{-}5$, $2\text{-}6$, $2\text{-}8$,
$3\text{-}5$, $3\text{-}7$, $3\text{-}9$, $4\text{-}6$, $4\text{-}7$, $4\text{-}8$, $4\text{-}9$,
$5\text{-}6$, $5\text{-}7$, $5\text{-}8$, $5\text{-}9$, $6\text{-}8$, $6\text{-}9$, $7\text{-}8$ and
$7\text{-}9$. Here $\alpha = 4$, $\mathrm{residue} = 2$ and $\lambda_{\mathrm{avg}} = 8/5$, so the
right side is $\lfloor 19/5 \rfloor = 3$.
-/
theorem conjecture110 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) ≤ ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := open Aportes.WOWII110 SimpleGraph in by
  intro h
  have hb := h (Fin 10) G conexo
  simp only [Fintype.card_fin] at hb
  rw [residuo] at hb
  have h1 := alfa_ge
  have h2 := lam_suma
  have h1' : (4 : ℤ) ≤ (G.indepNum : ℤ) := by exact_mod_cast h1
  have h3 := h1'.trans hb
  rw [Int.le_floor] at h3
  push_cast at h3
  linarith

end WrittenOnTheWallII.GraphConjecture110
