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
import LeanAportes.WOWII.Conj22

@[expose] public section

/-! WOWII 26 es falsa en el grafo de 163 vértices del docstring: dos cliques, A = {0..81} y
B = {82..162}, con i ∈ A unido a 82 + j cuando j < i. Hay 82 grados distintos (81..162), así que la
cota pide ⌈1 + 82^(1/4)⌉ = 5, y un bipartito inducido toma a lo más dos vértices de cada clique. -/

namespace Aportes.WOWII26

open SimpleGraph

/-- Las dos cliques y las aristas cruzadas, en aritmética para que el núcleo las evalúe rápido. -/
def r (a b : Fin 163) : Prop :=
  (a.val < 82 ∧ b.val < 82) ∨ (82 ≤ a.val ∧ 82 ≤ b.val) ∨ (a.val < 82 ∧ 82 ≤ b.val ∧ b.val - 82 < a.val)

instance : DecidableRel r := fun a b => by unfold r; infer_instance

def G : SimpleGraph (Fin 163) := SimpleGraph.fromRel r

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (r a b ∨ r b a)))

theorem grados : (Finset.univ.image fun v => G.degree v).card = 82 := by decide +kernel

theorem conexo : G.Connected := by
  have hA : ∀ a b : Fin 163, a.val < 82 → b.val < 82 → a ≠ b → G.Adj a b :=
    fun a b ha hb hab => ⟨hab, Or.inl (Or.inl ⟨ha, hb⟩)⟩
  have hB : ∀ a b : Fin 163, 82 ≤ a.val → 82 ≤ b.val → a ≠ b → G.Adj a b :=
    fun a b ha hb hab => ⟨hab, Or.inl (Or.inr (Or.inl ⟨ha, hb⟩))⟩
  have h81 : G.Adj 81 82 := by decide +kernel
  have r82 : G.Reachable 0 82 :=
    (hA 0 81 (by decide) (by decide) (by decide)).reachable.trans h81.reachable
  refine (connected_iff_exists_forall_reachable G).mpr ⟨0, fun w => ?_⟩
  by_cases hw : w.val < 82
  · by_cases h0 : w = 0
    · subst h0; exact Reachable.refl _
    · exact (hA 0 w (by decide) hw (Ne.symm h0)).reachable
  · by_cases h82 : w = 82
    · subst h82; exact r82
    · exact r82.trans (hB 82 w (by decide) (by omega) (Ne.symm h82)).reachable

/-- Tres vértices distintos de una misma clique no caben en un conjunto 2-coloreable. -/
theorem dos_por_clique (s : Finset (Fin 163)) (c : Fin 163 → Fin 2)
    (hc : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) (p : Fin 163 → Prop) [DecidablePred p]
    (hp : ∀ a b, p a → p b → a ≠ b → G.Adj a b) : (s.filter p).card ≤ 2 := by
  by_contra hlt
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp (not_le.mp hlt)
  simp only [Finset.mem_filter] at ha hb hd
  have fin2 : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
  exact fin2 _ _ _ (hc a ha.1 b hb.1 (hp a b ha.2 hb.2 hab)) (hc b hb.1 d hd.1 (hp b d hb.2 hd.2 hbd))
    (hc a ha.1 d hd.1 (hp a d ha.2 hd.2 had))

theorem bipartito_le : G.largestInducedBipartiteSubgraphSize ≤ 4 := by
  refine csSup_le' fun n ⟨s, hs, hn⟩ => hn ▸ ?_
  obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G s).mp hs
  have h1 := dos_por_clique s c hc (fun a => a.val < 82)
    (fun a b ha hb hab => ⟨hab, Or.inl (Or.inl ⟨ha, hb⟩)⟩)
  have h2 := dos_por_clique s c hc (fun a => ¬ a.val < 82)
    (fun a b ha hb hab => ⟨hab, Or.inl (Or.inr (Or.inl ⟨not_lt.mp ha, not_lt.mp hb⟩))⟩)
  have := Finset.card_filter_add_card_filter_not (s := s) (fun a : Fin 163 => a.val < 82)
  omega

theorem raiz : (3 : ℝ) < (82 : ℝ) ^ (1 / 4 : ℝ) := by
  have h81 : (81 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
    rw [show (81 : ℝ) = 3 ^ (4 : ℕ) by norm_num, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  rw [← h81]
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

end Aportes.WOWII26

namespace WrittenOnTheWallII.GraphConjecture26

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 26](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 1 + \mathrm{dd}(G)^{1/4} \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph and $\mathrm{dd}(G)$ is the number
of distinct vertex degrees. The statement assumes two vertices, since $K_1$ gives $1 \ge 2$.

The claim is false. Take two cliques, on $A = \{0, \dots, 81\}$ and on $\{82, \dots, 162\}$, and
join $i \in A$ to $82 + j$ exactly when $j < i$. The vertex $i \in A$ has degree $81 + i$ and the
vertex $82 + j$ has degree $161 - j$, so $\mathrm{dd} = 82$ and the right side is
$\lceil 1 + 82^{1/4} \rceil = 5$. An induced bipartite subgraph has at most two vertices in each
clique, so $b = 4$.
-/
theorem conjecture26 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌈1 + ((Finset.univ.image fun v => G.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ ≤
        (G.largestInducedBipartiteSubgraphSize : ℤ) := open Aportes.WOWII26 SimpleGraph in by
  intro h
  have hb := h (Fin 163) G conexo
  rw [grados, ← not_lt] at hb
  apply hb
  calc (G.largestInducedBipartiteSubgraphSize : ℤ) ≤ 4 := by exact_mod_cast bipartito_le
    _ < _ := by rw [Int.lt_ceil]; push_cast; linarith [raiz]

end WrittenOnTheWallII.GraphConjecture26
