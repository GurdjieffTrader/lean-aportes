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

public import LeanAportes.AcyclicIndex.Main

@[expose] public section

/-! The definitions `SimpleGraph.IsEdgeColouring`, `SimpleGraph.IsProperEdgeColouring`,
`SimpleGraph.IsAcyclicEdgeColouring`, `SimpleGraph.AcyclicEdgeColourable`,
`SimpleGraph.acyclicChromaticIndex` and `Constant55a.C55a`, and the statements `c55a_lower_bound`,
`c55a_upper_bound_first` and `c55a_le_4`, are copied verbatim from google-deepmind/formal-conjectures
(commit 384a0d0e7), files FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeColouring.lean and
FormalConjectures/OptimizationConstants/55a.lean, without the `@[category]` and
`@[optimization_constant]` attributes. The docstrings of `c55a_upper_bound_first` and `c55a_le_4` are
reworded.

The bound $\chi_a'(G) \le 4\Delta$ (`AcyclicIndex.acyclicChromaticIndex_le`) is proved in
`LeanAportes.AcyclicIndex` following the entropy compression argument of L. Esperet and
A. Parreau, *Acyclic edge-coloring using entropy compression*, European J. Combin. 34(6) (2013),
1019-1027, arXiv:1206.1535. Their paper proves the sharper $4(\Delta - 1)$; the weaker bound is
enough for the three statements. -/

namespace SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges
of `H`: the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- An edge colouring `c : ι → SimpleGraph V` is proper if no two adjacent edges are assigned
the same colour, i.e. there is no path of length 2 in a colour class. -/
def IsProperEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  ∀ (i : ι) (v u w : V), (c i).Adj v u → (c i).Adj v w → u = w

/-- An acyclic edge colouring is a proper edge colouring `c : ι → SimpleGraph V` with no
2-coloured cycle, i.e. the union of any two colour classes is acyclic. -/
def IsAcyclicEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  IsProperEdgeColouring c ∧ ∀ a b : ι, (c a ⊔ c b).IsAcyclic

/-- `AcyclicEdgeColourable G k` asserts that the graph `G` has an acyclic edge colouring
with at most `k` colours. -/
def AcyclicEdgeColourable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → SimpleGraph V, IsEdgeColouring G c ∧ IsAcyclicEdgeColouring c

/-- `acyclicChromaticIndex G` is the acyclic chromatic index of `G`: the smallest number of
colours in an acyclic edge colouring of `G`. It is `0` if `G` has no acyclic edge colouring
with finitely many colours, which can only happen for infinite graphs. -/
noncomputable def acyclicChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.AcyclicEdgeColourable k}

end SimpleGraph

namespace AcyclicIndex

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma biGraph_sup {K : ℕ} (Φ : PCol K V) (a b : Fin K) :
    biGraph G Φ a a ⊔ biGraph G Φ b b = biGraph G Φ a b := by
  ext x y
  simp only [sup_adj, biGraph]
  tauto

/-- A full colouring with the invariant is an acyclic edge colouring. -/
theorem colourable_of_good {K : ℕ} {Φ : PCol K V} (hΦ : Good G Φ) (hfull : unc G Φ = ∅) :
    G.AcyclicEdgeColourable K := by
  obtain ⟨hon, hpr, hac⟩ := hΦ
  refine ⟨fun i => biGraph G Φ i i, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext x y
    rw [iSup_adj]
    constructor
    · intro h
      have hx : s(x, y) ∉ unc G Φ := by rw [hfull]; exact Finset.notMem_empty _
      simp only [unc, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, not_and] at hx
      obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (hx h)
      exact ⟨γ, h, Or.inl hγ⟩
    · rintro ⟨i, h⟩; exact h.1
  · intro i j hij
    rw [disjoint_iff]
    ext x y
    simp only [inf_adj, bot_adj, iff_false]
    rintro ⟨h1, h2⟩
    have e1 : Φ s(x, y) = some i := h1.2.elim id id
    have e2 : Φ s(x, y) = some j := h2.2.elim id id
    exact hij (Option.some.inj (e1.symm.trans e2))
  · intro i v u w h1 h2
    by_contra huw
    simp only [biGraph, or_self] at h1 h2
    exact hpr v u w i huw h1.2 h2.2
  · intro a b
    rw [biGraph_sup]
    exact hac a b

omit [DecidableEq V] in
lemma edgeFinset_eq_empty (h : G.maxDegree = 0) : G.edgeFinset = ∅ := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.notMem_empty, iff_false]
    intro hxy
    have h1 := (G.degree_pos_iff_exists_adj x).2 ⟨y, hxy⟩
    have h2 := G.degree_le_maxDegree x
    omega

omit [DecidableEq V] in
/-- The acyclic chromatic index of a finite graph is at most four times its maximum degree. -/
theorem colourable_four (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.AcyclicEdgeColourable (4 * G.maxDegree) := by
  classical
  rcases Nat.eq_zero_or_pos G.maxDegree with h | h
  · apply colourable_of_good (Φ := fun _ => none) good_empty
    rw [unc_empty, edgeFinset_eq_empty h]
  · obtain ⟨Φ, hΦ, hfull⟩ := exists_full h
    exact colourable_of_good hΦ hfull

omit [DecidableEq V] in
theorem acyclicChromaticIndex_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.acyclicChromaticIndex ≤ 4 * G.maxDegree :=
  Nat.sInf_le (colourable_four G)

omit [DecidableEq V] in
/-- The edges at a vertex need distinct colours. -/
theorem maxDegree_le_acyclicChromaticIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.acyclicChromaticIndex := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : G.maxDegree = 0 := by
      apply Nat.le_zero.1
      exact G.maxDegree_le_of_forall_degree_le 0 (fun v => isEmptyElim v)
    omega
  obtain ⟨c, ⟨hcov, -⟩, hpr, -⟩ := Nat.sInf_mem (⟨_, colourable_four G⟩ :
    {k : ℕ | G.AcyclicEdgeColourable k}.Nonempty)
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hcol : ∀ w ∈ G.neighborFinset v, ∃ i, (c i).Adj v w := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rw [hcov, iSup_adj] at hw
    exact hw
  rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
  · rw [hv, h0]; exact Nat.zero_le _
  obtain ⟨w0, hw0⟩ := (G.degree_pos_iff_exists_adj v).1 hpos
  obtain ⟨i0, -⟩ := hcol w0 (by simpa using hw0)
  have : Nonempty (Fin (sInf {k | G.AcyclicEdgeColourable k})) := ⟨i0⟩
  choose! g hg using hcol
  rw [hv, ← card_neighborFinset_eq_degree]
  calc (G.neighborFinset v).card ≤ (Finset.univ : Finset (Fin G.acyclicChromaticIndex)).card :=
        Finset.card_le_card_of_injOn g (fun w _ => Finset.mem_univ _)
          (fun w hw w' hw' h => hpr _ v w w' (hg w hw) (h ▸ hg w' hw'))
    _ = _ := by simp

end AcyclicIndex

open SimpleGraph Asymptotics Filter

namespace Constant55a

open AcyclicIndex in
lemma four_mem : (4 : ℝ) ∈ {c : ℝ | ∃ o : ℕ → ℝ, o =o[atTop] (fun d ↦ (d : ℝ)) ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.acyclicChromaticIndex : ℝ) ≤ c * G.maxDegree + o G.maxDegree} := by
  refine ⟨0, isLittleO_zero _ _, fun G _ => ?_⟩
  have := acyclicChromaticIndex_le G
  simp only [Pi.zero_apply, add_zero]
  exact_mod_cast this

open AcyclicIndex in
lemma one_le_of_mem {c : ℝ} (hc : c ∈ {c : ℝ | ∃ o : ℕ → ℝ, o =o[atTop] (fun d ↦ (d : ℝ)) ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.acyclicChromaticIndex : ℝ) ≤ c * G.maxDegree + o G.maxDegree}) : 1 ≤ c := by
  obtain ⟨o, ho, hb⟩ := hc
  by_contra hlt
  have hlt : c < 1 := lt_of_not_ge hlt
  have hε : 0 < (1 - c) / 2 := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ho.def hε)
  set d := N + 1
  have h1 := hb (⊤ : SimpleGraph (Fin (d + 1)))
  have hmax : (⊤ : SimpleGraph (Fin (d + 1))).maxDegree = d := by
    rw [maxDegree_top]; simp
  have h2 := maxDegree_le_acyclicChromaticIndex (⊤ : SimpleGraph (Fin (d + 1)))
  rw [hmax] at h1 h2
  have h3 := hN d (by omega)
  rw [Real.norm_eq_abs, Real.norm_natCast] at h3
  have h4 : (d : ℝ) ≤ c * d + o d := le_trans (by exact_mod_cast h2) h1
  have h5 := le_abs_self (o d)
  have hd : (0 : ℝ) < d := by positivity
  nlinarith [mul_pos hd hε]


/-- **Tao's Optimization Constant 55a / Coefficient of the acyclic chromatic index**:
the infimum of all $c$ such that for all finite simple graphs $G$,
$\chi_a'(G) \le c\Delta + o(\Delta)$, where $\chi_a'(G)$ is the acyclic chromatic
index (`SimpleGraph.acyclicChromaticIndex`) and $\Delta$ the maximum degree of $G$. -/
noncomputable def C55a : ℝ :=
  sInf {c : ℝ | ∃ o : ℕ → ℝ, o =o[atTop] (fun d ↦ (d : ℝ)) ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.acyclicChromaticIndex : ℝ) ≤ c * G.maxDegree + o G.maxDegree}

/-- The trivial lower bound: $\chi_a'(G) \ge \Delta(G)$, since the edges at a vertex of maximum
degree need distinct colours, and stars $K_{1,n}$ have arbitrarily large maximum degree. -/
theorem c55a_lower_bound : 1 ≤ C55a := by
  exact le_csInf ⟨4, four_mem⟩ fun c hc => one_le_of_mem hc

/-- The constant satisfies `C55a ≤ 4`. It follows from the graph bound $\chi_a'(G) \le 4\Delta$,
which is the one proved in this development. Historical context: Esperet and Parreau [EP2013] proved
the sharper graph bound $\chi_a'(G) \le 4(\Delta - 1)$, which is not proved here. -/
theorem c55a_le_4 : C55a ≤ 4 := by
  exact csInf_le ⟨1, fun c hc => one_le_of_mem hc⟩ four_mem

/-- The constant satisfies `C55a ≤ 16`. In this development it follows from `C55a ≤ 4`. Historical
context: the first graph bound was $\chi_a'(G) \le 64\Delta$ [AMR1991], improved to
$\chi_a'(G) \le 16\Delta$ [MR1998]. -/
theorem c55a_upper_bound_first : C55a ≤ 16 := by
  exact c55a_le_4.trans (by norm_num)

end Constant55a
