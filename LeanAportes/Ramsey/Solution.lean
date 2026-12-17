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

/-!
# Solution: $R(3,3) = 6$ and $R(3,4) = 9$

* $R(3,3) \le 6$: in a graph on 6 vertices, vertex 0 has 3 neighbours or 3 non-neighbours; among
  those three, two adjacent ones close a triangle with 0, otherwise the three are independent.
  $R(3,3) > 5$: the 5-cycle has no triangle and no independent set of size 3 (checked by
  `decide`).
* $R(3,4) \le 9$: in a graph on 9 vertices with no triangle and no independent 4-set, every
  vertex has at most 3 neighbours (its neighbourhood is independent) and at most 5
  non-neighbours (by the $R(3,3) \le 6$ argument applied inside them), hence degree exactly 3;
  the degree sum would then be 27, which is odd. $R(3,4) > 8$: the Wagner graph (the circulant
  graph on 8 vertices with steps 1 and 4) has no triangle and no independent 4-set (checked by
  `decide`).
-/

@[expose] public section


namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph


namespace RamseyNumbers

/-!
## Shared API, copied from `FormalConjectures/Wikipedia/RamseyNumbers.lean`
-/

/--
`IsGraphRamsey n k l` means that for every simple graph `G` on `n` vertices, either
`G` contains a clique of size `k`, or the complement graph `Gᶜ` contains a clique of size `l`.
-/
def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

/-- Monotonicity in the number of vertices. -/
theorem IsGraphRamsey.succ (n k l : ℕ) :
    IsGraphRamsey n k l → IsGraphRamsey (n + 1) k l := by
  intro h G
  let H : SimpleGraph (Fin n) := G.comap (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))
  have emb : H ↪g G := SimpleGraph.Embedding.comap (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) G
  have embc : (Hᶜ) ↪g (Gᶜ) := (SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun emb
  rintro ⟨hG, hGc⟩
  have hH : H.CliqueFree k := SimpleGraph.CliqueFree.comap emb.isContained hG
  have hHc : (Hᶜ).CliqueFree l := SimpleGraph.CliqueFree.comap embc.isContained hGc
  exact (h H) ⟨hH, hHc⟩

/-- The shared Ramsey number agrees with the clique-free formulation. -/
theorem classicalRamsey_eq_sInf (k l : ℕ) :
    SimpleGraph.classicalRamsey k l = sInf {n : ℕ | IsGraphRamsey n k l} := by
  classical
  simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
    IsGraphRamsey, not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]

end RamseyNumbers

open SimpleGraph RamseyNumbers

namespace Ramsey33


/-- The 5-cycle: `i ~ j` when they differ by 1 modulo 5. -/
def pentagon : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j : Fin 5 => (i.val + 1) % 5 = j.val)

instance : DecidableRel pentagon.Adj := fun i j => by
  unfold pentagon; simp only [fromRel_adj]; infer_instance

theorem pentagon_cliqueFree : pentagon.CliqueFree 3 := by
  unfold CliqueFree; decide

theorem pentagon_compl_cliqueFree : pentagonᶜ.CliqueFree 3 := by
  unfold CliqueFree; decide

theorem not_isGraphRamsey_five : ¬ IsGraphRamsey 5 3 3 :=
  fun h => h pentagon ⟨pentagon_cliqueFree, pentagon_compl_cliqueFree⟩

theorem mono {n m : ℕ} (hnm : n ≤ m) (h : IsGraphRamsey n 3 3) : IsGraphRamsey m 3 3 := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact IsGraphRamsey.succ _ _ _ ih

/-- Three distinct neighbours of one vertex give a triangle or an independent set of size 3. -/
theorem three_neighbours {V : Type*} (G : SimpleGraph V) (v a b c : V)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (G.CliqueFree 3 ∧ Gᶜ.CliqueFree 3) := by
  classical
  rintro ⟨h1, h2⟩
  by_cases gab : G.Adj a b
  · exact h1 {v, a, b} (by rw [is3Clique_triple_iff]; exact ⟨ha, hb, gab⟩)
  by_cases gac : G.Adj a c
  · exact h1 {v, a, c} (by rw [is3Clique_triple_iff]; exact ⟨ha, hc, gac⟩)
  by_cases gbc : G.Adj b c
  · exact h1 {v, b, c} (by rw [is3Clique_triple_iff]; exact ⟨hb, hc, gbc⟩)
  exact h2 {a, b, c} (by rw [is3Clique_triple_iff]; simp [compl_adj, *])

theorem isGraphRamsey_six : IsGraphRamsey 6 3 3 := by
  intro G
  classical
  set N := (Finset.univ : Finset (Fin 6)).filter (G.Adj 0)
  set M := (Finset.univ : Finset (Fin 6)).filter (Gᶜ.Adj 0)
  have hcub : (Finset.univ : Finset (Fin 6)) ⊆ {0} ∪ N ∪ M := by
    intro x _
    by_cases h0 : x = 0
    · simp [h0]
    · by_cases hx : G.Adj 0 x
      · simp [N, hx]
      · simp [M, compl_adj, hx, Ne.symm h0]
  have hc := Finset.card_le_card hcub
  have h1 := Finset.card_union_le ({0} ∪ N) M
  have h2 := Finset.card_union_le ({0} : Finset (Fin 6)) N
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc h1 h2
  rcases (show 2 < N.card ∨ 2 < M.card by omega) with h | h
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    exact three_neighbours G 0 a b c ha hb hc hab hac hbc
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have := three_neighbours Gᶜ 0 a b c ha hb hc hab hac hbc
    rw [compl_compl] at this
    exact fun ⟨x, y⟩ => this ⟨y, x⟩

/-- `R(3, 3) = 6` for `SimpleGraph.classicalRamsey`. -/
theorem ramsey_number_three_three : SimpleGraph.classicalRamsey 3 3 = 6 := by
  rw [classicalRamsey_eq_sInf]
  apply le_antisymm
  · exact Nat.sInf_le isGraphRamsey_six
  · apply le_csInf ⟨6, isGraphRamsey_six⟩
    intro n hn
    by_contra hlt
    exact not_isGraphRamsey_five (mono (by omega) hn)

end Ramsey33

namespace Ramsey34


variable {V : Type*}

/-- Three distinct neighbours of `v`: two adjacent ones close a triangle with `v`; otherwise
the three are independent. -/
theorem three {G : SimpleGraph V} [DecidableEq V] {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ T ⊆ ({v, a, b, c} : Finset V), G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T := by
  by_cases gab : G.Adj a b
  · exact ⟨{v, a, b}, by intro x; simp; tauto, Or.inl (by rw [is3Clique_triple_iff]; exact ⟨ha, hb, gab⟩)⟩
  by_cases gac : G.Adj a c
  · exact ⟨{v, a, c}, by intro x; simp; tauto, Or.inl (by rw [is3Clique_triple_iff]; exact ⟨ha, hc, gac⟩)⟩
  by_cases gbc : G.Adj b c
  · exact ⟨{v, b, c}, by intro x; simp; tauto, Or.inl (by rw [is3Clique_triple_iff]; exact ⟨hb, hc, gbc⟩)⟩
  exact ⟨{a, b, c}, by intro x; simp; tauto,
    Or.inr (by rw [is3Clique_triple_iff]; simp [compl_adj, *])⟩

/-- The `R(3,3) ≤ 6` argument inside any set of at least 6 vertices. -/
theorem six (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (S : Finset V)
    (hS : 6 ≤ S.card) : ∃ T ⊆ S, G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T := by
  classical
  obtain ⟨u, hu⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  set N := (S.erase u).filter (G.Adj u)
  set M := (S.erase u).filter (Gᶜ.Adj u)
  have hcub : S.erase u ⊆ N ∪ M := by
    intro x hx
    have hxu : x ≠ u := Finset.ne_of_mem_erase hx
    by_cases h : G.Adj u x
    · simp [N, hx, h]
    · simp [M, hx, h, compl_adj, Ne.symm hxu]
  have h1 := Finset.card_le_card hcub
  have h2 := Finset.card_union_le N M
  have h3 := Finset.card_erase_of_mem hu
  rcases (show 2 < N.card ∨ 2 < M.card by omega) with h | h
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
    simp only [N, Finset.mem_filter] at ha hb hc
    obtain ⟨T, hT, hT'⟩ := three ha.2 hb.2 hc.2 hab hac hbc
    refine ⟨T, fun x hx => ?_, hT'⟩
    have := hT hx; simp at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [hu, Finset.mem_of_mem_erase ha.1, Finset.mem_of_mem_erase hb.1, Finset.mem_of_mem_erase hc.1]
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
    simp only [M, Finset.mem_filter] at ha hb hc
    obtain ⟨T, hT, hT'⟩ := three (G := Gᶜ) ha.2 hb.2 hc.2 hab hac hbc
    refine ⟨T, fun x hx => ?_, by rw [compl_compl] at hT'; exact hT'.symm⟩
    have := hT hx; simp at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [hu, Finset.mem_of_mem_erase ha.1, Finset.mem_of_mem_erase hb.1, Finset.mem_of_mem_erase hc.1]

/-- The Wagner graph: `i ~ j` when `j - i ≡ ±1` or `4 (mod 8)`. -/
def wagner : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel (fun i j : Fin 8 => (i.val + 1) % 8 = j.val ∨ (i.val + 4) % 8 = j.val)

instance : DecidableRel wagner.Adj := fun i j => by
  unfold wagner; simp only [fromRel_adj]; infer_instance

set_option maxRecDepth 100000 in
theorem wagner_cliqueFree : wagner.CliqueFree 3 := by
  unfold CliqueFree; decide

set_option maxRecDepth 100000 in
theorem wagner_compl_cliqueFree : wagnerᶜ.CliqueFree 4 := by
  unfold CliqueFree; decide

theorem not_isGraphRamsey_eight : ¬ IsGraphRamsey 8 3 4 :=
  fun h => h wagner ⟨wagner_cliqueFree, wagner_compl_cliqueFree⟩

theorem mono {n m : ℕ} (hnm : n ≤ m) (h : IsGraphRamsey n 3 4) : IsGraphRamsey m 3 4 := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact IsGraphRamsey.succ _ _ _ ih

theorem isGraphRamsey_nine : IsGraphRamsey 9 3 4 := by
  intro G
  classical
  rintro ⟨h3, h4⟩
  -- (a) at most 3 neighbours
  have ha : ∀ v, ((Finset.univ : Finset (Fin 9)).filter (G.Adj v)).card ≤ 3 := by
    intro v
    by_contra hv
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 9)).filter (G.Adj v))
      (n := 4) (by omega)
    apply h4 S
    rw [isNClique_iff]
    refine ⟨fun x hx y hy hxy => ?_, hcard⟩
    rw [compl_adj]
    refine ⟨hxy, fun gxy => h3 {v, x, y} ?_⟩
    have hx' := (Finset.mem_filter.mp (hS hx)).2
    have hy' := (Finset.mem_filter.mp (hS hy)).2
    rw [is3Clique_triple_iff]; exact ⟨hx', hy', gxy⟩
  -- (b) at most 5 non-neighbours
  have hb : ∀ v, ((Finset.univ : Finset (Fin 9)).filter (Gᶜ.Adj v)).card ≤ 5 := by
    intro v
    by_contra hv
    obtain ⟨T, hT, hT'⟩ := six G ((Finset.univ : Finset (Fin 9)).filter (Gᶜ.Adj v)) (by omega)
    rcases hT' with hT' | hT'
    · exact h3 T hT'
    · have hvT : v ∉ T := fun hv => (Finset.mem_filter.mp (hT hv)).2.ne rfl
      have := hT'.insert (fun b hb => (Finset.mem_filter.mp (hT hb)).2)
      exact h4 _ this
  -- (c) hence every vertex has degree 3
  have hdeg : ∀ v, G.degree v = 3 := by
    intro v
    have hcub : (Finset.univ : Finset (Fin 9)).erase v ⊆
        (Finset.univ.filter (G.Adj v)) ∪ (Finset.univ.filter (Gᶜ.Adj v)) := by
      intro x hx
      have hxv : x ≠ v := Finset.ne_of_mem_erase hx
      by_cases h : G.Adj v x
      · simp [h]
      · simp [h, compl_adj, Ne.symm hxv]
    have h1 := Finset.card_le_card hcub
    have h2 := Finset.card_union_le (Finset.univ.filter (G.Adj v)) (Finset.univ.filter (Gᶜ.Adj v))
    have h3' := Finset.card_erase_of_mem (Finset.mem_univ v)
    simp only [Finset.card_univ, Fintype.card_fin] at h3'
    have := ha v; have := hb v
    have hd : G.degree v = ((Finset.univ : Finset (Fin 9)).filter (G.Adj v)).card := by
      rw [← card_neighborFinset_eq_degree]; congr 1; ext; simp
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- `R(3, 4) = 9` for `SimpleGraph.classicalRamsey`. -/
theorem ramsey_number_three_four : SimpleGraph.classicalRamsey 3 4 = 9 := by
  rw [classicalRamsey_eq_sInf]
  apply le_antisymm
  · exact Nat.sInf_le isGraphRamsey_nine
  · apply le_csInf ⟨9, isGraphRamsey_nine⟩
    intro n hn
    by_contra hlt
    exact not_isGraphRamsey_eight (mono (by omega) hn)

end Ramsey34

namespace RamseyNumbers

/-- $R(3,3) = 6$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_three_three : SimpleGraph.classicalRamsey 3 3 = 6 :=
  Ramsey33.ramsey_number_three_three

/-- $R(3,4) = 9$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_three_four : SimpleGraph.classicalRamsey 3 4 = 9 :=
  Ramsey34.ramsey_number_three_four

end RamseyNumbers
