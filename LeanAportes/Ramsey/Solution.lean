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
# Solution: $R(3,3) = 6$, $R(3,4) = 9$, $R(3,5) = 14$ and $R(4,4) = 18$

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
* $R(3,5) \le 14$ and $R(4,4) \le 18$: the Erdős–Szekeres step inside a set of vertices. A vertex
  `v` of a set `S` with $|S| \ge a + b$ has at least `a` neighbours or at least `b`
  non-neighbours in `S`, so one side already contains the required clique or independent set,
  adding `v` where needed: $R(3,5) \le R(2,5) + R(3,4) = 5 + 9$ and
  $R(4,4) \le R(3,4) + R(4,3) = 9 + 9$.
* $R(3,5) > 13$ and $R(4,4) > 17$ (Greenwood and Gleason, 1955): the circulant graph on
  $\mathbb{Z}/13$ with differences $\pm 1, \pm 5$ has no triangle and no independent set of
  size 5, and the Paley graph of order 17 has no 4-clique and no independent set of size 4. Both
  are checked by `decide` on a Boolean search over lists of natural numbers, linked to
  `SimpleGraph.CliqueFree` by a short lemma that extracts the pairwise-adjacent vertices of a
  clique.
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

namespace RamseyMore

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]


/-- `S` contains a `k`-clique of `G` or an `l`-clique of `Gᶜ` (an independent set of size `l`). -/
def P (G : SimpleGraph V) (k l : ℕ) (S : Finset V) : Prop :=
  ∃ T ⊆ S, G.IsNClique k T ∨ Gᶜ.IsNClique l T

omit [DecidableEq V] in
theorem P.compl {G : SimpleGraph V} {k l : ℕ} {S : Finset V} (h : P G k l S) : P Gᶜ l k S := by
  obtain ⟨T, hT, h | h⟩ := h
  · exact ⟨T, hT, Or.inr (by rwa [compl_compl])⟩
  · exact ⟨T, hT, Or.inl h⟩

/-- `R(2, l) ≤ l`: in a set of at least `l` vertices there is an edge or `l` independent vertices. -/
theorem P_two (G : SimpleGraph V) (l : ℕ) (S : Finset V) (hS : l ≤ S.card) : P G 2 l S := by
  by_cases h : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    refine ⟨{a, b}, by intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption,
      Or.inl ?_⟩
    rw [isNClique_iff]
    exact ⟨by rw [coe_pair]; exact isClique_pair.2 (fun _ => hab), card_pair hab.ne⟩
  · push Not at h
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hS
    refine ⟨T, hT, Or.inr ?_⟩
    rw [isNClique_iff]
    refine ⟨fun x hx y hy hxy => ?_, hcard⟩
    rw [compl_adj]
    exact ⟨hxy, h x (hT hx) y (hT hy)⟩

/-- The Erdős–Szekeres step `R(k+1, l+1) ≤ R(k, l+1) + R(k+1, l)`, inside a set. -/
theorem P_step (G : SimpleGraph V) [DecidableRel G.Adj] (k l a b : ℕ) (S : Finset V)
    (hS : a + b ≤ S.card) (hpos : 0 < S.card)
    (hN : ∀ N ⊆ S, a ≤ N.card → P G k (l + 1) N) (hM : ∀ M ⊆ S, b ≤ M.card → P G (k + 1) l M) :
    P G (k + 1) (l + 1) S := by
  obtain ⟨v, hv⟩ := card_pos.1 hpos
  set N := (S.erase v).filter (G.Adj v)
  set M := (S.erase v).filter (fun w => ¬ G.Adj v w)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
  have hNS : N ⊆ S := fun x hx => mem_of_mem_erase (mem_filter.1 hx).1
  have hMS : M ⊆ S := fun x hx => mem_of_mem_erase (mem_filter.1 hx).1
  rcases (show a ≤ N.card ∨ b ≤ M.card by omega) with h | h
  · obtain ⟨T, hT, hc | hc⟩ := hN N hNS h
    · refine ⟨insert v T, insert_subset hv (hT.trans hNS), Or.inl (hc.insert fun w hw => ?_)⟩
      exact (mem_filter.1 (hT hw)).2
    · exact ⟨T, hT.trans hNS, Or.inr hc⟩
  · obtain ⟨T, hT, hc | hc⟩ := hM M hMS h
    · exact ⟨T, hT.trans hMS, Or.inl hc⟩
    · refine ⟨insert v T, insert_subset hv (hT.trans hMS), Or.inr (hc.insert fun w hw => ?_)⟩
      have := mem_filter.1 (hT hw)
      rw [compl_adj]
      exact ⟨(ne_of_mem_erase this.1).symm, this.2⟩



theorem peel {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {t : Finset V}
    (h : G.IsNClique (n + 1) t) : ∃ a ∈ t, G.IsNClique n (t.erase a) ∧ ∀ x ∈ t.erase a, G.Adj a x := by
  obtain ⟨a, ha⟩ : t.Nonempty := Finset.card_pos.1 (by rw [h.2]; omega)
  refine ⟨a, ha, ⟨h.1.subset (by simp), by rw [Finset.card_erase_of_mem ha, h.2]; rfl⟩, fun x hx => ?_⟩
  exact h.1 ha (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm

/-- A 4-clique gives four pairwise adjacent vertices. -/
theorem four {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : Finset V} (h : G.IsNClique 4 t) :
    ∃ a b c d, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d := by
  obtain ⟨a, -, h3, ha⟩ := peel h
  obtain ⟨b, c, d, hbc, hbd, hcd, he⟩ := is3Clique_iff.1 h3
  exact ⟨a, b, c, d, ha b (by rw [he]; simp), ha c (by rw [he]; simp), ha d (by rw [he]; simp), hbc, hbd, hcd⟩

theorem five {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : Finset V} (h : G.IsNClique 5 t) :
    ∃ a b c d e, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj a e ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj b e ∧
      G.Adj c d ∧ G.Adj c e ∧ G.Adj d e := by
  obtain ⟨a, -, h4, ha⟩ := peel h
  obtain ⟨b, hb', h3, hb⟩ := peel h4
  obtain ⟨c, d, e, hcd, hce, hde, he⟩ := is3Clique_iff.1 h3
  have hm : ∀ x ∈ ({c, d, e} : Finset V), x ∈ (t.erase a).erase b ∧ x ∈ t.erase a := by
    intro x hx; rw [← he] at hx; exact ⟨hx, Finset.mem_of_mem_erase hx⟩
  exact ⟨a, b, c, d, e, ha b hb', ha c (hm c (by simp)).2, ha d (hm d (by simp)).2, ha e (hm e (by simp)).2,
    hb c (hm c (by simp)).1, hb d (hm d (by simp)).1, hb e (hm e (by simp)).1, hcd, hce, hde⟩

-- The Paley graph of order 17

def qr17 (d : ℕ) : Bool := d == 1 || d == 2 || d == 4 || d == 8 || d == 9 || d == 13 || d == 15 || d == 16
def adjP (i j : ℕ) : Bool := qr17 ((j + 17 - i) % 17)

theorem adjP_symm : ∀ i j : Fin 17, adjP i j = adjP j i := by decide
theorem adjP_irrefl : ∀ i : Fin 17, adjP i i = false := by decide

def paley17 : SimpleGraph (Fin 17) where
  Adj i j := adjP i j = true
  symm := ⟨fun i j (h : adjP i j = true) => show adjP j i = true from (adjP_symm i j) ▸ h⟩
  loopless := ⟨fun i (h : adjP i i = true) => by simp [adjP_irrefl i] at h⟩

/-- No four pairwise adjacent vertices among `0, …, n-1` (a computation on `ℕ`). -/
def noK4 (adj : ℕ → ℕ → Bool) (n : ℕ) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => !adj a b ||
    (List.range n).all fun c => !(adj a c && adj b c) ||
      (List.range n).all fun d => !(adj a d && adj b d && adj c d)

theorem cliqueFree4_of {n : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hG : ∀ i j : Fin n, G.Adj i j → adj i j = true) (h : noK4 adj n = true) : G.CliqueFree 4 := by
  intro t ht
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ := four ht
  simp only [noK4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  rcases h a a.isLt b b.isLt with h1 | h1
  · simp [hG _ _ hab] at h1
  rcases h1 c c.isLt with h2 | h2
  · rcases h2 with h2 | h2 <;> simp_all
  rcases h2 d d.isLt with h3 | h3 <;> simp_all

theorem paley_free : paley17.CliqueFree 4 :=
  cliqueFree4_of _ adjP (fun _ _ h => h) (by decide)

theorem paley_compl_free : paley17ᶜ.CliqueFree 4 :=
  cliqueFree4_of _ (fun i j => i != j && !adjP i j)
    (fun i j h => by
      rw [compl_adj] at h
      simp only [paley17] at h
      simp [h.2, Fin.val_ne_of_ne h.1])
    (by decide)


-- Moving between a set and the graph it induces

theorem of_isGraphRamsey {W : Type*} [Fintype W] {n k l : ℕ} (h : RamseyNumbers.IsGraphRamsey n k l)
    (hW : n ≤ Fintype.card W) (H : SimpleGraph W) : ¬ (H.CliqueFree k ∧ Hᶜ.CliqueFree l) := by
  let e : Fin n ↪ W := (Fin.castLEEmb hW).trans (Fintype.equivFin W).symm.toEmbedding
  have emb : H.comap e ↪g H := SimpleGraph.Embedding.comap e H
  have embc : (H.comap e)ᶜ ↪g Hᶜ := (SimpleGraph.Embedding.complEquiv (G := H.comap e) (H := H)).toFun emb
  rintro ⟨h1, h2⟩
  exact h (H.comap e) ⟨SimpleGraph.CliqueFree.comap emb.isContained h1,
    SimpleGraph.CliqueFree.comap embc.isContained h2⟩

omit [DecidableEq V] in
theorem P_of_induce (G : SimpleGraph V) (k l : ℕ) (S : Finset V)
    (h : ¬ ((G.induce (S : Set V)).CliqueFree k ∧ (G.induce (S : Set V))ᶜ.CliqueFree l)) : P G k l S := by
  by_contra hP
  apply h
  have hsub : ∀ t : Finset (S : Set V), t.map (Function.Embedding.subtype _) ⊆ S := by
    intro t x hx
    simp only [mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact mem_coe.1 y.2
  constructor
  · intro t ht
    apply hP
    refine ⟨_, hsub t, Or.inl ?_⟩
    rw [isNClique_iff] at ht ⊢
    refine ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    simp only [coe_map, Set.mem_image, mem_coe, Function.Embedding.coe_subtype] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ht.1 hx' hy' (fun e => hxy (by rw [e]))
  · intro t ht
    apply hP
    refine ⟨_, hsub t, Or.inr ?_⟩
    rw [isNClique_iff] at ht ⊢
    refine ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    simp only [coe_map, Set.mem_image, mem_coe, Function.Embedding.coe_subtype] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have := ht.1 hx' hy' (fun e => hxy (by rw [e]))
    rw [compl_adj] at this ⊢
    exact ⟨hxy, this.2⟩

-- The upper bounds

omit [DecidableEq V] in
/-- `R(3,4) ≤ 9` inside any set, from the statement on `Fin 9`. -/
theorem P34 (G : SimpleGraph V) (S : Finset V) (hS : 9 ≤ S.card) : P G 3 4 S :=
  P_of_induce G 3 4 S (of_isGraphRamsey Ramsey34.isGraphRamsey_nine (by simpa using hS) _)

/-- `R(3,5) ≤ R(2,5) + R(3,4) = 14`. -/
theorem P35 (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : 14 ≤ S.card) : P G 3 5 S :=
  P_step G 2 4 5 9 S (by omega) (by omega) (fun N _ hN => P_two G 5 N hN) (fun M _ hM => P34 G M hM)

/-- `R(4,4) ≤ R(3,4) + R(4,3) = 18`. -/
theorem P44 (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : 18 ≤ S.card) : P G 4 4 S :=
  P_step G 3 3 9 9 S (by omega) (by omega) (fun N _ hN => P34 G N hN)
    (fun M _ hM => by simpa using (P34 Gᶜ M hM).compl)

theorem isGraphRamsey_fourteen : RamseyNumbers.IsGraphRamsey 14 3 5 := by
  intro G
  classical
  rintro ⟨h1, h2⟩
  obtain ⟨T, -, hT | hT⟩ := P35 G univ (by simp)
  · exact h1 T hT
  · exact h2 T hT

theorem isGraphRamsey_eighteen : RamseyNumbers.IsGraphRamsey 18 4 4 := by
  intro G
  classical
  rintro ⟨h1, h2⟩
  obtain ⟨T, -, hT | hT⟩ := P44 G univ (by simp)
  · exact h1 T hT
  · exact h2 T hT

theorem mono {n m k l : ℕ} (hnm : n ≤ m) (h : RamseyNumbers.IsGraphRamsey n k l) :
    RamseyNumbers.IsGraphRamsey m k l := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact RamseyNumbers.IsGraphRamsey.succ _ _ _ ih

-- The lower bounds: explicit graphs, checked by computation

/-- No three pairwise adjacent vertices among `0, …, n-1`. -/
def noK3 (adj : ℕ → ℕ → Bool) (n : ℕ) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => !adj a b ||
    (List.range n).all fun c => !(adj a c && adj b c)

/-- No five pairwise adjacent vertices among `0, …, n-1`. -/
def noK5 (adj : ℕ → ℕ → Bool) (n : ℕ) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => !adj a b ||
    (List.range n).all fun c => !(adj a c && adj b c) ||
      (List.range n).all fun d => !(adj a d && adj b d && adj c d) ||
        (List.range n).all fun e => !(adj a e && adj b e && adj c e && adj d e)

theorem cliqueFree3_of {n : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hG : ∀ i j : Fin n, G.Adj i j → adj i j = true) (h : noK3 adj n = true) : G.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 ht
  simp only [noK3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  rcases h a a.isLt b b.isLt with h1 | h1
  · simp [hG _ _ hab] at h1
  rcases h1 c c.isLt with h2 | h2 <;> simp_all

theorem cliqueFree5_of {n : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hG : ∀ i j : Fin n, G.Adj i j → adj i j = true) (h : noK5 adj n = true) : G.CliqueFree 5 := by
  intro t ht
  obtain ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ := five ht
  simp only [noK5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  rcases h a a.isLt b b.isLt with h1 | h1
  · simp [hG _ _ hab] at h1
  rcases h1 c c.isLt with h2 | h2
  · rcases h2 with h2 | h2 <;> simp_all
  rcases h2 d d.isLt with h3 | h3
  · simp_all
  rcases h3 e e.isLt with h4 | h4 <;> simp_all

/-- The circulant graph on `ℤ/13` with differences `±1, ±5`. -/
def adjC (i j : ℕ) : Bool :=
  let d := (j + 13 - i) % 13
  d == 1 || d == 5 || d == 8 || d == 12

theorem adjC_symm : ∀ i j : Fin 13, adjC i j = adjC j i := by decide
theorem adjC_irrefl : ∀ i : Fin 13, adjC i i = false := by decide

def circ13 : SimpleGraph (Fin 13) where
  Adj i j := adjC i j = true
  symm := ⟨fun i j (h : adjC i j = true) => show adjC j i = true from (adjC_symm i j) ▸ h⟩
  loopless := ⟨fun i (h : adjC i i = true) => by simp [adjC_irrefl i] at h⟩

theorem circ13_free : circ13.CliqueFree 3 :=
  cliqueFree3_of _ adjC (fun _ _ h => h) (by decide)

theorem circ13_compl_free : circ13ᶜ.CliqueFree 5 :=
  cliqueFree5_of _ (fun i j => i != j && !adjC i j)
    (fun i j h => by
      rw [compl_adj] at h
      simp only [circ13] at h
      simp [h.2, Fin.val_ne_of_ne h.1])
    (by decide)

theorem not_isGraphRamsey_thirteen : ¬ RamseyNumbers.IsGraphRamsey 13 3 5 :=
  fun h => h circ13 ⟨circ13_free, circ13_compl_free⟩

theorem not_isGraphRamsey_seventeen : ¬ RamseyNumbers.IsGraphRamsey 17 4 4 :=
  fun h => h paley17 ⟨paley_free, paley_compl_free⟩

end RamseyMore

namespace RamseyNumbers

/-- $R(3,3) = 6$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_three_three : SimpleGraph.classicalRamsey 3 3 = 6 :=
  Ramsey33.ramsey_number_three_three

/-- $R(3,4) = 9$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_three_four : SimpleGraph.classicalRamsey 3 4 = 9 :=
  Ramsey34.ramsey_number_three_four


/-- $R(3,5) = 14$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_three_five : SimpleGraph.classicalRamsey 3 5 = 14 := by
  rw [classicalRamsey_eq_sInf]
  apply le_antisymm
  · exact Nat.sInf_le RamseyMore.isGraphRamsey_fourteen
  · apply le_csInf ⟨14, RamseyMore.isGraphRamsey_fourteen⟩
    intro n hn
    by_contra hlt
    exact RamseyMore.not_isGraphRamsey_thirteen (RamseyMore.mono (by omega) hn)

/-- $R(4,4) = 18$ (Greenwood and Gleason, 1955). -/
theorem ramsey_number_four_four : SimpleGraph.classicalRamsey 4 4 = 18 := by
  rw [classicalRamsey_eq_sInf]
  apply le_antisymm
  · exact Nat.sInf_le RamseyMore.isGraphRamsey_eighteen
  · apply le_csInf ⟨18, RamseyMore.isGraphRamsey_eighteen⟩
    intro n hn
    by_contra hlt
    exact RamseyMore.not_isGraphRamsey_seventeen (RamseyMore.mono (by omega) hn)

end RamseyNumbers
