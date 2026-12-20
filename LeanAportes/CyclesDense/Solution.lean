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

/-! The definitions `IsThreeFree`, `IsAcyclic`, `nonEdgeCount` and `deleteArcs` and the statement
`chudnovsky_seymour_sullivan.variants.le_gamma` are copied verbatim from
google-deepmind/formal-conjectures (commit f4da7a28d),
FormalConjectures/Other/ChudnovskySeymourSullivan.lean, without the `@[category]` attribute.

* [CSS08] M. Chudnovsky, P. Seymour and B. Sullivan, *Cycles in dense digraphs*, Combinatorica 28
  (2008), pp. 1--18, arXiv:math/0702147. -/

namespace ChudnovskySeymourSullivan

variable {V : Type*}

/-- `G` is $3$-free: it has no directed cycle of length at most $3$, that is, no loop, no digon
and no directed triangle. -/
def IsThreeFree (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, G.Adj u v → ¬ G.Adj v u) ∧
    ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj w u

/-- `G` has no directed cycle. -/
def IsAcyclic (G : Digraph V) : Prop := ∀ v, ¬ Relation.TransGen G.Adj v v

/-- $\gamma(G)$: the number of unordered pairs of distinct vertices joined by no arc of `G`. -/
noncomputable def nonEdgeCount (G : Digraph V) : ℕ :=
  (G.toSimpleGraphInclusiveᶜ).edgeSet.ncard

/-- `G` with the arcs in `F` deleted. -/
def deleteArcs (G : Digraph V) (F : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ F

end ChudnovskySeymourSullivan

/-!
# Cycles in dense digraphs

Chudnovsky, Seymour and Sullivan (Combinatorica 28, 2008, Theorem 1.1): a digraph with no directed
cycle of length at most three becomes acyclic after deleting at most `γ` arcs, where `γ` is the number
of pairs of nonadjacent vertices.

The proof follows the paper. Call `x → y → z` a 2-path when `x` and `z` are nonadjacent. Counting
2-paths by their first vertex and by their middle vertex gives the same total, so some vertex `v`
begins at most as many 2-paths as it is the middle of. Let `A` be the set of out-neighbours of `v`.
No arc goes from `A` to an in-neighbour of `v`, so the arcs that leave `A` are the 2-paths that begin
at `v`, and the 2-paths with middle `v` are nonadjacent pairs between `A` and the other vertices.
Delete the arcs that leave `A` and use induction on both sides.

Here the acyclic digraph is recorded by a rank function: `Good S` says that some rank has few arcs
of `S` that do not increase it.
-/

namespace CyclesDense

open Finset

variable {V : Type*}

open Classical in
/-- The number of pairs in `X × Y` with the property `P`. -/
noncomputable def e (P : V → V → Prop) (X Y : Finset V) : ℕ :=
  ∑ a ∈ X, ∑ b ∈ Y, if P a b then 1 else 0

theorem e_mono {P Q : V → V → Prop} {X Y : Finset V} (h : ∀ a ∈ X, ∀ b ∈ Y, P a b → Q a b) :
    e P X Y ≤ e Q X Y := by
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  by_cases hp : P a b
  · simp [hp, h a ha b hb hp]
  · simp [hp]

theorem e_eq_zero {P : V → V → Prop} {X Y : Finset V} (h : ∀ a ∈ X, ∀ b ∈ Y, ¬ P a b) :
    e P X Y = 0 :=
  sum_eq_zero fun a ha => sum_eq_zero fun b hb => by simp [h a ha b hb]

theorem e_restrict {P Q : V → V → Prop} {S A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ S)
    (h : ∀ a ∈ S, ∀ b ∈ S, P a b → a ∈ A ∧ b ∈ B ∧ Q a b) : e P S S ≤ e Q A B := by
  have h1 : e P S S = e P A B := by
    unfold e
    rw [← sum_subset hA fun a ha hn => sum_eq_zero fun b hb => ite_eq_right fun hp => hn (h a ha b hb hp).1]
    refine sum_congr rfl fun a ha => (sum_subset hB fun b hb hn =>
      ite_eq_right fun hp => hn (h a (hA ha) b hb hp).2.1).symm
  rw [h1]
  exact e_mono fun a ha b hb hp => (h a (hA ha) b (hB hb) hp).2.2

theorem e_swap (P : V → V → Prop) (X Y : Finset V) : e P X Y = e (fun a b => P b a) Y X :=
  sum_comm

theorem e_union [DecidableEq V] (P : V → V → Prop) {X Y : Finset V} (h : Disjoint X Y) :
    e P (X ∪ Y) (X ∪ Y) = e P X X + e P Y Y + e P X Y + e P Y X := by
  simp only [e, sum_union h, sum_add_distrib]; ring

/-- `a` and `b` are distinct and joined by no arc. -/
def Nad (R : V → V → Prop) (a b : V) : Prop := a ≠ b ∧ ¬ R a b ∧ ¬ R b a

theorem Nad.symm {R : V → V → Prop} {a b : V} (h : Nad R a b) : Nad R b a := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Some rank function is increased by all arcs inside `S` but at most `γ(S)` of them. -/
def Good (R : V → V → Prop) (S : Finset V) : Prop :=
  ∃ r : V → ℕ, 2 * e (fun a b => R a b ∧ r b ≤ r a) S S ≤ e (Nad R) S S

/-- Two good sets can be joined when the cut between them has at most as many arcs in one direction as
nonadjacent pairs. -/
theorem Good.join [DecidableEq V] {R : V → V → Prop} {X Y : Finset V} (hd : Disjoint X Y)
    (hX : Good R X) (hY : Good R Y) (hc : e R X Y ≤ e (Nad R) X Y) : Good R (X ∪ Y) := by
  obtain ⟨r, hr⟩ := hX
  obtain ⟨s, hs⟩ := hY
  have hn : ∀ b ∈ Y, b ∉ X := fun b hb hx => disjoint_left.1 hd hx hb
  obtain ⟨q, hqX, hqY⟩ : ∃ q : V → ℕ, (∀ a ∈ X, q a = r a + (Y.sup s + 1)) ∧ ∀ a ∈ Y, q a = s a :=
    ⟨fun a => if a ∈ X then r a + (Y.sup s + 1) else s a, fun a ha => by simp [ha],
      fun a ha => by simp [hn a ha]⟩
  refine ⟨q, ?_⟩
  rw [e_union _ hd, e_union _ hd]
  have h1 : e (fun a b => R a b ∧ q b ≤ q a) X X ≤ e (fun a b => R a b ∧ r b ≤ r a) X X :=
    e_mono fun a ha b hb h => ⟨h.1, by have := h.2; rw [hqX a ha, hqX b hb] at this; omega⟩
  have h2 : e (fun a b => R a b ∧ q b ≤ q a) Y Y ≤ e (fun a b => R a b ∧ s b ≤ s a) Y Y :=
    e_mono fun a ha b hb h => ⟨h.1, by have := h.2; rwa [hqY a ha, hqY b hb] at this⟩
  have h3 : e (fun a b => R a b ∧ q b ≤ q a) X Y ≤ e R X Y := e_mono fun a _ b _ h => h.1
  have h4 : e (fun a b => R a b ∧ q b ≤ q a) Y X = 0 := by
    refine e_eq_zero fun a ha b hb h => ?_
    have h5 := h.2
    rw [hqY a ha, hqX b hb] at h5
    have := le_sup (f := s) ha
    omega
  have h5 : e (Nad R) Y X = e (Nad R) X Y := by
    rw [e_swap]
    exact le_antisymm (e_mono fun a _ b _ h => h.symm) (e_mono fun a _ b _ h => h.symm)
  omega

/-- A vertex that begins at most as many 2-paths as it is the middle of. -/
theorem exists_vertex (R : V → V → Prop) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, e (fun a c => R v a ∧ R a c ∧ Nad R v c) S S ≤
      e (fun b a => R b v ∧ R v a ∧ Nad R b a) S S := by
  refine exists_le_of_sum_le hS (le_of_eq ?_)
  simp only [e]
  rw [sum_comm]

/-- Every set of vertices of a 3-free digraph is good. -/
theorem good {R : V → V → Prop} (h1 : ∀ v, ¬ R v v) (h2 : ∀ u v, R u v → ¬ R v u)
    (h3 : ∀ u v w, R u v → R v w → ¬ R w u) (S : Finset V) : Good R S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => 0, by simp [e]⟩
  obtain ⟨v, hv, hle⟩ := exists_vertex R hS
  set A := S.filter (R v) with hA
  have hvA : v ∉ A := fun h => h1 v (mem_filter.1 h).2
  rcases A.eq_empty_or_nonempty with h0 | hne
  · have hj : Good R ({v} ∪ S.erase v) := by
      refine Good.join (by simp) ⟨fun _ => 0, by
        rw [e_eq_zero]
        · simp
        · intro a ha b hb h
          rw [mem_singleton.1 ha, mem_singleton.1 hb] at h
          exact h1 v h.1⟩ (ih _ (erase_ssubset hv)) ?_
      refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      refine e_eq_zero fun a ha b hb h => ?_
      rw [mem_singleton.1 ha] at h
      have : b ∈ A := mem_filter.2 ⟨(mem_erase.1 hb).2, h⟩
      simp [h0] at this
    rwa [← insert_eq, insert_erase hv] at hj
  · have hsub : A ⊆ S := filter_subset _ _
    have hj : Good R (A ∪ S \ A) := by
      refine Good.join disjoint_sdiff
        (ih A (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hvA (h ▸ hv)⟩))
        (ih _ (sdiff_ssubset hsub hne)) ?_
      calc e R A (S \ A)
          ≤ e (fun a c => R v a ∧ R a c ∧ Nad R v c) A (S \ A) := by
            refine e_mono fun a ha c hc h => ?_
            have hva := (mem_filter.1 ha).2
            have hc' := mem_sdiff.1 hc
            exact ⟨hva, h, fun hvc => h2 v a hva (hvc ▸ h),
              fun hvc => hc'.2 (mem_filter.2 ⟨hc'.1, hvc⟩), h3 v a c hva h⟩
        _ ≤ e (fun a c => R v a ∧ R a c ∧ Nad R v c) S S :=
            (sum_le_sum fun a _ => sum_le_sum_of_subset sdiff_subset).trans
              (sum_le_sum_of_subset hsub)
        _ ≤ e (fun b a => R b v ∧ R v a ∧ Nad R b a) S S := hle
        _ = e (fun a b => R b v ∧ R v a ∧ Nad R b a) S S := e_swap _ _ _
        _ ≤ e (Nad R) A (S \ A) :=
            e_restrict hsub sdiff_subset fun a ha b hb h =>
              ⟨mem_filter.2 ⟨ha, h.2.1⟩, mem_sdiff.2 ⟨hb, fun hbA => h2 _ _ (mem_filter.1 hbA).2 h.1⟩,
                h.2.2.symm⟩
    rwa [union_sdiff_of_subset hsub] at hj

open ChudnovskySeymourSullivan

/-- Twice the number of nonadjacent unordered pairs is the number of nonadjacent ordered pairs. -/
theorem two_mul_nonEdgeCount [Fintype V] (G : Digraph V) :
    e (Nad G.Adj) univ univ = 2 * nonEdgeCount G := by
  classical
  have h := (G.toSimpleGraphInclusiveᶜ).sum_degrees_eq_twice_card_edges
  rw [nonEdgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← h]
  refine sum_congr rfl fun a _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_sum_ones, SimpleGraph.neighborFinset_eq_filter,
    sum_filter]
  refine sum_congr rfl fun b _ => if_congr ?_ rfl rfl
  simp only [Nad, SimpleGraph.compl_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  tauto

/-- **Chudnovsky, Seymour and Sullivan.** A 3-free digraph has `β ≤ γ`. -/
theorem le_gamma {V : Type} [Fintype V] (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  classical
  obtain ⟨r, hr⟩ := good hG.1 hG.2.1 hG.2.2 (univ : Finset V)
  refine ⟨univ.filter fun p => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1, ?_, ?_⟩
  · rw [two_mul_nonEdgeCount] at hr
    have h : (univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1).card =
        e (fun a b => G.Adj a b ∧ r b ≤ r a) univ univ := by
      rw [card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        by_cases hp : G.Adj a b ∧ r b ≤ r a
        · rw [ite_eq_left hp, ite_eq_left hp]
        · rw [ite_eq_right hp, ite_eq_right hp]
    omega
  · intro v hv
    have h : ∀ a b, Relation.TransGen (deleteArcs G (univ.filter fun p : V × V =>
        G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)).Adj a b → r a < r b := by
      have hs : ∀ a b, (deleteArcs G (univ.filter fun p : V × V =>
          G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)).Adj a b → r a < r b := by
        intro a b hab
        by_contra hlt
        exact hab.2 (mem_filter.2 ⟨mem_univ _, hab.1, not_lt.1 hlt⟩)
      intro a b hab
      induction hab with
      | single h => exact hs _ _ h
      | tail _ h ih => exact ih.trans (hs _ _ h)
    exact lt_irrefl _ (h v v hv)

end CyclesDense

namespace ChudnovskySeymourSullivan

/-- If $G$ is $3$-free, then $\beta(G) \le \gamma(G)$ [CSS08, 1.1]. -/
theorem chudnovsky_seymour_sullivan.variants.le_gamma {V : Type} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  exact CyclesDense.le_gamma G hG

end ChudnovskySeymourSullivan

end
