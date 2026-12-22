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

/-! The definitions `IsFree`, `IsAcyclic`, `nonEdgeCount` and `deleteArcs` and the statement
`chudnovsky_seymour_sullivan.variants.fox_keevash_sudakov` are copied verbatim from
google-deepmind/formal-conjectures (commit e67fd72ee),
FormalConjectures/Other/ChudnovskySeymourSullivan.lean, without the `@[category]` attribute.

* [FKS10] J. Fox, P. Keevash and B. Sudakov, *Directed graphs without short cycles*, Combin. Probab.
  Comput. 19 (2010), pp. 285--301, arXiv:0809.4690. -/

namespace ChudnovskySeymourSullivan

variable {V : Type*}

/-- `G` is $m$-free: there is no closed directed walk $p_0 \to \dots \to p_n \to p_0$ of length
$n + 1 \le m$. -/
def IsFree (G : Digraph V) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin (n + 1) → V), n < m → (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) →
    ¬ G.Adj (p (Fin.last n)) (p 0)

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
# Directed graphs without short cycles

Fox, Keevash and Sudakov (Combin. Probab. Comput. 19, 2010, Theorem 1.1): if every directed cycle of a
digraph has length at least `r ≥ 4`, then deleting at most `cγ/r²` arcs makes it acyclic, where `γ` is
the number of pairs of nonadjacent vertices and `c` is an absolute constant.

The proof follows the plan of the paper. An acyclic digraph is recorded by a rank function, `bad R r S`
is the number of arcs inside `S` that do not increase the rank `r`, and `k` is about `r/2`.

* **Balls.** The vertices reached from `v` by at most `k` arcs and those that reach `v` by at most `k`
  arcs are disjoint, so one of the two balls has less than half of the vertices. The arcs that leave a
  ball join two consecutive spheres, so a ball with a large cut grows fast.
* **Any digraph** (`cut_sq`, `bad_sq`): some part `X` with at most half of the vertices has a cut with at
  most `2n|X|/k²` arcs. Deleting it and using induction on both sides leaves at most `2n²/k²` arcs.
* **Nearly complete digraphs** (`cut_lin`): if `γ` is small compared with `n²`, some vertex has large
  indegree, large outdegree and few nonneighbours (`exists_middle`, by counting). Its balls start large
  and have little room to grow, so one of them has a cut with `O(γ²|X|/(n³k²))` arcs.
* **Induction** (`bad_pot`): the potential `γ - γ²/2n²` pays for these cuts (`pot_split`).
* **Small `r`** (`css`): the theorem of Chudnovsky, Seymour and Sullivan, `β ≤ γ` for 3-free digraphs.

The counting in `exists_middle` replaces Lemmas 2.1 and 2.2 of the paper, and the growth of the balls is
bounded without square roots. The constant obtained is `262144`; it was not optimized.
-/

namespace ShortCycles

open Finset

section basic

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

theorem e_restrict {P Q : V → V → Prop} {S T A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ T)
    (h : ∀ a ∈ S, ∀ b ∈ T, P a b → a ∈ A ∧ b ∈ B ∧ Q a b) : e P S T ≤ e Q A B := by
  have h1 : e P S T = e P A B := by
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

theorem e_le_card (P : V → V → Prop) (X Y : Finset V) : e P X Y ≤ X.card * Y.card := by
  calc e P X Y ≤ ∑ _a ∈ X, ∑ _b ∈ Y, 1 :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => by split_ifs <;> simp
    _ = _ := by simp

theorem e_mono_set (P : V → V → Prop) {X Y X' Y' : Finset V} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    e P X Y ≤ e P X' Y' :=
  (sum_le_sum fun _ _ => sum_le_sum_of_subset hY).trans (sum_le_sum_of_subset hX)

open Classical in
theorem e_row (P : V → V → Prop) (v : V) (Y : Finset V) :
    (∑ b ∈ Y, if P v b then 1 else 0) = (Y.filter (P v)).card := by
  rw [card_eq_sum_ones, sum_filter]

/-- `a` and `b` are distinct and joined by no arc. -/
def Nad (R : V → V → Prop) (a b : V) : Prop := a ≠ b ∧ ¬ R a b ∧ ¬ R b a

theorem Nad.symm {R : V → V → Prop} {a b : V} (h : Nad R a b) : Nad R b a := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- The number of arcs inside `S` that the rank `r` does not increase. -/
noncomputable def bad (R : V → V → Prop) (r : V → ℕ) (S : Finset V) : ℕ :=
  e (fun a b => R a b ∧ r b ≤ r a) S S

/-- Ranks of two disjoint sets are joined at the cost of the arcs from the first to the second. -/
theorem bad_join [DecidableEq V] (R : V → V → Prop) {X Y : Finset V} (hd : Disjoint X Y)
    (r s : V → ℕ) : ∃ q : V → ℕ, bad R q (X ∪ Y) ≤ bad R r X + bad R s Y + e R X Y := by
  have hn : ∀ b ∈ Y, b ∉ X := fun b hb hx => disjoint_left.1 hd hx hb
  obtain ⟨q, hqX, hqY⟩ : ∃ q : V → ℕ, (∀ a ∈ X, q a = r a + (Y.sup s + 1)) ∧ ∀ a ∈ Y, q a = s a :=
    ⟨fun a => if a ∈ X then r a + (Y.sup s + 1) else s a, fun a ha => by simp [ha],
      fun a ha => by simp [hn a ha]⟩
  refine ⟨q, ?_⟩
  unfold bad
  rw [e_union _ hd]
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
  omega

/-- A set `X ⊆ S` and the smaller of its two cuts split `S`. -/
theorem bad_split [DecidableEq V] (R : V → V → Prop) {S X : Finset V} (hX : X ⊆ S) (r s : V → ℕ)
    {c : ℕ} (hc : e R X (S \ X) ≤ c ∨ e R (S \ X) X ≤ c) :
    ∃ q : V → ℕ, bad R q S ≤ bad R r X + bad R s (S \ X) + c := by
  rcases hc with hc | hc
  · obtain ⟨q, hq⟩ := bad_join R (disjoint_sdiff (s := X) (t := S)) r s
    rw [union_sdiff_of_subset hX] at hq
    exact ⟨q, by omega⟩
  · obtain ⟨q, hq⟩ := bad_join R (disjoint_sdiff (s := X) (t := S)).symm s r
    rw [sdiff_union_of_subset hX] at hq
    exact ⟨q, by omega⟩

/-! ### The theorem of Chudnovsky, Seymour and Sullivan, for small girth -/

/-- A vertex that begins at most as many 2-paths as it is the middle of. -/
theorem exists_vertex (R : V → V → Prop) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, e (fun a c => R v a ∧ R a c ∧ Nad R v c) S S ≤
      e (fun b a => R b v ∧ R v a ∧ Nad R b a) S S := by
  refine exists_le_of_sum_le hS (le_of_eq ?_)
  simp only [e]
  rw [sum_comm]

/-- Some rank is increased by all but at most `γ(S)` arcs inside `S`, for a 3-free digraph. -/
theorem css {R : V → V → Prop} (h1 : ∀ v, ¬ R v v) (h2 : ∀ u v, R u v → ¬ R v u)
    (h3 : ∀ u v w, R u v → R v w → ¬ R w u) (S : Finset V) :
    ∃ r : V → ℕ, 2 * bad R r S ≤ e (Nad R) S S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => 0, by simp [e, bad]⟩
  have key : ∀ X ⊆ S, X.Nonempty → X ≠ S → e R X (S \ X) ≤ e (Nad R) X (S \ X) →
      ∃ r : V → ℕ, 2 * bad R r S ≤ e (Nad R) S S := by
    intro X hX hne hXS hc
    obtain ⟨r, hr⟩ := ih X (Finset.ssubset_iff_subset_ne.2 ⟨hX, hXS⟩)
    obtain ⟨s, hs⟩ := ih _ (sdiff_ssubset hX hne)
    obtain ⟨q, hq⟩ := bad_split R hX r s (Or.inl le_rfl)
    refine ⟨q, ?_⟩
    have h4 := e_union (Nad R) (disjoint_sdiff (s := X) (t := S))
    rw [union_sdiff_of_subset hX] at h4
    have h5 : e (Nad R) (S \ X) X = e (Nad R) X (S \ X) := by
      rw [e_swap]
      exact le_antisymm (e_mono fun a _ b _ h => h.symm) (e_mono fun a _ b _ h => h.symm)
    omega
  obtain ⟨v, hv, hle⟩ := exists_vertex R hS
  set A := S.filter (R v) with hA
  have hvA : v ∉ A := fun h => h1 v (mem_filter.1 h).2
  have hsub : A ⊆ S := filter_subset _ _
  rcases A.eq_empty_or_nonempty with h0 | hne
  · by_cases hS1 : {v} = S
    · refine ⟨fun _ => 0, ?_⟩
      rw [bad, e_eq_zero]
      · simp
      · intro a ha b hb h
        rw [← hS1] at ha hb
        rw [mem_singleton.1 ha, mem_singleton.1 hb] at h
        exact h1 v h.1
    · refine key {v} (singleton_subset_iff.2 hv) (singleton_nonempty v) hS1
        (le_trans (le_of_eq ?_) (Nat.zero_le _))
      refine e_eq_zero fun a ha b hb h => ?_
      rw [mem_singleton.1 ha] at h
      have : b ∈ A := mem_filter.2 ⟨(mem_sdiff.1 hb).1, h⟩
      simp [h0] at this
  · refine key A hsub hne (fun h => hvA (h ▸ hv)) ?_
    calc e R A (S \ A)
        ≤ e (fun a c => R v a ∧ R a c ∧ Nad R v c) A (S \ A) := by
          refine e_mono fun a ha c hc h => ?_
          have hva := (mem_filter.1 ha).2
          have hc' := mem_sdiff.1 hc
          exact ⟨hva, h, fun hvc => h2 v a hva (hvc ▸ h),
            fun hvc => hc'.2 (mem_filter.2 ⟨hc'.1, hvc⟩), h3 v a c hva h⟩
      _ ≤ e (fun a c => R v a ∧ R a c ∧ Nad R v c) S S := e_mono_set _ hsub sdiff_subset
      _ ≤ e (fun b a => R b v ∧ R v a ∧ Nad R b a) S S := hle
      _ = e (fun a b => R b v ∧ R v a ∧ Nad R b a) S S := e_swap _ _ _
      _ ≤ e (Nad R) A (S \ A) :=
          e_restrict hsub sdiff_subset fun a ha b hb h =>
            ⟨mem_filter.2 ⟨ha, h.2.1⟩, mem_sdiff.2 ⟨hb, fun hbA => h2 _ _ (mem_filter.1 hbA).2 h.1⟩,
              h.2.2.symm⟩

/-! ### Walks and balls -/

/-- There is a walk with `n` arcs from `a` to `b`. -/
def Walk (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, Walk R n a c ∧ R c b

theorem Walk.trans {R : V → V → Prop} {i j : ℕ} {a b c : V} (h : Walk R i a b) (h' : Walk R j b c) :
    Walk R (i + j) a c := by
  induction j generalizing c with
  | zero => obtain rfl : b = c := h'; exact h
  | succ j ih =>
    obtain ⟨d, hd, hdc⟩ := h'
    exact ⟨d, ih hd, hdc⟩

theorem Walk.one {R : V → V → Prop} {a b : V} (h : R a b) : Walk R 1 a b := ⟨a, rfl, h⟩

theorem Walk.flip {R : V → V → Prop} {n : ℕ} {a b : V} (h : Walk (fun x y => R y x) n a b) :
    Walk R n b a := by
  induction n generalizing b with
  | zero => exact Eq.symm h
  | succ n ih =>
    obtain ⟨c, hc, hcb⟩ := h
    rw [Nat.add_comm]
    exact (Walk.one hcb).trans (ih hc)

/-- No closed walk has at least one and at most `m` arcs. -/
def Free (R : V → V → Prop) (m : ℕ) : Prop := ∀ n a, 1 ≤ n → n ≤ m → ¬ Walk R n a a

theorem Free.flip {R : V → V → Prop} {m : ℕ} (h : Free R m) : Free (fun x y => R y x) m :=
  fun n a h1 h2 h3 => h n a h1 h2 h3.flip

open Classical in
/-- The vertices of `S` reached from `v` inside `S` by a walk with at least one and at most `i` arcs. -/
noncomputable def ball (R : V → V → Prop) (S : Finset V) (v : V) : ℕ → Finset V
  | 0 => ∅
  | i + 1 => S.filter fun b => R v b ∨ ∃ a ∈ ball R S v i, R a b

section ball

variable {R : V → V → Prop} {S : Finset V} {v : V}

theorem ball_subset (i : ℕ) : ball R S v i ⊆ S := by
  classical
  cases i with
  | zero => exact empty_subset _
  | succ i => exact filter_subset _ _

theorem mem_ball {i : ℕ} {b : V} :
    b ∈ ball R S v (i + 1) ↔ b ∈ S ∧ (R v b ∨ ∃ a ∈ ball R S v i, R a b) := by
  classical
  rw [ball, mem_filter]

theorem ball_succ (i : ℕ) : ball R S v i ⊆ ball R S v (i + 1) := by
  induction i with
  | zero => exact empty_subset _
  | succ i ih =>
    intro b hb
    obtain ⟨hbS, hb⟩ := mem_ball.1 hb
    exact mem_ball.2 ⟨hbS, hb.imp_right fun ⟨a, ha, h⟩ => ⟨a, ih ha, h⟩⟩

theorem ball_mono : Monotone (ball R S v) := monotone_nat_of_le_succ ball_succ

theorem walk_of_mem {i : ℕ} {w : V} (h : w ∈ ball R S v i) :
    ∃ n, 1 ≤ n ∧ n ≤ i ∧ Walk R n v w := by
  classical
  induction i generalizing w with
  | zero => exact absurd h (notMem_empty _)
  | succ i ih =>
    rcases (mem_ball.1 h).2 with h | ⟨a, ha, h⟩
    · exact ⟨1, le_rfl, by omega, Walk.one h⟩
    · obtain ⟨n, h1, h2, h3⟩ := ih ha
      exact ⟨n + 1, by omega, by omega, a, h3, h⟩

/-- The arcs that leave a ball join consecutive spheres. -/
theorem cut_ball [DecidableEq V] (i : ℕ) :
    e R (ball R S v (i + 1)) (S \ ball R S v (i + 1)) ≤
      ((ball R S v (i + 1)).card - (ball R S v i).card) *
        ((ball R S v (i + 2)).card - (ball R S v (i + 1)).card) := by
  rw [← card_sdiff_of_subset (ball_succ i), ← card_sdiff_of_subset (ball_succ (i + 1))]
  refine le_trans (e_restrict (Q := R) (A := ball R S v (i + 1) \ ball R S v i)
    (B := ball R S v (i + 2) \ ball R S v (i + 1)) sdiff_subset
    (sdiff_subset_sdiff (ball_subset _) subset_rfl) fun a ha b hb h => ?_) (e_le_card _ _ _)
  obtain ⟨hbS, hb⟩ := mem_sdiff.1 hb
  exact ⟨mem_sdiff.2 ⟨ha, fun ha' => hb (mem_ball.2 ⟨hbS, Or.inr ⟨a, ha', h⟩⟩)⟩,
    mem_sdiff.2 ⟨mem_ball.2 ⟨hbS, Or.inr ⟨a, ha, h⟩⟩, hb⟩, h⟩

theorem cut_vertex [DecidableEq V] : e R {v} (S \ {v}) ≤ (ball R S v 1).card := by
  classical
  rw [e, sum_singleton, e_row]
  exact card_le_card fun b hb =>
    mem_ball.2 ⟨(mem_sdiff.1 (mem_filter.1 hb).1).1, Or.inl (mem_filter.1 hb).2⟩

/-- An out-ball, an in-ball and their centre are disjoint. -/
theorem card_balls {m i j : ℕ} (hF : Free R m) (hv : v ∈ S) (hij : i + j ≤ m) :
    (ball R S v i).card + (ball (fun x y => R y x) S v j).card + 1 ≤ S.card := by
  classical
  have h1 : Disjoint (ball R S v i) (ball (fun x y => R y x) S v j) := by
    refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨a, ha1, ha2, ha⟩ := walk_of_mem hw
    obtain ⟨b, hb1, hb2, hb⟩ := walk_of_mem hw'
    exact hF (a + b) v (by omega) (by omega) (ha.trans hb.flip)
  have h2 : v ∉ ball R S v i ∪ ball (fun x y => R y x) S v j := by
    intro h
    rcases mem_union.1 h with h | h
    · obtain ⟨a, ha1, ha2, ha⟩ := walk_of_mem h
      exact hF a v ha1 (by omega) ha
    · obtain ⟨a, ha1, ha2, ha⟩ := walk_of_mem h
      exact hF a v ha1 (by omega) ha.flip
  rw [← card_union_of_disjoint h1, ← card_insert_of_notMem h2]
  exact card_le_card (insert_subset hv (union_subset (ball_subset _) (ball_subset _)))

end ball

/-! ### Sets with a small cut -/

/-- `X` is a nonempty part of `S` with at most half of its vertices, and one of its two cuts `c`
satisfies `C c`. -/
def Cut [DecidableEq V] (R : V → V → Prop) (S : Finset V) (C : ℕ → ℕ → Prop) : Prop :=
  ∃ X ⊆ S, X.Nonempty ∧ 2 * X.card ≤ S.card ∧ ∃ c, C X.card c ∧ (e R X (S \ X) ≤ c ∨ e R (S \ X) X ≤ c)

theorem Cut.flip [DecidableEq V] {R : V → V → Prop} {S : Finset V} {C : ℕ → ℕ → Prop}
    (h : Cut (fun x y => R y x) S C) : Cut R S C := by
  obtain ⟨X, hX, hne, hc, c, hC, h⟩ := h
  exact ⟨X, hX, hne, hc, c, hC, by rw [e_swap, e_swap R (S \ X)]; exact h.symm⟩

section cuts

variable [DecidableEq V] {R : V → V → Prop} {S : Finset V} {v : V} {k : ℕ}

/-- Either some ball around `v` with radius less than `k` has a good cut, or no cut is good. -/
theorem cut_or (C : ℕ → ℕ → Prop) (hv : v ∈ S) (h2 : 2 ≤ S.card)
    (hk : 2 * (ball R S v k).card ≤ S.card) (h0 : C 1 0) :
    Cut R S C ∨ (¬ C 1 (ball R S v 1).card ∧ 0 < (ball R S v 1).card ∧ ∀ i, i + 1 < k →
      ¬ C (ball R S v (i + 1)).card (((ball R S v (i + 1)).card - (ball R S v i).card) *
        ((ball R S v (i + 2)).card - (ball R S v (i + 1)).card))) := by
  by_contra! h
  obtain ⟨h, h'⟩ := h
  have h1 : ¬ C 1 (ball R S v 1).card := fun hC => h ⟨{v}, singleton_subset_iff.2 hv,
    singleton_nonempty v, by simpa using h2, _, by simpa using hC, Or.inl cut_vertex⟩
  have hp : 0 < (ball R S v 1).card := Nat.pos_of_ne_zero fun h3 => h1 (h3 ▸ h0)
  obtain ⟨i, hi, hC⟩ := h' h1 hp
  refine h ⟨ball R S v (i + 1), ball_subset _, card_pos.1 (hp.trans_le
    (card_le_card (ball_mono (by omega)))), ?_, _, hC, Or.inl (cut_ball i)⟩
  have := card_le_card (ball_mono (R := R) (S := S) (v := v) hi.le)
  omega

end cuts

end basic

/-! ### Growth of the balls and the potential -/

/-- Quadratic growth: the numbers `p` are the sizes of balls all of whose cuts exceed `2np/k²`. -/
theorem growth_sq {p : ℕ → ℕ} {n k : ℕ} (hp : Monotone p) (h0 : p 0 = 0) (hk : 1 ≤ k)
    (h1 : 2 * n < k ^ 2 * p 1)
    (h : ∀ i, i + 1 < k → 2 * n * p (i + 1) < k ^ 2 * ((p (i + 1) - p i) * (p (i + 2) - p (i + 1)))) :
    n ≤ 2 * p k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1' : (2 * n : ℝ) < k ^ 2 * p 1 := by exact_mod_cast h1
  have key : ∀ i, i ≤ k → (n * i ^ 2 : ℝ) ≤ 2 * k ^ 2 * p i ∧
      (i + 1 ≤ k → (n * (i + 1) ^ 2 : ℝ) ≤ 2 * k ^ 2 * p (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨by simp [h0], fun _ => ?_⟩
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      norm_num
      linarith
    | succ i ih =>
      intro hi
      obtain ⟨h2, h3⟩ := ih (by omega)
      refine ⟨by push_cast; exact h3 hi, fun hi' => ?_⟩
      have h4 := h i (by omega)
      have m1 := hp (Nat.le_succ i)
      have m2 := hp (Nat.le_succ (i + 1))
      have h5 : (2 * n * p (i + 1) : ℝ) < k ^ 2 * ((p (i + 1) - p i) * (p (i + 2) - p (i + 1))) := by
        rw [← Nat.cast_sub m1, ← Nat.cast_sub m2]; exact_mod_cast h4
      have m1' : (p i : ℝ) ≤ p (i + 1) := by exact_mod_cast m1
      have m2' : (p (i + 1) : ℝ) ≤ p (i + 2) := by exact_mod_cast m2
      have h6 := h3 hi
      set a : ℝ := ((p i : ℕ) : ℝ)
      set b : ℝ := ((p (i + 1) : ℕ) : ℝ)
      set c : ℝ := ((p (i + 2) : ℕ) : ℝ)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h7 : (2 * n * (i + 1)) ^ 2 ≤ (k ^ 2 * (c - a) : ℝ) ^ 2 := by
        have e1 : (k ^ 2 * ((b - a) * (c - b)) : ℝ) ≤ k ^ 2 * ((c - a) ^ 2 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (b - a - (c - b))]
        have e2 : (2 * n * (n * (i + 1) ^ 2) : ℝ) ≤ 2 * n * (2 * k ^ 2 * b) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
        have e3 : (k ^ 2 * (2 * n * b) : ℝ) ≤ k ^ 2 * (k ^ 2 * ((c - a) ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (h5.le.trans e1) (by positivity)
        nlinarith
      have h8 : (2 * n * (i + 1) : ℝ) ≤ k ^ 2 * (c - a) :=
        le_of_sq_le_sq h7 (mul_nonneg (by positivity) (by linarith))
      push_cast
      nlinarith
  have h9 := (key k le_rfl).1
  have : (n : ℝ) * k ^ 2 ≤ (2 * p k) * k ^ 2 := by linarith
  exact_mod_cast le_of_mul_le_mul_right this (by positivity)

/-- Linear growth, for balls with at least `n/16` vertices. -/
theorem growth_lin {p : ℕ → ℕ} {n k g : ℕ} (hp : Monotone p) (hn : 0 < n) (hk : 3 ≤ k)
    (h1 : n ≤ 16 * p 1)
    (h : ∀ i, i + 1 < k → 4096 * g ^ 2 * p (i + 1) <
      k ^ 2 * n ^ 3 * ((p (i + 1) - p i) * (p (i + 2) - p (i + 1)))) :
    8 * g < n * (p k - p 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have step : ∀ i, i + 1 < k → (32 * g : ℝ) < k * n * (p (i + 2) - p i) := by
    intro i hi
    have h4 := h i hi
    have m1 := hp (Nat.le_succ i)
    have m2 := hp (Nat.le_succ (i + 1))
    have m3 := hp (show 1 ≤ i + 1 by omega)
    have h5 : (4096 * g ^ 2 * p (i + 1) : ℝ) <
        k ^ 2 * n ^ 3 * ((p (i + 1) - p i) * (p (i + 2) - p (i + 1))) := by
      rw [← Nat.cast_sub m1, ← Nat.cast_sub m2]; exact_mod_cast h4
    have m1' : (p i : ℝ) ≤ p (i + 1) := by exact_mod_cast m1
    have m2' : (p (i + 1) : ℝ) ≤ p (i + 2) := by exact_mod_cast m2
    have m4 : (n : ℝ) ≤ 16 * p (i + 1) := by exact_mod_cast h1.trans (by omega)
    set a : ℝ := ((p i : ℕ) : ℝ)
    set b : ℝ := ((p (i + 1) : ℕ) : ℝ)
    set c : ℝ := ((p (i + 2) : ℕ) : ℝ)
    have h7 : (32 * g : ℝ) ^ 2 < (k * n * (c - a)) ^ 2 := by
      have e1 : (k ^ 2 * n ^ 3 * ((b - a) * (c - b)) : ℝ) ≤ k ^ 2 * n ^ 3 * ((c - a) ^ 2 / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg (b - a - (c - b))]
      have e2 : (256 * g ^ 2 * n : ℝ) ≤ 256 * g ^ 2 * (16 * b) :=
        mul_le_mul_of_nonneg_left m4 (by positivity)
      have e3 : (256 * g ^ 2 * n : ℝ) < (k ^ 2 * n ^ 2 * ((c - a) ^ 2 / 4)) * n := by nlinarith
      have e4 := lt_of_mul_lt_mul_right e3 hn0.le
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by positivity) (by linarith)) h7
  have sum : ∀ j, 1 + 2 * j ≤ k → (32 * g * j : ℝ) ≤ k * n * (p (1 + 2 * j) - p 1) ∧
      (1 ≤ j → (32 * g * j : ℝ) < k * n * (p (1 + 2 * j) - p 1)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have s := step (1 + 2 * j) (by omega)
      have i1 := (ih (by omega)).1
      have : 1 + 2 * (j + 1) = 1 + 2 * j + 2 := by ring
      rw [this]
      push_cast
      constructor
      · nlinarith
      · intro _; nlinarith
  obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j, 1 + 2 * j ≤ k ∧ k ≤ 4 * j ∧ 1 ≤ j :=
    ⟨(k - 1) / 2, by omega, by omega, by omega⟩
  have s1 := (sum j hj1).2 hj3
  have m1 := hp hj1
  have m2 := hp (show 1 ≤ k by omega)
  have s2 : (p (1 + 2 * j) : ℝ) ≤ p k := by exact_mod_cast m1
  have s3 : (k : ℝ) ≤ 4 * j := by exact_mod_cast hj2
  have s4 : (k * (8 * g) : ℝ) < k * (n * (p k - p 1)) := by
    have : (k * n * (p (1 + 2 * j) - p 1) : ℝ) ≤ k * n * (p k - p 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left s3 hg0]
  have s5 := lt_of_mul_lt_mul_left s4 hk0.le
  rw [← Nat.cast_sub m2] at s5
  exact_mod_cast s5

/-- The potential `γ - γ²/2n²` of the induction. -/
noncomputable def pot (g n : ℕ) : ℝ := g - (g : ℝ) ^ 2 / (2 * n ^ 2)

theorem pot_ge {g n : ℕ} (h : g ≤ n ^ 2) : (g / 2 : ℝ) ≤ pot g n := by
  have h' : (g : ℝ) ≤ n ^ 2 := by exact_mod_cast h
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have : (g : ℝ) ^ 2 / (2 * n ^ 2) ≤ g / 2 := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    nlinarith
  unfold pot
  linarith

theorem pot_le (g n : ℕ) : pot g n ≤ g := by
  have : (0 : ℝ) ≤ (g : ℝ) ^ 2 / (2 * n ^ 2) := by positivity
  unfold pot
  linarith

/-- The potential of the parts pays for the cut. -/
theorem pot_split {g g₁ g₂ x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hg : g₁ + g₂ ≤ g)
    (hgn : 2 * g ≤ (x + y) ^ 2) :
    pot g₁ x + pot g₂ y + (g : ℝ) ^ 2 * x / (2 * (x + y) ^ 3) ≤ pot g (x + y) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hy' : (0 : ℝ) < y := hx'.trans_le hxy'
  have hg' : (g₁ + g₂ : ℝ) ≤ g := by exact_mod_cast hg
  have hgn' : (2 * g : ℝ) ≤ (x + y) ^ 2 := by exact_mod_cast hgn
  have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  unfold pot
  push_cast
  generalize (g : ℝ) = G at *
  generalize (g₁ : ℝ) = A at *
  generalize (g₂ : ℝ) = B at *
  generalize (x : ℝ) = X at *
  generalize (y : ℝ) = Y at *
  set l := G / (X ^ 2 + Y ^ 2) with hl
  have hs : 0 < X ^ 2 + Y ^ 2 := by positivity
  have hlG : l * (X ^ 2 + Y ^ 2) = G := div_mul_cancel₀ _ hs.ne'
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one hs]
    nlinarith [sq_nonneg (X - Y)]
  have a1 : l * A - l ^ 2 * X ^ 2 / 2 ≤ A ^ 2 / (2 * X ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (A - l * X ^ 2)]
  have a2 : l * B - l ^ 2 * Y ^ 2 / 2 ≤ B ^ 2 / (2 * Y ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (B - l * Y ^ 2)]
  have a3 : G ^ 2 / (2 * (X + Y) ^ 2) + G ^ 2 * X / (2 * (X + Y) ^ 3) ≤ l * G / 2 := by
    have : G ^ 2 / (2 * (X + Y) ^ 2) + G ^ 2 * X / (2 * (X + Y) ^ 3) =
        G ^ 2 / 2 * ((2 * X + Y) / (X + Y) ^ 3) := by field_simp; ring
    rw [this]
    have : l * G / 2 = G ^ 2 / 2 * (1 / (X ^ 2 + Y ^ 2)) := by rw [hl]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith [mul_pos hx' hy', mul_nonneg hx'.le (sub_nonneg.2 hxy'), mul_nonneg (mul_nonneg hx'.le hx'.le) (sub_nonneg.2 hxy'), mul_nonneg (mul_nonneg hx'.le hy'.le) (sub_nonneg.2 hxy')]
  have a4 : l ^ 2 * X ^ 2 / 2 + l ^ 2 * Y ^ 2 / 2 = l * G / 2 := by rw [← hlG]; ring
  nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hg')]

/-! ### Sparse cuts -/

section sparse

variable {V : Type*} {R : V → V → Prop} {S : Finset V} {v : V} {k : ℕ}

theorem Free.three (hF : Free R 3) : (∀ v, ¬ R v v) ∧ (∀ u v, R u v → ¬ R v u) ∧
    ∀ u v w, R u v → R v w → ¬ R w u :=
  ⟨fun v h => hF 1 v le_rfl (by norm_num) (Walk.one h),
    fun u _ h h' => hF 2 u (by norm_num) (by norm_num) ((Walk.one h).trans (Walk.one h')),
    fun u _ _ h h' h'' => hF 3 u (by norm_num) le_rfl
      (((Walk.one h).trans (Walk.one h')).trans (Walk.one h''))⟩

theorem Free.mono {m m' : ℕ} (h : Free R m) (hm : m' ≤ m) : Free R m' :=
  fun n a h1 h2 => h n a h1 (h2.trans hm)

theorem ball_card_mono : Monotone fun i => (ball R S v i).card :=
  fun _ _ h => card_le_card (ball_mono h)

variable [DecidableEq V]

/-- A set with at most `2k` vertices has a cut without arcs. -/
theorem cut_zero (hF : Free R (2 * k)) (hv : v ∈ S) (h2 : 2 ≤ S.card) (hn : S.card ≤ 2 * k) :
    Cut R S fun _ c => c = 0 := by
  have main : ∀ {R : V → V → Prop}, 2 * (ball R S v k).card < S.card → Cut R S fun _ c => c = 0 := by
    intro R h
    refine (cut_or _ hv h2 h.le rfl).resolve_right fun ⟨_, h1, h3⟩ => ?_
    have h4 : ∀ i, i ≤ k → i ≤ (ball R S v i).card ∧ (i + 1 ≤ k → i + 1 ≤ (ball R S v (i + 1)).card) := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨Nat.zero_le _, fun _ => h1⟩
      | succ i ih =>
        intro hi
        obtain ⟨_, h5⟩ := ih (by omega)
        refine ⟨h5 hi, fun hi' => ?_⟩
        have h6 := h3 i (by omega)
        have h7 : (ball R S v (i + 2)).card - (ball R S v (i + 1)).card ≠ 0 :=
          fun h => h6 (by rw [h, mul_zero])
        have := h5 hi
        show i + 1 + 1 ≤ (ball R S v (i + 2)).card
        omega
    have := (h4 k le_rfl).1
    omega
  have h3 := card_balls (i := k) (j := k) hF hv (by omega)
  by_cases h : 2 * (ball R S v k).card < S.card
  · exact main h
  · exact (main (R := fun x y => R y x) (by omega)).flip

/-- Every set of at least two vertices has a part `X` with a cut of at most `2n|X|/k²` arcs. -/
theorem cut_sq (hk : 1 ≤ k) (hF : Free R (2 * k)) (hv : v ∈ S) (h2 : 2 ≤ S.card) :
    Cut R S fun x c => k ^ 2 * c ≤ 2 * S.card * x := by
  have main : ∀ {R : V → V → Prop}, 2 * (ball R S v k).card < S.card →
      Cut R S fun x c => k ^ 2 * c ≤ 2 * S.card * x := by
    intro R h
    refine (cut_or _ hv h2 h.le (by simp)).resolve_right fun ⟨h0, _, h3⟩ => ?_
    have := growth_sq (p := fun i => (ball R S v i).card) (n := S.card) ball_card_mono rfl hk
      (by simpa using h0) (fun i hi => not_le.1 (h3 i hi))
    omega
  have h3 := card_balls (i := k) (j := k) hF hv (by omega)
  by_cases h : 2 * (ball R S v k).card < S.card
  · exact main h
  · exact (main (R := fun x y => R y x) (by omega)).flip

open Classical in
/-- Few vertices have small outdegree. -/
theorem few_small (hn : 16 ≤ S.card) (hg : 16 * e (Nad R) S S ≤ S.card ^ 2) :
    16 * (S.filter fun v => 16 * (S.filter (R v)).card < S.card).card < 7 * S.card := by
  set T := S.filter fun v => 16 * (S.filter (R v)).card < S.card with hT
  have hTS : T ⊆ S := filter_subset _ _
  have h1 : 16 * e R T T ≤ T.card * S.card := by
    calc 16 * e R T T ≤ 16 * e R T S := Nat.mul_le_mul_left _ (e_mono_set _ subset_rfl hTS)
      _ = ∑ a ∈ T, 16 * (S.filter (R a)).card := by
          rw [e, mul_sum]; exact sum_congr rfl fun a _ => by rw [e_row]
      _ ≤ ∑ _a ∈ T, S.card := sum_le_sum fun a ha => (mem_filter.1 ha).2.le
      _ = _ := by simp
  have h2 : T.card * T.card ≤ T.card + e R T T + e R T T + e (Nad R) S S := by
    have h3 : e R T T = ∑ a ∈ T, ∑ b ∈ T, if R b a then 1 else 0 := e_swap _ _ _
    have h4 : T.card = ∑ a ∈ T, ∑ b ∈ T, if a = b then 1 else 0 := by simp
    have h5 : T.card * T.card = ∑ a ∈ T, ∑ b ∈ T, 1 := by simp
    calc T.card * T.card = ∑ a ∈ T, ∑ b ∈ T, 1 := h5
      _ ≤ ∑ a ∈ T, ∑ b ∈ T, ((if a = b then 1 else 0) + (if R a b then 1 else 0) +
          (if R b a then 1 else 0) + if Nad R a b then 1 else 0) := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          by_cases c1 : a = b
          · rw [ite_eq_left c1]; omega
          by_cases c2 : R a b
          · rw [ite_eq_left c2]; omega
          by_cases c3 : R b a
          · rw [ite_eq_left c3]; omega
          · rw [ite_eq_left (show Nad R a b from ⟨c1, c2, c3⟩)]; omega
      _ = T.card + e R T T + e R T T + e (Nad R) T T := by
          simp only [sum_add_distrib]
          rw [← h4, ← h3]
          rfl
      _ ≤ _ := Nat.add_le_add_left (e_mono_set _ hTS hTS) _
  by_contra! h
  nlinarith

open Classical in
/-- A nearly complete digraph has a vertex with large degrees and few nonneighbours. -/
theorem exists_middle (hn : 16 ≤ S.card) (hg : 16 * e (Nad R) S S ≤ S.card ^ 2) :
    ∃ v ∈ S, S.card ≤ 16 * (S.filter (R v)).card ∧ S.card ≤ 16 * (S.filter fun w => R w v).card ∧
      S.card * (S.filter (Nad R v)).card ≤ 8 * e (Nad R) S S := by
  by_contra! h
  have hg' : e (Nad fun x y => R y x) S S = e (Nad R) S S :=
    le_antisymm (e_mono fun a _ b _ h => ⟨h.1, h.2.2, h.2.1⟩)
      (e_mono fun a _ b _ h => ⟨h.1, h.2.2, h.2.1⟩)
  have t1 := few_small (R := R) hn hg
  have t2 := few_small (R := fun x y => R y x) hn (hg' ▸ hg)
  have t3 : 8 * (S.filter fun v => 8 * e (Nad R) S S < S.card * (S.filter (Nad R v)).card).card ≤
      S.card := by
    set T := S.filter fun v => 8 * e (Nad R) S S < S.card * (S.filter (Nad R v)).card with hT
    have h1 : T.card * (8 * e (Nad R) S S + 1) ≤ S.card * e (Nad R) S S := by
      calc T.card * (8 * e (Nad R) S S + 1) = ∑ _a ∈ T, (8 * e (Nad R) S S + 1) := by simp
        _ ≤ ∑ a ∈ T, S.card * (S.filter (Nad R a)).card := sum_le_sum fun a ha => (mem_filter.1 ha).2
        _ = S.card * e (Nad R) T S := by
            rw [e, mul_sum]; exact sum_congr rfl fun a _ => by rw [e_row]
        _ ≤ _ := Nat.mul_le_mul_left _ (e_mono_set _ (filter_subset _ _) subset_rfl)
    rcases Nat.eq_zero_or_pos (e (Nad R) S S) with h0 | h0
    · rw [h0] at h1; omega
    · by_contra! h2
      nlinarith
  have h4 : S ⊆ ((S.filter fun v => 16 * (S.filter (R v)).card < S.card) ∪
      (S.filter fun v => 16 * (S.filter fun w => R w v).card < S.card)) ∪
      S.filter fun v => 8 * e (Nad R) S S < S.card * (S.filter (Nad R v)).card := by
    intro v hv
    simp only [mem_union, mem_filter, hv, true_and]
    by_contra! h5
    exact absurd (h v hv h5.1.1 h5.1.2) (not_lt.2 h5.2)
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  omega

omit [DecidableEq V] in
theorem ball_one : (ball R S v 1) = @Finset.filter V (R v) (Classical.decPred _) S := by
  classical
  ext b
  rw [mem_ball, mem_filter]
  simp [ball]

/-- A nearly complete set has a much sparser cut. -/
theorem cut_lin (hk : 8 ≤ k) (hF : Free R (2 * k)) (hn : 2 * k < S.card)
    (hg : 16 * e (Nad R) S S ≤ S.card ^ 2) :
    Cut R S fun x c => k ^ 2 * S.card ^ 3 * c ≤ 4096 * e (Nad R) S S ^ 2 * x := by
  classical
  obtain ⟨v, hv, h1, h2, h3⟩ := exists_middle (R := R) (by omega) hg
  have main : ∀ {R : V → V → Prop} {g : ℕ}, 2 * (ball R S v k).card < S.card →
      S.card ≤ 16 * (ball R S v 1).card →
      S.card * ((ball R S v k).card - (ball R S v 1).card) ≤ 8 * g →
      Cut R S fun x c => k ^ 2 * S.card ^ 3 * c ≤ 4096 * g ^ 2 * x := by
    intro R g h h1 h2
    refine (cut_or _ hv (by omega) h.le (by simp)).resolve_right fun ⟨_, _, h3⟩ => ?_
    exact absurd (growth_lin (p := fun i => (ball R S v i).card) ball_card_mono (by omega)
      (by omega) h1 (fun i hi => not_le.1 (h3 i hi))) (not_lt.2 h2)
  have b1 : (ball R S v 1).card = (S.filter (R v)).card := by rw [ball_one]
  have b2 : (ball (fun x y => R y x) S v 1).card = (S.filter fun w => R w v).card := by
    rw [ball_one]
  have b3 : S.card ≤ 1 + (S.filter (R v)).card + (S.filter fun w => R w v).card +
      (S.filter (Nad R v)).card := by
    have : S ⊆ (({v} ∪ S.filter (R v)) ∪ S.filter fun w => R w v) ∪ S.filter (Nad R v) := by
      intro w hw
      simp only [mem_union, mem_singleton, mem_filter, hw, true_and, Nad]
      by_cases c1 : w = v
      · exact Or.inl (Or.inl (Or.inl c1))
      · have : v ≠ w := fun h => c1 h.symm
        tauto
    refine (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) _)) _))
    simp
  have c1 := card_balls (i := k) (j := k) hF hv (by omega)
  have c2 := card_balls (i := k) (j := 1) hF hv (by omega)
  have c3 := card_balls (i := 1) (j := k) hF hv (by omega)
  by_cases h : 2 * (ball R S v k).card < S.card
  · exact main h (b1 ▸ h1) ((Nat.mul_le_mul_left _ (by omega)).trans h3)
  · exact (main (R := fun x y => R y x) (by omega) (b2 ▸ h2)
      ((Nat.mul_le_mul_left _ (by omega)).trans h3)).flip

end sparse

/-! ### Induction -/

section induction

variable {V : Type*} [DecidableEq V] {R : V → V → Prop} {k : ℕ}

/-- Some rank is increased by all but `2n²/k²` arcs. -/
theorem bad_sq (hk : 1 ≤ k) (hF : Free R (2 * k)) (S : Finset V) :
    ∃ r : V → ℕ, k ^ 2 * bad R r S ≤ 2 * S.card ^ 2 := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases Nat.lt_or_ge S.card 2 with h1 | h2
  · refine ⟨fun _ => 0, ?_⟩
    rw [bad, e_eq_zero]
    · simp
    · intro a ha b hb h
      obtain rfl := card_le_one.1 (Nat.lt_succ_iff.1 h1) a ha b hb
      exact hF 1 a le_rfl (by omega) (Walk.one h.1)
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨X, hX, hne, hX2, c, hc, hcut⟩ := cut_sq hk hF hv h2
  have hx := hne.card_pos
  have hcard : (S \ X).card + X.card = S.card := card_sdiff_add_card_eq_card hX
  obtain ⟨r, hr⟩ := ih X (Finset.ssubset_iff_subset_ne.2 ⟨hX, fun h => by rw [h] at hX2; omega⟩)
  obtain ⟨s, hs⟩ := ih _ (sdiff_ssubset hX hne)
  obtain ⟨q, hq⟩ := bad_split R hX r s hcut
  refine ⟨q, ?_⟩
  have h3 := Nat.mul_le_mul_left (k ^ 2) hq
  rw [← hcard] at hc hX2 ⊢
  generalize (S \ X).card = y at *
  generalize X.card = x at *
  have h4 : x * x ≤ x * y := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem nad_split {S X : Finset V} (hX : X ⊆ S) :
    e (Nad R) X X + e (Nad R) (S \ X) (S \ X) ≤ e (Nad R) S S := by
  have h := e_union (Nad R) (disjoint_sdiff (s := X) (t := S))
  rw [union_sdiff_of_subset hX] at h
  omega

/-- **Fox, Keevash and Sudakov**, for ranks: all but `8192 γ/k²` arcs increase some rank. -/
theorem bad_pot (hk : 2 ≤ k) (hF : Free R (2 * k)) (S : Finset V) :
    ∃ r : V → ℕ, (k ^ 2 * bad R r S : ℝ) ≤ 8192 * pot (e (Nad R) S S) S.card := by
  have hgn : ∀ S : Finset V, e (Nad R) S S ≤ S.card ^ 2 := fun S =>
    (e_le_card _ _ _).trans (sq _).ge
  induction S using Finset.strongInduction with
  | H S ih =>
  have hp := pot_ge (hgn S)
  rcases Nat.lt_or_ge k 8 with hk8 | hk8
  · obtain ⟨h1, h2, h3⟩ := (hF.mono (show 3 ≤ 2 * k by omega)).three
    obtain ⟨r, hr⟩ := css h1 h2 h3 S
    refine ⟨r, ?_⟩
    have h4 : k ^ 2 * bad R r S ≤ 64 * e (Nad R) S S := by
      have : k ^ 2 ≤ 64 := by nlinarith
      nlinarith [Nat.mul_le_mul_right (bad R r S) this]
    have h5 : (k ^ 2 * bad R r S : ℝ) ≤ 64 * e (Nad R) S S := by exact_mod_cast h4
    have h6 : (0 : ℝ) ≤ e (Nad R) S S := Nat.cast_nonneg _
    linarith
  rcases Nat.lt_or_ge (S.card ^ 2) (16 * e (Nad R) S S) with hg | hg
  · obtain ⟨r, hr⟩ := bad_sq (by omega) hF S
    refine ⟨r, ?_⟩
    have h5 : (k ^ 2 * bad R r S : ℝ) ≤ 32 * e (Nad R) S S := by
      exact_mod_cast (show k ^ 2 * bad R r S ≤ 32 * e (Nad R) S S by omega)
    have h6 : (0 : ℝ) ≤ e (Nad R) S S := Nat.cast_nonneg _
    linarith
  rcases Nat.lt_or_ge S.card 2 with h1 | h2
  · refine ⟨fun _ => 0, ?_⟩
    rw [bad, e_eq_zero]
    · have h6 : (0 : ℝ) ≤ e (Nad R) S S := Nat.cast_nonneg _
      simp only [Nat.cast_zero, mul_zero]
      linarith
    · intro a ha b hb h
      obtain rfl := card_le_one.1 (Nat.lt_succ_iff.1 h1) a ha b hb
      exact hF 1 a le_rfl (by omega) (Walk.one h.1)
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  have hC : Cut R S fun x c => k ^ 2 * S.card ^ 3 * c ≤ 4096 * e (Nad R) S S ^ 2 * x := by
    rcases Nat.lt_or_ge (2 * k) S.card with h3 | h3
    · exact cut_lin hk8 hF h3 hg
    · obtain ⟨X, hX, hne, hX2, c, hc, hcut⟩ := cut_zero hF hv h2 h3
      exact ⟨X, hX, hne, hX2, c, by simp [hc], hcut⟩
  obtain ⟨X, hX, hne, hX2, c, hc, hcut⟩ := hC
  have hx := hne.card_pos
  have hcard : X.card + (S \ X).card = S.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hX
  obtain ⟨r, hr⟩ := ih X (Finset.ssubset_iff_subset_ne.2 ⟨hX, fun h => by rw [h] at hX2; omega⟩)
  obtain ⟨s, hs⟩ := ih _ (sdiff_ssubset hX hne)
  obtain ⟨q, hq⟩ := bad_split R hX r s hcut
  refine ⟨q, ?_⟩
  have h7 := pot_split hx (show X.card ≤ (S \ X).card by omega) (nad_split (R := R) hX)
    (by rw [hcard]; omega)
  have h8 : (k ^ 2 * c : ℝ) ≤
      8192 * ((e (Nad R) S S : ℝ) ^ 2 * X.card / (2 * ((X.card : ℝ) + (S \ X).card) ^ 3)) := by
    have hn : ((X.card : ℝ) + (S \ X).card) = S.card := by exact_mod_cast hcard
    have hn0 : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    have hc' : (k ^ 2 * S.card ^ 3 * c : ℝ) ≤ 4096 * (e (Nad R) S S : ℝ) ^ 2 * X.card := by
      exact_mod_cast hc
    rw [hn, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have h9 : (k ^ 2 * bad R q S : ℝ) ≤ k ^ 2 * bad R r X + k ^ 2 * bad R s (S \ X) + k ^ 2 * c := by
    exact_mod_cast (Nat.mul_le_mul_left (k ^ 2) hq).trans (le_of_eq (by ring))
  rw [hcard] at h7
  linarith

end induction

/-! ### Digraphs -/

open ChudnovskySeymourSullivan

section digraphs

variable {V : Type*}

theorem Walk.exists_fun {R : V → V → Prop} {n : ℕ} {a b : V} (h : Walk R n a b) :
    ∃ p : Fin (n + 1) → V, p 0 = a ∧ p (Fin.last n) = b ∧ ∀ i : Fin n, R (p i.castSucc) (p i.succ) := by
  induction n generalizing b with
  | zero => exact ⟨fun _ => a, rfl, h, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨c, hc, hcb⟩ := h
    obtain ⟨p, h0, h1, h2⟩ := ih hc
    refine ⟨Fin.snoc p b, ?_, Fin.snoc_last _ _, fun i => ?_⟩
    · rw [← h0, ← Fin.castSucc_zero, Fin.snoc_castSucc]
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, h1]; exact hcb
      | cast i => rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact h2 i

theorem free_of_isFree {G : Digraph V} {m : ℕ} (h : IsFree G m) : Free G.Adj m := by
  rintro (_ | n) a h1 h2 h3
  · omega
  obtain ⟨c, hc, hca⟩ := h3
  obtain ⟨p, h0, h1, h2'⟩ := hc.exists_fun
  exact h n p (by omega) h2' (by rwa [h0, h1])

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

/-- The arcs that do not increase a rank are a feedback arc set. -/
theorem exists_feedback [Fintype V] (G : Digraph V) (r : V → ℕ) :
    ∃ F : Finset (V × V), F.card = bad G.Adj r univ ∧ IsAcyclic (deleteArcs G F) := by
  classical
  refine ⟨univ.filter fun p => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1, ?_, ?_⟩
  · rw [bad, e, card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      by_cases hp : G.Adj a b ∧ r b ≤ r a
      · rw [ite_eq_left hp, ite_eq_left hp]
      · rw [ite_eq_right hp, ite_eq_right hp]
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

/-- **Fox, Keevash and Sudakov**, with an explicit constant. -/
theorem feedback_le [Fintype V] (G : Digraph V) (r : ℕ) (hr : 4 ≤ r) (hG : IsFree G (r - 1)) :
    ∃ F : Finset (V × V), (F.card : ℝ) ≤ 262144 * nonEdgeCount G / r ^ 2 ∧
      IsAcyclic (deleteArcs G F) := by
  classical
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, 1 ≤ k ∧ 2 * k ≤ r - 1 ∧ r ≤ 4 * k :=
    ⟨(r - 1) / 2, by omega, by omega, by omega⟩
  have hF := free_of_isFree hG
  obtain ⟨q, hq⟩ : ∃ q : V → ℕ,
      (k ^ 2 * bad G.Adj q univ : ℝ) ≤ 8192 * e (Nad G.Adj) univ univ := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      obtain ⟨h1, h2, h3⟩ := (hF.mono (show 3 ≤ r - 1 by omega)).three
      obtain ⟨q, hq⟩ := css h1 h2 h3 univ
      refine ⟨q, ?_⟩
      have : (2 * bad G.Adj q univ : ℝ) ≤ e (Nad G.Adj) univ univ := by exact_mod_cast hq
      have h0 : (0 : ℝ) ≤ e (Nad G.Adj) univ univ := Nat.cast_nonneg _
      norm_num
      linarith
    · obtain ⟨q, hq⟩ := bad_pot h (hF.mono hk2) univ
      exact ⟨q, hq.trans (mul_le_mul_of_nonneg_left (pot_le _ _) (by norm_num))⟩
  obtain ⟨F, hFc, hFa⟩ := exists_feedback G q
  refine ⟨F, ?_, hFa⟩
  have h1 : (e (Nad G.Adj) univ univ : ℝ) = 2 * nonEdgeCount G := by
    exact_mod_cast two_mul_nonEdgeCount G
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h2 : (r : ℝ) ^ 2 ≤ 16 * k ^ 2 := by
    exact_mod_cast (show r ^ 2 ≤ 16 * k ^ 2 by nlinarith)
  rw [hFc, le_div_iff₀ (by positivity)]
  have h3 : (0 : ℝ) ≤ bad G.Adj q univ := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

end digraphs

end ShortCycles

namespace ChudnovskySeymourSullivan

/-- There is a constant $c$ such that $\beta(G) \le c\,\gamma(G)/r^2$ whenever every directed cycle
of $G$ has length at least $r \ge 4$ [FKS10]. -/
theorem chudnovsky_seymour_sullivan.variants.fox_keevash_sudakov :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type} [Fintype V] (G : Digraph V) (r : ℕ), 4 ≤ r →
      IsFree G (r - 1) → ∃ F : Finset (V × V),
        (F.card : ℝ) ≤ c * nonEdgeCount G / r ^ 2 ∧ IsAcyclic (deleteArcs G F) := by
  exact ⟨262144, by norm_num, fun G r hr hG => ShortCycles.feedback_le G r hr hG⟩

end ChudnovskySeymourSullivan

end
