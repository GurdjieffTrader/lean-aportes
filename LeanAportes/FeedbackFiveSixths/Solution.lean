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

/-! The definitions `IsThreeFree`, `IsAcyclic`, `nonEdgeCount` and `deleteArcs` and the statements
`chudnovsky_seymour_sullivan.variants.dunkum_hamburger_por` and
`chudnovsky_seymour_sullivan.variants.chen_karson_liu_shen` are copied verbatim from
google-deepmind/formal-conjectures (commit c92e9b90b),
FormalConjectures/Other/ChudnovskySeymourSullivan.lean, without the `@[category]` attribute. Both statements
follow from the theorem `five_sixths`, which is written here: a search of the literature on 2026-12-23, which was not
exhaustive, found no earlier statement of its bound.

* [DHP11] M. Dunkum, P. Hamburger and A. Pór, *Destroying cycles in digraphs*, Combinatorica 31 (2011),
  pp. 55--66.
* [CKLS15] K. Chen, S. Karson, D. Liu and J. Shen, *On the Chudnovsky--Seymour--Sullivan conjecture on
  cycles in triangle-free digraphs*, Electron. J. Linear Algebra 28 (2015), arXiv:0909.2468. -/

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
# Feedback arc sets in digraphs without directed cycles of length at most three

Let `G` be a finite digraph without directed cycles of length at most three and let `γ` be the number of
pairs of distinct vertices joined by no arc. Deleting at most `5γ/6` arcs makes `G` acyclic.

* **Cut** (`exists_cut`). For a vertex `v`, the in-neighbours of `v` go to one part and the out-neighbours
  to the other, and each vertex not adjacent to `v` is given to one of the two. Every directed cycle that
  is not inside a part uses an arc from the second part to the first. It is enough to find a cut in which
  these arcs are at most `5/6` of the nonadjacent pairs that it separates, and to use induction
  (`exists_rank`, where an acyclic digraph is recorded by a rank function).
* **Bias** (`bias`). A vertex `u` not adjacent to `v` has a cost on each side: the number `k` of arcs from
  out-neighbours of `v` to `u`, or the number `l` of arcs from `u` to in-neighbours of `v`. It goes to the
  second part with weight `1/2 + z`, where `z` is `(k - l)/(20c)` truncated to `[-2/15, 2/15]` and `c` is the
  number of vertices not adjacent to `v`. The gain of the cut is affine in each weight, so some choice of
  sides is at least as good as the weights (`round`).
* **Sum over `v`.** Directed paths with two arcs and nonadjacent ends are counted by their first, middle
  or last vertex, and pairs of an arc and a vertex adjacent to neither end are counted in three ways.
  These identities allow a correction to the gain at each vertex, and the corrected gain is never
  negative (`local_ineq`).
* **One vertex.** `k * l` is at most the number of nonadjacent pairs of an out-neighbour and an in-neighbour
  of `v`. The rest is a quadratic inequality for each vertex (`cost_ge`) and a bound for the sum of
  `|z u - z w|` in terms of the sum of `z u ^ 2` (`mean_difference`).
-/

namespace FiveSixths

open Finset

variable {V : Type*}

/-! ### Mean differences -/

theorem sign_triple (a b c : ℝ) : Real.sign (a - b) * Real.sign (a - c) +
    Real.sign (b - a) * Real.sign (b - c) + Real.sign (c - a) * Real.sign (c - b) ≤ 1 := by
  have pos : ∀ {x y : ℝ}, x < y → Real.sign (y - x) = 1 := fun h => Real.sign_of_pos (sub_pos.2 h)
  have neg : ∀ {x y : ℝ}, x < y → Real.sign (x - y) = -1 := fun h => Real.sign_of_neg (sub_neg.2 h)
  rcases lt_trichotomy a b with h | h | h <;> rcases lt_trichotomy a c with h' | h' | h' <;>
    rcases lt_trichotomy b c with h'' | h'' | h'' <;>
    first
    | (exfalso; linarith)
    | (subst_vars; simp_all)

theorem sum_sign_sq (C : Finset V) (z : V → ℝ) :
    3 * ∑ u ∈ C, (∑ w ∈ C, Real.sign (z u - z w)) ^ 2 ≤ (C.card : ℝ) ^ 3 := by
  have h0 : ∑ u ∈ C, (∑ w ∈ C, Real.sign (z u - z w)) ^ 2 =
      ∑ u ∈ C, ∑ w ∈ C, ∑ t ∈ C, Real.sign (z u - z w) * Real.sign (z u - z t) :=
    sum_congr rfl fun u _ => by rw [sq, sum_mul_sum]
  have h1 : ∑ u ∈ C, (∑ w ∈ C, Real.sign (z u - z w)) ^ 2 =
      ∑ u ∈ C, ∑ w ∈ C, ∑ t ∈ C, Real.sign (z w - z u) * Real.sign (z w - z t) := by
    rw [h0, sum_comm]
  have h2 : ∑ u ∈ C, (∑ w ∈ C, Real.sign (z u - z w)) ^ 2 =
      ∑ u ∈ C, ∑ w ∈ C, ∑ t ∈ C, Real.sign (z t - z u) * Real.sign (z t - z w) := by
    rw [h0, sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  calc 3 * ∑ u ∈ C, (∑ w ∈ C, Real.sign (z u - z w)) ^ 2
      = ∑ u ∈ C, ∑ w ∈ C, ∑ t ∈ C, (Real.sign (z u - z w) * Real.sign (z u - z t) +
          Real.sign (z w - z u) * Real.sign (z w - z t) +
          Real.sign (z t - z u) * Real.sign (z t - z w)) := by
        simp only [sum_add_distrib]
        rw [← h0, ← h1, ← h2]; ring
    _ ≤ ∑ _u ∈ C, ∑ _w ∈ C, ∑ _t ∈ C, (1 : ℝ) :=
        sum_le_sum fun u _ => sum_le_sum fun w _ => sum_le_sum fun t _ => sign_triple _ _ _
    _ = (C.card : ℝ) ^ 3 := by simp; ring

/-- The mean difference of `z` is small compared with its second moment. -/
theorem mean_difference (C : Finset V) (hC : C.Nonempty) (z : V → ℝ) :
    3 / 10 * ∑ u ∈ C, ∑ w ∈ C, |z u - z w| ≤
      12 * C.card * ∑ u ∈ C, z u ^ 2 + (C.card : ℝ) ^ 2 / 300 := by
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  set s : V → ℝ := fun u => ∑ w ∈ C, Real.sign (z u - z w) with hs
  have h1 : ∑ u ∈ C, ∑ w ∈ C, |z u - z w| = 2 * ∑ u ∈ C, z u * s u := by
    have h2 : ∑ u ∈ C, ∑ w ∈ C, |z u - z w| =
        ∑ u ∈ C, ∑ w ∈ C, z u * Real.sign (z u - z w) +
          ∑ u ∈ C, ∑ w ∈ C, z w * Real.sign (z w - z u) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      rcases lt_trichotomy (z u) (z w) with h | h | h
      · rw [abs_of_neg (sub_neg.2 h), Real.sign_of_neg (sub_neg.2 h), Real.sign_of_pos (sub_pos.2 h)]
        ring
      · simp [h]
      · rw [abs_of_pos (sub_pos.2 h), Real.sign_of_neg (sub_neg.2 h), Real.sign_of_pos (sub_pos.2 h)]
        ring
    rw [h2, sum_comm (f := fun u w => z w * Real.sign (z w - z u))]
    simp only [hs, mul_sum, two_mul, sum_add_distrib]
  have h3 : ∑ u ∈ C, (C.card : ℝ) * (3 / 5 * (z u * s u)) ≤
      ∑ u ∈ C, (12 * (C.card : ℝ) ^ 2 * z u ^ 2 + 3 / 400 * s u ^ 2) :=
    sum_le_sum fun u _ => by nlinarith [sq_nonneg (C.card * z u - s u / 40)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at h3
  have h4 := sum_sign_sq C z
  have h5 : (C.card : ℝ) * (3 / 10 * ∑ u ∈ C, ∑ w ∈ C, |z u - z w|) ≤
      C.card * (12 * C.card * ∑ u ∈ C, z u ^ 2 + (C.card : ℝ) ^ 2 / 300) := by
    rw [h1]
    have h6 : (0 : ℝ) ≤ (C.card : ℝ) ^ 3 := by positivity
    calc _ = (C.card : ℝ) * (3 / 5 * ∑ u ∈ C, z u * s u) := by ring
      _ ≤ _ := h3
      _ ≤ 12 * (C.card : ℝ) ^ 2 * ∑ u ∈ C, z u ^ 2 + (C.card : ℝ) ^ 3 / 300 := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h5 hc

/-! ### The inequality at one vertex -/

/-- The bias of a vertex: `d` is the difference of the two costs and `c` the number of vertices. -/
noncomputable def bias (c d : ℝ) : ℝ := max (-(2 / 15)) (min (2 / 15) (d / (20 * c)))

theorem bias_mem (c d : ℝ) : -(2 / 15) ≤ bias c d ∧ bias c d ≤ 2 / 15 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem cost_ge {c k l : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    c * (12 * bias c (k - l) ^ 2 - 16 / 75) ≤
      -(4 / 25) * (k + l) + 6 / 5 * bias c (k - l) * (k - l) + 3 / (25 * c) * (k * l) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = c * K := ⟨k / c, by field_simp⟩
  obtain ⟨L, rfl⟩ : ∃ L, l = c * L := ⟨l / c, by field_simp⟩
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_right hk hc
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right hl hc
  have h1 : (c * K - c * L) / (20 * c) = (K - L) / 20 := by field_simp
  have h2 : 3 / (25 * c) * (c * K * (c * L)) = c * (3 / 25 * (K * L)) := by field_simp
  rw [h2]
  suffices h : 12 * bias c (c * K - c * L) ^ 2 - 16 / 75 ≤
      -(4 / 25) * (K + L) + 6 / 5 * bias c (c * K - c * L) * (K - L) + 3 / 25 * (K * L) by
    calc _ ≤ c * _ := mul_le_mul_of_nonneg_left h hc.le
      _ = _ := by ring
  unfold bias
  rw [h1]
  rcases le_total (2 / 15) ((K - L) / 20) with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num)]
    nlinarith [mul_nonneg hL (show 0 ≤ K - L - 8 / 3 by linarith), mul_nonneg hL hL]
  · rw [min_eq_right h]
    rcases le_total (-(2 / 15)) ((K - L) / 20) with h' | h'
    · rw [max_eq_right h']
      nlinarith [sq_nonneg (K + L - 8 / 3)]
    · rw [max_eq_left h']
      nlinarith [mul_nonneg hK (show 0 ≤ L - K - 8 / 3 by linarith), mul_nonneg hK hK]

theorem local_ineq (C : Finset V) (k l p q : V → ℝ) (g : ℝ) (r n : V → V → ℝ) (hg : 0 ≤ g)
    (hk : ∀ u ∈ C, 0 ≤ k u) (hl : ∀ u ∈ C, 0 ≤ l u) (hp : ∀ u ∈ C, 0 ≤ p u) (hq : ∀ u ∈ C, 0 ≤ q u)
    (hkl : ∀ u ∈ C, k u * l u ≤ g) (h0 : ∀ u ∈ C, r u u = 0 ∧ n u u = 0)
    (h1 : ∀ u ∈ C, ∀ w ∈ C, u ≠ w → (r u w = 1 ∧ r w u = 0 ∧ n u w = 0 ∧ n w u = 0) ∨
      (r u w = 0 ∧ r w u = 1 ∧ n u w = 0 ∧ n w u = 0) ∨
      (r u w = 0 ∧ r w u = 0 ∧ n u w = 1 ∧ n w u = 1)) :
    ∃ x : V → ℝ, (∀ u, 0 ≤ x u ∧ x u ≤ 1) ∧
      0 ≤ (C.card : ℝ) + g + ∑ u ∈ C, (x u * (q u - 6 / 5 * l u) + (1 - x u) * (p u - 6 / 5 * k u)) +
        ∑ u ∈ C, ∑ w ∈ C, x u * (1 - x w) * (n u w - 6 / 5 * r u w) +
        11 / 25 * (∑ u ∈ C, k u + ∑ u ∈ C, l u - 2 * g) -
        11 / 30 * (∑ u ∈ C, p u + ∑ u ∈ C, q u - 2 * ∑ u ∈ C, ∑ w ∈ C, r u w) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC
  · refine ⟨fun _ => 0, fun _ => by norm_num, ?_⟩
    simp only [sum_empty, card_empty, Nat.cast_zero]
    linarith
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  set c : ℝ := (C.card : ℝ) with hcdef
  set z : V → ℝ := fun u => bias c (k u - l u) with hz
  have hzm : ∀ u, -(2 / 15) ≤ z u ∧ z u ≤ 2 / 15 := fun u => bias_mem _ _
  refine ⟨fun u => 1 / 2 + z u, fun u => ⟨by linarith [(hzm u).1], by linarith [(hzm u).2]⟩, ?_⟩
  -- the costs of the vertices
  have e1 : ∑ u ∈ C, (c * (12 * z u ^ 2 - 16 / 75) - 3 / (25 * c) * (k u * l u)) ≤
      ∑ u ∈ C, ((1 / 2 + z u) * (q u - 6 / 5 * l u) + (1 - (1 / 2 + z u)) * (p u - 6 / 5 * k u) +
        11 / 25 * (k u + l u) - 11 / 30 * (p u + q u)) := by
    refine sum_le_sum fun u hu => ?_
    have h2 := cost_ge hc (hk u hu) (hl u hu)
    have h3 := mul_nonneg (hq u hu) (show 0 ≤ z u + 2 / 15 by linarith [(hzm u).1])
    have h4 := mul_nonneg (hp u hu) (show 0 ≤ 2 / 15 - z u by linarith [(hzm u).2])
    change c * (12 * z u ^ 2 - 16 / 75) ≤ -(4 / 25) * (k u + l u) + 6 / 5 * z u * (k u - l u) +
      3 / (25 * c) * (k u * l u) at h2
    linarith
  have e2 : ∑ u ∈ C, 3 / (25 * c) * (k u * l u) ≤ 3 / 25 * g := by
    calc _ ≤ ∑ _u ∈ C, 3 / (25 * c) * g :=
          sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hkl u hu) (by positivity)
      _ = 3 / 25 * g := by
          rw [sum_const, nsmul_eq_mul, ← hcdef]; field_simp
  -- the pairs inside `C`
  have e3 : ∑ u ∈ C, ∑ w ∈ C, (13 / 30 - 3 / 5 * |z u - z w| + 6 / 5 * (z u * z w) -
      if u = w then 1 else 0) ≤
      2 * ∑ u ∈ C, ∑ w ∈ C, ((1 / 2 + z u) * (1 - (1 / 2 + z w)) * (n u w - 6 / 5 * r u w) +
        11 / 15 * r u w) := by
    have h2 : ∀ P : V → V → ℝ, 2 * ∑ u ∈ C, ∑ w ∈ C, P u w = ∑ u ∈ C, ∑ w ∈ C, (P u w + P w u) := by
      intro P
      simp only [sum_add_distrib]
      rw [two_mul]
      congr 1
      exact sum_comm
    refine le_of_le_of_eq ?_ (h2 fun u w =>
      (1 / 2 + z u) * (1 - (1 / 2 + z w)) * (n u w - 6 / 5 * r u w) + 11 / 15 * r u w).symm
    refine sum_le_sum fun u hu => sum_le_sum fun w hw => ?_
    have hzz : z u * z w ≤ 4 / 225 := by
      nlinarith [hzm u, hzm w, mul_nonneg (show 0 ≤ 2 / 15 - z u by linarith [(hzm u).2])
        (show 0 ≤ 2 / 15 + z w by linarith [(hzm w).1]),
        mul_nonneg (show 0 ≤ 2 / 15 + z u by linarith [(hzm u).1])
        (show 0 ≤ 2 / 15 - z w by linarith [(hzm w).2])]
    by_cases huw : u = w
    · subst huw
      rw [(h0 u hu).1, (h0 u hu).2]
      simp only [sub_self, abs_zero, ite_true]
      linarith
    · rw [ite_eq_right huw]
      have ha := le_abs_self (z u - z w)
      have hb := neg_abs_le (z u - z w)
      rcases h1 u hu w hw huw with ⟨a, b, d, f⟩ | ⟨a, b, d, f⟩ | ⟨a, b, d, f⟩ <;>
        rw [a, b, d, f] <;> nlinarith [abs_nonneg (z u - z w)]
  have e4 : ∑ u ∈ C, ∑ w ∈ C, (13 / 30 - 3 / 5 * |z u - z w| + 6 / 5 * (z u * z w) -
      if u = w then (1 : ℝ) else 0) =
      13 / 30 * c ^ 2 - 3 / 5 * ∑ u ∈ C, ∑ w ∈ C, |z u - z w| + 6 / 5 * (∑ u ∈ C, z u) ^ 2 - c := by
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_ite_eq,
      ← hcdef]
    rw [sum_congr rfl fun u hu => ite_eq_left hu, sq (∑ u ∈ C, z u), sum_mul_sum]
    simp only [sum_const, nsmul_eq_mul, ← hcdef, mul_sum]
    ring
  have e5 := mean_difference C hC z
  rw [← hcdef] at e5
  have e6 : ∑ u ∈ C, (c * (12 * z u ^ 2 - 16 / 75) - 3 / (25 * c) * (k u * l u)) =
      12 * c * ∑ u ∈ C, z u ^ 2 - 16 / 75 * c ^ 2 - ∑ u ∈ C, 3 / (25 * c) * (k u * l u) := by
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hcdef]
    ring
  have e7 : ∑ u ∈ C, ((1 / 2 + z u) * (q u - 6 / 5 * l u) + (1 - (1 / 2 + z u)) * (p u - 6 / 5 * k u) +
      11 / 25 * (k u + l u) - 11 / 30 * (p u + q u)) =
      ∑ u ∈ C, ((1 / 2 + z u) * (q u - 6 / 5 * l u) + (1 - (1 / 2 + z u)) * (p u - 6 / 5 * k u)) +
      11 / 25 * (∑ u ∈ C, k u + ∑ u ∈ C, l u) - 11 / 30 * (∑ u ∈ C, p u + ∑ u ∈ C, q u) := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib (f := k),
      sum_add_distrib (f := p)]
  have e8 : ∑ u ∈ C, ∑ w ∈ C, ((1 / 2 + z u) * (1 - (1 / 2 + z w)) * (n u w - 6 / 5 * r u w) +
      11 / 15 * r u w) =
      ∑ u ∈ C, ∑ w ∈ C, (1 / 2 + z u) * (1 - (1 / 2 + z w)) * (n u w - 6 / 5 * r u w) +
      11 / 15 * ∑ u ∈ C, ∑ w ∈ C, r u w := by
    simp only [sum_add_distrib, ← mul_sum]
  rw [e6, e7] at e1
  rw [e4, e8] at e3
  have e9 := sq_nonneg (∑ u ∈ C, z u)
  simp only
  linarith

/-! ### From weights to a set -/

theorem round [DecidableEq V] (f : (V → ℝ) → ℝ)
    (hf : ∀ x u t, f (Function.update x u t) =
      (1 - t) * f (Function.update x u 0) + t * f (Function.update x u 1))
    (x : V → ℝ) (hx : ∀ u, 0 ≤ x u ∧ x u ≤ 1) (C : Finset V) :
    ∃ y : V → ℝ, f x ≤ f y ∧ (∀ u ∈ C, y u = 0 ∨ y u = 1) ∧ ∀ u ∉ C, y u = x u := by
  induction C using Finset.induction_on with
  | empty => exact ⟨x, le_rfl, by simp, fun _ _ => rfl⟩
  | insert u C hu ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    have h4 := hf y u (y u)
    rw [Function.update_eq_self, h3 u hu] at h4
    obtain ⟨t, ht, h5⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ f y ≤ f (Function.update y u t) := by
      rcases le_total (f (Function.update y u 0)) (f (Function.update y u 1)) with h | h
      · exact ⟨1, Or.inr rfl, by nlinarith [hx u]⟩
      · exact ⟨0, Or.inl rfl, by nlinarith [hx u]⟩
    refine ⟨Function.update y u t, h1.trans h5, fun w hw => ?_, fun w hw => ?_⟩
    · by_cases hwu : w = u
      · subst hwu; simpa using ht
      · rw [Function.update_of_ne hwu]
        exact h2 w ((mem_insert.1 hw).resolve_left hwu)
    · rw [mem_insert, not_or] at hw
      rw [Function.update_of_ne hw.1, h3 w hw.2]

theorem affine_sum [DecidableEq V] (S : Finset V) (c : ℝ) (α β γ δ : V → ℝ) (M : V → V → ℝ)
    (hM : ∀ a, M a a = 0) (x : V → ℝ) (u : V) (t : ℝ) :
    c + ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u t a) *
        (γ b + δ b * (1 - Function.update x u t b)) * M a b =
      (1 - t) * (c + ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u 0 a) *
        (γ b + δ b * (1 - Function.update x u 0 b)) * M a b) +
      t * (c + ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u 1 a) *
        (γ b + δ b * (1 - Function.update x u 1 b)) * M a b) := by
  have h : ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u t a) *
        (γ b + δ b * (1 - Function.update x u t b)) * M a b =
      (1 - t) * ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u 0 a) *
        (γ b + δ b * (1 - Function.update x u 0 b)) * M a b +
      t * ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u 1 a) *
        (γ b + δ b * (1 - Function.update x u 1 b)) * M a b := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases ha : a = u
    · by_cases hb : b = u
      · rw [ha, hb, hM]; ring
      · subst ha; simp only [Function.update_self, Function.update_of_ne hb]; ring
    · by_cases hb : b = u
      · subst hb; simp only [Function.update_self, Function.update_of_ne ha]; ring
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb]; ring
  rw [h]; ring

/-! ### Counting pairs -/

open Classical in
/-- The indicator of `P a b`. -/
noncomputable def ind (P : V → V → Prop) (a b : V) : ℝ := if P a b then 1 else 0

theorem ind_nonneg (P : V → V → Prop) (a b : V) : 0 ≤ ind P a b := by
  unfold ind; split_ifs <;> norm_num

theorem ind_pos {P : V → V → Prop} {a b : V} (h : P a b) : ind P a b = 1 := by simp [ind, h]

theorem ind_neg {P : V → V → Prop} {a b : V} (h : ¬ P a b) : ind P a b = 0 := by simp [ind, h]

/-- `a` and `b` are distinct and joined by no arc. -/
def Nad (R : V → V → Prop) (a b : V) : Prop := a ≠ b ∧ ¬ R a b ∧ ¬ R b a

theorem Nad.symm {R : V → V → Prop} {a b : V} (h : Nad R a b) : Nad R b a := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem ind_nad_comm (R : V → V → Prop) (a b : V) : ind (Nad R) a b = ind (Nad R) b a := by
  by_cases h : Nad R a b
  · rw [ind_pos h, ind_pos h.symm]
  · rw [ind_neg h, ind_neg fun h' => h h'.symm]

/-- The number of pairs in `X × Y` with the property `P`. -/
noncomputable def e (P : V → V → Prop) (X Y : Finset V) : ℝ := ∑ a ∈ X, ∑ b ∈ Y, ind P a b

theorem e_mono {P Q : V → V → Prop} {X Y : Finset V} (h : ∀ a ∈ X, ∀ b ∈ Y, P a b → Q a b) :
    e P X Y ≤ e Q X Y := by
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  by_cases hp : P a b
  · rw [ind_pos hp, ind_pos (h a ha b hb hp)]
  · rw [ind_neg hp]; exact ind_nonneg _ _ _

theorem e_nonneg (P : V → V → Prop) (X Y : Finset V) : 0 ≤ e P X Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _ _ _

theorem e_eq_zero {P : V → V → Prop} {X Y : Finset V} (h : ∀ a ∈ X, ∀ b ∈ Y, ¬ P a b) :
    e P X Y = 0 :=
  sum_eq_zero fun a ha => sum_eq_zero fun b hb => ind_neg (h a ha b hb)

theorem e_union [DecidableEq V] (P : V → V → Prop) {X Y : Finset V} (h : Disjoint X Y) :
    e P (X ∪ Y) (X ∪ Y) = e P X X + e P Y Y + e P X Y + e P Y X := by
  simp only [e, sum_union h, sum_add_distrib]; ring

theorem e_nad_comm (R : V → V → Prop) (X Y : Finset V) : e (Nad R) X Y = e (Nad R) Y X := by
  unfold e
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => ind_nad_comm R b a

/-! ### A cut around a vertex -/

section cut

variable (R : V → V → Prop) (S : Finset V)

/-- The number of nonadjacent pairs minus `6/5` of the number of arcs that go from the part
`{a | v → a} ∪ {a | y a = 1}` to the part `{b | b → v} ∪ {b | y b = 0}`, plus the number of
vertices that are not adjacent to `v`. -/
noncomputable def gain (v : V) (y : V → ℝ) : ℝ :=
  ∑ u ∈ S, ind (Nad R) v u + ∑ a ∈ S, ∑ b ∈ S, (ind R v a + ind (Nad R) v a * y a) *
    (ind R b v + ind (Nad R) v b * (1 - y b)) * (ind (Nad R) a b - 6 / 5 * ind R a b)

variable {R S}

theorem gain_eq (h3 : ∀ u v w, R u v → R v w → ¬ R w u) (v : V) (x : V → ℝ) :
    gain R S v x = ∑ u ∈ S, ind (Nad R) v u +
      ∑ a ∈ S, ∑ b ∈ S, ind R v a * ind R b v * ind (Nad R) a b +
      ∑ u ∈ S, ind (Nad R) v u * (x u * (∑ b ∈ S, ind R b v * ind (Nad R) u b -
          6 / 5 * ∑ b ∈ S, ind R b v * ind R u b) +
        (1 - x u) * (∑ a ∈ S, ind R v a * ind (Nad R) a u - 6 / 5 * ∑ a ∈ S, ind R v a * ind R a u)) +
      ∑ u ∈ S, ind (Nad R) v u * ∑ w ∈ S, ind (Nad R) v w *
        (x u * (1 - x w) * (ind (Nad R) u w - 6 / 5 * ind R u w)) := by
  have h0 : ∀ a b, ind R v a * ind R b v * ind R a b = 0 := by
    intro a b
    by_cases ha : R v a
    · by_cases hb : R b v
      · rw [ind_neg (h3 b v a hb ha)]; ring
      · rw [ind_neg hb]; ring
    · rw [ind_neg ha]; ring
  have h1 : ∑ u ∈ S, ind (Nad R) v u * (x u * (∑ b ∈ S, ind R b v * ind (Nad R) u b -
          6 / 5 * ∑ b ∈ S, ind R b v * ind R u b) +
        (1 - x u) * (∑ a ∈ S, ind R v a * ind (Nad R) a u - 6 / 5 * ∑ a ∈ S, ind R v a * ind R a u)) =
      ∑ a ∈ S, ∑ b ∈ S, ind (Nad R) v a * x a * (ind R b v * (ind (Nad R) a b - 6 / 5 * ind R a b)) +
      ∑ a ∈ S, ∑ b ∈ S, ind (Nad R) v b * (1 - x b) *
        (ind R v a * (ind (Nad R) a b - 6 / 5 * ind R a b)) := by
    rw [sum_comm (s := S) (t := S) (f := fun a b => ind (Nad R) v b * (1 - x b) *
      (ind R v a * (ind (Nad R) a b - 6 / 5 * ind R a b))), ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have h2 : ∀ f g : V → ℝ, ∑ b ∈ S, f b * (g b - 6 / 5 * ind R u b) =
        ∑ b ∈ S, f b * g b - 6 / 5 * ∑ b ∈ S, f b * ind R u b := by
      intro f g
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    have h2' : ∀ f g : V → ℝ, ∑ a ∈ S, f a * (g a - 6 / 5 * ind R a u) =
        ∑ a ∈ S, f a * g a - 6 / 5 * ∑ a ∈ S, f a * ind R a u := by
      intro f g
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [← mul_sum, ← mul_sum, h2 (fun b => ind R b v) (fun b => ind (Nad R) u b),
      h2' (fun a => ind R v a) (fun a => ind (Nad R) a u)]
    ring
  rw [h1, gain]
  simp only [mul_sum]
  simp only [add_assoc]
  refine congrArg _ ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  linear_combination (-6 / 5) * h0 a b

/-- Some vertex and some choice of a side for each vertex not adjacent to it give a good cut. -/
theorem exists_cut (hS : S.Nonempty) (h1 : ∀ v, ¬ R v v) (h2 : ∀ u v, R u v → ¬ R v u)
    (h3 : ∀ u v w, R u v → R v w → ¬ R w u) :
    ∃ v ∈ S, ∃ y : V → ℝ, (∀ u ∈ S, y u = 0 ∨ y u = 1) ∧ 0 ≤ gain R S v y := by
  classical
  have hn0 : ∀ v, ind (Nad R) v v = 0 := fun v => ind_neg fun h => h.1 rfl
  -- the inequality at one vertex
  have hloc : ∀ v, ∃ x : V → ℝ, (∀ u, 0 ≤ x u ∧ x u ≤ 1) ∧ 0 ≤ gain R S v x +
      11 / 25 * (∑ u ∈ S, ind (Nad R) v u * ∑ a ∈ S, ind R v a * ind R a u +
        ∑ u ∈ S, ind (Nad R) v u * ∑ b ∈ S, ind R b v * ind R u b -
        2 * ∑ a ∈ S, ∑ b ∈ S, ind R v a * ind R b v * ind (Nad R) a b) -
      11 / 30 * (∑ u ∈ S, ind (Nad R) v u * ∑ a ∈ S, ind R v a * ind (Nad R) a u +
        ∑ u ∈ S, ind (Nad R) v u * ∑ b ∈ S, ind R b v * ind (Nad R) u b -
        2 * ∑ u ∈ S, ind (Nad R) v u * ∑ w ∈ S, ind (Nad R) v w * ind R u w) := by
    intro v
    have hf : ∀ f : V → ℝ, ∑ u ∈ S.filter (Nad R v), f u = ∑ u ∈ S, ind (Nad R) v u * f u := by
      intro f
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases h : Nad R v u
      · rw [ite_eq_left h, ind_pos h, one_mul]
      · rw [ite_eq_right h, ind_neg h, zero_mul]
    have hcard : ((S.filter (Nad R v)).card : ℝ) = ∑ u ∈ S, ind (Nad R) v u := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      rw [hf]; simp
    have nn : ∀ (P Q : V → V → Prop) (a b c d : V), 0 ≤ ind P a b * ind Q c d :=
      fun P Q a b c d => mul_nonneg (ind_nonneg _ _ _) (ind_nonneg _ _ _)
    obtain ⟨x, hx, h⟩ := local_ineq (S.filter (Nad R v)) (fun u => ∑ a ∈ S, ind R v a * ind R a u)
      (fun u => ∑ b ∈ S, ind R b v * ind R u b) (fun u => ∑ a ∈ S, ind R v a * ind (Nad R) a u)
      (fun u => ∑ b ∈ S, ind R b v * ind (Nad R) u b)
      (∑ a ∈ S, ∑ b ∈ S, ind R v a * ind R b v * ind (Nad R) a b) (ind R) (ind (Nad R))
      (sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (nn _ _ _ _ _ _) (ind_nonneg _ _ _))
      (fun u _ => sum_nonneg fun a _ => nn _ _ _ _ _ _) (fun u _ => sum_nonneg fun a _ => nn _ _ _ _ _ _)
      (fun u _ => sum_nonneg fun a _ => nn _ _ _ _ _ _) (fun u _ => sum_nonneg fun a _ => nn _ _ _ _ _ _)
      (fun u _ => by
        rw [sum_mul_sum]
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        by_cases ha : R v a
        · by_cases hb : R b v
          · by_cases hau : R a u
            · by_cases hub : R u b
              · have hab : Nad R a b := ⟨fun h => h2 v a ha (h ▸ hb), fun h => h3 v a b ha h hb,
                  fun h => h3 a u b hau hub h⟩
                rw [ind_pos ha, ind_pos hb, ind_pos hau, ind_pos hub, ind_pos hab]; norm_num
              · rw [ind_neg hub, mul_zero, mul_zero]
                exact mul_nonneg (nn _ _ _ _ _ _) (ind_nonneg _ _ _)
            · rw [ind_neg hau, mul_zero, zero_mul]
              exact mul_nonneg (nn _ _ _ _ _ _) (ind_nonneg _ _ _)
          · rw [ind_neg hb]; simp
        · rw [ind_neg ha]; simp)
      (fun u _ => ⟨ind_neg (h1 u), hn0 u⟩)
      (fun u _ w _ huw => by
        by_cases ha : R u w
        · exact Or.inl ⟨ind_pos ha, ind_neg (h2 u w ha), ind_neg fun h => h.2.1 ha,
            ind_neg fun h => h.2.2 ha⟩
        · by_cases hb : R w u
          · exact Or.inr (Or.inl ⟨ind_neg ha, ind_pos hb, ind_neg fun h => h.2.2 hb,
              ind_neg fun h => h.2.1 hb⟩)
          · exact Or.inr (Or.inr ⟨ind_neg ha, ind_neg hb, ind_pos ⟨huw, ha, hb⟩,
              ind_pos ⟨huw.symm, hb, ha⟩⟩))
    refine ⟨x, hx, ?_⟩
    rw [gain_eq h3]
    simp only [hf, hcard] at h
    linarith
  choose x hx hloc using hloc
  -- the corrections add up to zero
  have hk : ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * ∑ a ∈ S, ind R v a * ind R a u =
      ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, ind R v a * ind R b v * ind (Nad R) a b := by
    -- paths `v → a → u` on the left and `b → v → a` on the right
    simp only [mul_sum]
    calc _ = ∑ v ∈ S, ∑ a ∈ S, ∑ u ∈ S, ind (Nad R) v u * (ind R v a * ind R a u) :=
          sum_congr rfl fun v _ => sum_comm
      _ = ∑ a ∈ S, ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * (ind R v a * ind R a u) := sum_comm
      _ = ∑ a ∈ S, ∑ u ∈ S, ∑ v ∈ S, ind (Nad R) v u * (ind R v a * ind R a u) :=
          sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
          rw [ind_nad_comm R v u]; ring
  have hl : ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * ∑ b ∈ S, ind R b v * ind R u b =
      ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, ind R v a * ind R b v * ind (Nad R) a b := by
    -- paths `u → b → v` on the left
    simp only [mul_sum]
    calc _ = ∑ v ∈ S, ∑ b ∈ S, ∑ u ∈ S, ind (Nad R) v u * (ind R b v * ind R u b) :=
          sum_congr rfl fun v _ => sum_comm
      _ = ∑ b ∈ S, ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * (ind R b v * ind R u b) := sum_comm
      _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hT : ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * ∑ w ∈ S, ind (Nad R) v w * ind R u w =
      ∑ v ∈ S, ∑ u ∈ S, ∑ w ∈ S, ind (Nad R) v u * (ind (Nad R) v w * ind R u w) := by
    simp only [mul_sum]
  have hp : ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * ∑ a ∈ S, ind R v a * ind (Nad R) a u =
      ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * ∑ w ∈ S, ind (Nad R) v w * ind R u w := by
    -- an arc `v → a` and a vertex `u` adjacent to neither
    rw [hT]
    simp only [mul_sum]
    calc _ = ∑ u ∈ S, ∑ v ∈ S, ∑ a ∈ S, ind (Nad R) v u * (ind R v a * ind (Nad R) a u) := sum_comm
      _ = _ := sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun a _ => by
          rw [ind_nad_comm R v u, ind_nad_comm R a u]; ring
  have hq : ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * ∑ b ∈ S, ind R b v * ind (Nad R) u b =
      ∑ v ∈ S, ∑ u ∈ S, ind (Nad R) v u * ∑ w ∈ S, ind (Nad R) v w * ind R u w := by
    -- an arc `b → v` and a vertex `u` adjacent to neither
    rw [hT]
    simp only [mul_sum]
    calc _ = ∑ u ∈ S, ∑ v ∈ S, ∑ b ∈ S, ind (Nad R) v u * (ind R b v * ind (Nad R) u b) := sum_comm
      _ = ∑ u ∈ S, ∑ b ∈ S, ∑ v ∈ S, ind (Nad R) v u * (ind R b v * ind (Nad R) u b) :=
          sum_congr rfl fun u _ => sum_comm
      _ = _ := sum_congr rfl fun u _ => sum_congr rfl fun b _ => sum_congr rfl fun v _ => by
          rw [ind_nad_comm R v u]; ring
  have hsum := sum_nonneg fun v (_ : v ∈ S) => hloc v
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
  have h0 : ∑ v ∈ S, (0 : ℝ) ≤ ∑ v ∈ S, gain R S v (x v) := by
    simp only [sum_const_zero]
    linarith
  obtain ⟨v, hv, h4⟩ := exists_le_of_sum_le hS h0
  obtain ⟨y, hy, hy1, -⟩ := round (gain R S v) (fun z u t => affine_sum S _ (fun a => ind R v a)
    (fun a => ind (Nad R) v a) (fun b => ind R b v) (fun b => ind (Nad R) v b)
    (fun a b => ind (Nad R) a b - 6 / 5 * ind R a b)
    (fun a => by simp only [hn0, ind_neg (h1 a)]; ring) z u t) (x v) (hx v) S
  exact ⟨v, hv, y, hy1, h4.trans hy⟩

end cut

/-! ### Induction -/

/-- The number of arcs inside `S` that the rank `r` does not increase. -/
noncomputable def bad (R : V → V → Prop) (r : V → ℕ) (S : Finset V) : ℝ :=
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
  linarith

/-- Some rank is increased by all but at most `5/6` of `γ(S)` arcs inside `S`; the number of ordered
pairs of nonadjacent vertices is `2γ(S)`. -/
theorem exists_rank {R : V → V → Prop} (h1 : ∀ v, ¬ R v v) (h2 : ∀ u v, R u v → ¬ R v u)
    (h3 : ∀ u v w, R u v → R v w → ¬ R w u) (S : Finset V) :
    ∃ r : V → ℕ, 12 * bad R r S ≤ 5 * e (Nad R) S S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => 0, by simp [e, bad]⟩
  obtain ⟨v, hv, y, hy, hgain⟩ := exists_cut hS h1 h2 h3
  set X := S.filter fun a => R v a ∨ Nad R v a ∧ y a = 1 with hX
  set Y := S.filter fun b => R b v ∨ Nad R v b ∧ y b = 0 with hY
  have hvX : v ∉ X := fun h => (mem_filter.1 h).2.elim (h1 v) fun h => h.1.1 rfl
  have hvY : v ∉ Y := fun h => (mem_filter.1 h).2.elim (h1 v) fun h => h.1.1 rfl
  have hXY : Disjoint X Y := by
    refine disjoint_left.2 fun a ha hb => ?_
    rcases (mem_filter.1 ha).2 with h | h <;> rcases (mem_filter.1 hb).2 with h' | h'
    · exact h2 _ _ h h'
    · exact h'.1.2.1 h
    · exact h.1.2.2 h'
    · linarith [h.2, h'.2]
  have hd1 : Disjoint {v} Y := disjoint_singleton_left.2 hvY
  have hd2 : Disjoint X ({v} ∪ Y) := disjoint_union_right.2 ⟨disjoint_singleton_right.2 hvX, hXY⟩
  have hU : X ∪ ({v} ∪ Y) = S := by
    ext a
    simp only [mem_union, mem_singleton, hX, hY, mem_filter]
    constructor
    · rintro (h | rfl | h)
      exacts [h.1, hv, h.1]
    · intro ha
      by_cases hav : a = v
      · exact Or.inr (Or.inl hav)
      by_cases h : R v a
      · exact Or.inl ⟨ha, Or.inl h⟩
      by_cases h' : R a v
      · exact Or.inr (Or.inr ⟨ha, Or.inl h'⟩)
      have hn : Nad R v a := ⟨fun h => hav h.symm, h, h'⟩
      rcases hy a ha with h0 | h0
      · exact Or.inr (Or.inr ⟨ha, Or.inr ⟨hn, h0⟩⟩)
      · exact Or.inl ⟨ha, Or.inr ⟨hn, h0⟩⟩
  have hXS : X ⊂ S := (filter_subset _ _).ssubset_of_mem_notMem hv hvX
  have hYS : Y ⊂ S := (filter_subset _ _).ssubset_of_mem_notMem hv hvY
  obtain ⟨r, hr⟩ := ih X hXS
  obtain ⟨s, hs⟩ := ih Y hYS
  obtain ⟨q, hq⟩ := bad_join R hd1 (fun _ => 0) s
  obtain ⟨t, ht⟩ := bad_join R hd2 r q
  rw [hU] at ht
  refine ⟨t, ?_⟩
  -- no arcs from `v` to `Y`, from `X` to `v`, nor from `v` to `v`
  have hb0 : bad R (fun _ => 0) {v} = 0 := e_eq_zero fun a ha b hb h => by
    rw [mem_singleton.1 ha, mem_singleton.1 hb] at h; exact h1 v h.1
  have hvY0 : e R {v} Y = 0 := e_eq_zero fun a ha b hb h => by
    rw [mem_singleton.1 ha] at h
    rcases (mem_filter.1 hb).2 with h' | h'
    exacts [h2 _ _ h h', h'.1.2.1 h]
  have hXv : e R X {v} = 0 := e_eq_zero fun a ha b hb h => by
    rw [mem_singleton.1 hb] at h
    rcases (mem_filter.1 ha).2 with h' | h'
    exacts [h2 _ _ h h', h'.1.2.2 h]
  have hs1 : ∀ P : V → V → Prop, e P X ({v} ∪ Y) = e P X {v} + e P X Y := fun P => by
    simp only [e, sum_union hd1, sum_add_distrib]
  -- the gain in terms of the parts
  have hiX : ∀ a ∈ S, ind R v a + ind (Nad R) v a * y a = if a ∈ X then 1 else 0 := by
    intro a ha
    by_cases h : R v a
    · rw [ite_eq_left (mem_filter.2 ⟨ha, Or.inl h⟩), ind_pos h, ind_neg fun h' => h'.2.1 h]; ring
    · by_cases h' : Nad R v a
      · rw [ind_neg h, ind_pos h']
        rcases hy a ha with h0 | h0
        · rw [ite_eq_right fun hm => ?_, h0]; · ring
          rcases (mem_filter.1 hm).2 with h5 | h5
          exacts [h h5, by linarith [h5.2]]
        · rw [ite_eq_left (mem_filter.2 ⟨ha, Or.inr ⟨h', h0⟩⟩), h0]; ring
      · rw [ite_eq_right fun hm => (mem_filter.1 hm).2.elim h fun h5 => h' h5.1, ind_neg h, ind_neg h']
        ring
  have hiY : ∀ b ∈ S, ind R b v + ind (Nad R) v b * (1 - y b) = if b ∈ Y then 1 else 0 := by
    intro b hb
    by_cases h : R b v
    · rw [ite_eq_left (mem_filter.2 ⟨hb, Or.inl h⟩), ind_pos h, ind_neg fun h' => h'.2.2 h]; ring
    · by_cases h' : Nad R v b
      · rw [ind_neg h, ind_pos h']
        rcases hy b hb with h0 | h0
        · rw [ite_eq_left (mem_filter.2 ⟨hb, Or.inr ⟨h', h0⟩⟩), h0]; ring
        · rw [ite_eq_right fun hm => ?_, h0]; · ring
          rcases (mem_filter.1 hm).2 with h5 | h5
          exacts [h h5, by linarith [h5.2]]
      · rw [ite_eq_right fun hm => (mem_filter.1 hm).2.elim h fun h5 => h' h5.1, ind_neg h, ind_neg h']
        ring
  have hsub : ∀ (Z : Finset V) (f : V → ℝ), Z ⊆ S →
      ∑ a ∈ S, (if a ∈ Z then (1 : ℝ) else 0) * f a = ∑ a ∈ Z, f a := by
    intro Z f hZ
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, inter_eq_right.2 hZ]
  have hg : gain R S v y = e (Nad R) {v} S + (e (Nad R) X Y - 6 / 5 * e R X Y) := by
    have h5 : ∑ a ∈ S, ∑ b ∈ S, (ind R v a + ind (Nad R) v a * y a) *
        (ind R b v + ind (Nad R) v b * (1 - y b)) * (ind (Nad R) a b - 6 / 5 * ind R a b) =
        ∑ a ∈ X, ∑ b ∈ Y, (ind (Nad R) a b - 6 / 5 * ind R a b) := by
      rw [← hsub X _ hXS.subset]
      refine sum_congr rfl fun a ha => ?_
      rw [hiX a ha, ← hsub Y _ hYS.subset, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [hiY b hb]; ring
    rw [gain, h5]
    simp only [e, sum_singleton, sum_sub_distrib, mul_sum]
  have h6 : e (Nad R) S S = e (Nad R) X X + e (Nad R) Y Y + 2 * e (Nad R) X Y +
      2 * e (Nad R) {v} S := by
    have h7 : e (Nad R) {v} S = e (Nad R) {v} X + e (Nad R) {v} Y := by
      conv_lhs => rw [← hU]
      simp only [e, sum_singleton]
      rw [sum_union hd2, sum_union hd1, sum_singleton, ind_neg fun h : Nad R v v => h.1 rfl]
      ring
    have h8 : e (Nad R) {v} {v} = 0 := by simp [e, ind_neg fun h : Nad R v v => h.1 rfl]
    rw [h7]
    conv_lhs => rw [← hU]
    rw [e_union _ hd2, e_union _ hd1, e_nad_comm R ({v} ∪ Y) X, hs1, h8, e_nad_comm R Y {v},
      e_nad_comm R X {v}]
    ring
  rw [hg] at hgain
  rw [hs1, hXv] at ht
  rw [hb0, hvY0] at hq
  linarith

/-! ### Digraphs -/

open ChudnovskySeymourSullivan

/-- Twice the number of nonadjacent unordered pairs is the number of nonadjacent ordered pairs. -/
theorem two_mul_nonEdgeCount [Fintype V] (G : Digraph V) :
    e (Nad G.Adj) univ univ = 2 * nonEdgeCount G := by
  classical
  have h := (G.toSimpleGraphInclusiveᶜ).sum_degrees_eq_twice_card_edges
  have h' : (∑ a, ((G.toSimpleGraphInclusiveᶜ).degree a : ℝ)) = 2 * nonEdgeCount G := by
    rw [nonEdgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast h
  rw [← h']
  refine sum_congr rfl fun a _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_sum_ones,
    SimpleGraph.neighborFinset_eq_filter, sum_filter, Nat.cast_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold ind
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  simp only [Nad, SimpleGraph.compl_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  tauto

/-- The arcs that do not increase a rank are a feedback arc set. -/
theorem exists_feedback [Fintype V] (G : Digraph V) (r : V → ℕ) :
    ∃ F : Finset (V × V), (F.card : ℝ) = bad G.Adj r univ ∧ IsAcyclic (deleteArcs G F) := by
  classical
  refine ⟨univ.filter fun p => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1, ?_, ?_⟩
  · rw [bad, e, card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product, Nat.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Nat.cast_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases hp : G.Adj a b ∧ r b ≤ r a
    · rw [ite_eq_left hp, Nat.cast_one]
      exact (ind_pos (P := fun a b => G.Adj a b ∧ r b ≤ r a) hp).symm
    · rw [ite_eq_right hp, Nat.cast_zero]
      exact (ind_neg (P := fun a b => G.Adj a b ∧ r b ≤ r a) hp).symm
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

end FiveSixths

namespace ChudnovskySeymourSullivan

/-- If $G$ is $3$-free, then $\beta(G) \le \frac{5}{6}\gamma(G)$: some set of at most
$\frac{5}{6}\gamma(G)$ arcs meets every directed cycle of `G`. -/
theorem five_sixths.{u} {V : Type u} [Fintype V] (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), 6 * F.card ≤ 5 * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  obtain ⟨r, hr⟩ := FiveSixths.exists_rank hG.1 hG.2.1 hG.2.2 Finset.univ
  obtain ⟨F, hF, hA⟩ := FiveSixths.exists_feedback G r
  refine ⟨F, ?_, hA⟩
  rw [← hF, FiveSixths.two_mul_nonEdgeCount] at hr
  have h : (6 * F.card : ℝ) ≤ 5 * nonEdgeCount G := by linarith
  exact_mod_cast h

/-- If $G$ is $3$-free, then $\beta(G) \le 0.88\,\gamma(G)$ [DHP11]. -/
theorem chudnovsky_seymour_sullivan.variants.dunkum_hamburger_por {V : Type} [Fintype V]
    (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), (F.card : ℝ) ≤ 0.88 * nonEdgeCount G ∧
      IsAcyclic (deleteArcs G F) := by
  obtain ⟨F, hF, hA⟩ := five_sixths G hG
  refine ⟨F, ?_, hA⟩
  have h : (6 * F.card : ℝ) ≤ 5 * nonEdgeCount G := by exact_mod_cast hF
  have h0 : (0 : ℝ) ≤ nonEdgeCount G := Nat.cast_nonneg _
  norm_num
  linarith

/-- If $G$ is $3$-free, then $\beta(G) \le 0.8616\,\gamma(G)$ [CKLS15]. -/
theorem chudnovsky_seymour_sullivan.variants.chen_karson_liu_shen {V : Type} [Fintype V]
    (G : Digraph V) (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), (F.card : ℝ) ≤ 0.8616 * nonEdgeCount G ∧
      IsAcyclic (deleteArcs G F) := by
  obtain ⟨F, hF, hA⟩ := five_sixths G hG
  refine ⟨F, ?_, hA⟩
  have h : (6 * F.card : ℝ) ≤ 5 * nonEdgeCount G := by exact_mod_cast hF
  have h0 : (0 : ℝ) ≤ nonEdgeCount G := Nat.cast_nonneg _
  norm_num
  linarith

end ChudnovskySeymourSullivan

end
