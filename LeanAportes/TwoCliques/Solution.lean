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
`chudnovsky_seymour_sullivan.variants.two_cliques` are copied verbatim from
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
# Dense digraphs covered by two cliques

Chudnovsky, Seymour and Sullivan (Combinatorica 28, 2008, Theorem 3.1): a digraph without directed
cycles of length at most three whose vertices are covered by two cliques `M` and `Mᶜ` becomes acyclic
after deleting at most `γ / 2` arcs, all of them between the two cliques, where `γ` is the number of
pairs of nonadjacent vertices.

The proof here is different from the one in the paper, which uses König's theorem and an inequality
related to the four functions theorem. Each clique is a transitive tournament. An acyclic order that
merges the two is a set `S` of pairs `(x, y)`, with `x` in `M` and `y` outside, closed upwards along
the arcs of `M` and against the arcs of `Mᶜ`: `S x y` says that `y` comes before `x`. Close the set
of arcs from `Mᶜ` to `M` upwards in the first variable to get `U`, and in the second variable to get
`W`. Since the digraph is 3-free, the arcs from `M` to `Mᶜ` avoid `U` and `W`, so the points where
`U` and `W` differ are nonadjacent pairs, and it is enough to find `S` with at most `|U Δ W| / 2`
errors, where an error is a point of `U ∩ W` outside `S` or a point of `S` outside `U ∪ W`.

Let `K₁` and `K₂` be the cones of real functions that are monotone in the first and in the second
variable, and let `u ∈ K₁` and `w ∈ K₂` be the indicators of `U` and `W`. The metric projection onto
`K₁` maps `K₂` into itself. So the projection `g` of `w` onto `K₁` is monotone in both variables, and
`‖w - g‖² + ‖g - u‖² ≤ ‖w - u‖²` gives `dist(w, K₁)² + dist(u, K₂)² ≤ ‖w - u‖² = |U Δ W|`. The
number of errors, extended linearly to functions with values in `[0, 1]`, is at most `dist(w, K₁)²`
at `g`, and symmetrically for the projection of `u` onto `K₂`. One of the two is at most
`|U Δ W| / 2`, and a function with values in `[0, 1]` is an average of its superlevel sets.
-/

namespace TwoCliques

open Finset

/-- Metric projection onto a closed convex set of functions, in coordinates. -/
theorem exists_proj {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) (hne : K.Nonempty)
    (hcl : IsClosed K) (hcv : Convex ℝ K) (f : ι → ℝ) :
    ∃ g ∈ K, ∀ h ∈ K, ∑ i, (f i - g i) * (h i - g i) ≤ 0 := by
  let e := EuclideanSpace.equiv ι ℝ
  let K' : Set (EuclideanSpace ℝ ι) := e ⁻¹' K
  have hcl' : IsClosed K' := hcl.preimage e.continuous
  have hcv' : Convex ℝ K' := hcv.linear_preimage e.toLinearEquiv.toLinearMap
  have hne' : K'.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨e.symm k, by simpa [K'] using hk⟩
  obtain ⟨v, hv, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne' hcl'.isComplete hcv' (e.symm f)
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hcv' hv).1 hmin
  refine ⟨e v, hv, fun h hh => ?_⟩
  have := hvar (e.symm h) (by simpa [K'] using hh)
  rw [PiLp.inner_apply] at this
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) this
  simp [e, mul_comm]

section Grid

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Projecting a function that is monotone in the second variable onto the cone of functions that
are monotone in the first variable keeps the first property and the bounds `0` and `1`. -/
theorem exists_grid_proj (r : X → X → Prop) (s : Y → Y → Prop) (w : X → Y → ℝ)
    (hw : ∀ x y y', s y y' → w x y ≤ w x y') (h0 : ∀ x y, 0 ≤ w x y) (h1 : ∀ x y, w x y ≤ 1) :
    ∃ g : X → Y → ℝ, (∀ x x' y, r x x' → g x y ≤ g x' y) ∧ (∀ x y y', s y y' → g x y ≤ g x y') ∧
      (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ 1) ∧
      ∀ h : X → Y → ℝ, (∀ x x' y, r x x' → h x y ≤ h x' y) →
        ∑ p : X × Y, (w p.1 p.2 - g p.1 p.2) * (h p.1 p.2 - g p.1 p.2) ≤ 0 := by
  classical
  let K : Set (X × Y → ℝ) := {f | ∀ x x' y, r x x' → f (x, y) ≤ f (x', y)}
  have hcl : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun x' => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply _) (continuous_apply _)
  have hcv : Convex ℝ K := by
    intro f hf g hg a b ha hb _ x x' y hx
    have h1 := mul_le_mul_of_nonneg_left (hf x x' y hx) ha
    have h2 := mul_le_mul_of_nonneg_left (hg x x' y hx) hb
    simpa using add_le_add h1 h2
  obtain ⟨g, hg, hvar⟩ := exists_proj K ⟨0, fun _ _ _ _ => le_rfl⟩ hcl hcv (fun p => w p.1 p.2)
  refine ⟨fun x y => g (x, y), hg, ?_, ?_, ?_, fun h hh => hvar (fun p => h p.1 p.2) hh⟩
  · intro x₀ y y' hs
    by_cases hy : y = y'
    · rw [hy]
    let δ : X → ℝ := fun x => max (g (x, y) - g (x, y')) 0
    let h : X × Y → ℝ := fun p =>
      if p.2 = y then min (g (p.1, y)) (g (p.1, y'))
      else if p.2 = y' then max (g (p.1, y)) (g (p.1, y')) else g p
    have hh : h ∈ K := by
      intro x x' z hx
      by_cases hz : z = y
      · simpa [h, hz] using min_le_min (hg x x' y hx) (hg x x' y' hx)
      · by_cases hz' : z = y'
        · subst hz'
          simpa [h, hz] using max_le_max (hg x x' y hx) (hg x x' z hx)
        · simpa [h, hz, hz'] using hg x x' z hx
    have hv := hvar h hh
    rw [Fintype.sum_prod_type] at hv
    have key : ∀ x, δ x ^ 2 ≤ ∑ z, (w x z - g (x, z)) * (h (x, z) - g (x, z)) := by
      intro x
      have hsub : ∑ z ∈ ({y, y'} : Finset Y), (w x z - g (x, z)) * (h (x, z) - g (x, z)) =
          ∑ z, (w x z - g (x, z)) * (h (x, z) - g (x, z)) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [h, hz.1, hz.2]
      rw [← hsub, Finset.sum_pair hy]
      have e1 : h (x, y) = min (g (x, y)) (g (x, y')) := by simp [h]
      have e2 : h (x, y') = max (g (x, y)) (g (x, y')) := by simp [h, Ne.symm hy]
      rw [e1, e2]
      have hwx := hw x y y' hs
      rcases le_total (g (x, y)) (g (x, y')) with hle | hle
      · simp [δ, hle]
      · simp only [δ, min_eq_right hle, max_eq_left hle, max_eq_left (sub_nonneg.2 hle)]
        nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hwx)]
    have hsum : ∑ x, δ x ^ 2 ≤ 0 := (Finset.sum_le_sum fun x _ => key x).trans hv
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (δ x)).1
      (le_antisymm hsum (Finset.sum_nonneg fun x _ => sq_nonneg (δ x))) x₀ (Finset.mem_univ _)
    have hz' : δ x₀ = 0 := by simpa using hz
    have := le_max_left (g (x₀, y) - g (x₀, y')) 0
    change _ ≤ δ x₀ at this
    linarith
  · intro x y
    have hv := hvar (fun p => max (g p) 0) fun a a' z hr => max_le_max (hg a a' z hr) le_rfl
    have key : ∀ p : X × Y, max (-g p) 0 ^ 2 ≤ (w p.1 p.2 - g p) * (max (g p) 0 - g p) := by
      intro p
      have := h0 p.1 p.2
      rcases le_total (g p) 0 with hle | hle
      · rw [max_eq_right hle, max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_left hle, max_eq_right (by linarith)]
        simp
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (max (-g p) 0)).1
      (le_antisymm ((Finset.sum_le_sum fun p _ => key p).trans hv)
        (Finset.sum_nonneg fun p _ => sq_nonneg _)) (x, y) (Finset.mem_univ _)
    have hz' : max (-g (x, y)) 0 = 0 := by simpa using hz
    have := le_max_left (-g (x, y)) 0
    linarith
  · intro x y
    have hv := hvar (fun p => min (g p) 1) fun a a' z hr => min_le_min (hg a a' z hr) le_rfl
    have key : ∀ p : X × Y, max (g p - 1) 0 ^ 2 ≤ (w p.1 p.2 - g p) * (min (g p) 1 - g p) := by
      intro p
      have := h1 p.1 p.2
      rcases le_total (g p) 1 with hle | hle
      · rw [min_eq_left hle, max_eq_right (by linarith)]
        simp
      · rw [min_eq_right hle, max_eq_left (by linarith)]
        nlinarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (max (g p - 1) 0)).1
      (le_antisymm ((Finset.sum_le_sum fun p _ => key p).trans hv)
        (Finset.sum_nonneg fun p _ => sq_nonneg _)) (x, y) (Finset.mem_univ _)
    have hz' : max (g (x, y) - 1) 0 = 0 := by simpa using hz
    have := le_max_left (g (x, y) - 1) 0
    linarith

/-- The projection `g` of `w` costs at most the squared distance from `w` to `g`, and the squared
distances from `w` to `g` and from `g` to `u` add up to at most that from `w` to `u`. -/
theorem exists_grid_proj_cost (r : X → X → Prop) (s : Y → Y → Prop) (u w : X → Y → ℝ)
    (hu : ∀ x x' y, r x x' → u x y ≤ u x' y) (hw : ∀ x y y', s y y' → w x y ≤ w x y')
    (hw01 : ∀ x y, w x y = 0 ∨ w x y = 1) :
    ∃ g : X → Y → ℝ, (∀ x x' y, r x x' → g x y ≤ g x' y) ∧ (∀ x y y', s y y' → g x y ≤ g x y') ∧
      (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ 1) ∧
      (∀ h : X → Y → ℝ, (∀ x x' y, r x x' → h x y ≤ h x' y) →
        ∑ p : X × Y, (w p.1 p.2 - g p.1 p.2) ^ 2 + ∑ p : X × Y, (g p.1 p.2 - h p.1 p.2) ^ 2 ≤
          ∑ p : X × Y, (w p.1 p.2 - h p.1 p.2) ^ 2) ∧
      ∑ p : X × Y, (g p.1 p.2 * (1 - u p.1 p.2 - w p.1 p.2) + u p.1 p.2 * w p.1 p.2) ≤
        ∑ p : X × Y, (w p.1 p.2 - g p.1 p.2) ^ 2 := by
  obtain ⟨g, hg, hgs, h0, h1, hvar⟩ := exists_grid_proj r s w hw
    (fun x y => by rcases hw01 x y with h | h <;> simp [h])
    (fun x y => by rcases hw01 x y with h | h <;> simp [h])
  refine ⟨g, hg, hgs, h0, h1, fun h hh => ?_, ?_⟩
  · have := hvar h hh
    rw [← Finset.sum_add_distrib]
    have e : ∑ p : X × Y, (w p.1 p.2 - h p.1 p.2) ^ 2 =
        ∑ p : X × Y, ((w p.1 p.2 - g p.1 p.2) ^ 2 + (g p.1 p.2 - h p.1 p.2) ^ 2) -
          2 * ∑ p : X × Y, (w p.1 p.2 - g p.1 p.2) * (h p.1 p.2 - g p.1 p.2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith
  · have a1 := hvar (fun x y => g x y + g x y + u x y - 1) fun x x' y hr => by
      have := hg x x' y hr
      have := hu x x' y hr
      linarith
    rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun p _ => ?_) a1
    rcases hw01 p.1 p.2 with h | h <;> rw [h] <;> ring

/-- Some function that is monotone in both variables costs at most half the number of points where
`u` and `w` differ. -/
theorem exists_grid_function (r : X → X → Prop) (s : Y → Y → Prop) (u w : X → Y → ℝ)
    (hu : ∀ x x' y, r x x' → u x y ≤ u x' y) (hw : ∀ x y y', s y y' → w x y ≤ w x y')
    (hu01 : ∀ x y, u x y = 0 ∨ u x y = 1) (hw01 : ∀ x y, w x y = 0 ∨ w x y = 1) :
    ∃ g : X → Y → ℝ, (∀ x x' y, r x x' → g x y ≤ g x' y) ∧ (∀ x y y', s y y' → g x y ≤ g x y') ∧
      (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ 1) ∧
      2 * ∑ p : X × Y, (g p.1 p.2 * (1 - u p.1 p.2 - w p.1 p.2) + u p.1 p.2 * w p.1 p.2) ≤
        ∑ p : X × Y, (w p.1 p.2 - u p.1 p.2) ^ 2 := by
  obtain ⟨g, a1, a2, a3, a4, a5, a6⟩ := exists_grid_proj_cost r s u w hu hw hw01
  obtain ⟨g', b1, b2, b3, b4, b5, b6⟩ := exists_grid_proj_cost s r (fun y x => w x y)
    (fun y x => u x y) (fun y y' x h => hw x y y' h) (fun y x x' h => hu x x' y h)
    (fun y x => hu01 x y)
  have c1 := a5 u hu
  have c2 := b5 (fun y x => g x y) fun y y' x h => a2 x y y' h
  have swap : ∀ F : Y × X → ℝ, ∑ p : Y × X, F p = ∑ p : X × Y, F (p.2, p.1) := fun F =>
    (Equiv.sum_comp (Equiv.prodComm X Y) F).symm
  rw [swap, swap, swap] at c2
  rw [swap, swap] at b6
  simp only at c2 b6
  have c3 : 0 ≤ ∑ p : X × Y, (g' p.2 p.1 - g p.1 p.2) ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  have c4 : ∑ p : X × Y, (u p.1 p.2 - g p.1 p.2) ^ 2 = ∑ p : X × Y, (g p.1 p.2 - u p.1 p.2) ^ 2 :=
    Finset.sum_congr rfl fun p _ => by ring
  have c5 : ∑ p : X × Y, (g' p.2 p.1 * (1 - w p.1 p.2 - u p.1 p.2) + w p.1 p.2 * u p.1 p.2) =
      ∑ p : X × Y, (g' p.2 p.1 * (1 - u p.1 p.2 - w p.1 p.2) + u p.1 p.2 * w p.1 p.2) :=
    Finset.sum_congr rfl fun p _ => by ring
  rcases le_total (∑ p : X × Y, (w p.1 p.2 - g p.1 p.2) ^ 2)
    (∑ p : X × Y, (u p.1 p.2 - g' p.2 p.1) ^ 2) with h | h
  · exact ⟨g, a1, a2, a3, a4, by linarith⟩
  · exact ⟨fun x y => g' y x, fun x x' y hr => b2 y x x' hr, fun x y y' hs => b1 y y' x hs,
      fun x y => b3 y x, fun x y => b4 y x, by linarith⟩

end Grid

open MeasureTheory in
/-- A function with values in `[0, 1]` is the average of its superlevel sets, so one of these costs
at most as much as the function does. -/
theorem exists_threshold {ι : Type*} [Fintype ι] (c g : ι → ℝ) (h0 : ∀ i, 0 ≤ g i)
    (h1 : ∀ i, g i ≤ 1) :
    ∃ t : ℝ, ∑ i, (if t < g i then 1 else 0) * c i ≤ ∑ i, g i * c i := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hind : ∀ i, (fun t : ℝ => (if t < g i then (1 : ℝ) else 0) * c i) =
      fun t => (Set.Iio (g i)).indicator 1 t * c i := by
    intro i
    ext t
    simp [Set.indicator_apply]
  have hint : ∀ i, Integrable (fun t : ℝ => (if t < g i then (1 : ℝ) else 0) * c i) μ := by
    intro i
    rw [hind]
    exact ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).mul_const _
  obtain ⟨t, ht⟩ := exists_le_integral (μ := μ)
    (f := fun t : ℝ => ∑ i, (if t < g i then (1 : ℝ) else 0) * c i)
    (integrable_finsetSum _ fun i _ => hint i)
  refine ⟨t, ht.trans_eq ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hind, integral_mul_const, integral_indicator_one measurableSet_Iio]
  congr 1
  have : Set.Iio (g i) ∩ Set.Ioo 0 1 = Set.Ioo 0 (g i) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le (h1 i)⟩⟩
  simp [μ, measureReal_def, Measure.restrict_apply measurableSet_Iio, this, h0 i]

/-- **Grid lemma.** Let `U` be closed upwards in the first variable and `W` in the second one. Some
`S` closed upwards in both variables misses `U ∩ W` and meets the complement of `U ∪ W` in at most
half as many points as there are in the symmetric difference of `U` and `W`. -/
theorem exists_grid_set {X Y : Type*} [Fintype X] [Fintype Y] (r : X → X → Prop)
    (s : Y → Y → Prop) (U W : X → Y → Prop) (hU : ∀ x x' y, r x x' → U x y → U x' y)
    (hW : ∀ x y y', s y y' → W x y → W x y') :
    ∃ S : X → Y → Prop, (∀ x x' y, r x x' → S x y → S x' y) ∧
      (∀ x y y', s y y' → S x y → S x y') ∧
      2 * {p : X × Y | (U p.1 p.2 ∧ W p.1 p.2 ∧ ¬ S p.1 p.2) ∨
        (¬ U p.1 p.2 ∧ ¬ W p.1 p.2 ∧ S p.1 p.2)}.ncard ≤
        {p : X × Y | ¬ (U p.1 p.2 ↔ W p.1 p.2)}.ncard := by
  classical
  let u : X → Y → ℝ := fun x y => if U x y then 1 else 0
  let w : X → Y → ℝ := fun x y => if W x y then 1 else 0
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := exists_grid_function r s u w
    (fun x x' y h => by
      by_cases hx : U x y
      · simp [u, hx, hU x x' y h hx]
      · simp only [u, hx, ite_false]; split_ifs <;> norm_num)
    (fun x y y' h => by
      by_cases hx : W x y
      · simp [w, hx, hW x y y' h hx]
      · simp only [w, hx, ite_false]; split_ifs <;> norm_num)
    (fun x y => by by_cases h : U x y <;> simp [u, h])
    (fun x y => by by_cases h : W x y <;> simp [w, h])
  obtain ⟨t, ht⟩ := exists_threshold (fun p : X × Y => 1 - u p.1 p.2 - w p.1 p.2)
    (fun p => g p.1 p.2) (fun p => g3 _ _) (fun p => g4 _ _)
  refine ⟨fun x y => t < g x y, fun x x' y h hx => hx.trans_le (g1 x x' y h),
    fun x y y' h hx => hx.trans_le (g2 x y y' h), ?_⟩
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_ofPred]
  have e1 : ((#{p : X × Y | (U p.1 p.2 ∧ W p.1 p.2 ∧ ¬ t < g p.1 p.2) ∨
      (¬ U p.1 p.2 ∧ ¬ W p.1 p.2 ∧ t < g p.1 p.2)} : ℕ) : ℝ) =
      ∑ p : X × Y, ((if t < g p.1 p.2 then 1 else 0) * (1 - u p.1 p.2 - w p.1 p.2) +
        u p.1 p.2 * w p.1 p.2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases a : U p.1 p.2 <;> by_cases b : W p.1 p.2 <;> by_cases d : t < g p.1 p.2 <;>
      simp [u, w, a, b, d]
  have e2 : ((#{p : X × Y | ¬ (U p.1 p.2 ↔ W p.1 p.2)} : ℕ) : ℝ) =
      ∑ p : X × Y, (w p.1 p.2 - u p.1 p.2) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases a : U p.1 p.2 <;> by_cases b : W p.1 p.2 <;> simp [u, w, a, b]
  have : (2 : ℝ) * (#{p : X × Y | (U p.1 p.2 ∧ W p.1 p.2 ∧ ¬ t < g p.1 p.2) ∨
      (¬ U p.1 p.2 ∧ ¬ W p.1 p.2 ∧ t < g p.1 p.2)} : ℕ) ≤
      (#{p : X × Y | ¬ (U p.1 p.2 ↔ W p.1 p.2)} : ℕ) := by
    rw [e1, e2]
    rw [Finset.sum_add_distrib] at g5 ⊢
    linarith
  exact_mod_cast this

open ChudnovskySeymourSullivan

/-- Theorem 3.1 of the paper: the deleted arcs can be taken between the two cliques. -/
theorem exists_cross_arcs {V : Type*} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) (M : Set V) (hM : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → G.Adj u v ∨ G.Adj v u)
    (hMc : ∀ u ∉ M, ∀ v ∉ M, u ≠ v → G.Adj u v ∨ G.Adj v u) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2 ∧ ¬ (p.1 ∈ M ↔ p.2 ∈ M)) ∧
      2 * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hG
  -- Each clique is transitive.
  have trans : ∀ {a b c : V}, (a ≠ c → G.Adj a c ∨ G.Adj c a) → G.Adj a b → G.Adj b c →
      G.Adj a c := by
    intro a b c hac hab hbc
    have hne : a ≠ c := by
      rintro rfl
      exact h2 _ _ hab hbc
    exact (hac hne).resolve_right (h3 _ _ _ hab hbc)
  let U : M → (Mᶜ : Set V) → Prop := fun x y => ∃ x₀ : M, (x₀ = x ∨ G.Adj x₀ x) ∧ G.Adj y x₀
  let W : M → (Mᶜ : Set V) → Prop := fun x y =>
    ∃ y₀ : (Mᶜ : Set V), (y₀ = y ∨ G.Adj y y₀) ∧ G.Adj y₀ x
  obtain ⟨S, hS1, hS2, hS⟩ := exists_grid_set (fun x x' : M => G.Adj x x')
    (fun y y' : (Mᶜ : Set V) => G.Adj y' y) U W
    (by
      rintro x x' y hx ⟨x₀, h | h, hy⟩
      · exact ⟨x₀, Or.inr (h ▸ hx), hy⟩
      · exact ⟨x₀, Or.inr (trans (hM _ x₀.2 _ x'.2) h hx), hy⟩)
    (by
      rintro x y y' hy ⟨y₀, h | h, hx⟩
      · exact ⟨y₀, Or.inr (h ▸ hy), hx⟩
      · exact ⟨y₀, Or.inr (trans (hMc _ y'.2 _ y₀.2) hy h), hx⟩)
  have hback : ∀ (x : M) (y : (Mᶜ : Set V)), G.Adj y x → U x y ∧ W x y := fun x y h =>
    ⟨⟨x, Or.inl rfl, h⟩, ⟨y, Or.inl rfl, h⟩⟩
  have hforth : ∀ (x : M) (y : (Mᶜ : Set V)), G.Adj x y → ¬ U x y ∧ ¬ W x y := by
    intro x y h
    constructor
    · rintro ⟨x₀, h' | h', hy⟩
      · exact h2 _ _ h (h' ▸ hy)
      · exact h3 _ _ _ h' h hy
    · rintro ⟨y₀, h' | h', hx⟩
      · exact h2 _ _ h (h' ▸ hx)
      · exact h3 _ _ _ h h' hx
  let B : Set (M × (Mᶜ : Set V)) := {p | (U p.1 p.2 ∧ W p.1 p.2 ∧ ¬ S p.1 p.2) ∨
        (¬ U p.1 p.2 ∧ ¬ W p.1 p.2 ∧ S p.1 p.2)}
  -- The deleted arcs: those that go back in the merged order.
  let φ : M × (Mᶜ : Set V) → V × V := fun p => if S p.1 p.2 then (p.1, p.2) else (p.2, p.1)
  refine ⟨(B.toFinset.image φ).filter fun p => G.Adj p.1 p.2, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp, hadj⟩ := Finset.mem_filter.1 hp
    obtain ⟨⟨x, y⟩, -, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨hadj, ?_⟩
    have hx : (x : V) ∈ M := x.2
    have hy : (y : V) ∉ M := y.2
    by_cases h : S x y <;> simp [φ, h, hx, hy]
  · have c1 : ((B.toFinset.image φ).filter fun p => G.Adj p.1 p.2).card ≤ B.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      exact (Finset.card_filter_le _ _).trans Finset.card_image_le
    have c2 : {p : M × (Mᶜ : Set V) | ¬ (U p.1 p.2 ↔ W p.1 p.2)}.ncard ≤ nonEdgeCount G := by
      refine Set.ncard_le_ncard_of_injOn (fun p => s((p.1 : V), (p.2 : V))) ?_ ?_ (Set.toFinite _)
      · rintro ⟨x, y⟩ hp
        have hne : (x : V) ≠ y := fun h => y.2 (h ▸ x.2)
        have n1 : ¬ G.Adj x y := fun h => hp (iff_of_false (hforth x y h).1 (hforth x y h).2)
        have n2 : ¬ G.Adj y x := fun h => hp (iff_of_true (hback x y h).1 (hback x y h).2)
        simp [Digraph.toSimpleGraphInclusive, SimpleGraph.compl_adj, hne, n1, n2]
      · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
        rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, _⟩
        · exact Prod.ext (Subtype.ext a) (Subtype.ext b)
        · exact absurd (a ▸ x.2) y'.2
    change 2 * B.ncard ≤ _ at hS
    omega
  -- The merged order.
  let T : V → V → Prop := fun a b =>
    if ha : a ∈ M then
      if hb : b ∈ M then G.Adj a b else ¬ S ⟨a, ha⟩ ⟨b, hb⟩
    else if hb : b ∈ M then S ⟨b, hb⟩ ⟨a, ha⟩ else G.Adj a b
  have hsub : ∀ a b, (deleteArcs G ((B.toFinset.image φ).filter fun p => G.Adj p.1 p.2)).Adj a b →
      T a b := by
    rintro a b ⟨hab, hF'⟩
    have hF : (a, b) ∉ B.toFinset.image φ := fun h => hF' (Finset.mem_filter.2 ⟨h, hab⟩)
    by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> simp only [T, ha, hb, dite_eq_left, dite_eq_right,
      not_false_eq_true]
    · exact hab
    · intro hs
      refine hF (Finset.mem_image.2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp [φ, hs]⟩)
      have := hforth ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact Set.mem_toFinset.2 (Or.inr ⟨this.1, this.2, hs⟩)
    · by_contra hs
      refine hF (Finset.mem_image.2 ⟨(⟨b, hb⟩, ⟨a, ha⟩), ?_, by simp [φ, hs]⟩)
      have := hback ⟨b, hb⟩ ⟨a, ha⟩ hab
      exact Set.mem_toFinset.2 (Or.inl ⟨this.1, this.2, hs⟩)
    · exact hab
  have hirr : ∀ a, ¬ T a a := by
    intro a
    by_cases ha : a ∈ M <;> simp [T, ha, h1]
  have htrans : ∀ a b c, T a b → T b c → T a c := by
    intro a b c
    by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> by_cases hc : c ∈ M <;>
      simp only [T, ha, hb, hc, dite_eq_left, dite_eq_right, not_false_eq_true] <;> intro hab hbc
    · exact trans (hM _ ha _ hc) hab hbc
    · exact fun h => hbc (hS1 ⟨a, ha⟩ ⟨b, hb⟩ _ hab h)
    · by_cases hac : a = c
      · subst hac
        exact absurd hbc hab
      · exact (hM _ ha _ hc hac).resolve_right
          fun h => hab (hS1 ⟨c, hc⟩ ⟨a, ha⟩ _ h hbc)
    · exact fun h => hab (hS2 _ ⟨c, hc⟩ ⟨b, hb⟩ hbc h)
    · exact hS1 ⟨b, hb⟩ ⟨c, hc⟩ _ hbc hab
    · by_cases hac : a = c
      · subst hac
        exact absurd hab hbc
      · exact (hMc _ ha _ hc hac).resolve_right
          fun h => hbc (hS2 _ ⟨a, ha⟩ ⟨c, hc⟩ h hab)
    · exact hS2 _ ⟨b, hb⟩ ⟨a, ha⟩ hab hbc
    · exact trans (hMc _ ha _ hc) hab hbc
  intro v hv
  have : ∀ b, Relation.TransGen (deleteArcs G
      ((B.toFinset.image φ).filter fun p => G.Adj p.1 p.2)).Adj v b → T v b := by
    intro b hb
    induction hb with
    | single h => exact hsub _ _ h
    | tail _ h ih => exact htrans _ _ _ ih (hsub _ _ h)
  exact hirr v (this v hv)

end TwoCliques

namespace ChudnovskySeymourSullivan

/-- The conjecture holds when the vertex set is the union of two sets $M$ and $M^c$ in which every
two distinct vertices are joined by an arc [CSS08, 3.1]. -/
theorem chudnovsky_seymour_sullivan.variants.two_cliques {V : Type} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) (M : Set V) (hM : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → G.Adj u v ∨ G.Adj v u)
    (hMc : ∀ u ∉ M, ∀ v ∉ M, u ≠ v → G.Adj u v ∨ G.Adj v u) :
    ∃ F : Finset (V × V), 2 * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  obtain ⟨F, -, hF⟩ := TwoCliques.exists_cross_arcs G hG M hM hMc
  exact ⟨F, hF⟩

end ChudnovskySeymourSullivan

end
