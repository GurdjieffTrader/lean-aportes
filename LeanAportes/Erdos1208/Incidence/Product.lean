/-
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

public import LeanAportes.Erdos1208.Incidence.Guth

@[expose] public section

/-! # A product partition for circles centered at the points

For circles `P × D` (centers in `P`, radii in `D`), the centers are split by Guth's partition of the
plane and the radii into groups of at most `m` consecutive values. A point `x` meets only the pairs
(cell, group) whose group contains a distance from `x` to a center of the cell; since a cell is
connected, the distances from `x` to the cell form an interval, so these pairs number at most
`#cells + #thresholds · (2D + 2)`. Centers on the zero set contribute at most `2D + 1` incidences per
circle around a point, plus `D/2` circles inside the zero set. This replaces the partition of the
3-dimensional space of circles. -/

namespace LeanAportes.Erdos1208.Incidence

open Finset Real

/-! ## Groups of radii -/

/-- The group of a radius: the number of thresholds below it. -/
noncomputable def grp (T : Finset ℝ) (d : ℝ) : ℕ := (T.filter (· < d)).card

theorem grp_le_card (T : Finset ℝ) (d : ℝ) : grp T d ≤ T.card := card_le_card (filter_subset _ _)

theorem grp_mono (T : Finset ℝ) {d d' : ℝ} (h : d ≤ d') : grp T d ≤ grp T d' := by
  refine card_le_card fun e he => ?_
  simp only [mem_filter] at he ⊢
  exact ⟨he.1, lt_of_lt_of_le he.2 h⟩

/-- Between two radii the group grows by the thresholds in between. -/
theorem grp_le_add (T : Finset ℝ) (a b : ℝ) :
    grp T b ≤ grp T a + (T.filter fun e => a ≤ e ∧ e < b).card := by
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_union] at he ⊢
  by_cases h : e < a
  · exact Or.inl ⟨he.1, h⟩
  · exact Or.inr ⟨he.1, not_lt.mp h, he.2⟩

theorem grp_insert_of_le {T : Finset ℝ} {e d : ℝ} (h : d ≤ e) : grp (insert e T) d = grp T d := by
  unfold grp
  rw [filter_insert, ite_eq_right (not_lt.mpr h)]

theorem grp_eq_card {T : Finset ℝ} {d : ℝ} (h : ∀ e ∈ T, e < d) : grp T d = T.card := by
  unfold grp
  rw [filter_true_of_mem h]

/-- The invariant of the greedy grouping: full groups below the top one. -/
def GoodThresholds (m : ℕ) (D T : Finset ℝ) : Prop :=
  T ⊆ D ∧ (∀ j < T.card, (D.filter fun d => grp T d = j).card = m) ∧
    (D.filter fun d => grp T d = T.card).card ≤ m

theorem exists_goodThresholds (m : ℕ) (hm : 1 ≤ m) (D : Finset ℝ) :
    ∃ T, GoodThresholds m D T := by
  induction D using Finset.induction_on_max with
  | empty => exact ⟨∅, empty_subset _, fun j hj => by simp at hj, by rw [filter_empty, card_empty]; omega⟩
  | insert a D' ha ih =>
    obtain ⟨T', hT'D, hfull, htop⟩ := ih
    have hT'a : ∀ e ∈ T', e < a := fun e he => ha e (hT'D he)
    have haD : a ∉ D' := fun h => lt_irrefl a (ha a h)
    have hga : grp T' a = T'.card := grp_eq_card hT'a
    by_cases hlt : (D'.filter fun d => grp T' d = T'.card).card < m
    · -- room in the top group
      refine ⟨T', hT'D.trans (subset_insert _ _), fun j hj => ?_, ?_⟩
      · rw [filter_insert, ite_eq_right (by omega)]
        exact hfull j hj
      · rw [filter_insert, ite_eq_left hga]
        exact (card_insert_le _ _).trans (by omega)
    · -- the top group is full: close it at its largest element
      have hm' : (D'.filter fun d => grp T' d = T'.card).card = m := le_antisymm htop (not_lt.mp hlt)
      have hne : (D'.filter fun d => grp T' d = T'.card).Nonempty := by
        rw [← card_pos, hm']; omega
      have hD'ne : D'.Nonempty := hne.mono (filter_subset _ _)
      set e := D'.max' hD'ne with he
      have heD : e ∈ D' := max'_mem _ _
      have hle : ∀ d ∈ D', d ≤ e := fun d hd => le_max' _ _ hd
      have heT : e ∉ T' := by
        intro heT
        obtain ⟨d, hd⟩ := hne
        obtain ⟨hdD, hdg⟩ := mem_filter.mp hd
        have : grp T' d < T'.card := by
          unfold grp
          refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
          have := mem_filter.mp (hsub heT)
          exact absurd this.2 (not_lt.mpr (hle d hdD))
        omega
      have hcard : (insert e T').card = T'.card + 1 := card_insert_of_notMem heT
      have hgD : ∀ d ∈ D', grp (insert e T') d = grp T' d := fun d hd => grp_insert_of_le (hle d hd)
      have hga' : grp (insert e T') a = T'.card + 1 := by
        rw [grp_eq_card (fun x hx => ?_), hcard]
        rcases mem_insert.mp hx with rfl | hx
        · exact ha _ heD
        · exact hT'a x hx
      have hfilt : ∀ j, j ≠ T'.card + 1 →
          ((insert a D').filter fun d => grp (insert e T') d = j) =
            D'.filter fun d => grp T' d = j := by
        intro j hj
        rw [filter_insert, ite_eq_right (by rw [hga']; exact Ne.symm hj)]
        exact filter_congr fun d hd => by rw [hgD d hd]
      refine ⟨insert e T', insert_subset (mem_insert_of_mem heD) (hT'D.trans (subset_insert _ _)),
        fun j hj => ?_, ?_⟩
      · rw [hcard] at hj
        rw [hfilt j (by omega)]
        rcases Nat.lt_or_ge j T'.card with h | h
        · exact hfull j h
        · rw [show j = T'.card by omega]; exact hm'
      · rw [hcard, filter_insert, ite_eq_left hga']
        have : (D'.filter fun d => grp (insert e T') d = T'.card + 1) = ∅ := by
          refine filter_eq_empty_iff.mpr fun d hd => ?_
          rw [hgD d hd]
          have := grp_le_card T' d
          omega
        rw [this, insert_empty, card_singleton]
        exact hm

/-- Thresholds inside `D` cutting it into groups of at most `m` radii, with `|T| m ≤ |D|`. -/
theorem exists_thresholds (m : ℕ) (hm : 1 ≤ m) (D : Finset ℝ) :
    ∃ T ⊆ D, T.card * m ≤ D.card ∧ ∀ j, (D.filter fun d => grp T d = j).card ≤ m := by
  classical
  obtain ⟨T, hTD, hfull, htop⟩ := exists_goodThresholds m hm D
  refine ⟨T, hTD, ?_, fun j => ?_⟩
  · have h := card_eq_sum_card_fiberwise (f := grp T) (s := D) (t := range (T.card + 1))
      (fun d _ => mem_range.mpr (Nat.lt_succ_of_le (grp_le_card T d)))
    rw [h, sum_range_succ]
    have : ∑ j ∈ range T.card, (D.filter fun d => grp T d = j).card = T.card * m := by
      rw [sum_congr rfl fun j hj => hfull j (mem_range.mp hj), sum_const, card_range, smul_eq_mul]
    omega
  · rcases lt_trichotomy j T.card with h | rfl | h
    · exact (hfull j h).le
    · exact htop
    · have : (D.filter fun d => grp T d = j) = ∅ :=
        filter_eq_empty_iff.mpr fun d _ => by have := grp_le_card T d; omega
      rw [this, card_empty]; omega

/-! ## Points and centers play symmetric roles -/

theorem incidences_swap (A B : Finset Point) (D : Finset ℝ) :
    incidences A (B ×ˢ D) = incidences B (A ×ˢ D) := by
  unfold incidences
  refine card_nbij' (fun x => (x.2.1, (x.1, x.2.2))) (fun x => (x.2.1, (x.1, x.2.2)))
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2.1, hx.1.1, hx.1.2.2⟩, by rw [dist_comm]; exact hx.2⟩
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2.1, hx.1.1, hx.1.2.2⟩, by rw [dist_comm]; exact hx.2⟩

/-! ## How many (cell, group) pairs a point meets -/

section PerPoint

variable (P : Finset Point) (F : MvPolynomial (Fin 2) ℝ) (T D : Finset ℝ)

/-- The circle around `x` of radius `e` meets the set `K`. -/
def Meets (K : Set (Fin 2 → ℝ)) (x : Point) (e : ℝ) : Prop :=
  ∃ z ∈ K, OnCircle (x 0) (x 1) e z

open Classical in
/-- The radii of `D` realized between `x` and a center of the cell `K`. -/
noncomputable def radCell (x : Point) (K : Set (Fin 2 → ℝ)) : Finset ℝ :=
  D.filter fun d => ∃ c ∈ pCell P F K, dist x c = d

variable {P F T D}

theorem mem_cell_of_mem_pCell {K : Set (Fin 2 → ℝ)} {c : Point} (hc : c ∈ pCell P F K) :
    toF2 c ∈ K := by
  obtain ⟨hco, hcK⟩ := mem_filter.mp hc
  rw [← hcK]
  exact mem_connectedComponentIn (mem_filter.mp hco).2

theorem sqdist_toF2 (x c : Point) :
    (toF2 c 0 - x 0) ^ 2 + (toF2 c 1 - x 1) ^ 2 = dist x c ^ 2 := by
  have := (dist_eq_iff x c (dist x c)).mp rfl
  simp only [toF2]
  nlinarith [this.2]

open Classical in
/-- A cell meets the groups of an interval of radii: at most one more than the thresholds whose
circle around `x` meets the cell. -/
theorem card_image_grp_le (x : Point) (K : Set (Fin 2 → ℝ)) (hK : K ∈ cells P F) :
    ((radCell P F D x K).image (grp T)).card ≤ 1 + (T.filter fun e => Meets K x e).card := by
  classical
  rcases (radCell P F D x K).eq_empty_or_nonempty with h | hne
  · rw [h, image_empty, card_empty]; omega
  set R := radCell P F D x K
  set a := R.min' hne
  set b := R.max' hne
  have haR : a ∈ R := min'_mem _ _
  have hbR : b ∈ R := max'_mem _ _
  have hsub : R.image (grp T) ⊆ Icc (grp T a) (grp T b) := by
    intro j hj
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨grp_mono T (min'_le _ _ hd), grp_mono T (le_max' _ _ hd)⟩
  have h1 := (card_le_card hsub).trans (by rw [Nat.card_Icc])
  have h2 := grp_le_add T a b
  have h3 : (T.filter fun e => a ≤ e ∧ e < b) ⊆ T.filter fun e => Meets K x e := by
    intro e he
    obtain ⟨heT, hae, heb⟩ := by simpa only [mem_filter] using he
    refine mem_filter.mpr ⟨heT, ?_⟩
    obtain ⟨-, c₁, hc₁, hc₁a⟩ := mem_filter.mp haR
    obtain ⟨-, c₂, hc₂, hc₂b⟩ := mem_filter.mp hbR
    -- `K` is a connected component, so the squared distances to `x` form an interval
    obtain ⟨p, -, rfl⟩ := mem_image.mp hK
    have hpre : IsPreconnected (cellOf F p) := isPreconnected_connectedComponentIn
    set φ : (Fin 2 → ℝ) → ℝ := fun z => (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2
    have hφ : Continuous φ := by fun_prop
    have himg := hpre.image φ hφ.continuousOn
    have hA : a ^ 2 ∈ φ '' cellOf F p :=
      ⟨toF2 c₁, mem_cell_of_mem_pCell hc₁, by simp only [φ]; rw [sqdist_toF2, hc₁a]⟩
    have hB : b ^ 2 ∈ φ '' cellOf F p :=
      ⟨toF2 c₂, mem_cell_of_mem_pCell hc₂, by simp only [φ]; rw [sqdist_toF2, hc₂b]⟩
    have ha0 : 0 ≤ a := by rw [← hc₁a]; exact dist_nonneg
    have he2 : e ^ 2 ∈ Set.Icc (a ^ 2) (b ^ 2) :=
      ⟨pow_le_pow_left₀ ha0 hae 2, pow_le_pow_left₀ (ha0.trans hae) heb.le 2⟩
    obtain ⟨z, hz, hze⟩ := himg.Icc_subset hA hB he2
    exact ⟨z, hz, hze⟩
  have h4 := card_le_card h3
  omega

open Classical in
/-- A circle around `x` of positive radius meets at most `2D + 2` cells. -/
theorem card_cells_meets_le {deg : ℕ} (hFD : F.totalDegree ≤ deg) (x : Point) {e : ℝ} (he : 0 < e) :
    ((cells P F).filter fun K => Meets K x e).card ≤ 2 * deg + 2 := by
  classical
  set U : Set (Fin 2 → ℝ) := {y | MvPolynomial.eval y F ≠ 0}
  set Ks := (cells P F).filter fun K => Meets K x e
  have hrep : ∀ K ∈ Ks, ∃ z, z ∈ K ∧ OnCircle (x 0) (x 1) e z := by
    intro K hK
    obtain ⟨z, hz, hzc⟩ := (mem_filter.mp hK).2
    exact ⟨z, hz, hzc⟩
  choose! zK hzK hzc using hrep
  have hcomp : ∀ K ∈ Ks, zK K ∈ U ∧ connectedComponentIn U (zK K) = K := by
    intro K hK
    obtain ⟨p, -, rfl⟩ := mem_image.mp (mem_filter.mp hK).1
    exact ⟨connectedComponentIn_subset _ _ (hzK _ hK), (connectedComponentIn_eq (hzK _ hK)).symm⟩
  have hinj : Set.InjOn zK Ks := by
    intro K hK K' hK' h
    rw [← (hcomp K hK).2, ← (hcomp K' hK').2, show zK K = zK K' from h]
  rw [← card_image_of_injOn hinj]
  refine card_components_on_circle hFD (a := x 0) (b := x 1) he.ne' _ ?_ ?_
  · intro z hz
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hz
    exact ⟨hzc K hK, (hcomp K hK).1⟩
  · intro z hz w hw hzw
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hz
    obtain ⟨K', hK', rfl⟩ := mem_image.mp hw
    rw [(hcomp K hK).2, (hcomp K' hK').2]
    intro hKK
    exact hzw (by rw [hKK])

open Classical in
/-- Summed over the cells, a point meets at most `#cells + |T| (2D + 2)` (cell, group) pairs. -/
theorem sum_card_image_grp_le {deg : ℕ} (hFD : F.totalDegree ≤ deg) (hT : ∀ e ∈ T, 0 < e)
    (x : Point) :
    ∑ K ∈ cells P F, ((radCell P F D x K).image (grp T)).card ≤
      (cells P F).card + T.card * (2 * deg + 2) := by
  classical
  calc ∑ K ∈ cells P F, ((radCell P F D x K).image (grp T)).card
      ≤ ∑ K ∈ cells P F, (1 + (T.filter fun e => Meets K x e).card) :=
        sum_le_sum fun K hK => card_image_grp_le x K hK
    _ = (cells P F).card + ∑ e ∈ T, ((cells P F).filter fun K => Meets K x e).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        congr 1
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
    _ ≤ (cells P F).card + ∑ _e ∈ T, (2 * deg + 2) := by
        gcongr with e he
        exact card_cells_meets_le hFD x (hT e he)
    _ = (cells P F).card + T.card * (2 * deg + 2) := by rw [sum_const, smul_eq_mul]

end PerPoint

/-! ## The subproblems -/

section Subproblems

variable (P : Finset Point) (F : MvPolynomial (Fin 2) ℝ) (T D : Finset ℝ)

open Classical in
/-- Circles of the subproblem `(K, j)`: centers in the cell `K`, radii in the group `j`. -/
noncomputable def cKj (K : Set (Fin 2 → ℝ)) (j : ℕ) : Finset (Point × ℝ) :=
  pCell P F K ×ˢ D.filter fun d => grp T d = j

open Classical in
/-- Points of the subproblem `(K, j)`. -/
noncomputable def xKj (K : Set (Fin 2 → ℝ)) (j : ℕ) : Finset Point :=
  P.filter fun x => ∃ c ∈ pCell P F K, ∃ d ∈ D, grp T d = j ∧ dist x c = d

variable {P F T D}

theorem incidences_out_eq_sum :
    incidences P (pOut P F ×ˢ D) =
      ∑ y ∈ cells P F ×ˢ range (T.card + 1), incidences (xKj P F T D y.1 y.2) (cKj P F T D y.1 y.2) := by
  classical
  rw [incidences_eq_sum]
  rw [← sum_fiberwise_of_maps_to (g := fun c : Point × ℝ => (cellOf F c.1, grp T c.2))
    (t := cells P F ×ˢ range (T.card + 1)) (fun c hc => by
      obtain ⟨hc1, -⟩ := mem_product.mp hc
      exact mem_product.mpr ⟨mem_image_of_mem _ hc1,
        mem_range.mpr (Nat.lt_succ_of_le (grp_le_card T c.2))⟩)]
  refine sum_congr rfl fun y _ => ?_
  have hset : ((pOut P F ×ˢ D).filter fun c : Point × ℝ => (cellOf F c.1, grp T c.2) = y) =
      cKj P F T D y.1 y.2 := by
    ext c
    simp only [cKj, pCell, mem_filter, mem_product, Prod.ext_iff]
    tauto
  rw [hset, incidences_eq_sum]
  refine sum_congr rfl fun c hc => ?_
  congr 1
  ext x
  simp only [onCircle, xKj, mem_filter]
  constructor
  · rintro ⟨hx, hxc⟩
    obtain ⟨hc1, hc2⟩ := mem_product.mp hc
    exact ⟨⟨hx, c.1, hc1, c.2, (mem_filter.mp hc2).1, (mem_filter.mp hc2).2, hxc⟩, hxc⟩
  · rintro ⟨⟨hx, -⟩, hxc⟩
    exact ⟨hx, hxc⟩

theorem sum_card_xKj_le {deg : ℕ} (hFD : F.totalDegree ≤ deg) (hT : ∀ e ∈ T, 0 < e) :
    ∑ y ∈ cells P F ×ˢ range (T.card + 1), (xKj P F T D y.1 y.2).card ≤
      P.card * ((cells P F).card + T.card * (2 * deg + 2)) := by
  classical
  set Q : (Set (Fin 2 → ℝ) × ℕ) → Point → Prop :=
    fun y x => ∃ c ∈ pCell P F y.1, ∃ d ∈ D, grp T d = y.2 ∧ dist x c = d
  have h1 : ∑ y ∈ cells P F ×ˢ range (T.card + 1), (xKj P F T D y.1 y.2).card =
      ∑ x ∈ P, ((cells P F ×ˢ range (T.card + 1)).filter fun y => Q y x).card := by
    simp only [xKj, card_filter]
    exact sum_comm
  rw [h1]
  refine (sum_le_card_nsmul P _ _ fun x _ => ?_).trans (smul_eq_mul _ _).le
  have h2 : ((cells P F ×ˢ range (T.card + 1)).filter fun y => Q y x).card =
      ∑ K ∈ cells P F, ((range (T.card + 1)).filter fun j => Q (K, j) x).card := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun K _ => (card_filter _ _).symm
  rw [h2]
  refine le_trans (sum_le_sum fun K _ => card_le_card ?_) (sum_card_image_grp_le (D := D) hFD hT x)
  intro j hj
  obtain ⟨-, c, hc, d, hd, hdj, hxc⟩ := mem_filter.mp hj
  exact mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, c, hc, hxc⟩, hdj⟩

theorem sum_card_pCell_le :
    ∑ K ∈ cells P F, (pCell P F K).card ≤ P.card := by
  classical
  have h := card_eq_sum_card_fiberwise (f := cellOf F) (s := pOut P F) (t := cells P F)
    (fun p hp => mem_image_of_mem _ hp)
  calc ∑ K ∈ cells P F, (pCell P F K).card = (pOut P F).card := by rw [h]; rfl
    _ ≤ P.card := card_le_card (filter_subset _ _)

theorem sum_card_cKj_le :
    ∑ y ∈ cells P F ×ˢ range (T.card + 1), (cKj P F T D y.1 y.2).card ≤ P.card * D.card := by
  classical
  have hD : ∑ j ∈ range (T.card + 1), (D.filter fun d => grp T d = j).card = D.card :=
    (card_eq_sum_card_fiberwise fun d _ => mem_range.mpr (Nat.lt_succ_of_le (grp_le_card T d))).symm
  rw [sum_product]
  simp only [cKj, card_product, ← mul_sum, hD, ← sum_mul]
  exact Nat.mul_le_mul_right _ sum_card_pCell_le

end Subproblems

/-! ## The bound -/

theorem incidences_zero_part {P : Finset Point} {F : MvPolynomial (Fin 2) ℝ} (hF0 : F ≠ 0) {deg : ℕ}
    (hFD : F.totalDegree ≤ deg) {D : Finset ℝ} (hD : ∀ d ∈ D, 0 < d) :
    (incidences P (pZero P F ×ˢ D) : ℝ) ≤ P.card + deg ^ 2 + P.card * D.card * (2 * deg + 1) := by
  rw [incidences_swap]
  have h := incidences_zero_le (P := P) (C := P ×ˢ D) hF0 hFD (fun c hc => hD _ (mem_product.mp hc).2)
  rw [card_product] at h
  push_cast at h
  exact h

/-- Hölder with exponents `3/2` and `3`. -/
theorem sum_mul_le_holder {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, x i ^ (2 / 3 : ℝ) * y i ^ (2 / 3 : ℝ) ≤
      (∑ i ∈ s, x i) ^ (2 / 3 : ℝ) * (∑ i ∈ s, y i ^ 2) ^ (1 / 3 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  have h := inner_le_Lp_mul_Lq_of_nonneg s hpq (f := fun i => x i ^ (2 / 3 : ℝ))
    (g := fun i => y i ^ (2 / 3 : ℝ)) (fun i hi => rpow_nonneg (hx i hi) _)
    (fun i hi => rpow_nonneg (hy i hi) _)
  have e1 : ∀ i ∈ s, (x i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = x i := fun i hi => by
    rw [← rpow_mul (hx i hi)]; norm_num
  have e2 : ∀ i ∈ s, (y i ^ (2 / 3 : ℝ)) ^ (3 : ℝ) = y i ^ 2 := fun i hi => by
    rw [← rpow_mul (hy i hi)]; norm_num
  rw [sum_congr rfl e1, sum_congr rfl e2] at h
  convert h using 2
  norm_num

/-- **Product partition.** From an incidence bound `I(X, C) ≤ K (|X|^{2/3}|C|^{2/3} + |C|^α + |X|)`
for arbitrary circles, a bound for the circles `P × D` with centers in `P`, with free parameters
`deg` (degree of the partition) and `m` (radii per group). -/
theorem incidences_product_le : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ {K₀ α : ℝ}, 0 ≤ K₀ → 1 ≤ α →
    (∀ (X : Finset Point) (C : Finset (Point × ℝ)), (∀ c ∈ C, 0 < c.2) →
      (incidences X C : ℝ) ≤
        K₀ * ((X.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ) + (C.card : ℝ) ^ α + X.card)) →
    ∀ (P : Finset Point) (D : Finset ℝ), (∀ d ∈ D, 0 < d) → ∀ deg m : ℕ, 1 ≤ deg → 1 ≤ m →
      (incidences P (P ×ˢ D) : ℝ) ≤ P.card + deg ^ 2 + P.card * D.card * (2 * deg + 1) +
        K₀ * ((P.card * (18 * deg ^ 2 + D.card / m * (2 * deg + 2))) ^ (2 / 3 : ℝ) *
            (C₁ * P.card / deg ^ 2 * m * (P.card * D.card)) ^ (1 / 3 : ℝ) +
          (C₁ * P.card / deg ^ 2 * m) ^ (α - 1) * (P.card * D.card) +
          P.card * (18 * deg ^ 2 + D.card / m * (2 * deg + 2))) := by
  classical
  obtain ⟨C₁, hC₁, hpart⟩ := exists_partition
  refine ⟨C₁, hC₁, fun {K₀ α} hK₀ hα hin P D hD deg m hdeg hm => ?_⟩
  obtain ⟨F, hF0, hFD, hcells, hA⟩ := hpart P deg hdeg
  obtain ⟨T, hTD, hTm, hgrp⟩ := exists_thresholds m hm D
  have hT : ∀ e ∈ T, 0 < e := fun e he => hD e (hTD he)
  -- split the centers
  have hP : P = pOut P F ∪ pZero P F := by
    ext p
    simp only [pOut, pZero, mem_union, mem_filter]
    tauto
  have hdisj : Disjoint (pOut P F ×ˢ D) (pZero P F ×ˢ D) := by
    refine disjoint_product.mpr (Or.inl ?_)
    simp only [pOut, pZero]
    exact disjoint_filter.mpr fun p _ h1 h2 => h1 h2
  have hsplit : incidences P (P ×ˢ D) = incidences P (pOut P F ×ˢ D) + incidences P (pZero P F ×ˢ D) := by
    rw [← incidences_union_right _ _ _ hdisj, ← union_product, ← hP]
  rw [hsplit]
  push_cast
  have hzero := incidences_zero_part (P := P) hF0 hFD hD
  -- the subproblems
  set S := cells P F ×ˢ range (T.card + 1)
  set xs : Set (Fin 2 → ℝ) × ℕ → ℝ := fun y => ((xKj P F T D y.1 y.2).card : ℝ)
  set ys : Set (Fin 2 → ℝ) × ℕ → ℝ := fun y => ((cKj P F T D y.1 y.2).card : ℝ)
  have hxs0 : ∀ y ∈ S, 0 ≤ xs y := fun y _ => Nat.cast_nonneg _
  have hys0 : ∀ y ∈ S, 0 ≤ ys y := fun y _ => Nat.cast_nonneg _
  set n : ℝ := (P.card : ℝ)
  set B : ℝ := C₁ * n / deg ^ 2 * m
  set N : ℝ := n * D.card
  set Xs : ℝ := n * (18 * deg ^ 2 + D.card / m * (2 * deg + 2))
  have hdeg' : (1 : ℝ) ≤ deg := by exact_mod_cast hdeg
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hCn0 : 0 ≤ C₁ * n / (deg : ℝ) ^ 2 := div_nonneg (mul_nonneg (by linarith) hn0) (sq_nonneg _)
  have hB0 : 0 ≤ B := mul_nonneg hCn0 (by linarith)
  have hys : ∀ y ∈ S, ys y ≤ B := by
    intro y hy
    obtain ⟨hK, -⟩ := mem_product.mp hy
    show (((pCell P F y.1 ×ˢ D.filter fun d => grp T d = y.2).card : ℕ) : ℝ) ≤ B
    rw [card_product, Nat.cast_mul]
    have h1 := hA y.1 hK
    have h2 : ((D.filter fun d => grp T d = y.2).card : ℝ) ≤ m := by exact_mod_cast hgrp y.2
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hCn0
  have hsumy : ∑ y ∈ S, ys y ≤ N := by
    have := sum_card_cKj_le (P := P) (F := F) (T := T) (D := D)
    show ∑ y ∈ S, ((cKj P F T D y.1 y.2).card : ℝ) ≤ (P.card : ℝ) * D.card
    exact_mod_cast this
  have hsumx : ∑ y ∈ S, xs y ≤ Xs := by
    have h1 := sum_card_xKj_le (P := P) (D := D) hFD hT
    have h2 : (∑ y ∈ S, xs y) ≤ n * ((cells P F).card + T.card * (2 * deg + 2)) := by
      show ∑ y ∈ S, ((xKj P F T D y.1 y.2).card : ℝ) ≤
        (P.card : ℝ) * ((cells P F).card + T.card * (2 * deg + 2))
      exact_mod_cast h1
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hn0)
    have hTm' : (T.card : ℝ) ≤ D.card / m := by
      rw [le_div_iff₀ (by linarith)]
      exact_mod_cast hTm
    have := mul_le_mul_of_nonneg_right hTm' (show (0 : ℝ) ≤ 2 * deg + 2 by positivity)
    linarith
  -- incidences in each subproblem
  have hsub : (incidences P (pOut P F ×ˢ D) : ℝ) ≤
      K₀ * (∑ y ∈ S, xs y ^ (2 / 3 : ℝ) * ys y ^ (2 / 3 : ℝ) + ∑ y ∈ S, ys y ^ α + ∑ y ∈ S, xs y) := by
    rw [incidences_out_eq_sum]
    push_cast
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y hy => hin _ _ fun c hc => ?_
    exact hD _ (mem_filter.mp (mem_product.mp hc).2).1
  have hhold := sum_mul_le_holder S xs ys hxs0 hys0
  have hsq : ∑ y ∈ S, ys y ^ 2 ≤ B * N := by
    calc ∑ y ∈ S, ys y ^ 2 ≤ ∑ y ∈ S, B * ys y := sum_le_sum fun y hy => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hys y hy) (hys0 y hy)
      _ = B * ∑ y ∈ S, ys y := (mul_sum _ _ _).symm
      _ ≤ B * N := mul_le_mul_of_nonneg_left hsumy hB0
  have hpowα : ∑ y ∈ S, ys y ^ α ≤ B ^ (α - 1) * N := by
    calc ∑ y ∈ S, ys y ^ α ≤ ∑ y ∈ S, B ^ (α - 1) * ys y := sum_le_sum fun y hy => by
          rcases (hys0 y hy).eq_or_lt with h0 | hpos
          · rw [← h0, zero_rpow (by linarith), mul_zero]
          · rw [show α = (α - 1) + 1 by ring, rpow_add hpos, rpow_one, show α - 1 + 1 - 1 = α - 1 by ring]
            exact mul_le_mul_of_nonneg_right (rpow_le_rpow (hys0 y hy) (hys y hy) (by linarith))
              (hys0 y hy)
      _ = B ^ (α - 1) * ∑ y ∈ S, ys y := (mul_sum _ _ _).symm
      _ ≤ B ^ (α - 1) * N := mul_le_mul_of_nonneg_left hsumy (rpow_nonneg hB0 _)
  have hX0 : 0 ≤ ∑ y ∈ S, xs y := sum_nonneg hxs0
  have hY0 : 0 ≤ ∑ y ∈ S, ys y ^ 2 := sum_nonneg fun y hy => sq_nonneg _
  have hmono : (∑ y ∈ S, xs y) ^ (2 / 3 : ℝ) * (∑ y ∈ S, ys y ^ 2) ^ (1 / 3 : ℝ) ≤
      Xs ^ (2 / 3 : ℝ) * (B * N) ^ (1 / 3 : ℝ) :=
    mul_le_mul (rpow_le_rpow hX0 hsumx (by norm_num)) (rpow_le_rpow hY0 hsq (by norm_num))
      (rpow_nonneg hY0 _) (rpow_nonneg (hX0.trans hsumx) _)
  have hfin : ∑ y ∈ S, xs y ^ (2 / 3 : ℝ) * ys y ^ (2 / 3 : ℝ) + ∑ y ∈ S, ys y ^ α + ∑ y ∈ S, xs y ≤
      Xs ^ (2 / 3 : ℝ) * (B * N) ^ (1 / 3 : ℝ) + B ^ (α - 1) * N + Xs := by linarith
  have := mul_le_mul_of_nonneg_left hfin hK₀
  linarith

end LeanAportes.Erdos1208.Incidence
