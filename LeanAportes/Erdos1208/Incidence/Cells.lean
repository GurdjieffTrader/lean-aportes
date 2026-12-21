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

public import LeanAportes.Erdos1208.Incidence.ZeroCircles

@[expose] public section

/-! # Incidences from a polynomial partition

Given `F ≠ 0` of total degree at most `D ≥ 1`, split the points into those off `Z(F)`, grouped by the
connected component of `{F ≠ 0}` that contains them (the cells), and those on `Z(F)`. If there are
at most `N` cells and each holds at most `A` points, then
`I(P, C) ≤ |P| + D² + 3 D |C| + 8 D |C| + A N^{1/3} (4 D |C|)^{2/3}`. -/

namespace LeanAportes.Erdos1208.Incidence

open Finset Real

/-- Coordinates of a point of the plane. -/
def toF2 (p : Point) : Fin 2 → ℝ := fun i => p i

theorem toF2_injective : Function.Injective toF2 := fun _ _ h =>
  point_ext (congrFun h 0) (congrFun h 1)

theorem onCircle_iff {p : Point} {c : Point × ℝ} (hr : 0 < c.2) :
    OnCircle (c.1 0) (c.1 1) c.2 (toF2 p) ↔ dist p c.1 = c.2 := by
  rw [dist_eq_iff]
  simp [OnCircle, toF2, hr.le]

theorem incidences_union_left (P Q : Finset Point) (C : Finset (Point × ℝ)) (h : Disjoint P Q) :
    incidences (P ∪ Q) C = incidences P C + incidences Q C := by
  simp only [incidences_eq_sum_points, sum_union h]

theorem incidences_union_right (P : Finset Point) (C C' : Finset (Point × ℝ)) (h : Disjoint C C') :
    incidences P (C ∪ C') = incidences P C + incidences P C' := by
  simp only [incidences_eq_sum, sum_union h]

/-- Hölder for counts: `Σ x^{2/3} ≤ N^{1/3} (Σ x)^{2/3}`. -/
theorem sum_rpow_two_thirds_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ (2 / 3 : ℝ) ≤ (s.card : ℝ) ^ (1 / 3 : ℝ) * (∑ i ∈ s, x i) ^ (2 / 3 : ℝ) := by
  have hf : ∀ i ∈ s, 0 ≤ x i ^ (2 / 3 : ℝ) := fun i hi => rpow_nonneg (hx i hi) _
  have h := rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (f := fun i => x i ^ (2 / 3 : ℝ))
    (p := 3 / 2) (by norm_num) hf
  have hpow : ∀ i ∈ s, (x i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = x i := by
    intro i hi
    rw [← rpow_mul (hx i hi)]; norm_num
  rw [sum_congr rfl hpow] at h
  have hS : 0 ≤ ∑ i ∈ s, x i ^ (2 / 3 : ℝ) := sum_nonneg hf
  have hT : 0 ≤ ∑ i ∈ s, x i := sum_nonneg hx
  have h2 := rpow_le_rpow (rpow_nonneg hS _) h (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← rpow_mul hS, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, rpow_one,
    mul_rpow (rpow_nonneg (Nat.cast_nonneg _) _) hT, ← rpow_mul (Nat.cast_nonneg _)] at h2
  convert h2 using 2
  norm_num

section Cells

variable (P : Finset Point) (C : Finset (Point × ℝ)) (F : MvPolynomial (Fin 2) ℝ)

/-- Points off the zero set. -/
noncomputable def pOut : Finset Point := P.filter fun p => MvPolynomial.eval (toF2 p) F ≠ 0

/-- Points on the zero set. -/
noncomputable def pZero : Finset Point := P.filter fun p => MvPolynomial.eval (toF2 p) F = 0

/-- The cell of a point. -/
noncomputable def cellOf (p : Point) : Set (Fin 2 → ℝ) :=
  connectedComponentIn {y | MvPolynomial.eval y F ≠ 0} (toF2 p)

open Classical in
/-- The cells that contain points. -/
noncomputable def cells : Finset (Set (Fin 2 → ℝ)) := (pOut P F).image (cellOf F)

open Classical in
/-- Points in a cell. -/
noncomputable def pCell (K : Set (Fin 2 → ℝ)) : Finset Point := (pOut P F).filter fun p => cellOf F p = K

open Classical in
/-- Circles through a point of a cell. -/
noncomputable def cCell (K : Set (Fin 2 → ℝ)) : Finset (Point × ℝ) :=
  C.filter fun c => ∃ p ∈ pCell P F K, dist p c.1 = c.2

variable {P C F}

/-- A circle meets at most `2D + 2` cells. -/
theorem card_cells_on_circle {D : ℕ} (hFD : F.totalDegree ≤ D) {c : Point × ℝ} (hc : 0 < c.2) :
    ((cells P F).filter fun K => ∃ p ∈ pCell P F K, dist p c.1 = c.2).card ≤ 2 * D + 2 := by
  classical
  set Kc := (cells P F).filter fun K => ∃ p ∈ pCell P F K, dist p c.1 = c.2
  have hrep : ∀ K ∈ Kc, ∃ p, p ∈ pCell P F K ∧ dist p c.1 = c.2 := by
    intro K hK
    obtain ⟨p, hp, hpc⟩ := (mem_filter.mp hK).2
    exact ⟨p, hp, hpc⟩
  choose! rep hrepK hrepc using hrep
  have hcell : ∀ K ∈ Kc, cellOf F (rep K) = K := fun K hK => (mem_filter.mp (hrepK K hK)).2
  have hout : ∀ K ∈ Kc, MvPolynomial.eval (toF2 (rep K)) F ≠ 0 := fun K hK =>
    (mem_filter.mp (mem_filter.mp (hrepK K hK)).1).2
  set S := Kc.image fun K => toF2 (rep K)
  have hinj : Set.InjOn (fun K => toF2 (rep K)) Kc := by
    intro K hK K' hK' h
    rw [← hcell K hK, ← hcell K' hK']
    simp only [cellOf]
    rw [show toF2 (rep K) = toF2 (rep K') from h]
  have hS : S.card = Kc.card := card_image_of_injOn hinj
  have hb := card_components_on_circle hFD (a := c.1 0) (b := c.1 1) (r := c.2) hc.ne' S
    (by
      intro z hz
      obtain ⟨K, hK, rfl⟩ := mem_image.mp hz
      exact ⟨(onCircle_iff hc).mpr (hrepc K hK), hout K hK⟩)
    (by
      intro z hz w hw hzw
      obtain ⟨K, hK, rfl⟩ := mem_image.mp hz
      obtain ⟨K', hK', rfl⟩ := mem_image.mp hw
      have h1 := hcell K hK
      have h2 := hcell K' hK'
      simp only [cellOf] at h1 h2
      rw [h1, h2]
      intro hKK
      exact hzw (by rw [hKK]))
  omega

/-- Incidences off the zero set, cell by cell. -/
theorem incidences_pOut_eq_sum :
    incidences (pOut P F) C = ∑ K ∈ cells P F, incidences (pCell P F K) C := by
  classical
  simp only [incidences_eq_sum_points]
  rw [← sum_fiberwise_of_maps_to (g := cellOf F) (t := cells P F)
    (fun p hp => mem_image_of_mem _ hp)]
  rfl

/-- Only the circles through a point of the cell count. -/
theorem incidences_pCell_eq (K : Set (Fin 2 → ℝ)) :
    incidences (pCell P F K) C = incidences (pCell P F K) (cCell P C F K) := by
  classical
  simp only [incidences_eq_sum, cCell]
  symm
  rw [sum_filter_of_ne]
  intro c _ hne
  obtain ⟨p, hp⟩ := card_ne_zero.mp hne
  exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

/-- The pairs (cell, circle through a point of the cell) number at most `|C| (2D + 2)`. -/
theorem sum_card_cCell_le {D : ℕ} (hFD : F.totalDegree ≤ D) (hC : ∀ c ∈ C, 0 < c.2) :
    ∑ K ∈ cells P F, ((cCell P C F K).card : ℝ) ≤ C.card * (2 * D + 2) := by
  classical
  have : ∑ K ∈ cells P F, (cCell P C F K).card ≤ C.card * (2 * D + 2) := by
    have e : ∀ K, (cCell P C F K).card =
        ∑ c ∈ C, if (∃ p ∈ pCell P F K, dist p c.1 = c.2) then 1 else 0 := fun K => by
      rw [cCell, card_filter]
    rw [sum_congr rfl fun K _ => e K, sum_comm]
    calc ∑ c ∈ C, ∑ K ∈ cells P F, (if ∃ p ∈ pCell P F K, dist p c.1 = c.2 then 1 else 0)
        = ∑ c ∈ C, ((cells P F).filter fun K => ∃ p ∈ pCell P F K, dist p c.1 = c.2).card := by
          refine sum_congr rfl fun c _ => ?_
          rw [card_filter]
      _ ≤ ∑ _c ∈ C, (2 * D + 2) := sum_le_sum fun c hc => card_cells_on_circle hFD (hC c hc)
      _ = C.card * (2 * D + 2) := by rw [sum_const, smul_eq_mul]
  exact_mod_cast this

/-- Incidences inside the cells. -/
theorem incidences_out_le {D : ℕ} (hFD : F.totalDegree ≤ D) (hC : ∀ c ∈ C, 0 < c.2) {A N : ℝ}
    (hA0 : 0 ≤ A) (hN : ((cells P F).card : ℝ) ≤ N)
    (hA : ∀ K ∈ cells P F, ((pCell P F K).card : ℝ) ≤ A) :
    (incidences (pOut P F) C : ℝ) ≤ 2 * (C.card * (2 * D + 2)) +
      A * N ^ (1 / 3 : ℝ) * (C.card * (2 * D + 2) : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  have hsplit := incidences_pOut_eq_sum (P := P) (C := C) (F := F)
  have hcell : ∀ K, incidences (pCell P F K) C = incidences (pCell P F K) (cCell P C F K) :=
    fun K => incidences_pCell_eq K
  have hK : ∀ K ∈ cells P F, (incidences (pCell P F K) C : ℝ) ≤
      2 * (cCell P C F K).card + ((cCell P C F K).card : ℝ) ^ (2 / 3 : ℝ) * A := by
    intro K hKc
    rw [hcell]
    refine (kst _ _).trans ?_
    gcongr
    exact hA K hKc
  have hsumC := sum_card_cCell_le (P := P) hFD hC
  have hsum0 : 0 ≤ ∑ K ∈ cells P F, ((cCell P C F K).card : ℝ) :=
    sum_nonneg fun K _ => Nat.cast_nonneg _
  have hHold := sum_rpow_two_thirds_le (cells P F) (fun K => ((cCell P C F K).card : ℝ))
    (fun K _ => Nat.cast_nonneg _)
  rw [hsplit]
  push_cast
  calc ∑ K ∈ cells P F, (incidences (pCell P F K) C : ℝ)
      ≤ ∑ K ∈ cells P F, (2 * (cCell P C F K).card + ((cCell P C F K).card : ℝ) ^ (2 / 3 : ℝ) * A) :=
        sum_le_sum hK
    _ = 2 * ∑ K ∈ cells P F, ((cCell P C F K).card : ℝ) +
        A * ∑ K ∈ cells P F, ((cCell P C F K).card : ℝ) ^ (2 / 3 : ℝ) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
        congr 1
        exact sum_congr rfl fun K _ => by ring
    _ ≤ 2 * (C.card * (2 * D + 2)) +
        A * (((cells P F).card : ℝ) ^ (1 / 3 : ℝ) *
          (∑ K ∈ cells P F, ((cCell P C F K).card : ℝ)) ^ (2 / 3 : ℝ)) := by
        gcongr
    _ ≤ 2 * (C.card * (2 * D + 2)) +
        A * (N ^ (1 / 3 : ℝ) * (C.card * (2 * D + 2) : ℝ) ^ (2 / 3 : ℝ)) := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hA0) _
        exact mul_le_mul (rpow_le_rpow (Nat.cast_nonneg _) hN (by norm_num))
          (rpow_le_rpow hsum0 hsumC (by norm_num)) (rpow_nonneg hsum0 _)
          (rpow_nonneg (le_trans (Nat.cast_nonneg _) hN) _)
    _ = _ := by ring

/-- Incidences on the zero set. -/
theorem incidences_zero_le (hF0 : F ≠ 0) {D : ℕ} (hFD : F.totalDegree ≤ D)
    (hC : ∀ c ∈ C, 0 < c.2) :
    (incidences (pZero P F) C : ℝ) ≤ P.card + D ^ 2 + C.card * (2 * D + 1) := by
  classical
  set C1 := C.filter fun c => ∃ p : Point, dist p c.1 = c.2 ∧ MvPolynomial.eval (toF2 p) F ≠ 0
  set C2 := C.filter fun c => ¬ ∃ p : Point, dist p c.1 = c.2 ∧ MvPolynomial.eval (toF2 p) F ≠ 0
  have hC12 : C = C1 ∪ C2 := (filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint C1 C2 := disjoint_filter_filter_not _ _ _
  have h1 : (incidences (pZero P F) C1 : ℝ) ≤ C.card * (2 * D + 1) := by
    have : incidences (pZero P F) C1 ≤ C.card * (2 * D + 1) := by
      rw [incidences_eq_sum]
      calc ∑ c ∈ C1, (onCircle (pZero P F) c).card ≤ ∑ _c ∈ C1, (2 * D + 1) := by
            refine sum_le_sum fun c hc => ?_
            obtain ⟨hcC, p₀, hp₀, hF₀⟩ := mem_filter.mp hc
            have hr := hC c hcC
            rw [← card_image_of_injective _ toF2_injective]
            refine card_zeros_on_circle hFD hr.ne' ((onCircle_iff hr).mpr hp₀) hF₀ _ ?_
            intro z hz
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
            obtain ⟨hpZ, hpc⟩ := mem_filter.mp hp
            exact ⟨(onCircle_iff hr).mpr hpc, (mem_filter.mp hpZ).2⟩
        _ = C1.card * (2 * D + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ C.card * (2 * D + 1) := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
    exact_mod_cast this
  have h2 : (incidences (pZero P F) C2 : ℝ) ≤ P.card + D ^ 2 := by
    have hK : 2 * C2.card ≤ D := by
      set K := C2.image fun c => (c.1 0, c.1 1, c.2)
      have hinj : Set.InjOn (fun c : Point × ℝ => (c.1 0, c.1 1, c.2)) C2 := by
        intro c _ c' _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (point_ext h.1 h.2.1) h.2.2
      rw [← card_image_of_injOn hinj]
      refine two_mul_card_circles_le hF0 hFD K ?_ ?_
      · intro k hk
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hk
        exact hC c (mem_filter.mp hc).1
      · intro k hk z hz
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hk
        obtain ⟨hcC, hno⟩ := mem_filter.mp hc
        have hr := hC c hcC
        by_contra hne
        apply hno
        have ez : toF2 (WithLp.toLp 2 z) = z := rfl
        refine ⟨WithLp.toLp 2 z, (onCircle_iff hr).mp (by rw [ez]; exact hz), by rw [ez]; exact hne⟩
    have := incidences_le_points_add (pZero P F) C2
    have hP : ((pZero P F).card : ℝ) ≤ P.card := by
      exact_mod_cast card_le_card (filter_subset _ _)
    have hK' : (2 * C2.card : ℝ) ≤ D := by exact_mod_cast hK
    have : 2 * (C2.card : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ C2.card := Nat.cast_nonneg _
      nlinarith
    linarith
  have hsplit : incidences (pZero P F) C = incidences (pZero P F) C1 + incidences (pZero P F) C2 := by
    rw [← incidences_union_right _ _ _ hdisj, ← hC12]
  rw [hsplit]
  push_cast
  linarith

/-- The partition bound. -/
theorem incidences_le_of_partition (hF0 : F ≠ 0) {D : ℕ} (hFD : F.totalDegree ≤ D)
    (hC : ∀ c ∈ C, 0 < c.2) {A N : ℝ} (hA0 : 0 ≤ A) (hN : ((cells P F).card : ℝ) ≤ N)
    (hA : ∀ K ∈ cells P F, ((pCell P F K).card : ℝ) ≤ A) :
    (incidences P C : ℝ) ≤ P.card + D ^ 2 + C.card * (2 * D + 1) + 2 * (C.card * (2 * D + 2)) +
      A * N ^ (1 / 3 : ℝ) * (C.card * (2 * D + 2) : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  have hP : P = pOut P F ∪ pZero P F := by
    ext p
    simp only [pOut, pZero, mem_union, mem_filter]
    tauto
  have hdisj : Disjoint (pOut P F) (pZero P F) := by
    simp only [pOut, pZero]
    exact disjoint_filter.mpr fun p _ h1 h2 => h1 h2
  rw [hP, incidences_union_left _ _ _ hdisj]
  push_cast
  have h1 := incidences_out_le (P := P) hFD hC hA0 hN hA
  have h2 := incidences_zero_le (P := P) hF0 hFD hC
  have : ((pOut P F ∪ pZero P F).card : ℝ) = P.card := by rw [← hP]
  linarith

end Cells

end LeanAportes.Erdos1208.Incidence
