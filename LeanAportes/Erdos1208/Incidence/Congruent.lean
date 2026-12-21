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

/-! # Repeated distances: `O(n^{4/3})` (Spencer, Szemerédi and Trotter)

For circles of a common radius, two points lie on at most two of them, so
`I(P, C) ≤ |C| + 2 |P| |C|^{1/2}`. In the cells of Guth's partition with `D = ⌈n^{1/3}⌉` this gives
`O(n^{4/3})` incidences between `n` points and the `n` circles of radius `d` centered at them. -/

namespace LeanAportes.Erdos1208.Incidence

open Finset Real

/-- Two points lie on at most two circles of a given radius. -/
theorem card_circles_through_two_le {C : Finset (Point × ℝ)} {d : ℝ} (hC : ∀ c ∈ C, c.2 = d)
    {p q : Point} (hpq : p ≠ q) :
    (C.filter fun c => dist p c.1 = c.2 ∧ dist q c.1 = c.2).card ≤ 2 := by
  classical
  have h2 := card_common_le_two (C.image Prod.fst) (c := (p, d)) (c' := (q, d))
    (fun h => hpq (congrArg Prod.fst h))
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) h2
  · intro c hc
    obtain ⟨hcC, h1, h2⟩ := mem_filter.mp hc
    have hd := hC c hcC
    refine mem_filter.mpr ⟨mem_image_of_mem _ hcC, ?_, ?_⟩
    · show dist c.1 p = d; rw [dist_comm, h1, hd]
    · show dist c.1 q = d; rw [dist_comm, h2, hd]
  · intro c hc c' hc' h
    exact Prod.ext h ((hC c (mem_filter.mp hc).1).trans (hC c' (mem_filter.mp hc').1).symm)

/-- Ordered pairs of points on a common circle. -/
theorem sum_card_offDiag_onCircle_le {C : Finset (Point × ℝ)} {d : ℝ} (hC : ∀ c ∈ C, c.2 = d)
    (P : Finset Point) :
    ∑ c ∈ C, (onCircle P c).offDiag.card ≤ 2 * P.offDiag.card := by
  classical
  have e : ∀ c, (onCircle P c).offDiag =
      P.offDiag.filter fun x => dist x.1 c.1 = c.2 ∧ dist x.2 c.1 = c.2 := by
    intro c
    ext x
    simp only [onCircle, mem_offDiag, mem_filter]
    tauto
  calc ∑ c ∈ C, (onCircle P c).offDiag.card
      = ∑ c ∈ C, ∑ x ∈ P.offDiag, if dist x.1 c.1 = c.2 ∧ dist x.2 c.1 = c.2 then 1 else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [e, card_filter]
    _ = ∑ x ∈ P.offDiag, (C.filter fun c => dist x.1 c.1 = c.2 ∧ dist x.2 c.1 = c.2).card := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [card_filter]
    _ ≤ ∑ _x ∈ P.offDiag, 2 := sum_le_sum fun x hx =>
        card_circles_through_two_le hC (mem_offDiag.mp hx).2.2
    _ = 2 * P.offDiag.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Kővári–Sós–Turán for circles of a common radius. -/
theorem incidences_le_congruent {C : Finset (Point × ℝ)} {d : ℝ} (hC : ∀ c ∈ C, c.2 = d)
    (P : Finset Point) :
    (incidences P C : ℝ) ≤ C.card + 2 * P.card * Real.sqrt C.card := by
  classical
  set I : ℝ := (incidences P C : ℝ) with hI
  set N : ℝ := (C.card : ℝ) with hN
  set m : ℝ := (P.card : ℝ) with hm
  have hI0 : 0 ≤ I := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hsum : I = ∑ c ∈ C, ((onCircle P c).card : ℝ) := by
    rw [hI, incidences_eq_sum]; push_cast; rfl
  have hsq : ∑ c ∈ C, ((onCircle P c).card : ℝ) ^ 2 ≤ 2 * m ^ 2 + I := by
    have h := sum_card_offDiag_onCircle_le hC P
    have h' : ∑ c ∈ C, (((onCircle P c).card : ℝ) ^ 2 - (onCircle P c).card) ≤ 2 * m ^ 2 := by
      have e : ∀ c, (((onCircle P c).offDiag.card : ℕ) : ℝ) =
          ((onCircle P c).card : ℝ) ^ 2 - (onCircle P c).card := by
        intro c
        rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
        push_cast; ring
      have hP : ((P.offDiag.card : ℕ) : ℝ) ≤ m ^ 2 := by
        rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
        push_cast
        have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
        rw [hm]; nlinarith
      calc ∑ c ∈ C, (((onCircle P c).card : ℝ) ^ 2 - (onCircle P c).card)
          = ∑ c ∈ C, (((onCircle P c).offDiag.card : ℕ) : ℝ) := sum_congr rfl fun c _ => (e c).symm
        _ = ((∑ c ∈ C, (onCircle P c).offDiag.card : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((2 * P.offDiag.card : ℕ) : ℝ) := by exact_mod_cast h
        _ ≤ 2 * m ^ 2 := by push_cast; linarith
    rw [sum_sub_distrib, ← hsum] at h'
    linarith
  have hCS : I ^ 2 ≤ N * (2 * m ^ 2 + I) := by
    have := sq_sum_le_card_mul_sum_sq (s := C) (f := fun c => ((onCircle P c).card : ℝ))
    rw [← hsum] at this
    calc I ^ 2 ≤ C.card * ∑ c ∈ C, ((onCircle P c).card : ℝ) ^ 2 := this
      _ ≤ N * (2 * m ^ 2 + I) := mul_le_mul_of_nonneg_left hsq hN0
  set s := Real.sqrt N with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = N := Real.sq_sqrt hN0
  by_contra hlt
  push Not at hlt
  have h1 : 0 ≤ 2 * m * s := by positivity
  have h2 : 2 * m * s < I - N := by linarith
  have h3 : I * (I - N) > (N + 2 * m * s) * (2 * m * s) := by
    have : N + 2 * m * s ≤ I := by linarith
    calc I * (I - N) ≥ (N + 2 * m * s) * (I - N) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ > (N + 2 * m * s) * (2 * m * s) := by
          rcases (show 0 ≤ N + 2 * m * s by positivity).eq_or_lt with h0 | h0
          · rw [← h0]; simp
            nlinarith
          · exact mul_lt_mul_of_pos_left h2 h0
  nlinarith

/-- Cauchy–Schwarz for square roots. -/
theorem sum_sqrt_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, Real.sqrt (x i) ≤ Real.sqrt (s.card * ∑ i ∈ s, x i) := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => Real.sqrt (x i))
  have e : ∑ i ∈ s, Real.sqrt (x i) ^ 2 = ∑ i ∈ s, x i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hx i hi)
  rw [e] at h
  exact Real.le_sqrt_of_sq_le h

/-- **(c2)** A distance is repeated `O(n^{4/3})` times. -/
theorem reps_le_aux :
    ∃ K : ℝ, ∀ (P : Finset Point) (d : ℝ), 0 < d →
      ((P.offDiag.filter fun x => dist x.1 x.2 = d).card : ℝ) ≤ K * (P.card : ℝ) ^ (4 / 3 : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hpart⟩ := exists_partition
  refine ⟨30 + 24 * C₁, fun P d hd => ?_⟩
  set n := P.card with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hP : P = ∅ := card_eq_zero.mp h0
    have : (P.offDiag.filter fun x => dist x.1 x.2 = d).card = 0 := by simp [hP]
    rw [this, Nat.cast_zero]
    exact mul_nonneg (by linarith) (rpow_nonneg hn0 _)
  set C := P.image fun p => (p, d) with hCdef
  have hCd : ∀ c ∈ C, c.2 = d := by
    intro c hc; obtain ⟨p, -, rfl⟩ := mem_image.mp hc; rfl
  have hCpos : ∀ c ∈ C, 0 < c.2 := fun c hc => (hCd c hc).symm ▸ hd
  have hCn : (C.card : ℝ) ≤ n := by exact_mod_cast card_image_le
  -- reps ≤ incidences
  have hreps : (P.offDiag.filter fun x => dist x.1 x.2 = d).card ≤ incidences P C := by
    refine card_le_card_of_injOn (fun x => (x.2, (x.1, d))) ?_ ?_
    · intro x hx
      obtain ⟨hx, hxd⟩ := mem_filter.mp hx
      obtain ⟨h1, h2, -⟩ := mem_offDiag.mp hx
      refine mem_filter.mpr ⟨mem_product.mpr ⟨h2, mem_image_of_mem _ h1⟩, ?_⟩
      show dist x.2 x.1 = d
      rw [dist_comm]; exact hxd
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 h.1
  -- the degree
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hν1 : 1 ≤ ν := hν ▸ one_le_rpow hn1 (by norm_num)
  have hnν : (n : ℝ) = ν ^ 3 := by rw [hν, ← rpow_natCast, ← rpow_mul hn0]; norm_num
  have h43 : (n : ℝ) ^ (4 / 3 : ℝ) = ν ^ 4 := by rw [hν, ← rpow_natCast, ← rpow_mul hn0]; norm_num
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈ν⌉₊ := ⟨_, rfl⟩
  have hDν : ν ≤ D := hD ▸ Nat.le_ceil _
  have hDν' : (D : ℝ) ≤ ν + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ν by linarith)
    rw [← hD] at this; linarith
  have hD1 : 1 ≤ D := by exact_mod_cast (show (1 : ℝ) ≤ D by linarith)
  have hDpos : (0 : ℝ) < D := by linarith
  obtain ⟨F, hF0, hFD, hN, hA⟩ := hpart P D hD1
  -- split
  have hPsplit : P = pOut P F ∪ pZero P F := by
    ext p; simp only [pOut, pZero, mem_union, mem_filter]; tauto
  have hdisj : Disjoint (pOut P F) (pZero P F) := by
    simp only [pOut, pZero]
    exact disjoint_filter.mpr fun p _ h1 h2 => h1 h2
  have hIsplit : (incidences P C : ℝ) = incidences (pOut P F) C + incidences (pZero P F) C := by
    conv_lhs => rw [hPsplit]
    rw [incidences_union_left _ _ _ hdisj]; push_cast; ring
  have hZ := incidences_zero_le (P := P) hF0 hFD hCpos
  -- cells
  set A : ℝ := C₁ * n / (D : ℝ) ^ 2 with hAdef
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg (by linarith) hn0) (by positivity)
  have hK : ∀ K ∈ cells P F, (incidences (pCell P F K) C : ℝ) ≤
      (cCell P C F K).card + 2 * A * Real.sqrt (cCell P C F K).card := by
    intro K hKc
    rw [incidences_pCell_eq]
    have hCK : ∀ c ∈ cCell P C F K, c.2 = d := fun c hc => hCd c (mem_filter.mp hc).1
    refine (incidences_le_congruent hCK _).trans ?_
    have := hA K hKc
    have : 0 ≤ Real.sqrt (cCell P C F K).card := Real.sqrt_nonneg _
    nlinarith
  have hS := sum_card_cCell_le (P := P) hFD hCpos
  set S := ∑ K ∈ cells P F, ((cCell P C F K).card : ℝ) with hSdef
  have hS0 : 0 ≤ S := sum_nonneg fun K _ => Nat.cast_nonneg _
  have hout : (incidences (pOut P F) C : ℝ) ≤ S + 2 * A * Real.sqrt (18 * (D : ℝ) ^ 2 * S) := by
    rw [incidences_pOut_eq_sum]
    push_cast
    calc ∑ K ∈ cells P F, (incidences (pCell P F K) C : ℝ)
        ≤ ∑ K ∈ cells P F, (((cCell P C F K).card : ℝ) + 2 * A * Real.sqrt (cCell P C F K).card) :=
          sum_le_sum hK
      _ = S + 2 * A * ∑ K ∈ cells P F, Real.sqrt (cCell P C F K).card := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ S + 2 * A * Real.sqrt ((cells P F).card * S) := by
          have := sum_sqrt_le (cells P F) (fun K => ((cCell P C F K).card : ℝ))
            (fun K _ => Nat.cast_nonneg _)
          nlinarith
      _ ≤ S + 2 * A * Real.sqrt (18 * (D : ℝ) ^ 2 * S) := by
          have : Real.sqrt ((cells P F).card * S) ≤ Real.sqrt (18 * (D : ℝ) ^ 2 * S) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hN hS0)
          nlinarith
  -- bounds in terms of ν
  have hSb : S ≤ 6 * ν ^ 4 := by
    have : (C.card : ℝ) * (2 * D + 2) ≤ ν ^ 3 * (6 * ν) := by
      have h1 : (2 * (D : ℝ) + 2) ≤ 6 * ν := by linarith
      rw [← hnν]
      exact mul_le_mul hCn h1 (by positivity) hn0
    nlinarith
  have hsqrt : Real.sqrt (18 * (D : ℝ) ^ 2 * S) ≤ 11 * D * ν ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 18 * (D : ℝ) ^ 2 * S ≤ 18 * (D : ℝ) ^ 2 * (6 * ν ^ 4) :=
      mul_le_mul_of_nonneg_left hSb (by positivity)
    nlinarith
  have hAD : 2 * A * (11 * D * ν ^ 2) ≤ 22 * C₁ * ν ^ 4 := by
    have e : 2 * A * (11 * D * ν ^ 2) = 22 * C₁ * ν ^ 3 * ν ^ 2 / D := by
      rw [hAdef, hnν]; field_simp; ring
    rw [e, div_le_iff₀ hDpos]
    have : 0 ≤ 22 * C₁ * ν ^ 4 := by positivity
    nlinarith
  have hZb : (n : ℝ) + (D : ℝ) ^ 2 + C.card * (2 * D + 1) ≤ 10 * ν ^ 4 := by
    have hν3 : ν ^ 3 ≤ ν ^ 4 := pow_le_pow_right₀ hν1 (by norm_num)
    have hν2 : ν ^ 2 ≤ ν ^ 4 := pow_le_pow_right₀ hν1 (by norm_num)
    have h1 : (n : ℝ) ≤ ν ^ 4 := by rw [hnν]; exact hν3
    have h2 : (D : ℝ) ^ 2 ≤ 4 * ν ^ 4 := by
      have : (D : ℝ) ^ 2 ≤ (2 * ν) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have e : (2 * ν) ^ 2 = 4 * ν ^ 2 := by ring
      linarith
    have h3 : (C.card : ℝ) * (2 * D + 1) ≤ ν ^ 3 * (2 * ν + 3) := by
      rw [← hnν]; exact mul_le_mul hCn (by linarith) (by positivity) hn0
    have e : ν ^ 3 * (2 * ν + 3) = 2 * ν ^ 4 + 3 * ν ^ 3 := by ring
    linarith
  have hfinal : (incidences P C : ℝ) ≤ (30 + 24 * C₁) * ν ^ 4 := by
    have h1 : 2 * A * Real.sqrt (18 * (D : ℝ) ^ 2 * S) ≤ 2 * A * (11 * D * ν ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt (by linarith)
    have : 0 ≤ C₁ * ν ^ 4 := by positivity
    have : 0 ≤ ν ^ 4 := by positivity
    have e : (30 + 24 * C₁) * ν ^ 4 = 30 * ν ^ 4 + 24 * (C₁ * ν ^ 4) := by ring
    have e2 : 22 * C₁ * ν ^ 4 = 22 * (C₁ * ν ^ 4) := by ring
    rw [e]; rw [e2] at hAD
    linarith
  rw [h43]
  calc ((P.offDiag.filter fun x => dist x.1 x.2 = d).card : ℝ) ≤ incidences P C := by
        exact_mod_cast hreps
    _ ≤ _ := hfinal

end LeanAportes.Erdos1208.Incidence
