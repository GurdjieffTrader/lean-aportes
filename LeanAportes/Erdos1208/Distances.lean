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

public import LeanAportes.Erdos1208.GuthKatz
public import LeanAportes.Erdos1208.Incidence.Basic

@[expose] public section

/-! # (c1) Distance energy

Guth and Katz: the ordered pairs of segments of equal length spanned by `n ≥ 2` points number
`O(n³ log n)`. The rich-point bound for the Elekes–Sharir lines comes from
`LeanAportes.GuthKatz.rich_point_bound` (copied from Left to Solve). -/

namespace LeanAportes.Erdos1208

open Finset Real

/-- **(c1)** Distance energy. -/
theorem distance_energy :
    ∃ K : ℝ, ∀ P : Finset Point, 2 ≤ P.card →
      (((P.offDiag ×ˢ P.offDiag).filter fun z => dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card : ℝ) ≤
        K * (P.card : ℝ) ^ 3 * log P.card := by
  obtain ⟨C, hC, h⟩ := GuthKatz.energy_le_of_rich GuthKatz.rich_point_bound
  refine ⟨(1 + 4 * C) + 4, fun P hP => ?_⟩
  have hn2 : (2 : ℝ) ≤ P.card := by exact_mod_cast hP
  have hlog0 : 0 ≤ log (P.card : ℝ) := log_nonneg (by linarith)
  have hcube : 0 ≤ (P.card : ℝ) ^ 3 * log P.card := mul_nonneg (by positivity) hlog0
  rcases Nat.lt_or_ge P.card 3 with h3 | h3
  · -- two points
    have hc : P.card = 2 := by omega
    have hE : ((P.offDiag ×ˢ P.offDiag).filter fun z => dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card
        ≤ 4 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, offDiag_card, hc]
    have hl2 : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
    rw [hc]
    push_cast
    have : ((((P.offDiag ×ˢ P.offDiag).filter fun z => dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card
        : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hE
    nlinarith
  · have h3' : (3 : ℝ) ≤ P.card := by exact_mod_cast h3
    have hlog1 : 1 ≤ log (P.card : ℝ) := by
      have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
      have : 1 < log (P.card : ℝ) := by
        rw [lt_log_iff_exp_lt (by linarith)]
        linarith
      exact this.le
    have hb := h P hlog1
    have : (1 + 4 * C) * (P.card : ℝ) ^ 3 * log P.card ≤
        ((1 + 4 * C) + 4) * (P.card : ℝ) ^ 3 * log P.card := by nlinarith
    linarith

end LeanAportes.Erdos1208
