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

public import LeanAportes.Erdos1208.Sidon.Main
public import LeanAportes.Erdos1208.Sidon.SZBound

@[expose] public section

/-! # `F 2 n ≫ n^{1/3}` from the incidence bounds

The statement of `Erdos1208.erdos_1208.lower_bound_plane`, from (b0) and (c1), each with its own
constant. The rich sum comes from the cutting of Sharir and Zahl (`exists_cuttingBound`), Székely's
argument (`inner_of_cutting`) and the product partition (`richSum_le`). -/

namespace LeanAportes.Erdos1208.Sidon

open Finset Real Filter Asymptotics

theorem lower_bound_plane_of
    (hb0 : ∃ K : ℝ, ∀ (P : Finset Point) (C : Finset (Point × ℝ)), (∀ c ∈ C, 0 < c.2) →
      (incidences P C : ℝ) ≤
        K * ((P.card : ℝ) ^ (3 / 5 : ℝ) * (C.card : ℝ) ^ (4 / 5 : ℝ) + P.card + C.card))
    (hE : ∃ K : ℝ, ∀ P : Finset Point, 2 ≤ P.card →
      (((P.offDiag ×ˢ P.offDiag).filter fun z => dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card : ℝ) ≤
        K * (P.card : ℝ) ^ 3 * log P.card) :
    (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop] fun n => (Erdos1208.F 2 n : ℝ) := by
  obtain ⟨Kb, hb⟩ := hb0
  obtain ⟨KT, hT⟩ := Incidence.isosceles_le_of_incidences ⟨Kb, hb⟩
  obtain ⟨KE, hE⟩ := hE
  obtain ⟨Kc, hKc0, hcut⟩ := Incidence.exists_cuttingBound
  obtain ⟨K₁, hK₁⟩ := richSum_le (K₀ := 6 + Kc) (by linarith) (inner_of_cutting hKc0 hcut)
  have hRich := hK₁ 3000 900 814 86 1372 4872 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 1 (max Kb (max KT (max KE K₁))) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ le_max_left _ _
  have hKb : Kb ≤ K := by rw [hK]; simp
  have hKT : KT ≤ K := by rw [hK]; simp
  have hKE : KE ≤ K := by rw [hK]; simp
  have hKR : K₁ ≤ K := by rw [hK]; simp
  obtain ⟨c, hc, N₀, hmain⟩ := exists_sidon_of hK1
    (fun P C hC => (hb P C hC).trans (mul_le_mul_of_nonneg_right hKb (by positivity)))
    (fun P => (hT P).trans (mul_le_mul_of_nonneg_right hKT (by positivity)))
    (fun P hP => by
      have hlog : 0 ≤ log (P.card : ℝ) := log_nonneg (by
        have : (2 : ℝ) ≤ P.card := by exact_mod_cast hP
        linarith)
      refine (hE P hP).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hKE (by positivity))
    (fun l Q D hl hQ hD hDc => (hRich l Q D hl hQ hD hDc).trans
      (mul_le_mul_of_nonneg_right hKR (pow_nonneg (by linarith) _)))
  refine IsBigO.of_bound (1 / c) (eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩)
  -- a set of `n` points realizing `F 2 n`
  have hne : {m | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧
      Erdos1208.maxDistinctDistanceSubset P = m}.Nonempty := by
    obtain ⟨P, -, hP⟩ := Infinite.exists_superset_card_eq (∅ : Finset (EuclideanSpace ℝ (Fin 2))) n
      (by simp)
    exact ⟨_, P, hP, rfl⟩
  obtain ⟨P, hPn, hPF⟩ := Nat.sInf_mem hne
  obtain ⟨I, hIP, hI, hIc⟩ := hmain P (hPn ▸ hn)
  have hbdd : BddAbove {m | ∃ S ⊆ P, Erdos1208.HasDistinctDistances S ∧ S.card = m} :=
    ⟨P.card, fun m ⟨S, hS, _, hm⟩ => hm ▸ card_le_card hS⟩
  have hle : I.card ≤ Erdos1208.maxDistinctDistanceSubset P :=
    le_csSup hbdd ⟨I, hIP, hI, rfl⟩
  have hF : (I.card : ℝ) ≤ Erdos1208.F 2 n := by
    unfold Erdos1208.F
    rw [← hPF]
    exact_mod_cast hle
  rw [hPn] at hIc
  have h0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg _), one_div_mul_eq_div,
    le_div_iff₀ hc]
  linarith

end LeanAportes.Erdos1208.Sidon
