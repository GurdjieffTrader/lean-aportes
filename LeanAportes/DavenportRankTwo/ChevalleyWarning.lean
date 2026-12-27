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

public import Mathlib

@[expose] public section

/-! Chevalley–Warning for `ℤ/p ⊕ ℤ/p`: `D(ℤ/p ⊕ ℤ/p) ≤ 2p - 1`, and every family of `3p - 2` terms has a
zero-sum subfamily with at most `p` terms. -/

open Finset MvPolynomial

namespace LeanAportes.DavenportRankTwo

variable {ι : Type*} {p : ℕ} [Fact p.Prime]

/-- Chevalley–Warning in the form used here: `r` linear forms in the indicators of a subfamily
have a common nontrivial zero when the family has more than `r (p - 1)` terms. -/
theorem exists_common_zero_subset (s : Finset ι) {r : ℕ} (c : Fin r → ι → ZMod p)
    (h : r * (p - 1) < #s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ j, ∑ i ∈ t, c j i = 0 := by
  classical
  let F : Fin r → MvPolynomial s (ZMod p) := fun j => ∑ i : s, c j i • X i ^ (p - 1)
  have hdeg : ∑ j, (F j).totalDegree < Fintype.card s := by
    calc ∑ j, (F j).totalDegree ≤ ∑ _j : Fin r, (p - 1) := by
          apply Finset.sum_le_sum; intro j _
          apply totalDegree_finsetSum_le; intro i _
          exact (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le
      _ = r * (p - 1) := by simp
      _ < Fintype.card s := by simpa using h
  have hpN : p ∣ Fintype.card {x : s → ZMod p // ∀ j, eval x (F j) = 0} := by
    convert char_dvd_card_solutions_of_fintype_sum_lt p hdeg
  let zero_sol : {x : s → ZMod p // ∀ j, eval x (F j) = 0} :=
    ⟨0, fun j => by simp [F, map_sum, (Fact.out : p.Prime).one_lt, tsub_eq_zero_iff_le]⟩
  have hN₀ : 0 < Fintype.card {x : s → ZMod p // ∀ j, eval x (F j) = 0} :=
    Fintype.card_pos_iff.2 ⟨zero_sol⟩
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card ((Fact.out : p.Prime).one_lt.trans_le <|
    Nat.le_of_dvd hN₀ hpN) zero_sol
  refine ⟨({i | x.1 i ≠ 0} : Finset s).map ⟨(↑), Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · simp +contextual [subset_iff]
  · rw [← Subtype.coe_ne_coe, Function.ne_iff] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i.1, by simp; exact hi⟩
  · intro j
    have := x.2 j
    simpa [F, ZMod.pow_card_sub_one, Finset.sum_filter, Finset.sum_map] using this

/-- `D(ℤ/p ⊕ ℤ/p) ≤ 2p - 1`. -/
theorem exists_zero_sum_two (s : Finset ι) (a : ι → ZMod p × ZMod p) (h : 2 * p - 1 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨t, hts, htn, ht⟩ := exists_common_zero_subset (r := 2) s
    (fun j i => if j = 0 then (a i).1 else (a i).2) (by omega)
  refine ⟨t, hts, htn, Prod.ext ?_ ?_⟩
  · simpa [Prod.fst_sum] using ht 0
  · simpa [Prod.snd_sum] using ht 1

/-- `η(ℤ/p ⊕ ℤ/p) ≤ 3p - 2`: a zero-sum subfamily with at most `p` terms. -/
theorem exists_short_zero_sum_two (s : Finset ι) (a : ι → ZMod p × ZMod p) (h : 3 * p - 2 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ #t ≤ p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨s', hs's, hs'⟩ := exists_subset_card_eq h
  obtain ⟨t, hts, htn, ht⟩ := exists_common_zero_subset (r := 3) s'
    (fun j i => if j = 0 then (a i).1 else if j = 1 then (a i).2 else 1) (by omega)
  have hsum : ∑ i ∈ t, a i = 0 := by
    refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum] using ht 0
    · simpa [Prod.snd_sum] using ht 1
  have hdvd : p ∣ #t := by
    have := ht 2
    simp at this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  have hle : #t ≤ 3 * p - 2 := hs' ▸ card_le_card hts
  have hpos : 0 < #t := card_pos.2 htn
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : k = 1 ∨ k = 2 := by
    rcases k with _ | _ | _ | k
    · omega
    · left; rfl
    · right; rfl
    · exfalso; rw [hk] at hle
      have : 3 * p ≤ p * (k + 1 + 1 + 1) := by nlinarith
      omega
  rcases hk2 with rfl | rfl
  · exact ⟨t, hts.trans hs's, htn, by omega, hsum⟩
  · obtain ⟨i, hi⟩ := htn
    obtain ⟨u, hut, hun, hu⟩ := exists_zero_sum_two (t.erase i) a (by rw [card_erase_of_mem hi]; omega)
    have hut' : u ⊆ t := hut.trans (erase_subset _ _)
    have hiu : i ∉ u := fun h => by simpa using hut h
    have hrest : ∑ j ∈ t \ u, a j = 0 := by
      rw [sum_sdiff_eq_sub hut', hsum, hu, sub_zero]
    have hcard : #(t \ u) + #u = #t := card_sdiff_add_card_eq_card hut'
    by_cases hc : #u ≤ p
    · exact ⟨u, hut'.trans (hts.trans hs's), hun, hc, hu⟩
    · refine ⟨t \ u, sdiff_subset.trans (hts.trans hs's), ⟨i, mem_sdiff.2 ⟨hi, hiu⟩⟩, by omega, hrest⟩

end LeanAportes.DavenportRankTwo
