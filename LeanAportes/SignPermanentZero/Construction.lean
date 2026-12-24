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

public import LeanAportes.SignPermanentZero.Valuation
public import LeanAportes.SignPermanentZero.Teichert

@[expose] public section

/-! A sign matrix with zero permanent for every `n` such that `n + 1` is not a power of 2. -/
open Finset Equiv

namespace LeanAportes.SignPermanentZero

/-- Swapping columns `2t` and `2t + 1`, for even orders. -/
def τf (y : ℕ) : ℕ := if y % 2 = 0 then y + 1 else y - 1

theorem τf_lt {n y : ℕ} (hn : Even n) (hy : y < n) : τf y < n := by
  obtain ⟨t, rfl⟩ := hn; unfold τf; split_ifs <;> omega

theorem τf_invol {y : ℕ} : τf (τf y) = y := by unfold τf; split_ifs <;> omega

def τp {n : ℕ} (hn : Even n) : Perm (Fin n) :=
  Function.Involutive.toPerm (fun y => ⟨τf y, τf_lt hn y.2⟩) (fun _ => Fin.ext τf_invol)

theorem T_one_zero (y : ℕ) : T 1 0 y = if y % 2 = 1 then -1 else 1 := by
  unfold T
  have key : (((1 : ℕ) : ℤ) ≤ ((y : ℤ) - ((0 : ℕ) : ℤ)) % (2 * ((1 : ℕ) : ℤ))) ↔ y % 2 = 1 := by
    push_cast; omega
  simp only [Nat.zero_lt_one, true_and]
  by_cases h : y % 2 = 1
  · rw [ite_eq_left (key.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (key.1 h')), ite_eq_right h]

/-- Even orders: one row with half of its entries equal to `-1`. -/
theorem even_sum_zero {n : ℕ} (hn : Even n) (hn0 : 0 < n) :
    ∑ σ : Perm (Fin n), ∏ i : Fin n, T 1 i (σ i) = 0 := by
  have hg : ∀ σ : Perm (Fin n), ∏ i : Fin n, T 1 i ((τp hn * σ) i) = -∏ i : Fin n, T 1 i (σ i) := by
    intro σ
    have hpt : ∀ i : Fin n, T 1 i ((τp hn * σ) i) =
        (if i.val = 0 then -1 else 1) * T 1 i (σ i) := by
      intro i
      by_cases hi : i.val = 0
      · rw [hi, ite_eq_left rfl]
        show T 1 0 (τf (σ i)) = -1 * T 1 0 (σ i)
        rw [T_one_zero, T_one_zero]
        unfold τf
        split_ifs <;> omega
      · rw [ite_eq_right hi, one_mul]
        unfold T
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [Finset.prod_congr rfl fun i _ => hpt i, Finset.prod_mul_distrib, prod_sign]
    have hc : (univ.filter (fun i : Fin n => i.val = 0)).card = 1 := by
      rw [card_filter_val (fun i => i = 0)]
      rw [show (range n).filter (fun i => i = 0) = {0} by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega]
      rfl
    rw [hc]; ring
  have h : ∑ σ : Perm (Fin n), ∏ i : Fin n, T 1 i ((τp hn * σ) i) =
      ∑ σ : Perm (Fin n), ∏ i : Fin n, T 1 i (σ i) :=
    Equiv.sum_comp (Equiv.mulLeft (τp hn)) (fun σ => ∏ i : Fin n, T 1 i (σ i))
  rw [Finset.sum_congr rfl fun σ _ => hg σ, Finset.sum_neg_distrib] at h
  linarith

/-- **Teichert.** If `n + 1` is not a power of 2, some matrix of the family has zero permanent. -/
theorem exists_zero (n : ℕ) (hn : 0 < n) (hp : ¬ ∃ k, n + 1 = 2 ^ k) :
    ∃ m, ∑ σ : Perm (Fin n), ∏ i : Fin n, T m i (σ i) = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · exact ⟨1, even_sum_zero he hn⟩
  · obtain ⟨k, r, hr, hkr⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    have hr1 : r ≠ 1 := fun h => hp ⟨k, by rw [hkr, h, mul_one]⟩
    have hk : k ≠ 0 := by
      rintro rfl
      obtain ⟨t, ht⟩ := ho
      obtain ⟨s, hs⟩ := hr
      omega
    obtain ⟨Q, hQ⟩ := hr
    have hm : 0 < 2 ^ k := Nat.two_pow_pos k
    have hme : Even (2 ^ k) := (Nat.even_pow' hk).2 even_two
    have hQ1 : 1 ≤ Q := by omega
    refine ⟨2 ^ k, teichert_sum_zero (m := 2 ^ k) ?_ hm hme Q ?_⟩
    · have : 2 ^ k * 3 ≤ n + 1 := by rw [hkr, hQ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [hkr, hQ]; ring

end LeanAportes.SignPermanentZero
