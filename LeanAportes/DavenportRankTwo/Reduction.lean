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

public import LeanAportes.DavenportRankTwo.ChevalleyWarning

@[expose] public section

/-! The cyclic bound `D(G) ≤ |G|` by partial sums, and the passage from `ℤ/(pM)` to `ℤ/M` for
multiples of `p`. -/

open Finset

namespace LeanAportes.DavenportRankTwo

/-- A family of at least `|G|` terms in a finite group has a nonempty zero-sum subfamily
(partial sums and the pigeonhole principle). -/
theorem exists_zero_sum_of_card_le {ι G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq ι]
    (s : Finset ι) (a : ι → G) (h : Fintype.card G ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  classical
  let e : Fin #s ≃ s := s.equivFin.symm
  let P : ℕ → Finset ι := fun j => (univ.filter (fun k : Fin #s => k.val < j)).image (fun k => (e k).1)
  have hinj : Function.Injective (fun k : Fin #s => (e k).1) :=
    fun k k' hk => e.injective (Subtype.ext hk)
  have hmono : ∀ j j', j ≤ j' → P j ⊆ P j' := by
    intro j j' hjj' x hx
    simp only [P, mem_image, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, by omega, rfl⟩
  have hmaps : ∀ j ∈ range (Fintype.card G + 1), (fun j => ∑ i ∈ P j, a i) j ∈ (univ : Finset G) :=
    fun _ _ => mem_univ _
  obtain ⟨j, hj, j', hj', hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  simp only [mem_range] at hj hj'
  have key : ∀ j j', j < j' → j' ≤ #s → (∑ i ∈ P j, a i) = (∑ i ∈ P j', a i) →
      ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
    intro j j' hlt hle heq
    refine ⟨P j' \ P j, ?_, ?_, ?_⟩
    · intro x hx
      simp only [P, mem_sdiff, mem_image, mem_filter, mem_univ, true_and] at hx
      obtain ⟨⟨k, _, rfl⟩, _⟩ := hx
      exact (e k).2
    · refine ⟨(e ⟨j, by omega⟩).1, mem_sdiff.2 ⟨?_, ?_⟩⟩
      · simp only [P, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨⟨j, by omega⟩, hlt, rfl⟩
      · simp only [P, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro k hk hk'
        have := hinj hk'
        rw [this] at hk
        simp at hk
    · rw [sum_sdiff_eq_sub (hmono _ _ hlt.le), heq, sub_self]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key j j' hlt (by omega) heq
  · exact key j' j hlt (by omega) heq.symm

/-- The reduction of `ℤ/N` modulo a divisor `p` of `N` kills exactly the multiples of `p`. -/
theorem dvd_val_of_cast_eq_zero {p N : ℕ} [NeZero N] (hpN : p ∣ N) (x : ZMod N)
    (hx : (ZMod.castHom hpN (ZMod p)) x = 0) : p ∣ x.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hx
  exact (ZMod.natCast_eq_zero_iff _ _).1 hx

/-- If every term of a family in `ℤ/N`, with `N = pM`, is a multiple of `p` and the quotients by
`p` sum to zero in `ℤ/M`, the family sums to zero. -/
theorem sum_eq_zero_of_div {κ : Type*} {p M N : ℕ} [NeZero N] (hN : p * M = N) (T : Finset κ)
    (y : κ → ZMod N) (hy : ∀ j ∈ T, p ∣ (y j).val)
    (h : ∑ j ∈ T, (((y j).val / p : ℕ) : ZMod M) = 0) : ∑ j ∈ T, y j = 0 := by
  have h1 : ∑ j ∈ T, y j = ((p * ∑ j ∈ T, (y j).val / p : ℕ) : ZMod N) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.mul_div_cancel' (hy j hj), ZMod.natCast_zmod_val]
  rw [h1, ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at h
  have h2 := Nat.mul_dvd_mul_left p h
  rw [hN] at h2
  exact h2

end LeanAportes.DavenportRankTwo
