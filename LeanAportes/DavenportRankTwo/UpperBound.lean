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

public import LeanAportes.DavenportRankTwo.Reduction

@[expose] public section

/-! Olson's upper bound `D(ℤ/n₁ ⊕ ℤ/n₂) ≤ n₁ + n₂ - 1` for `n₁ ∣ n₂`, by induction on the prime
factors of `n₁`. -/

open Finset

namespace LeanAportes.DavenportRankTwo

private theorem arith3 {a b c d e p : ℕ} (h1 : e ≤ c) (h2 : c + 3 * p ≤ b) (h3 : b - 1 ≤ a)
    (h4 : a - e ≤ d) : 3 * p - 2 ≤ d := by omega

private theorem arith2 {a b c d e p : ℕ} (h1 : e ≤ c) (h2 : c + 2 * p = b) (h3 : b - 1 ≤ a)
    (h4 : a - e ≤ d) : 2 * p - 1 ≤ d := by omega

/-- From `Bp - 1` terms, `B - 1` disjoint nonempty blocks whose sums lie in the kernel of a map to
`ℤ/p ⊕ ℤ/p`: `B - 2` short blocks (at most `p` terms each, from `η(ℤ/p ⊕ ℤ/p) ≤ 3p - 2`), then one
more from `D(ℤ/p ⊕ ℤ/p) ≤ 2p - 1`. -/
theorem exists_blocks {ι G : Type*} [AddCommGroup G] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (φ : G →+ ZMod p × ZMod p) (a : ι → G) (s : Finset ι) (B : ℕ) (hB : 2 ≤ B)
    (hs : B * p - 1 ≤ #s) :
    ∃ 𝒜 : Finset (Finset ι), #𝒜 = B - 1 ∧ (𝒜 : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ t ∈ 𝒜, t ⊆ s ∧ t.Nonempty ∧ φ (∑ i ∈ t, a i) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have short : ∀ j, j ≤ B - 2 → ∃ 𝒜 : Finset (Finset ι), #𝒜 = j ∧
      (𝒜 : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ t ∈ 𝒜, t ⊆ s ∧ t.Nonempty ∧ #t ≤ p ∧ φ (∑ i ∈ t, a i) = 0 := by
    intro j hj
    induction j with
    | zero => exact ⟨∅, by simp⟩
    | succ j ih =>
      obtain ⟨𝒜, hcard, hdisj, h𝒜⟩ := ih (by omega)
      have hU : #(𝒜.biUnion id) ≤ j * p := by
        calc #(𝒜.biUnion id) ≤ ∑ t ∈ 𝒜, #t := card_biUnion_le
          _ ≤ #𝒜 * p := by
            have := sum_le_card_nsmul 𝒜 (fun t => #t) p (fun t ht => (h𝒜 t ht).2.2.1)
            simpa using this
          _ = j * p := by rw [hcard]
      have hjB : (j + 3) * p ≤ B * p := Nat.mul_le_mul_right p (by omega)
      have hrem : 3 * p - 2 ≤ #(s \ 𝒜.biUnion id) := by
        rw [add_mul] at hjB
        exact arith3 hU hjB hs (le_card_sdiff (𝒜.biUnion id) s)
      obtain ⟨t₀, ht₀, ht₀n, ht₀c, ht₀s⟩ :=
        exists_short_zero_sum_two (s \ 𝒜.biUnion id) (fun i => φ (a i)) hrem
      have hmem : t₀ ∉ 𝒜 := by
        intro h
        obtain ⟨x, hx⟩ := ht₀n
        have := ht₀ hx
        simp only [mem_sdiff, mem_biUnion, id] at this
        exact this.2 ⟨t₀, h, hx⟩
      refine ⟨𝒜.cons t₀ hmem, by rw [card_cons, hcard], ?_, ?_⟩
      · simp only [cons_eq_insert, coe_insert]
        refine hdisj.insert fun t ht _ => ?_
        exact sdiff_disjoint.mono ht₀ (subset_biUnion_of_mem id ht)
      · simp only [cons_eq_insert, mem_insert, forall_eq_or_imp]
        exact ⟨⟨ht₀.trans sdiff_subset, ht₀n, ht₀c, by rw [map_sum]; exact ht₀s⟩, h𝒜⟩
  obtain ⟨𝒜, hcard, hdisj, h𝒜⟩ := short (B - 2) le_rfl
  have hU : #(𝒜.biUnion id) ≤ (B - 2) * p := by
    calc #(𝒜.biUnion id) ≤ ∑ t ∈ 𝒜, #t := card_biUnion_le
      _ ≤ #𝒜 * p := by
        have := sum_le_card_nsmul 𝒜 (fun t => #t) p (fun t ht => (h𝒜 t ht).2.2.1)
        simpa using this
      _ = (B - 2) * p := by rw [hcard]
  have hjB : (B - 2 + 2) * p = B * p := by congr 1; omega
  have hrem : 2 * p - 1 ≤ #(s \ 𝒜.biUnion id) := by
    rw [add_mul] at hjB
    exact arith2 hU hjB hs (le_card_sdiff (𝒜.biUnion id) s)
  obtain ⟨t₀, ht₀, ht₀n, ht₀s⟩ := exists_zero_sum_two (s \ 𝒜.biUnion id) (fun i => φ (a i)) hrem
  have hmem : t₀ ∉ 𝒜 := by
    intro h
    obtain ⟨x, hx⟩ := ht₀n
    have := ht₀ hx
    simp only [mem_sdiff, mem_biUnion, id] at this
    exact this.2 ⟨t₀, h, hx⟩
  refine ⟨𝒜.cons t₀ hmem, by rw [card_cons, hcard]; omega, ?_, ?_⟩
  · simp only [cons_eq_insert, coe_insert]
    refine hdisj.insert fun t ht _ => ?_
    exact sdiff_disjoint.mono ht₀ (subset_biUnion_of_mem id ht)
  · simp only [cons_eq_insert, mem_insert, forall_eq_or_imp]
    exact ⟨⟨ht₀.trans sdiff_subset, ht₀n, by rw [map_sum]; exact ht₀s⟩,
      fun t ht => ⟨(h𝒜 t ht).1, (h𝒜 t ht).2.1, (h𝒜 t ht).2.2.2⟩⟩

universe u

/-- **Olson's theorem in rank two**, upper bound: if `n₁ ∣ n₂`, every family of at least
`n₁ + n₂ - 1` terms in `ℤ/n₁ ⊕ ℤ/n₂` has a nonempty zero-sum subfamily. -/
theorem upper_bound : ∀ n₁, 1 ≤ n₁ → ∀ n₂, n₁ ∣ n₂ → 1 ≤ n₂ → ∀ {ι : Type u} [DecidableEq ι]
    (a : ι → ZMod n₁ × ZMod n₂) (s : Finset ι), n₁ + n₂ - 1 ≤ #s →
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih =>
  intro hn₁ n₂ hdvd hn₂ ι _ a s hs
  by_cases h1 : n₁ = 1
  · subst h1
    have : NeZero n₂ := ⟨by omega⟩
    exact exists_zero_sum_of_card_le s a (by simp [ZMod.card]; omega)
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := hpn
  obtain ⟨k, rfl⟩ := hdvd
  have hp2 := hp.two_le
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hn₁
    · exact h
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hn₂
    · exact h
  have hmlt : m < p * m := by nlinarith
  have : NeZero (p * m) := ⟨by positivity⟩
  have : NeZero (p * m * k) := ⟨by positivity⟩
  have : NeZero m := ⟨by omega⟩
  have : NeZero (m * k) := ⟨by positivity⟩
  have hd2 : p ∣ p * m * k := Dvd.intro (m * k) (by ring)
  let φ : ZMod (p * m) × ZMod (p * m * k) →+ ZMod p × ZMod p :=
    AddMonoidHom.prodMap (ZMod.castHom (dvd_mul_right p m) (ZMod p)).toAddMonoidHom
      (ZMod.castHom hd2 (ZMod p)).toAddMonoidHom
  obtain ⟨B, hB⟩ : ∃ B, B = m + m * k := ⟨_, rfl⟩
  have hB2 : 2 ≤ B := by nlinarith
  have hsB : B * p - 1 ≤ #s := by
    have : p * m + p * m * k = B * p := by rw [hB]; ring
    omega
  obtain ⟨𝒜, hcard, hdisj, h𝒜⟩ := exists_blocks φ a s B hB2 hsB
  let ψ : Finset ι → ZMod m × ZMod (m * k) := fun t =>
    ((((∑ i ∈ t, a i).1.val / p : ℕ) : ZMod m), (((∑ i ∈ t, a i).2.val / p : ℕ) : ZMod (m * k)))
  obtain ⟨ℬ, hℬ𝒜, hℬn, hℬ⟩ :=
    ih m hmlt hm (m * k) (dvd_mul_right m k) (by nlinarith) ψ 𝒜 (by rw [hcard]; omega)
  have hker : ∀ t ∈ ℬ, φ (∑ i ∈ t, a i) = 0 := fun t ht => (h𝒜 t (hℬ𝒜 ht)).2.2
  refine ⟨ℬ.biUnion id, ?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_biUnion, id] at hx
    obtain ⟨t, ht, hx⟩ := hx
    exact (h𝒜 t (hℬ𝒜 ht)).1 hx
  · obtain ⟨t, ht⟩ := hℬn
    obtain ⟨x, hx⟩ := (h𝒜 t (hℬ𝒜 ht)).2.1
    exact ⟨x, mem_biUnion.2 ⟨t, ht, hx⟩⟩
  · rw [sum_biUnion (hdisj.subset hℬ𝒜)]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      refine sum_eq_zero_of_div (p := p) (M := m) rfl ℬ (fun t => (∑ i ∈ t, a i).1) ?_ ?_
      · intro t ht
        exact dvd_val_of_cast_eq_zero (dvd_mul_right p m) _ (congrArg Prod.fst (hker t ht))
      · have := congrArg Prod.fst hℬ
        rw [Prod.fst_sum] at this
        exact this
    · rw [Prod.snd_sum]
      refine sum_eq_zero_of_div (p := p) (M := m * k) (by ring) ℬ (fun t => (∑ i ∈ t, a i).2) ?_ ?_
      · intro t ht
        exact dvd_val_of_cast_eq_zero hd2 _ (congrArg Prod.snd (hker t ht))
      · have := congrArg Prod.snd hℬ
        rw [Prod.snd_sum] at this
        exact this

end LeanAportes.DavenportRankTwo
