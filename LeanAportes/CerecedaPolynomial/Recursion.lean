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

public import LeanAportes.CerecedaPolynomial.FullColour

@[expose] public section

/-! Lemmas 9 and 10 of Bousquet and Heinrich with one full colour, and the recursion on the
number of colours: `N (16 N)^(k - 2)` steps for a palette of `k` colours. -/

open Finset

namespace LeanAportes.CerecedaPolynomial

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}

/-- `H` is an initial segment of `U` for the order `σ`. -/
def Down (σ : V → ℕ) (U H : Finset V) : Prop := ∀ v ∈ H, ∀ u ∈ U, σ u < σ v → u ∈ H

/-- **Lemma 9** of Bousquet and Heinrich, with one full colour: from any colouring, the vertices of
an initial segment `H` are made to satisfy the condition of a full colour, one vertex at a time,
with Lemma 8 applied to the vertices before it. -/
theorem exists_full_aux (hσ : Function.Injective σ) {N k F : ℕ} (ih : IH G σ N k F)
    {U : Finset V} {L : V → Finset ℕ} {K : Finset ℕ} (hN : #U ≤ N) (hF : Feas G σ U L)
    (hK : ∀ v ∈ U, L v ⊆ K) (hk : #K ≤ k + 1) (α : V → ℕ) (hα : Valid G U L α) :
    ∀ m, ∀ H : Finset V, #H = m → H ⊆ U → Down σ U H →
      ∃ β c, Reach G U L (m * (F + 3 * N)) α β ∧ (∀ w ∉ H, β w = α w) ∧ (H.Nonempty → c ∈ K) ∧
        ∀ v ∈ H, β v = c ∨ (∃ w ∈ outN G σ U v, β w = c) ∨ c ∉ L v := by
  intro m
  induction m with
  | zero =>
    intro H hH _ _
    rw [card_eq_zero] at hH; subst hH
    exact ⟨α, 0, by simpa using Reach.refl (G := G) (U := U) (L := L) 0 α hα, fun _ _ => rfl,
      by simp, by simp⟩
  | succ m ihm =>
    intro H hH hHU hHd
    obtain ⟨x, hx, hxmax⟩ := exists_max_image H σ (card_pos.1 (by omega))
    obtain ⟨H', hH'⟩ : ∃ H', H' = H.erase x := ⟨_, rfl⟩
    have hmH' : ∀ v, v ∈ H' ↔ v ≠ x ∧ v ∈ H := fun v => by rw [hH', mem_erase]
    have hH'H : H' ⊆ H := fun v hv => ((hmH' v).1 hv).2
    have hxH' : x ∉ H' := fun h => ((hmH' x).1 h).1 rfl
    have hH'U : H' ⊆ U := hH'H.trans hHU
    have hH'd : Down σ U H' := by
      intro v hv u hu hlt
      refine (hmH' u).2 ⟨?_, hHd v (hH'H hv) u hu hlt⟩
      rintro rfl
      have := hxmax v (hH'H hv); omega
    have hcard : #H' = m := by rw [hH', card_erase_of_mem hx]; omega
    obtain ⟨β', c, hR', hag', hc, hfull'⟩ := ihm H' hcard hH'U hH'd
    have hβ' : Valid G U L β' := hR'.valid_right
    have hxU := hHU hx
    have hc'K : β' x ∈ K := hK x hxU (hβ'.1 x hxU)
    have hagH : ∀ w ∉ H, β' w = α w := fun w hw => hag' w (fun h => hw (hH'H h))
    rcases H'.eq_empty_or_nonempty with hne | hne
    · refine ⟨β', β' x, hR'.mono (Nat.mul_le_mul_right _ (Nat.le_succ m)), hagH,
        fun _ => hc'K, fun v hv => ?_⟩
      have : v = x := by
        by_contra hvx
        have : v ∈ H' := (hmH' v).2 ⟨hvx, hv⟩
        rw [hne] at this; simp at this
      left; rw [this]
    have hcK := hc hne
    let L' : V → Finset ℕ := fun v => L v \ ((U \ H').filter (G.Adj v)).image β'
    have hout : ∀ v ∈ H', ∀ u ∈ U, u ∉ H' → G.Adj v u → σ v < σ u := by
      intro v hv u hu huH hadj
      rcases lt_trichotomy (σ u) (σ v) with h | h | h
      · exact absurd (hH'd v hv u hu h) huH
      · exact absurd (hσ h).symm hadj.ne
      · exact h
    have hsplit : ∀ v ∈ H',
        #(outN G σ U v) = #(outN G σ H' v) + #((U \ H').filter (G.Adj v)) := by
      intro v hv
      rw [← card_union_of_disjoint]
      · congr 1
        ext u
        simp only [mem_union, mem_outN, mem_filter, mem_sdiff]
        constructor
        · rintro ⟨hu, hadj, hlt⟩
          by_cases huH : u ∈ H'
          · exact Or.inl ⟨huH, hadj, hlt⟩
          · exact Or.inr ⟨⟨hu, huH⟩, hadj⟩
        · rintro (⟨huH, hadj, hlt⟩ | ⟨⟨hu, huH⟩, hadj⟩)
          · exact ⟨hH'U huH, hadj, hlt⟩
          · exact ⟨hu, hadj, hout v hv u hu huH hadj⟩
      · rw [disjoint_left]
        intro u hu1 hu2
        exact (mem_sdiff.1 (mem_filter.1 hu2).1).2 (mem_outN.1 hu1).1
    have hF' : Feas G σ H' L' := by
      intro v hv
      have h1 := le_card_sdiff (((U \ H').filter (G.Adj v)).image β') (L v)
      have h2 := card_image_le (s := (U \ H').filter (G.Adj v)) (f := β')
      have h3 := hF v (hH'U hv)
      have h4 := hsplit v hv
      show #(outN G σ H' v) + 2 ≤ #(L v \ ((U \ H').filter (G.Adj v)).image β')
      omega
    have hβ'H : Valid G H' L' β' := by
      refine ⟨fun v hv => mem_sdiff.2 ⟨hβ'.1 v (hH'U hv), ?_⟩,
        fun u hu v hv huv => hβ'.2 u (hH'U hu) v (hH'U hv) huv⟩
      rw [mem_image]
      rintro ⟨u, hu, hue⟩
      obtain ⟨hu1, hadj⟩ := mem_filter.1 hu
      exact hβ'.2 v (hH'U hv) u (mem_sdiff.1 hu1).1 hadj hue.symm
    have hfullH : Full G σ H' L' β' c := by
      intro v hv
      rcases hfull' v hv with h | ⟨w, hw, hwc⟩ | h
      · exact Or.inl h
      · by_cases hwH : w ∈ H'
        · exact Or.inr (Or.inl ⟨w, mem_outN.2 ⟨hwH, (mem_outN.1 hw).2⟩, hwc⟩)
        · refine Or.inr (Or.inr fun hcL => (mem_sdiff.1 hcL).2 (mem_image.2 ⟨w, ?_, hwc⟩))
          exact mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_outN.1 hw).1, hwH⟩, (mem_outN.1 hw).2.1⟩
      · exact Or.inr (Or.inr fun hcL => h (mem_sdiff.1 hcL).1)
    obtain ⟨α', hfa, hagα, hRα⟩ := reach_full hσ ih ((card_le_card hH'U).trans hN) hF'
      (fun v hv => sdiff_subset.trans (hK v (hH'U hv))) hk hcK hfullH hβ'H (β' x)
    have hRα' : Reach G U L (F + 3 * N) β' α' := by
      refine Reach.lift hH'U (fun v _ => sdiff_subset) ?_ hβ' hRα (fun _ _ => rfl)
      intro v _ u hu huH hadj hmem
      exact (mem_sdiff.1 hmem).2
        (mem_image.2 ⟨u, mem_filter.2 ⟨mem_sdiff.2 ⟨hu, huH⟩, hadj⟩, rfl⟩)
    refine ⟨α', β' x, ?_, ?_, fun _ => hc'K, ?_⟩
    · exact (hR'.trans hRα').mono (le_of_eq (by ring))
    · intro w hw
      rw [hagα w (fun h => hw (hH'H h)), hagH w hw]
    · intro v hv
      by_cases hvx : v = x
      · rw [hvx]; left; exact hagα x hxH'
      · have hvH' : v ∈ H' := (hmH' v).2 ⟨hvx, hv⟩
        rcases hfa v hvH' with h | ⟨w, hw, hwc⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨w, outN_mono hH'U v hw, hwc⟩)
        · by_cases hcL : β' x ∈ L v
          · have hmem : β' x ∈ ((U \ H').filter (G.Adj v)).image β' := by
              by_contra hn; exact h (mem_sdiff.2 ⟨hcL, hn⟩)
            obtain ⟨u, hu, hue⟩ := mem_image.1 hmem
            obtain ⟨hu1, hadj⟩ := mem_filter.1 hu
            obtain ⟨huU, huH⟩ := mem_sdiff.1 hu1
            refine Or.inr (Or.inl ⟨u, mem_outN.2 ⟨huU, hadj, hout v hvH' u huU huH hadj⟩, ?_⟩)
            rw [hagα u huH, hue]
          · exact Or.inr (Or.inr hcL)

/-- **Lemma 10** of Bousquet and Heinrich, with one full colour: the recursion on the number of
colours. -/
theorem step (hσ : Function.Injective σ) {N k F : ℕ} (ih : IH G σ N k F) :
    IH G σ N (k + 1) ((2 * N + 3) * F + 6 * N ^ 2 + 5 * N) := by
  intro U L K hN hF hK hk α β hα hβ hag
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst hU
    have : α = β := funext fun w => hag w (notMem_empty w)
    subst this
    exact Reach.refl _ _ hα
  have hdown : Down σ U U := fun _ _ _ hu _ => hu
  obtain ⟨α', c, hRa, haga, hca, hfa'⟩ :=
    exists_full_aux hσ ih hN hF hK hk α hα #U U rfl subset_rfl hdown
  obtain ⟨β', cb, hRb, hagb, hcb, hfb'⟩ :=
    exists_full_aux hσ ih hN hF hK hk β hβ #U U rfl subset_rfl hdown
  have hα' : Valid G U L α' := hRa.valid_right
  have hβ' : Valid G U L β' := hRb.valid_right
  obtain ⟨β'', hfb'', hagb'', hRb'⟩ := reach_full hσ ih hN hF hK hk (hcb hU) hfb' hβ' c
  have hβ'' : Valid G U L β'' := hRb'.valid_right
  obtain ⟨γ, hγout, hγ, hγc, -⟩ := exists_greedy hσ L c c α U hF
  have h1 := reach_avoid ih hN hF hK hk (hca hU) hfa' hα' hγ hγc
    (fun w hw => by rw [haga w hw, hγout w hw])
  have h2 := reach_avoid ih hN hF hK hk (hca hU) hfb'' hβ'' hγ hγc
    (fun w hw => by rw [hagb'' w hw, hagb w hw, hγout w hw, hag w hw])
  have hR := (((hRa.trans h1).trans h2.symm).trans hRb'.symm).trans hRb.symm
  refine hR.mono ?_
  have h3 : #U * (F + 3 * N) ≤ N * (F + 3 * N) := Nat.mul_le_mul_right _ hN
  nlinarith [h3]

/-- The base case: with at most two colours in all, the graph induced on `U` has no edges. -/
theorem baseIH (hσ : Function.Injective σ) (N : ℕ) {k : ℕ} (hk : k ≤ 2) :
    IH G σ N k (N * (16 * N) ^ (k - 2)) := by
  intro U L K hN hF hK hkK α β hα hβ hag
  have h1 : #(U.biUnion L) ≤ 2 := (card_le_card (biUnion_subset.2 hK)).trans (by omega)
  refine (base hσ hF h1 hα hβ hag).mono ?_
  rw [show k - 2 = 0 by omega, pow_zero, mul_one]
  exact hN

/-- **Theorem 6** of Bousquet and Heinrich, last point, with explicit constant: for a `1`-feasible
list assignment with a palette of `k` colours, any two list colourings of at most `N` vertices are
joined by at most `N (16 N)^(k - 2)` recolouring steps. -/
theorem main (hσ : Function.Injective σ) (N : ℕ) :
    ∀ k, IH G σ N k (N * (16 * N) ^ (k - 2)) := by
  intro k
  induction k with
  | zero => exact baseIH hσ N (by omega)
  | succ k ihk =>
    by_cases hk2 : k + 1 ≤ 2
    · exact baseIH hσ N hk2
    · have hs := step hσ ihk
      intro U L K hN hF hK hkK α β hα hβ hag
      refine (hs U L K hN hF hK hkK α β hα hβ hag).mono ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [show j + 2 + 1 - 2 = j + 1 by omega, show j + 2 - 2 = j by omega, pow_succ (16 * N) j]
      rcases Nat.eq_zero_or_pos N with h0 | hN1
      · subst h0; simp
      · set P := (16 * N) ^ j
        have hP : 0 < P := Nat.one_le_pow _ _ (by omega)
        have e1 : N * P ≤ N * (N * P) := Nat.le_mul_of_pos_left _ hN1
        have e2 : N * N ≤ N * (N * P) := by rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hP
        have e4 : N ≤ N * (N * P) := (Nat.le_mul_of_pos_left _ hN1).trans e2
        have expand : (2 * N + 3) * (N * P) + 6 * N ^ 2 + 5 * N =
            2 * (N * (N * P)) + 3 * (N * P) + 6 * (N * N) + 5 * N := by ring
        have rhs : N * (P * (16 * N)) = 16 * (N * (N * P)) := by ring
        rw [expand, rhs]; linarith

end LeanAportes.CerecedaPolynomial
