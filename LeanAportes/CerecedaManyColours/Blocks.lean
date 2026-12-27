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

public import LeanAportes.CerecedaManyColours.Exchange
public import LeanAportes.CerecedaPolynomial.Recursion

@[expose] public section

/-! Lemmas 9 and 10 of Bousquet and Heinrich for `a` colours of slack and at most `3a` colours in
all: the vertices are made to agree with a full set a block of `a` vertices at a time, and two
colourings then meet at a colouring that avoids a common full set.

* N. Bousquet and M. Heinrich, *A polynomial version of Cereceda's conjecture*,
  arXiv:1903.05619 (2019). -/

open Finset

namespace LeanAportes.CerecedaManyColours

open LeanAportes.CerecedaPolynomial

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}

/-- The `a` last vertices of `H` for the order `σ`. -/
theorem exists_top (hσ : Function.Injective σ) :
    ∀ a, ∀ H : Finset V, a ≤ #H → ∃ B ⊆ H, #B = a ∧ ∀ b ∈ B, ∀ v ∈ H \ B, σ v < σ b := by
  intro a
  induction a with
  | zero => intro H _; exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ a ih =>
    intro H hH
    obtain ⟨B, hBH, hB, hBtop⟩ := ih H (by omega)
    have hne : (H \ B).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hBH]; omega
    obtain ⟨x, hx, hxmax⟩ := exists_max_image (H \ B) σ hne
    obtain ⟨hxH, hxB⟩ := mem_sdiff.1 hx
    refine ⟨insert x B, insert_subset hxH hBH, by rw [card_insert_of_notMem hxB, hB], ?_⟩
    intro b hb v hv
    obtain ⟨hvH, hvB'⟩ := mem_sdiff.1 hv
    have hvB : v ∉ B := fun h => hvB' (mem_insert_of_mem h)
    have hvx : v ≠ x := fun h => hvB' (h ▸ mem_insert_self x B)
    rcases mem_insert.1 hb with rfl | hb
    · exact lt_of_le_of_ne (hxmax v (mem_sdiff.2 ⟨hvH, hvB⟩)) (fun h => hvx (hσ h))
    · exact hBtop b hb v (mem_sdiff.2 ⟨hvH, hvB⟩)

/-- **Lemma 9** of Bousquet and Heinrich: the vertices of an initial segment `H` are made to
satisfy the condition of a full set of `a` colours, a block of `a` vertices at a time, by Lemma 8
applied to the vertices before the block with the later vertices frozen. -/
theorem lemma9 (hσ : Function.Injective σ) {a : ℕ} (ha : 1 ≤ a) {U : Finset V}
    {L : V → Finset ℕ} {K : Finset ℕ} (hF : FeasA G σ a U L) (hK : ∀ v ∈ U, L v ⊆ K)
    (hk : #K ≤ 3 * a) (haK : a ≤ #K) (α : V → ℕ) (hα : Valid G U L α) :
    ∀ m, ∀ H : Finset V, #H ≤ m → H ⊆ U → Down σ U H →
      ∃ β S, Reach G U L (#H / a * ((4 * a + 2) * #U)) α β ∧ (∀ w ∉ H, β w = α w) ∧
        S ⊆ K ∧ #S = a ∧ ∀ v ∈ H, ∀ c ∈ S, β v ∈ S ∨ (∃ w ∈ outN G σ U v, β w = c) ∨ c ∉ L v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro H hHm hHU hHd
  by_cases hsmall : #H ≤ a
  · have himK : H.image α ⊆ K := fun c hc => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hc
      exact hK v (hHU hv) (hα.1 v (hHU hv))
    obtain ⟨S, hSsup, hSK, hS⟩ :=
      exists_subsuperset_card_eq himK (card_image_le.trans hsmall) haK
    refine ⟨α, S, (Reach.refl 0 α hα).mono (Nat.zero_le _), fun _ _ => rfl, hSK, hS, ?_⟩
    intro v hv c _
    exact Or.inl (hSsup (mem_image_of_mem α hv))
  push Not at hsmall
  obtain ⟨B, hBH, hB, hBtop⟩ := exists_top hσ a H hsmall.le
  obtain ⟨H', hH'⟩ : ∃ H', H' = H \ B := ⟨_, rfl⟩
  have hmH' : ∀ v, v ∈ H' ↔ v ∈ H ∧ v ∉ B := fun v => by rw [hH', mem_sdiff]
  have hH'H : H' ⊆ H := fun v hv => ((hmH' v).1 hv).1
  have hH'U : H' ⊆ U := hH'H.trans hHU
  have hcard : #H' = #H - a := by rw [hH', card_sdiff_of_subset hBH, hB]
  have hH'd : Down σ U H' := by
    intro v hv u hu hlt
    obtain ⟨hvH, hvB⟩ := (hmH' v).1 hv
    refine (hmH' u).2 ⟨hHd v hvH u hu hlt, fun huB => ?_⟩
    have := hBtop u huB v (mem_sdiff.2 ⟨hvH, hvB⟩)
    omega
  obtain ⟨β', S, hR', hag', hSK, hS, hfull'⟩ :=
    ihm #H' (by omega) H' le_rfl hH'U hH'd
  have hβ' : Valid G U L β' := hR'.valid_right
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
  have hF' : FeasA G σ a H' L' := by
    intro v hv
    have h1 := le_card_sdiff (((U \ H').filter (G.Adj v)).image β') (L v)
    have h2 := card_image_le (s := (U \ H').filter (G.Adj v)) (f := β')
    have h3 := hF v (hH'U hv)
    have h4 := hsplit v hv
    show #(outN G σ H' v) + a + 1 ≤ #(L v \ ((U \ H').filter (G.Adj v)).image β')
    omega
  have hβ'H : Valid G H' L' β' := by
    refine ⟨fun v hv => mem_sdiff.2 ⟨hβ'.1 v (hH'U hv), ?_⟩,
      fun u hu v hv huv => hβ'.2 u (hH'U hu) v (hH'U hv) huv⟩
    rw [mem_image]
    rintro ⟨u, hu, hue⟩
    obtain ⟨hu1, hadj⟩ := mem_filter.1 hu
    exact hβ'.2 v (hH'U hv) u (mem_sdiff.1 hu1).1 hadj hue.symm
  have hfullH : FullS G σ H' L' β' S := by
    intro v hv c hc
    rcases hfull' v hv c hc with h | ⟨w, hw, hwc⟩ | h
    · exact Or.inl h
    · by_cases hwH : w ∈ H'
      · exact Or.inr (Or.inl ⟨w, mem_outN.2 ⟨hwH, (mem_outN.1 hw).2⟩, hwc⟩)
      · refine Or.inr (Or.inr fun hcL => (mem_sdiff.1 hcL).2 (mem_image.2 ⟨w, ?_, hwc⟩))
        exact mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_outN.1 hw).1, hwH⟩, (mem_outN.1 hw).2.1⟩
    · exact Or.inr (Or.inr fun hcL => h (mem_sdiff.1 hcL).1)
  have himB : B.image β' ⊆ K := fun c hc => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hc
    exact hK v (hHU (hBH hv)) (hβ'.1 v (hHU (hBH hv)))
  obtain ⟨S', hS'sup, hS'K, hS'⟩ :=
    exists_subsuperset_card_eq himB (card_image_le.trans hB.le) haK
  obtain ⟨α', hfa, hagα, hRα⟩ := lemma8 hσ hF' (fun v hv => sdiff_subset.trans (hK v (hH'U hv)))
    hk hSK hS hfullH hβ'H S' hS'.le
  have hRα' : Reach G U L ((4 * a + 2) * #H') β' α' := by
    refine Reach.lift hH'U (fun v _ => sdiff_subset) ?_ hβ' hRα (fun _ _ => rfl)
    intro v _ u hu huH hadj hmem
    exact (mem_sdiff.1 hmem).2
      (mem_image.2 ⟨u, mem_filter.2 ⟨mem_sdiff.2 ⟨hu, huH⟩, hadj⟩, rfl⟩)
  refine ⟨α', S', ?_, ?_, hS'K, hS', ?_⟩
  · refine (hR'.trans hRα').mono ?_
    have hdiv : #H / a = #H' / a + 1 := by
      rw [hcard, show #H = #H - a + a by omega, Nat.add_div_right _ (by omega)]
      congr 2; omega
    have : (4 * a + 2) * #H' ≤ (4 * a + 2) * #U := Nat.mul_le_mul_left _ (card_le_card hH'U)
    rw [hdiv]
    calc #H' / a * ((4 * a + 2) * #U) + (4 * a + 2) * #H'
        ≤ #H' / a * ((4 * a + 2) * #U) + (4 * a + 2) * #U := by omega
      _ = (#H' / a + 1) * ((4 * a + 2) * #U) := by ring
  · intro w hw
    rw [hagα w (fun h => hw (hH'H h)), hag' w (fun h => hw (hH'H h))]
  · intro v hv c hc
    by_cases hvB : v ∈ B
    · left
      have hvH' : v ∉ H' := fun h => ((hmH' v).1 h).2 hvB
      rw [hagα v hvH']
      exact hS'sup (mem_image_of_mem β' hvB)
    · have hvH' : v ∈ H' := (hmH' v).2 ⟨hv, hvB⟩
      rcases hfa v hvH' c hc with h | ⟨w, hw, hwc⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨w, outN_mono hH'U v hw, hwc⟩)
      · by_cases hcL : c ∈ L v
        · have hmem : c ∈ ((U \ H').filter (G.Adj v)).image β' := by
            by_contra hn; exact h (mem_sdiff.2 ⟨hcL, hn⟩)
          obtain ⟨u, hu, hue⟩ := mem_image.1 hmem
          obtain ⟨hu1, hadj⟩ := mem_filter.1 hu
          obtain ⟨huU, huH⟩ := mem_sdiff.1 hu1
          refine Or.inr (Or.inl ⟨u, mem_outN.2 ⟨huU, hadj, hout v hvH' u huU huH hadj⟩, ?_⟩)
          rw [hagα u huH, hue]
        · exact Or.inr (Or.inr hcL)

/-- **Lemma 10** of Bousquet and Heinrich, one level: with at most `3a` colours in all, two
colourings reach colourings with a common full set of `a` colours, and then a common colouring
that avoids it. -/
theorem lemma10 (hσ : Function.Injective σ) {a : ℕ} (ha : 1 ≤ a) {U : Finset V}
    {L : V → Finset ℕ} {K : Finset ℕ} (hF : FeasA G σ a U L) (hK : ∀ v ∈ U, L v ⊆ K)
    (hk : #K ≤ 3 * a) {α β : V → ℕ} (hα : Valid G U L α) (hβ : Valid G U L β)
    (hag : ∀ w ∉ U, α w = β w) :
    Reach G U L (2 * (#U / a * ((4 * a + 2) * #U)) + (4 * a + 2) * #U +
      2 * (2 * a * #U + #U)) α β := by
  rcases U.eq_empty_or_nonempty with hU | ⟨v₀, hv₀⟩
  · subst hU
    have : α = β := funext fun w => hag w (notMem_empty w)
    subst this
    exact (Reach.refl 0 α hα).mono (Nat.zero_le _)
  have haK : a ≤ #K := by
    have h1 := hF v₀ hv₀
    have h2 := card_le_card (hK v₀ hv₀)
    omega
  have hdown : Down σ U U := fun _ _ _ hu _ => hu
  obtain ⟨α', Sα, hRa, haga, hSαK, hSα, hfa⟩ :=
    lemma9 hσ ha hF hK hk haK α hα #U U le_rfl subset_rfl hdown
  obtain ⟨β', Sβ, hRb, hagb, hSβK, hSβ, hfb⟩ :=
    lemma9 hσ ha hF hK hk haK β hβ #U U le_rfl subset_rfl hdown
  have hα' : Valid G U L α' := hRa.valid_right
  have hβ' : Valid G U L β' := hRb.valid_right
  obtain ⟨β'', hfb'', hagb'', hRb'⟩ := lemma8 hσ hF hK hk hSβK hSβ hfb hβ' Sα hSα.le
  have hβ'' : Valid G U L β'' := hRb'.valid_right
  obtain ⟨γ, hγout, hγ, hγS, -⟩ := exists_greedyS hσ L Sα ∅ hSα.le α U hF
  have h1 := reach_avoidS hσ hF hK hk hSαK hSα hfa hα' hγ hγS
    (fun w hw => by rw [haga w hw, hγout w hw])
  have h2 := reach_avoidS hσ hF hK hk hSαK hSα hfb'' hβ'' hγ hγS
    (fun w hw => by rw [hagb'' w hw, hagb w hw, hγout w hw, hag w hw])
  have hR := (((hRa.trans h1).trans h2.symm).trans hRb'.symm).trans hRb.symm
  refine hR.mono (le_of_eq ?_)
  ring

end LeanAportes.CerecedaManyColours
