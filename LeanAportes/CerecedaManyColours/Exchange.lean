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

public import LeanAportes.CerecedaManyColours.SetGreedy

@[expose] public section

/-! Deleting a full set of `a` colours with Lemma 7, and Lemma 8 of Bousquet and Heinrich: a full set
`S` is exchanged for any other set `S'` of at most `a` colours in `(4a + 2) n` steps.

* N. Bousquet and M. Heinrich, *A polynomial version of Cereceda's conjecture*,
  arXiv:1903.05619 (2019). -/

open Finset

namespace LeanAportes.CerecedaManyColours

open LeanAportes.CerecedaPolynomial

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}

/-- If the set `S` of `a` colours is full for `α`, then `α` reaches any colouring `γ` that avoids
`S`: delete the vertices coloured in `S` and the colours of `S`, recolour the rest by Lemma 7,
and recolour the deleted vertices last. -/
theorem reach_avoidS (hσ : Function.Injective σ) {a : ℕ} {U : Finset V} {L : V → Finset ℕ}
    {K S : Finset ℕ} (hF : FeasA G σ a U L) (hK : ∀ v ∈ U, L v ⊆ K) (hk : #K ≤ 3 * a)
    (hSK : S ⊆ K) (hS : #S = a) {α γ : V → ℕ} (hfull : FullS G σ U L α S)
    (hα : Valid G U L α) (hγ : Valid G U L γ) (hγS : ∀ v ∈ U, γ v ∉ S)
    (hag : ∀ w ∉ U, α w = γ w) : Reach G U L (2 * a * #U + #U) α γ := by
  set W := U.filter (fun v => α v ∉ S) with hW
  let LW : V → Finset ℕ := fun v => L v \ S
  have hWU : W ⊆ U := filter_subset _ _
  have hmemW : ∀ v, v ∈ W ↔ v ∈ U ∧ α v ∉ S := fun v => mem_filter
  have hnotW : ∀ u ∈ U, u ∉ W → α u ∈ S := fun u hu huW => by
    by_contra h; exact huW ((hmemW u).2 ⟨hu, h⟩)
  have hFW : FeasA G σ a W LW := by
    intro v hv
    obtain ⟨hvU, hvS⟩ := (hmemW v).1 hv
    have hsub : L v ∩ S ⊆ ((outN G σ U v).filter (· ∉ W)).image α := by
      intro c hc
      obtain ⟨hcL, hcS⟩ := mem_inter.1 hc
      rcases hfull v hvU c hcS with h | ⟨w, hw, hwc⟩ | h
      · exact absurd h hvS
      · refine mem_image.2 ⟨w, mem_filter.2 ⟨hw, fun hwW => ?_⟩, hwc⟩
        exact ((hmemW w).1 hwW).2 (hwc ▸ hcS)
      · exact absurd hcL h
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := (outN G σ U v).filter (· ∉ W)) (f := α)
    have h3 : #(outN G σ W v) ≤ #((outN G σ U v).filter (· ∈ W)) := by
      refine card_le_card fun x hx => mem_filter.2 ⟨outN_mono hWU v hx, (mem_outN.1 hx).1⟩
    have h4 := card_filter_add_card_filter_not (s := outN G σ U v) (p := (· ∈ W))
    have h5 := card_sdiff_add_card_inter (L v) S
    have h6 := hF v hvU
    show #(outN G σ W v) + a + 1 ≤ #(L v \ S)
    omega
  have hKW : ∀ v ∈ W, #(LW v) ≤ 2 * a := by
    intro v hv
    have h1 : LW v ⊆ K \ S := sdiff_subset_sdiff (hK v (hWU hv)) subset_rfl
    have h2 := card_le_card h1
    rw [card_sdiff_of_subset hSK] at h2
    omega
  let δ : V → ℕ := fun w => if w ∈ W then γ w else α w
  have hαW : Valid G W LW α := ⟨fun v hv => mem_sdiff.2 ⟨hα.1 v (hWU hv), ((hmemW v).1 hv).2⟩,
    fun u hu v hv huv => hα.2 u (hWU hu) v (hWU hv) huv⟩
  have hδW : Valid G W LW δ := by
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · simp only [δ, hv, ite_true]
      exact mem_sdiff.2 ⟨hγ.1 v (hWU hv), hγS v (hWU hv)⟩
    · simp only [δ, hu, hv, ite_true]
      exact hγ.2 u (hWU hu) v (hWU hv) huv
  have h1 : Reach G W LW (2 * a * #W) α δ :=
    lemma7_reach hσ hFW hKW hαW hδW (fun w hw => by simp [δ, hw])
  have h1' : Reach G U L (2 * a * #W) α δ := by
    refine Reach.lift hWU (fun v _ => sdiff_subset) ?_ hα h1 (fun _ _ => rfl)
    intro v _ u hu huW _ hmem
    exact (mem_sdiff.1 hmem).2 (hnotW u hu huW)
  have h2 : Reach G U L #(U \ W) δ γ := by
    refine Reach.batch sdiff_subset (fun w hw => ?_) (fun Y hY => ?_)
    · by_cases hwW : w ∈ W
      · simp [δ, hwW]
      · have : w ∉ U := fun hwU => hw (mem_sdiff.2 ⟨hwU, hwW⟩)
        simp only [δ, hwW, ite_false]; exact hag w this
    · have key : ∀ w ∈ U, (if w ∈ Y then γ w else δ w) = γ w ∨
          ((if w ∈ Y then γ w else δ w) = α w ∧ α w ∈ S) := by
        intro w hw
        by_cases hwY : w ∈ Y
        · simp [hwY]
        · by_cases hwW : w ∈ W
          · simp [hwY, δ, hwW]
          · right
            simp only [hwY, ite_false, δ, hwW, true_and]
            exact hnotW w hw hwW
      refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
      · show (if v ∈ Y then γ v else δ v) ∈ L v
        rcases key v hv with h | ⟨h, _⟩ <;> rw [h]
        · exact hγ.1 v hv
        · exact hα.1 v hv
      · show (if u ∈ Y then γ u else δ u) ≠ (if v ∈ Y then γ v else δ v)
        rcases key u hu with h | ⟨h, hc1⟩ <;> rcases key v hv with h' | ⟨h', hc2⟩ <;> rw [h, h']
        · exact hγ.2 u hu v hv huv
        · exact fun e => hγS u hu (e ▸ hc2)
        · exact fun e => hγS v hv (e ▸ hc1)
        · exact hα.2 u hu v hv huv
  refine (h1'.trans h2).mono ?_
  have := card_le_card hWU
  have := card_le_card (sdiff_subset (s := U) (t := W))
  have : 2 * a * #W ≤ 2 * a * #U := Nat.mul_le_mul_left _ (card_le_card hWU)
  omega

/-- **Lemma 8** of Bousquet and Heinrich: from a colouring with a full set `S` of `a` colours,
reach a colouring for which a prescribed set `S'` of at most `a` colours is full. -/
theorem lemma8 (hσ : Function.Injective σ) {a : ℕ} {U : Finset V} {L : V → Finset ℕ}
    {K S : Finset ℕ} (hF : FeasA G σ a U L) (hK : ∀ v ∈ U, L v ⊆ K) (hk : #K ≤ 3 * a)
    (hSK : S ⊆ K) (hS : #S = a) {α : V → ℕ} (hfull : FullS G σ U L α S)
    (hα : Valid G U L α) (S' : Finset ℕ) (hS' : #S' ≤ a) :
    ∃ α', FullS G σ U L α' S' ∧ (∀ w ∉ U, α' w = α w) ∧
      Reach G U L ((4 * a + 2) * #U) α α' := by
  obtain ⟨γ, hγout, hγ, hγS, hγp⟩ := exists_greedyS hσ L S S' hS.le α U hF
  have h1 := reach_avoidS hσ hF hK hk hSK hS hfull hα hγ hγS (fun w hw => (hγout w hw).symm)
  obtain ⟨X, hX⟩ : ∃ X, X = U.filter (fun v => γ v ∈ S') := ⟨_, rfl⟩
  have hmX : ∀ v, v ∈ X ↔ v ∈ U ∧ γ v ∈ S' := fun v => by rw [hX, mem_filter]
  have hXU : X ⊆ U := fun v hv => ((hmX v).1 hv).1
  let LK : V → Finset ℕ := fun v => L v ∩ (S ∪ S')
  have hFK : FeasA G σ a X LK := by
    intro v hv
    obtain ⟨hvU, hvS'⟩ := (hmX v).1 hv
    have hsub : L v \ (S ∪ S') ⊆ ((outN G σ U v).filter (· ∉ X)).image γ := by
      intro c hc
      obtain ⟨hcL, hcSS⟩ := mem_sdiff.1 hc
      simp only [mem_union, not_or] at hcSS
      obtain ⟨w, hw, hwc⟩ := hγp v hvU hvS' c hcL hcSS.1 hcSS.2
      refine mem_image.2 ⟨w, mem_filter.2 ⟨hw, fun hwX => ?_⟩, hwc⟩
      exact hcSS.2 (hwc ▸ ((hmX w).1 hwX).2)
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := (outN G σ U v).filter (· ∉ X)) (f := γ)
    have h3 : #(outN G σ X v) ≤ #((outN G σ U v).filter (· ∈ X)) := by
      refine card_le_card fun x hx => mem_filter.2 ⟨outN_mono hXU v hx, (mem_outN.1 hx).1⟩
    have h4 := card_filter_add_card_filter_not (s := outN G σ U v) (p := (· ∈ X))
    have h5 := card_sdiff_add_card_inter (L v) (S ∪ S')
    have h6 := hF v hvU
    show #(outN G σ X v) + a + 1 ≤ #(L v ∩ (S ∪ S'))
    omega
  have hKK : ∀ v ∈ X, #(LK v) ≤ 2 * a := by
    intro v _
    show #(L v ∩ (S ∪ S')) ≤ 2 * a
    have := card_le_card (inter_subset_right (s₁ := L v) (s₂ := S ∪ S'))
    have := card_union_le S S'
    omega
  obtain ⟨ρ, hρout, hρ, hρS', -⟩ := exists_greedyS hσ LK S' ∅ hS' γ X hFK
  have hγX : Valid G X LK γ := ⟨fun v hv => mem_inter.2 ⟨hγ.1 v (hXU hv),
      mem_union_right _ ((hmX v).1 hv).2⟩,
    fun u hu v hv huv => hγ.2 u (hXU hu) v (hXU hv) huv⟩
  have h2 : Reach G X LK (2 * a * #X) γ ρ :=
    lemma7_reach hσ hFK hKK hγX hρ (fun w hw => (hρout w hw).symm)
  have h2' : Reach G U L (2 * a * #X) γ ρ := by
    refine Reach.lift hXU (fun v _ => inter_subset_left) ?_ hγ h2 (fun _ _ => rfl)
    intro v _ u hu huX _ hmem
    obtain ⟨-, hSS⟩ := mem_inter.1 hmem
    rcases mem_union.1 hSS with h | h
    · exact hγS u hu h
    · exact huX ((hmX u).2 ⟨hu, h⟩)
  have hρU : Valid G U L ρ := h2'.valid_right
  have hρS'U : ∀ v ∈ U, ρ v ∉ S' := by
    intro v hv
    by_cases hvX : v ∈ X
    · exact hρS' v hvX
    · rw [hρout v hvX]; exact fun h => hvX ((hmX v).2 ⟨hv, h⟩)
  obtain ⟨τ, hτfull, hτout, h3⟩ := reach_sweepS hσ S' hρU hρS'U
  have hR := (h1.trans h2').trans h3
  refine ⟨τ, hτfull, fun w hw => (hR.agree w hw).symm, hR.mono ?_⟩
  have : 2 * a * #X ≤ 2 * a * #U := Nat.mul_le_mul_left _ (card_le_card hXU)
  nlinarith

end LeanAportes.CerecedaManyColours
