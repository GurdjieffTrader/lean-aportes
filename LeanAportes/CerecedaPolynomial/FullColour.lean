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

public import LeanAportes.CerecedaPolynomial.Greedy

@[expose] public section

/-! Lemma 8 of Bousquet and Heinrich with one full colour: from a colouring with a full colour,
reach any colouring that avoids it, and reach a colouring with any prescribed full colour. -/

open Finset

namespace LeanAportes.CerecedaPolynomial

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}

/-- The induction hypothesis on the number of colours: with a palette of at most `k` colours and at
most `N` vertices, any two list colourings are joined by at most `F` recolouring steps. -/
def IH (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (N k F : ℕ) : Prop :=
  ∀ (U : Finset V) (L : V → Finset ℕ) (K : Finset ℕ), #U ≤ N → Feas G σ U L →
    (∀ v ∈ U, L v ⊆ K) → #K ≤ k → ∀ α β : V → ℕ, Valid G U L α → Valid G U L β →
    (∀ w ∉ U, α w = β w) → Reach G U L F α β

/-- If the colour `c` is full for `α`, then `α` reaches any colouring `γ` that avoids `c`: delete
the vertices of colour `c` and the colour `c` itself, recolour the rest by induction, and recolour
the deleted vertices last. -/
theorem reach_avoid {N k F : ℕ} (ih : IH G σ N k F) {U : Finset V} {L : V → Finset ℕ}
    {K : Finset ℕ} (hN : #U ≤ N) (hF : Feas G σ U L) (hK : ∀ v ∈ U, L v ⊆ K) (hk : #K ≤ k + 1)
    {c : ℕ} (hc : c ∈ K) {α γ : V → ℕ} (hfull : Full G σ U L α c) (hα : Valid G U L α)
    (hγ : Valid G U L γ) (hγc : ∀ v ∈ U, γ v ≠ c) (hag : ∀ w ∉ U, α w = γ w) :
    Reach G U L (F + N) α γ := by
  set W := U.filter (fun v => α v ≠ c) with hW
  let LW : V → Finset ℕ := fun v => (L v).erase c
  have hWU : W ⊆ U := filter_subset _ _
  have hmemW : ∀ v, v ∈ W ↔ v ∈ U ∧ α v ≠ c := fun v => mem_filter
  have hnotW : ∀ u ∈ U, u ∉ W → α u = c := fun u hu huW => by
    by_contra h; exact huW ((hmemW u).2 ⟨hu, h⟩)
  have hFW : Feas G σ W LW := by
    intro v hv
    obtain ⟨hvU, hvc⟩ := (hmemW v).1 hv
    by_cases hcL : c ∈ L v
    · rcases hfull v hvU with h | ⟨w, hw, hwc⟩ | h
      · exact absurd h hvc
      · have hwW : w ∉ W := fun h => ((hmemW w).1 h).2 hwc
        have hsub : outN G σ W v ⊆ (outN G σ U v).erase w := by
          intro x hx
          refine mem_erase.2 ⟨fun h => hwW (h ▸ (mem_outN.1 hx).1), outN_mono hWU v hx⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hw] at h1
        have h2 : #(LW v) = #(L v) - 1 := card_erase_of_mem hcL
        have h3 := hF v hvU
        have h4 : 0 < #(outN G σ U v) := card_pos.2 ⟨w, hw⟩
        omega
      · exact absurd hcL h
    · have h1 : LW v = L v := erase_eq_of_notMem hcL
      have h2 := card_le_card (outN_mono (G := G) (σ := σ) hWU v)
      have h3 := hF v hvU
      rw [h1]; omega
  have hKW : ∀ v ∈ W, LW v ⊆ K.erase c := fun v hv => erase_subset_erase c (hK v (hWU hv))
  have hkW : #(K.erase c) ≤ k := by rw [card_erase_of_mem hc]; omega
  let δ : V → ℕ := fun w => if w ∈ W then γ w else α w
  have hαW : Valid G W LW α := ⟨fun v hv => mem_erase.2 ⟨((hmemW v).1 hv).2, hα.1 v (hWU hv)⟩,
    fun u hu v hv huv => hα.2 u (hWU hu) v (hWU hv) huv⟩
  have hδW : Valid G W LW δ := by
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · simp only [δ, hv, ite_true]
      exact mem_erase.2 ⟨hγc v (hWU hv), hγ.1 v (hWU hv)⟩
    · simp only [δ, hu, hv, ite_true]
      exact hγ.2 u (hWU hu) v (hWU hv) huv
  have h1 : Reach G W LW F α δ := ih W LW (K.erase c) ((card_le_card hWU).trans hN) hFW hKW hkW
    α δ hαW hδW (fun w hw => by simp [δ, hw])
  have h1' : Reach G U L F α δ := by
    refine Reach.lift hWU (fun v _ => erase_subset c (L v)) ?_ hα h1 (fun _ _ => rfl)
    intro v _ u hu huW _
    rw [hnotW u hu huW]
    exact notMem_erase c (L v)
  have h2 : Reach G U L #(U \ W) δ γ := by
    refine Reach.batch sdiff_subset (fun w hw => ?_) (fun Y hY => ?_)
    · by_cases hwW : w ∈ W
      · simp [δ, hwW]
      · have : w ∉ U := fun hwU => hw (mem_sdiff.2 ⟨hwU, hwW⟩)
        simp only [δ, hwW, ite_false]; exact hag w this
    · have key : ∀ w ∈ U, (if w ∈ Y then γ w else δ w) = γ w ∨
          ((if w ∈ Y then γ w else δ w) = α w ∧ α w = c) := by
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
        · rw [hc2]; exact hγc u hu
        · rw [hc1]; exact fun e => hγc v hv e.symm
        · exact hα.2 u hu v hv huv
  have h3 := h1'.trans h2
  exact h3.mono (by have := card_le_card (sdiff_subset (s := U) (t := W)); omega)

/-- **Lemma 8** of Bousquet and Heinrich, with one full colour: if `c` is full for `α`, then `α`
reaches a colouring for which any prescribed colour `c'` is full. -/
theorem reach_full (hσ : Function.Injective σ) {N k F : ℕ} (ih : IH G σ N k F) {U : Finset V}
    {L : V → Finset ℕ} {K : Finset ℕ} (hN : #U ≤ N) (hF : Feas G σ U L) (hK : ∀ v ∈ U, L v ⊆ K)
    (hk : #K ≤ k + 1) {c : ℕ} (hc : c ∈ K) {α : V → ℕ} (hfull : Full G σ U L α c)
    (hα : Valid G U L α) (c' : ℕ) :
    ∃ α', Full G σ U L α' c' ∧ (∀ w ∉ U, α' w = α w) ∧ Reach G U L (F + 3 * N) α α' := by
  by_cases hcc : c' = c
  · subst hcc
    exact ⟨α, hfull, fun _ _ => rfl, Reach.refl _ _ hα⟩
  obtain ⟨γ, hγout, hγ, hγc, hγp⟩ := exists_greedy hσ L c c' α U hF
  have h1 := reach_avoid ih hN hF hK hk hc hfull hα hγ hγc (fun w hw => (hγout w hw).symm)
  have hcK : ∀ v ∈ U, γ v = c' → c ∈ L v := by
    intro v hv hv'
    by_contra hcL
    have hsub : (L v).erase c' ⊆ (outN G σ U v).image γ := by
      intro x hx
      obtain ⟨hxc', hxL⟩ := mem_erase.1 hx
      obtain ⟨w, hw, hwx⟩ := hγp v hv hv' x hxL (fun h => hcL (h ▸ hxL)) hxc'
      exact mem_image.2 ⟨w, hw, hwx⟩
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := outN G σ U v) (f := γ)
    have h3 := hF v hv
    have h4 : c' ∈ L v := hv' ▸ hγ.1 v hv
    rw [card_erase_of_mem h4] at h1
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = U.filter (fun v => γ v = c') := ⟨_, rfl⟩
  have hmX : ∀ v, v ∈ X ↔ v ∈ U ∧ γ v = c' := fun v => by rw [hX, mem_filter]
  have hXU : X ⊆ U := fun v hv => ((hmX v).1 hv).1
  let τ₁ : V → ℕ := fun w => if w ∈ X then c else γ w
  have h2 : Reach G U L #X γ τ₁ := by
    refine Reach.batch hXU (fun w hw => by simp [τ₁, hw]) (fun Y hY => ?_)
    have hτ : ∀ w ∈ Y, τ₁ w = c := fun w hw => by simp [τ₁, hY hw]
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · show (if v ∈ Y then τ₁ v else γ v) ∈ L v
      by_cases hvY : v ∈ Y
      · rw [ite_eq_left hvY, hτ v hvY]; exact hcK v hv ((hmX v).1 (hY hvY)).2
      · rw [ite_eq_right hvY]; exact hγ.1 v hv
    · show (if u ∈ Y then τ₁ u else γ u) ≠ (if v ∈ Y then τ₁ v else γ v)
      by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
      · exfalso
        exact hγ.2 u hu v hv huv
          ((((hmX u).1 (hY huY)).2).trans (((hmX v).1 (hY hvY)).2).symm)
      · rw [ite_eq_left huY, ite_eq_right hvY, hτ u huY]; exact fun e => hγc v hv e.symm
      · rw [ite_eq_right huY, ite_eq_left hvY, hτ v hvY]; exact hγc u hu
      · rw [ite_eq_right huY, ite_eq_right hvY]; exact hγ.2 u hu v hv huv
  have hτ₁ : Valid G U L τ₁ := h2.valid_right
  have hτ₁c' : ∀ v ∈ U, τ₁ v ≠ c' := by
    intro v hv
    by_cases hvX : v ∈ X
    · simp only [τ₁, hvX, ite_true]; exact fun e => hcc e.symm
    · simp only [τ₁, hvX, ite_false]
      exact fun e => hvX ((hmX v).2 ⟨hv, e⟩)
  obtain ⟨Y, hYU, hYL, hYind, hYmax⟩ := exists_sweep (G := G) hσ L c' U
  let τ₂ : V → ℕ := fun w => if w ∈ Y then c' else τ₁ w
  have h3 : Reach G U L #Y τ₁ τ₂ := by
    refine Reach.batch hYU (fun w hw => by simp [τ₂, hw]) (fun Z hZ => ?_)
    have hτ : ∀ w ∈ Z, τ₂ w = c' := fun w hw => by simp [τ₂, hZ hw]
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · show (if v ∈ Z then τ₂ v else τ₁ v) ∈ L v
      by_cases hvZ : v ∈ Z
      · rw [ite_eq_left hvZ, hτ v hvZ]; exact hYL v (hZ hvZ)
      · rw [ite_eq_right hvZ]; exact hτ₁.1 v hv
    · show (if u ∈ Z then τ₂ u else τ₁ u) ≠ (if v ∈ Z then τ₂ v else τ₁ v)
      by_cases huZ : u ∈ Z <;> by_cases hvZ : v ∈ Z
      · exact absurd huv (hYind u (hZ huZ) v (hZ hvZ))
      · rw [ite_eq_left huZ, ite_eq_right hvZ, hτ u huZ]; exact fun e => hτ₁c' v hv e.symm
      · rw [ite_eq_right huZ, ite_eq_left hvZ, hτ v hvZ]; exact hτ₁c' u hu
      · rw [ite_eq_right huZ, ite_eq_right hvZ]; exact hτ₁.2 u hu v hv huv
  have hR := (h1.trans h2).trans h3
  refine ⟨τ₂, fun v hv => ?_, fun w hw => (hR.agree w hw).symm, hR.mono ?_⟩
  · by_cases hvY : v ∈ Y
    · left; simp [τ₂, hvY]
    · by_cases hc'L : c' ∈ L v
      · obtain ⟨w, hw, hwY⟩ := hYmax v hv hvY hc'L
        exact Or.inr (Or.inl ⟨w, hw, by simp [τ₂, hwY]⟩)
      · exact Or.inr (Or.inr hc'L)
  · have := card_le_card hXU
    have := card_le_card hYU
    omega

end LeanAportes.CerecedaPolynomial
