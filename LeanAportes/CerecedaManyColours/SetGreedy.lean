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

public import LeanAportes.CerecedaManyColours.LemmaSeven

@[expose] public section

/-! Greedy colourings that avoid a set `S` of colours and use a set `S'` only when forced, and the
sweep that makes a set of colours full (the generalisation to `a` colours of the greedy step of
Bousquet and Heinrich).

* N. Bousquet and M. Heinrich, *A polynomial version of Cereceda's conjecture*,
  arXiv:1903.05619 (2019). -/

open Finset

namespace LeanAportes.CerecedaManyColours

open LeanAportes.CerecedaPolynomial

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}

/-- The set `S` of colours is full for `α`: for every vertex `v` of `U` and every colour `c` of
`S`, either `v` has a colour of `S`, or an out-neighbour of colour `c`, or `c` is not in its
list. -/
def FullS (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (U : Finset V)
    (L : V → Finset ℕ) (α : V → ℕ) (S : Finset ℕ) : Prop :=
  ∀ v ∈ U, ∀ c ∈ S, α v ∈ S ∨ (∃ w ∈ outN G σ U v, α w = c) ∨ c ∉ L v

theorem FeasA.erase {a : ℕ} {U : Finset V} {L : V → Finset ℕ} (h : FeasA G σ a U L) {v : V}
    (hv : v ∈ U) (hmin : ∀ u ∈ U, σ v ≤ σ u) : FeasA G σ a (U.erase v) L := by
  intro u hu
  rw [outN_erase_min hv hmin hu]
  exact h u (mem_of_mem_erase hu)

/-- **Greedy colouring** from the last vertex to the first, avoiding the set `S` of at most `a`
colours and using a colour of `S'` only when every other colour of the list outside `S` is taken
by an out-neighbour. -/
theorem exists_greedyS (hσ : Function.Injective σ) {a : ℕ} (L : V → Finset ℕ) (S S' : Finset ℕ)
    (hS : #S ≤ a) (α₀ : V → ℕ) :
    ∀ U : Finset V, FeasA G σ a U L → ∃ γ : V → ℕ, (∀ w ∉ U, γ w = α₀ w) ∧ Valid G U L γ ∧
      (∀ v ∈ U, γ v ∉ S) ∧
      (∀ v ∈ U, γ v ∈ S' → ∀ c ∈ L v, c ∉ S → c ∉ S' → ∃ w ∈ outN G σ U v, γ w = c) := by
  refine induction_min (σ := σ) ?_ ?_
  · intro _
    exact ⟨α₀, fun _ _ => rfl, ⟨by simp, by simp⟩, by simp, by simp⟩
  intro U v hv hmin ih hF
  obtain ⟨γ', hγ'out, hγ'val, hγ's, hγ'p⟩ := ih (hF.erase hv hmin)
  set A := L v \ (S ∪ (outN G σ U v).image γ') with hA
  have hAcard : 0 < #A := by
    have h1 : #(S ∪ (outN G σ U v).image γ') ≤ a + #(outN G σ U v) :=
      (card_union_le _ _).trans (by have := card_image_le (s := outN G σ U v) (f := γ'); omega)
    have h2 : #(L v) - #(S ∪ (outN G σ U v).image γ') ≤ #A := le_card_sdiff _ _
    have h3 := hF v hv
    omega
  have hex : ∃ c ∈ A, c ∉ S' ∨ ∀ d ∈ A, d ∈ S' := by
    by_cases h : ∃ c ∈ A, c ∉ S'
    · obtain ⟨c, hc, hcs⟩ := h; exact ⟨c, hc, Or.inl hcs⟩
    · push Not at h
      obtain ⟨c, hc⟩ := card_pos.1 hAcard
      exact ⟨c, hc, Or.inr h⟩
  obtain ⟨c, hcA, hcs'⟩ := hex
  have hcA' := mem_sdiff.1 hcA
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hcA'
  obtain ⟨hcL, hcs, hcn⟩ := hcA'
  refine ⟨Function.update γ' v c, fun w hw => ?_, ⟨fun u hu => ?_, fun u hu w hw huw => ?_⟩,
    fun u hu => ?_, fun u hu hus' d hd hds hds' => ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hw hv)]
    exact hγ'out w (fun h => hw (mem_of_mem_erase h))
  · by_cases huv : u = v
    · subst huv; simpa using hcL
    · rw [Function.update_of_ne huv]; exact hγ'val.1 u (mem_erase.2 ⟨huv, hu⟩)
  · by_cases huv : u = v <;> by_cases hwv : w = v
    · subst huv; subst hwv; exact absurd huw G.irrefl
    · subst huv
      rw [Function.update_self, Function.update_of_ne hwv]
      exact fun h => hcn w (mem_outN_of_min hσ hmin hw huw) h.symm
    · subst hwv
      rw [Function.update_self, Function.update_of_ne huv]
      exact fun h => hcn u (mem_outN_of_min hσ hmin hu huw.symm) h
    · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
      exact hγ'val.2 u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) huw
  · by_cases huv : u = v
    · subst huv; simpa using hcs
    · rw [Function.update_of_ne huv]; exact hγ's u (mem_erase.2 ⟨huv, hu⟩)
  · by_cases huv : u = v
    · subst huv
      rw [Function.update_self] at hus'
      have hdA : d ∉ A := by
        intro hdA
        rcases hcs' with h | h
        · exact h hus'
        · exact hds' (h d hdA)
      simp only [hA, mem_sdiff, mem_union, mem_image, not_and, not_not] at hdA
      obtain h | ⟨w, hw, hwd⟩ := hdA hd
      · exact absurd h hds
      · refine ⟨w, hw, ?_⟩
        have hwu : w ≠ u := fun h => by
          subst h; have := (mem_outN.1 hw).2.2; omega
        rw [Function.update_of_ne hwu, hwd]
    · rw [Function.update_of_ne huv] at hus'
      obtain ⟨w, hw, hwd⟩ := hγ'p u (mem_erase.2 ⟨huv, hu⟩) hus' d hd hds hds'
      refine ⟨w, outN_mono (erase_subset v U) u hw, ?_⟩
      have hwv : w ≠ v := fun h => by
        have := (mem_outN.1 hw).1; subst h; simp at this
      rw [Function.update_of_ne hwv, hwd]

/-- The final sweep of Lemma 8: from the last vertex to the first, give each vertex a colour of
`S'` that its list contains and its out-neighbours do not use, if there is one. -/
theorem exists_sweepS (hσ : Function.Injective σ) (L : V → Finset ℕ) (S' : Finset ℕ)
    (γ : V → ℕ) :
    ∀ U : Finset V, Valid G U L γ → (∀ v ∈ U, γ v ∉ S') → ∃ τ : V → ℕ, (∀ w ∉ U, τ w = γ w) ∧
      Valid G U L τ ∧ (∀ v ∈ U, τ v = γ v ∨ τ v ∈ S') ∧ FullS G σ U L τ S' := by
  refine induction_min (σ := σ) ?_ ?_
  · intro _ _
    exact ⟨γ, fun _ _ => rfl, ⟨by simp, by simp⟩, by simp, by simp [FullS]⟩
  intro U v hv hmin ih hγ hγS
  have hγ' : Valid G (U.erase v) L γ := ⟨fun w hw => hγ.1 w (mem_of_mem_erase hw),
    fun u hu w hw huw => hγ.2 u (mem_of_mem_erase hu) w (mem_of_mem_erase hw) huw⟩
  obtain ⟨τ', hτ'out, hτ'val, hτ'or, hτ'full⟩ :=
    ih hγ' (fun u hu => hγS u (mem_of_mem_erase hu))
  have hτ'v : τ' v = γ v := hτ'out v (notMem_erase v U)
  have hnbr : ∀ u ∈ U, G.Adj v u → u ∈ U.erase v ∧ u ∈ outN G σ U v := fun u hu hadj =>
    ⟨mem_erase.2 ⟨hadj.ne.symm, hu⟩, mem_outN_of_min hσ hmin hu hadj⟩
  set A := (S' ∩ L v) \ (outN G σ U v).image τ' with hA
  by_cases hAne : A.Nonempty
  · obtain ⟨c, hc⟩ := hAne
    obtain ⟨hcS'L, hcn⟩ := mem_sdiff.1 hc
    obtain ⟨hcS', hcL⟩ := mem_inter.1 hcS'L
    have hcn' : ∀ u ∈ outN G σ U v, τ' u ≠ c := fun u hu e => hcn (mem_image.2 ⟨u, hu, e⟩)
    refine ⟨Function.update τ' v c, fun w hw => ?_, ⟨fun u hu => ?_, fun u hu w hw huw => ?_⟩,
      fun u hu => ?_, fun u hu e he => ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hw hv)]
      exact hτ'out w (fun h => hw (mem_of_mem_erase h))
    · by_cases huv : u = v
      · subst huv; simpa using hcL
      · rw [Function.update_of_ne huv]; exact hτ'val.1 u (mem_erase.2 ⟨huv, hu⟩)
    · by_cases huv : u = v <;> by_cases hwv : w = v
      · subst huv; subst hwv; exact absurd huw G.irrefl
      · subst huv
        rw [Function.update_self, Function.update_of_ne hwv]
        exact fun h => hcn' w (hnbr w hw huw).2 h.symm
      · subst hwv
        rw [Function.update_self, Function.update_of_ne huv]
        exact hcn' u (hnbr u hu huw.symm).2
      · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hτ'val.2 u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) huw
    · by_cases huv : u = v
      · subst huv; right; simpa using hcS'
      · rw [Function.update_of_ne huv]
        exact hτ'or u (mem_erase.2 ⟨huv, hu⟩)
    · by_cases huv : u = v
      · subst huv; left; simpa using hcS'
      · have huU' : u ∈ U.erase v := mem_erase.2 ⟨huv, hu⟩
        rcases hτ'full u huU' e he with h | ⟨w, hw, hwe⟩ | h
        · left; rw [Function.update_of_ne huv]; exact h
        · have hwv : w ≠ v := fun h => by
            have := (mem_outN.1 hw).1; subst h; simp at this
          exact Or.inr (Or.inl ⟨w, outN_mono (erase_subset v U) u hw,
            by rw [Function.update_of_ne hwv]; exact hwe⟩)
        · exact Or.inr (Or.inr h)
  · rw [not_nonempty_iff_eq_empty] at hAne
    refine ⟨τ', fun w hw => hτ'out w (fun h => hw (mem_of_mem_erase h)),
      ⟨fun u hu => ?_, fun u hu w hw huw => ?_⟩, fun u hu => ?_, fun u hu e he => ?_⟩
    · by_cases huv : u = v
      · subst huv; rw [hτ'v]; exact hγ.1 u hu
      · exact hτ'val.1 u (mem_erase.2 ⟨huv, hu⟩)
    · have key : ∀ x ∈ U.erase v, G.Adj v x → τ' v ≠ τ' x := by
        intro x hx hadj
        rw [hτ'v]
        rcases hτ'or x hx with h | h
        · rw [h]; exact hγ.2 v hv x (mem_of_mem_erase hx) hadj
        · exact fun e => hγS v hv (e ▸ h)
      by_cases huv : u = v <;> by_cases hwv : w = v
      · subst huv; subst hwv; exact absurd huw G.irrefl
      · subst huv; exact key w (mem_erase.2 ⟨hwv, hw⟩) huw
      · subst hwv; exact fun e => key u (mem_erase.2 ⟨huv, hu⟩) huw.symm e.symm
      · exact hτ'val.2 u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) huw
    · by_cases huv : u = v
      · subst huv; left; exact hτ'v
      · exact hτ'or u (mem_erase.2 ⟨huv, hu⟩)
    · by_cases huv : u = v
      · subst huv
        by_cases heL : e ∈ L u
        · have : e ∈ (outN G σ U u).image τ' := by
            by_contra hn
            have : e ∈ A := mem_sdiff.2 ⟨mem_inter.2 ⟨he, heL⟩, hn⟩
            rw [hAne] at this; simp at this
          obtain ⟨w, hw, hwe⟩ := mem_image.1 this
          exact Or.inr (Or.inl ⟨w, hw, hwe⟩)
        · exact Or.inr (Or.inr heL)
      · rcases hτ'full u (mem_erase.2 ⟨huv, hu⟩) e he with h | ⟨w, hw, hwe⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨w, outN_mono (erase_subset v U) u hw, hwe⟩)
        · exact Or.inr (Or.inr h)

/-- The sweep as a recolouring sequence. -/
theorem reach_sweepS (hσ : Function.Injective σ) {U : Finset V} {L : V → Finset ℕ}
    (S' : Finset ℕ) {γ : V → ℕ} (hγ : Valid G U L γ) (hγS : ∀ v ∈ U, γ v ∉ S') :
    ∃ τ, FullS G σ U L τ S' ∧ (∀ w ∉ U, τ w = γ w) ∧ Reach G U L #U γ τ := by
  obtain ⟨τ, hout, hτ, hor, hfull⟩ := exists_sweepS hσ L S' γ U hγ hγS
  refine ⟨τ, hfull, hout, Reach.batch subset_rfl (fun w hw => (hout w hw).symm) fun Y _ => ?_⟩
  refine ⟨fun v hv => ?_, fun u hu w hw huw => ?_⟩
  · show (if v ∈ Y then τ v else γ v) ∈ L v
    split_ifs
    · exact hτ.1 v hv
    · exact hγ.1 v hv
  · show (if u ∈ Y then τ u else γ u) ≠ (if w ∈ Y then τ w else γ w)
    have hmix : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → τ x ≠ γ y := by
      intro x hx y hy hxy
      rcases hor x hx with h | h
      · rw [h]; exact hγ.2 x hx y hy hxy
      · exact fun e => hγS y hy (e ▸ h)
    split_ifs
    · exact hτ.2 u hu w hw huw
    · exact hmix u hu w hw huw
    · exact fun e => hmix w hw u hu huw.symm e.symm
    · exact hγ.2 u hu w hw huw

end LeanAportes.CerecedaManyColours
