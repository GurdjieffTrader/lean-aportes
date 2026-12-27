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

public import LeanAportes.CerecedaPolynomial.Recolouring

@[expose] public section

/-! Degeneracy orders, `1`-feasible list assignments, full colours, the greedy colouring, a
sweep for an independent set, and the base case with two colours. -/

open Finset

namespace LeanAportes.CerecedaPolynomial

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}

/-- The out-neighbours of `v` in `U`: the neighbours that come later in the order `σ`. -/
def outN (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (U : Finset V) (v : V) : Finset V :=
  U.filter fun w => G.Adj v w ∧ σ v < σ w

/-- `L` is `1`-feasible on `U`: every list has at least two more colours than out-neighbours. -/
def Feas (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (U : Finset V) (L : V → Finset ℕ) :
    Prop :=
  ∀ v ∈ U, #(outN G σ U v) + 2 ≤ #(L v)

/-- The colour `c` is full for `α`: every vertex of `U` has colour `c`, or an out-neighbour of
colour `c`, or does not have `c` in its list. -/
def Full (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (U : Finset V) (L : V → Finset ℕ)
    (α : V → ℕ) (c : ℕ) : Prop :=
  ∀ v ∈ U, α v = c ∨ (∃ w ∈ outN G σ U v, α w = c) ∨ c ∉ L v

omit [DecidableEq V] in
theorem outN_mono {U U' : Finset V} (h : U' ⊆ U) (v : V) : outN G σ U' v ⊆ outN G σ U v :=
  filter_subset_filter _ h

omit [DecidableEq V] in
theorem mem_outN {U : Finset V} {v w : V} : w ∈ outN G σ U v ↔ w ∈ U ∧ G.Adj v w ∧ σ v < σ w := by
  simp [outN]

omit [DecidableEq V] in
/-- A `σ`-minimal vertex of `U` has all its neighbours in `U` among its out-neighbours. -/
theorem mem_outN_of_min (hσ : Function.Injective σ) {U : Finset V} {v : V}
    (hmin : ∀ u ∈ U, σ v ≤ σ u) {u : V} (hu : u ∈ U) (hadj : G.Adj v u) : u ∈ outN G σ U v := by
  refine mem_outN.2 ⟨hu, hadj, lt_of_le_of_ne (hmin u hu) fun h => hadj.ne (hσ h)⟩

theorem outN_erase_min {U : Finset V} {v : V} (hv : v ∈ U)
    (hmin : ∀ u ∈ U, σ v ≤ σ u) {u : V} (hu : u ∈ U.erase v) :
    outN G σ (U.erase v) u = outN G σ U u := by
  ext w
  simp only [mem_outN, mem_erase]
  constructor
  · rintro ⟨⟨_, hw⟩, h⟩; exact ⟨hw, h⟩
  · rintro ⟨hw, hadj, hlt⟩
    refine ⟨⟨fun h => ?_, hw⟩, hadj, hlt⟩
    subst h
    have := hmin u (mem_of_mem_erase hu)
    omega

theorem Feas.erase {U : Finset V} {L : V → Finset ℕ}
    (h : Feas G σ U L) {v : V} (hv : v ∈ U) (hmin : ∀ u ∈ U, σ v ≤ σ u) :
    Feas G σ (U.erase v) L := by
  intro u hu
  rw [outN_erase_min hv hmin hu]
  exact h u (mem_of_mem_erase hu)

/-- Induction on `U` by removing a `σ`-minimal vertex. -/
theorem induction_min {P : Finset V → Prop} (h0 : P ∅)
    (h1 : ∀ U : Finset V, ∀ v ∈ U, (∀ u ∈ U, σ v ≤ σ u) → P (U.erase v) → P U) (U : Finset V) :
    P U := by
  induction hn : #U generalizing U with
  | zero => rw [card_eq_zero.1 hn]; exact h0
  | succ n ih =>
    obtain ⟨v, hv, hmin⟩ := exists_min_image U σ (card_pos.1 (by omega))
    exact h1 U v hv hmin (ih _ (by rw [card_erase_of_mem hv]; omega))

/-- **Greedy colouring** from the last vertex to the first, never using `s` and using `s'` only
when every other colour of the list is taken by an out-neighbour. -/
theorem exists_greedy (hσ : Function.Injective σ) (L : V → Finset ℕ) (s s' : ℕ) (α₀ : V → ℕ) :
    ∀ U : Finset V, Feas G σ U L → ∃ γ : V → ℕ, (∀ w ∉ U, γ w = α₀ w) ∧ Valid G U L γ ∧
      (∀ v ∈ U, γ v ≠ s) ∧
      (∀ v ∈ U, γ v = s' → ∀ c ∈ L v, c ≠ s → c ≠ s' → ∃ w ∈ outN G σ U v, γ w = c) := by
  refine induction_min (σ := σ) ?_ ?_
  · intro _
    exact ⟨α₀, fun _ _ => rfl, ⟨by simp, by simp⟩, by simp, by simp⟩
  intro U v hv hmin ih hF
  obtain ⟨γ', hγ'out, hγ'val, hγ's, hγ'p⟩ := ih (hF.erase hv hmin)
  set A := L v \ insert s ((outN G σ U v).image γ') with hA
  have hAcard : 0 < #A := by
    have h1 : #(insert s ((outN G σ U v).image γ')) ≤ #(outN G σ U v) + 1 :=
      (card_insert_le _ _).trans (by have := card_image_le (s := outN G σ U v) (f := γ'); omega)
    have h2 : #(L v) - #(insert s ((outN G σ U v).image γ')) ≤ #A := le_card_sdiff _ _
    have h3 := hF v hv
    omega
  have hex : ∃ c ∈ A, c ≠ s' ∨ ∀ d ∈ A, d = s' := by
    by_cases h : ∃ c ∈ A, c ≠ s'
    · obtain ⟨c, hc, hcs⟩ := h; exact ⟨c, hc, Or.inl hcs⟩
    · push Not at h
      obtain ⟨c, hc⟩ := card_pos.1 hAcard
      exact ⟨c, hc, Or.inr h⟩
  obtain ⟨c, hcA, hcs'⟩ := hex
  have hcA' := mem_sdiff.1 hcA
  simp only [mem_insert, mem_image, not_or, not_exists, not_and] at hcA'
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
      subst hus'
      have hdA : d ∉ A := by
        intro hdA
        rcases hcs' with h | h
        · exact h rfl
        · exact hds' (h d hdA)
      simp only [hA, mem_sdiff, mem_insert, mem_image, not_and, not_not] at hdA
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

/-- A maximal independent set of vertices having `s'` in their lists, chosen from the last vertex
to the first. -/
theorem exists_sweep (hσ : Function.Injective σ) (L : V → Finset ℕ) (s' : ℕ) :
    ∀ U : Finset V, ∃ Y ⊆ U, (∀ v ∈ Y, s' ∈ L v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧
      (∀ v ∈ U, v ∉ Y → s' ∈ L v → ∃ w ∈ outN G σ U v, w ∈ Y) := by
  refine induction_min (σ := σ) ⟨∅, by simp⟩ ?_
  intro U v hv hmin ⟨Y', hY'U, hY'L, hY'ind, hY'max⟩
  have hvY' : v ∉ Y' := fun h => by simpa using hY'U h
  by_cases hadd : s' ∈ L v ∧ ∀ w ∈ outN G σ U v, w ∉ Y'
  · refine ⟨insert v Y', insert_subset hv (hY'U.trans (erase_subset v U)), ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · exact hadd.1
      · exact hY'L u hu
    · intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact G.irrefl hab
      · exact hadd.2 b (mem_outN_of_min hσ hmin (mem_of_mem_erase (hY'U hb')) hab) hb'
      · exact hadd.2 a (mem_outN_of_min hσ hmin (mem_of_mem_erase (hY'U ha')) hab.symm) ha'
      · exact hY'ind a ha' b hb' hab
    · intro u hu huY hu'
      have huv : u ≠ v := fun h => huY (h ▸ mem_insert_self v Y')
      obtain ⟨w, hw, hwY⟩ := hY'max u (mem_erase.2 ⟨huv, hu⟩) (fun h => huY (mem_insert_of_mem h)) hu'
      exact ⟨w, outN_mono (erase_subset v U) u hw, mem_insert_of_mem hwY⟩
  · refine ⟨Y', hY'U.trans (erase_subset v U), hY'L, hY'ind, ?_⟩
    intro u hu huY hu'
    by_cases huv : u = v
    · subst huv
      push Not at hadd
      obtain ⟨w, hw, hwY⟩ := hadd hu'
      exact ⟨w, hw, hwY⟩
    · obtain ⟨w, hw, hwY⟩ := hY'max u (mem_erase.2 ⟨huv, hu⟩) huY hu'
      exact ⟨w, outN_mono (erase_subset v U) u hw, hwY⟩

/-- **Base case** (Lemma 7 with two colours): a `1`-feasible assignment with at most two colours in
all has no edges, and every vertex is recoloured once. -/
theorem base (hσ : Function.Injective σ) {U : Finset V} {L : V → Finset ℕ} (hF : Feas G σ U L)
    (hk : #(U.biUnion L) ≤ 2) {α β : V → ℕ} (hα : Valid G U L α) (hβ : Valid G U L β)
    (hag : ∀ w ∉ U, α w = β w) : Reach G U L #U α β := by
  have hout : ∀ v ∈ U, outN G σ U v = ∅ := by
    intro v hv
    have h1 := hF v hv
    have h2 : #(L v) ≤ #(U.biUnion L) := card_le_card (subset_biUnion_of_mem L hv)
    exact card_eq_zero.1 (by omega)
  have hnoadj : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v := by
    intro u hu v hv huv
    rcases lt_or_gt_of_ne (fun h => huv.ne (hσ h)) with h | h
    · have : v ∈ outN G σ U u := mem_outN.2 ⟨hv, huv, h⟩
      rw [hout u hu] at this; simp at this
    · have : u ∈ outN G σ U v := mem_outN.2 ⟨hu, huv.symm, h⟩
      rw [hout v hv] at this; simp at this
  refine Reach.batch subset_rfl hag fun Y _ => ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · by_cases hvY : v ∈ Y
    · simp only [hvY, ite_true]; exact hβ.1 v hv
    · simp only [hvY, ite_false]; exact hα.1 v hv
  · exact absurd huv (hnoadj u hu v hv)

end LeanAportes.CerecedaPolynomial
