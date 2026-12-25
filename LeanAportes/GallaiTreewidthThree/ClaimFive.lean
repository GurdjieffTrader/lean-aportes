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

public import LeanAportes.GallaiTreewidthThree.ClaimFiveB

@[expose] public section

/-! # Claim 5: every terminal has degree 3

Choose the 3-tree `T` from `pkt_min`, in which every terminal is in `F`. If a terminal `u` had degree at most 2
in `F`, another terminal `v` (non-adjacent, by Fact 1) has degree at most 2 (contradicting `low_pair`) or degree 3
(contradicting cases α, β1, β2). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace MinCE

variable {F : Finset (Sym2 V)}

theorem deg3_low (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (hcl : IsClq Te (nb F u)) (hdu3 : deg F u = 3) (hv : v ∈ vs F) (hdv : deg F v ≤ 2) (huv : u ≠ v)
    (hnuv : s(u, v) ∉ F) : False := by
  have hll := h.loopless
  rw [deg_eq_card_nb] at hdu3
  obtain ⟨a, b, c, hab, hac, hbc, hN3⟩ := Finset.card_eq_three.mp hdu3
  have hN : ∀ w ∈ nb F u, w = a ∨ w = b ∨ w = c := by
    intro w hw; rw [hN3] at hw; simpa using hw
  have ha : a ∈ nb F u := by rw [hN3]; simp
  have hb : b ∈ nb F u := by rw [hN3]; simp
  have hc : c ∈ nb F u := by rw [hN3]; simp
  have hnu : ∀ w ∈ nb F u, w ≠ u := fun w hw h' => hll _ (mem_nb.mp hw) (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hnv : ∀ w ∈ nb F u, w ≠ v := fun w hw h' => hnuv (h' ▸ mem_nb.mp hw)
  -- the neighbours of `u` have degree at least 2
  have hd2 : ∀ w ∈ nb F u, 2 ≤ deg F w := by
    intro w hw
    by_contra hlt
    push Not at hlt
    have hwF : w ∈ vs F := mem_vs.mpr ⟨_, mem_nb.mp hw, Sym2.mem_mk_right _ _⟩
    refine h.low_pair (hnv w hw) ?_ hwF hv (by omega) hdv
    intro hwv
    have hsub : ({u, v} : Finset V) ⊆ nb F w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [mem_nb, Sym2.eq_swap]; exact mem_nb.mp hw
      · exact mem_nb.mpr hwv
    have := Finset.card_le_card hsub
    rw [Finset.card_pair huv, ← deg_eq_card_nb] at this; omega
  have hreach := h.reach_minus hN ha hb hc (by rw [deg_eq_card_nb, hdu3]; omega) (hd2 a ha) (hd2 b hb) (hd2 c hc)
  have hvu : v ≠ u := Ne.symm huv
  have hrv : ∀ x ∈ nb F u, (gr (F.filter (u ∉ ·))).Reachable x v := by
    intro x hx
    have hxF : x ∈ vs F := mem_vs.mpr ⟨_, mem_nb.mp hx, Sym2.mem_mk_right _ _⟩
    exact (hreach x hxF (hnu x hx)).symm.trans (hreach v hv hvu)
  have hTcl : ∀ x ∈ nb F u, ∀ y ∈ nb F u, x ≠ y → s(x, y) ∈ Te := hcl
  by_cases hclF : s(a, b) ∈ F ∧ s(b, c) ∈ F ∧ s(a, c) ∈ F
  · obtain ⟨hab', hbc', hac'⟩ := hclF
    have hF : ∀ x ∈ nb F u, ∀ y ∈ nb F u, x ≠ y → s(x, y) ∈ F := by
      intro x hx y hy hxy
      rcases hN x hx with rfl | rfl | rfl <;> rcases hN y hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | assumption | (rw [Sym2.eq_swap]; assumption)
    by_cases htwo : ∃ w w', w ∈ nb F u ∧ w ∈ nb F v ∧ w' ∈ nb F u ∧ w' ∈ nb F v ∧ w ≠ w'
    · obtain ⟨w, w', hwu, hwv, hw'u, hw'v, hww'⟩ := htwo
      obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {w, w'}) (t := nb F u)
        (by rw [Finset.card_pair hww', hdu3]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
      have hsub : ({w, z, w'} : Finset V) ⊆ nb F u := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have heq : ({w, z, w'} : Finset V) = nb F u := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [hdu3, Finset.card_eq_three.mpr ⟨w, z, w', Ne.symm hzn.1, hww', hzn.2, rfl⟩]
      have hN' : ∀ x ∈ nb F u, x = w ∨ x = z ∨ x = w' := by
        intro x hx; rw [← heq] at hx; simpa using hx
      exact h.beta2 hT hFT hN' hwu hz hw'u (Ne.symm hzn.1) hzn.2 hww' (hF w hwu z hz (Ne.symm hzn.1))
        (hTcl w hwu z hz (Ne.symm hzn.1)) hv hdv huv hnuv hwv hw'v
    · push Not at htwo
      obtain ⟨q, a', ha', hqnd, hqh, hqF, hqv, huq, hvq, honly⟩ :=
        vpath (S := nb F u) hll hdv huv hnuv (fun h' => hnv v h' rfl) hnu ⟨a, ha, hrv a ha⟩ htwo
      have hc2 : ((nb F u).erase a').card = 2 := by rw [Finset.card_erase_of_mem ha', hdu3]
      obtain ⟨b', c', hbc', hE⟩ := Finset.card_eq_two.mp hc2
      have hb' : b' ∈ (nb F u).erase a' := by rw [hE]; simp
      have hc' : c' ∈ (nb F u).erase a' := by rw [hE]; simp
      obtain ⟨hab', hb'u⟩ := Finset.mem_erase.mp hb'
      obtain ⟨hac', hc'u⟩ := Finset.mem_erase.mp hc'
      have hN' : ∀ x ∈ nb F u, x = a' ∨ x = b' ∨ x = c' := by
        intro x hx
        by_cases hxa : x = a'
        · exact Or.inl hxa
        · have : x ∈ (nb F u).erase a' := Finset.mem_erase.mpr ⟨hxa, hx⟩
          rw [hE] at this; simp at this; exact Or.inr this
      exact h.beta1 hT hFT hN' ha' hb'u hc'u (Ne.symm hab') hbc' (Ne.symm hac')
        (hF a' ha' b' hb'u (Ne.symm hab')) (hF b' hb'u c' hc'u hbc') (hTcl a' ha' b' hb'u (Ne.symm hab')) hv huv
        hnuv hqnd hqh hqF hqv huq hvq honly
  · simp only [not_and_or] at hclF
    rcases hclF with hn | hn | hn
    · exact h.alpha hT hFT (fun w hw => by rcases hN w hw with h' | h' | h' <;> simp [h']) hc ha hb
        (Ne.symm hac) hab (Ne.symm hbc) hn (hTcl a ha b hb hab) hv hdv huv hnuv (hrv c hc)
    · exact h.alpha hT hFT hN ha hb hc hab hbc hac hn (hTcl b hb c hc hbc) hv hdv huv hnuv (hrv a ha)
    · exact h.alpha hT hFT (fun w hw => by rcases hN w hw with h' | h' | h' <;> simp [h']) hb ha hc
        (Ne.symm hab) hac hbc hn (hTcl a ha c hc hac) hv hdv huv hnuv (hrv b hb)

/-- Claim 5. -/
theorem claim5 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    (hterm : ∀ w ∈ Wv, 3 + 1 ≤ Wv.card → deg Te w = 3 → w ∈ vs F) {u : V} (huW : u ∈ Wv)
    (hdu : deg Te u = 3) : deg F u = 3 := by
  have hvsW : vs F ⊆ Wv := by
    intro w hw
    obtain ⟨e, he, hwe⟩ := mem_vs.mp hw
    exact (hT.edge e (hFT he)).1 w hwe
  have h6 := h.six
  have hW : 6 ≤ Wv.card := h6.trans (Finset.card_le_card hvsW)
  have hu : u ∈ vs F := hterm u huW (by omega) hdu
  have hle : deg F u ≤ 3 := hdu ▸ deg_mono hFT u
  by_contra hne
  have hdu2 : deg F u ≤ 2 := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, h12, hd₁, hd₂⟩ := hT.two_terms (by omega)
  obtain ⟨v, hvW, hdv, hvu⟩ : ∃ v ∈ Wv, deg Te v = 3 ∧ v ≠ u := by
    by_cases h1 : u₁ = u
    · subst h1; exact ⟨u₂, hu₂, hd₂, Ne.symm h12⟩
    · exact ⟨u₁, hu₁, hd₁, h1⟩
  have hnT : s(u, v) ∉ Te := hT.nonadj (by omega) huW hdu hdv (Ne.symm hvu)
  have hnuv : s(u, v) ∉ F := fun h' => hnT (hFT h')
  have hv : v ∈ vs F := hterm v hvW (by omega) hdv
  have hvle : deg F v ≤ 3 := hdv ▸ deg_mono hFT v
  by_cases hv2 : deg F v ≤ 2
  · exact h.low_pair (Ne.symm hvu) hnuv hu hv hdu2 hv2
  · have hcl : IsClq Te (nb F v) := by
      have := (hT.remove (by omega) hvW hdv).2
      intro x hx y hy hxy
      apply this x _ y _ hxy
      · rw [mem_nbr]
        exact ⟨fun h' => h.loopless _ (mem_nb.mp hx) (Sym2.mk_isDiag_iff.mpr h'.symm), hFT (mem_nb.mp hx)⟩
      · rw [mem_nbr]
        exact ⟨fun h' => h.loopless _ (mem_nb.mp hy) (Sym2.mk_isDiag_iff.mpr h'.symm), hFT (mem_nb.mp hy)⟩
    exact h.deg3_low hT hFT hcl (by omega) hu hdu2 hvu (by rw [Sym2.eq_swap]; exact hnuv)

end MinCE

end LeanAportes.GallaiTwoDegenerate
