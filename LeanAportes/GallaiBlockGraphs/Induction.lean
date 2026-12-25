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

public import LeanAportes.GallaiBlockGraphs.Blocks

@[expose] public section

/-! # The induction

Every connected piece `U` of a block graph, rooted at `y ∈ U`, has a path decomposition in one of
the three states, the third (`2d ≤ n + 1`) only when `U` is a clique. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V] {F : Finset (Sym2 V)}

/-- `U` is a clique of `F`. -/
def IsClq (F : Finset (Sym2 V)) (U : Finset V) : Prop := ∀ a ∈ U, ∀ b ∈ U, a ≠ b → s(a, b) ∈ F

lemma root_mem_vs {U : Finset V} {w : V} (hC : Conn F U) (hw : w ∈ U) (h2 : 2 ≤ U.card) :
    w ∈ vs (EU F U) := by
  obtain ⟨z, hz, hzw⟩ := Finset.exists_mem_ne (s := U) (by omega) w
  exact mem_vs_of_reachable (hC z hz w hw) hzw

lemma card_blocks {U : Finset V} {y : V} (Bl : Blocks F U y) :
    U.card = Bl.K.card + ∑ w ∈ Bl.K.erase y, ((Bl.W w).card - 1) := by
  have hU : U = Bl.K ∪ (Bl.K.erase y).biUnion (fun w => (Bl.W w).erase w) := by
    refine Bl.cover.trans ?_
    ext z
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro (h | ⟨w, hw, hz⟩)
      · exact Or.inl h
      · by_cases hzw : z = w
        · exact Or.inl (hzw ▸ hw.2)
        · exact Or.inr ⟨w, hw, hzw, hz⟩
    · rintro (h | ⟨w, hw, -, hz⟩)
      exacts [Or.inl h, Or.inr ⟨w, hw, hz⟩]
  have hd : Disjoint Bl.K ((Bl.K.erase y).biUnion (fun w => (Bl.W w).erase w)) := by
    rw [Finset.disjoint_left]
    intro z hzK hz
    obtain ⟨w, hw, hz⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_erase.mp hz).1 (Bl.onK w hw z (Finset.mem_of_mem_erase hz) hzK)
  refine (congrArg Finset.card hU).trans ?_
  rw [Finset.card_union_of_disjoint hd, Finset.card_biUnion]
  · congr 1
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [Finset.card_erase_of_mem (Bl.root w hw)]
  · intro w hw w' hw' hne
    exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (Bl.disj w hw w' hw' hne))

/-- Combining the two sides at a cut vertex. -/
lemma combine_root {U₁ U₂ : Finset V} {y : V} {D₁ D₂ : List (List V)}
    (h₁ : IsDec (EU F U₁) D₁) (h₂ : IsDec (EU F U₂) D₂) (hsep : ∀ v, v ∈ U₁ → v ∈ U₂ → v = y)
    (hy₁ : y ∈ vs (EU F U₁)) (hy₂ : y ∈ vs (EU F U₂))
    (hs₁ : st U₁.card D₁.length (ends D₁ y)) (hs₂ : st U₂.card D₂.length (ends D₂ y)) :
    ∃ D, IsDec (EU F U₁ ∪ EU F U₂) D ∧
      (2 * D.length + 1 ≤ U₁.card + U₂.card - 1 ∨
        (2 * D.length ≤ U₁.card + U₂.card - 1 ∧ 1 ≤ ends D y)) := by
  have hsep' : ∀ v, v ∈ vs (EU F U₁) → v ∈ vs (EU F U₂) → v = y :=
    fun v h1 h2 => hsep v (vs_EU _ h1) (vs_EU _ h2)
  unfold st at hs₁ hs₂
  by_cases hc1 : ends D₁ y = 0 ∧ 2 ≤ ends D₂ y
  · obtain ⟨D₁', h₁', hl, he, -⟩ := split_at h₁ hy₁ hc1.1
    obtain ⟨D, hD, hlen, hex, -⟩ := glue 2 h₁' h₂ hsep' (by omega) hc1.2
    exact ⟨D, hD, by omega⟩
  by_cases hc2 : ends D₂ y = 0 ∧ 2 ≤ ends D₁ y
  · obtain ⟨D₂', h₂', hl, he, -⟩ := split_at h₂ hy₂ hc2.1
    obtain ⟨D, hD, hlen, hex, -⟩ := glue 2 h₁ h₂' hsep' hc2.2 (by omega)
    exact ⟨D, hD, by omega⟩
  obtain ⟨D, hD, hlen, hex, -⟩ := glue (min (ends D₁ y) (min (ends D₂ y) 2)) h₁ h₂ hsep'
    (by omega) (by omega)
  exact ⟨D, hD, by omega⟩

/-- **The induction on the size of the piece.** -/
theorem block_state (hB : BlkL F) (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ∀ n, ∀ U : Finset V, U.card = n → ∀ y ∈ U, Conn F U →
      ∃ D, IsDec (EU F U) D ∧ (2 * D.length + 1 ≤ U.card ∨ (2 * D.length ≤ U.card ∧ 1 ≤ ends D y) ∨
        (2 * D.length ≤ U.card + 1 ∧ 2 ≤ ends D y ∧ IsClq F U)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hUn y hy hC
  by_cases h1 : U.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨[], by rw [EU_singleton hF]; exact IsDec.empty, Or.inl (by simp)⟩
  have h2 : 2 ≤ U.card := by
    have := Finset.card_pos.mpr ⟨y, hy⟩; omega
  by_cases hc : Conn F (U.erase y)
  · -- the block case
    obtain ⟨Bl⟩ := blocks hB hF hy hC hc h2
    have hIH : ∀ w ∈ Bl.K.erase y, ∃ D, IsDec (EU F (Bl.W w)) D ∧
        st (Bl.W w).card D.length (ends D w) := by
      intro w hw
      have hlt : (Bl.W w).card < U.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Bl.WU w hw, fun h => Bl.yW w hw (by rw [h]; exact hy)⟩)
      obtain ⟨D, hD, hs⟩ := ih _ (lt_of_lt_of_eq hlt hUn) (Bl.W w) rfl w (Bl.root w hw) (Bl.conn w hw)
      exact ⟨D, hD, by unfold st; omega⟩
    choose! Dw hDw hst using hIH
    let H : Hang Bl.K y :=
      { U := Bl.W, E := fun w => EU F (Bl.W w), D := Dw, dec := hDw, vsE := fun w _ => vs_EU _,
        root := Bl.root, onK := Bl.onK, disj := Bl.disj, st := hst,
        triv := fun w hw h => by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
          have := hDw w hw
          rw [ha, EU_singleton hF] at this
          exact isDec_empty_eq this,
        nt := fun w hw h => root_mem_vs (Bl.conn w hw) (Bl.root w hw) h }
    obtain ⟨D, hD, hs⟩ := hang_state H Bl.yK Bl.K2
    have hcard := card_blocks Bl
    simp only [H] at hD hs
    rw [← Bl.edges] at hD
    refine ⟨D, hD, ?_⟩
    rw [hcard]
    rcases hs with hs | hs | ⟨hs1, hs2, hs3⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · refine Or.inr (Or.inr ⟨hs1, hs2, ?_⟩)
      have hUK : U = Bl.K := by
        refine Bl.cover.trans ?_
        refine Finset.union_eq_left.mpr (fun z hz => ?_)
        obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hs3 w hw)
        have hwa := ha ▸ Bl.root w hw
        rw [ha] at hzw
        rw [Finset.mem_singleton] at hzw hwa
        exact hzw ▸ hwa ▸ Finset.mem_of_mem_erase hw
      intro a ha b hb hab
      rw [hUK] at ha hb
      exact Bl.clique a ha b hb hab
  · -- the cut-vertex case
    obtain ⟨U₁, U₂, hy₁, hy₂, hl₁, hl₂, hsum, hC₁, hC₂, hE, hsep⟩ := root_split hC hy hc
    obtain ⟨D₁, hD₁, hs₁⟩ := ih _ (lt_of_lt_of_eq hl₁ hUn) U₁ rfl y hy₁ hC₁
    obtain ⟨D₂, hD₂, hs₂⟩ := ih _ (lt_of_lt_of_eq hl₂ hUn) U₂ rfl y hy₂ hC₂
    have h2₁ : 2 ≤ U₁.card := by omega
    have h2₂ : 2 ≤ U₂.card := by omega
    obtain ⟨D, hD, hs⟩ := combine_root hD₁ hD₂ hsep (root_mem_vs hC₁ hy₁ h2₁)
      (root_mem_vs hC₂ hy₂ h2₂) (by unfold st; omega) (by unfold st; omega)
    rw [← hE] at hD
    exact ⟨D, hD, by omega⟩

end LeanAportes.GallaiTwoDegenerate

end
