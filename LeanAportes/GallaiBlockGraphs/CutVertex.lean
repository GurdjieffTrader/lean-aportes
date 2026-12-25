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

public import LeanAportes.GallaiBlockGraphs.HangAll

@[expose] public section

/-! # Induced pieces and the cut-vertex case

`EU F U` is the set of edges of `F` inside `U`. If removing the root `y` disconnects a connected
`U`, one component `C` gives two connected pieces `C ∪ {y}` and `U \ C` that meet only in `y` and
share out the edges. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V] (F : Finset (Sym2 V))

/-- The edges of `F` with both ends in `U`. -/
def EU (U : Finset V) : Finset (Sym2 V) := F.filter fun e => ∀ v ∈ e, v ∈ U

/-- `U` is connected by the edges of `F` inside it. -/
def Conn (U : Finset V) : Prop := ∀ a ∈ U, ∀ b ∈ U, (gr (EU F U)).Reachable a b

variable {F}

lemma mk_mem_EU {U : Finset V} {a b : V} : s(a, b) ∈ EU F U ↔ s(a, b) ∈ F ∧ a ∈ U ∧ b ∈ U := by
  simp only [EU, Finset.mem_filter, Sym2.mem_iff]
  constructor
  · rintro ⟨h, h2⟩; exact ⟨h, h2 a (Or.inl rfl), h2 b (Or.inr rfl)⟩
  · rintro ⟨h, ha, hb⟩; exact ⟨h, fun v hv => hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩

lemma EU_subset (U : Finset V) : EU F U ⊆ F := Finset.filter_subset _ _

lemma EU_mono {U U' : Finset V} (h : U ⊆ U') : EU F U ⊆ EU F U' := by
  intro e he
  simp only [EU, Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun v hv => h (he.2 v hv)⟩

lemma vs_EU (U : Finset V) : vs (EU F U) ⊆ U := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_vs.mp hv
  exact (Finset.mem_filter.mp he).2 v hve

lemma reach_mono {U U' : Finset V} (h : U ⊆ U') {a b : V} (hr : (gr (EU F U)).Reachable a b) :
    (gr (EU F U')).Reachable a b :=
  hr.mono (gr_mono (EU_mono h))

lemma reach_in {U : Finset V} {a b : V} (hr : (gr (EU F U)).Reachable a b) (ha : a ∈ U) : b ∈ U :=
  reach_closed (R := (· ∈ U)) ha (fun p q hpq _ _ => (mk_mem_EU.mp hpq).2.2) hr

/-- A walk stays inside any set that holds everything reachable from its start. -/
lemma reach_sub {A B : Finset V} {w c : V} (hr : (gr (EU F A)).Reachable w c)
    (hB : ∀ z, (gr (EU F A)).Reachable w z → z ∈ B) : (gr (EU F B)).Reachable w c := by
  have := reach_closed (F := EU F A)
    (R := fun z => (gr (EU F A)).Reachable w z ∧ (gr (EU F B)).Reachable w z) ⟨by rfl, by rfl⟩
    (fun p q hpq hne hp => by
      have hq : (gr (EU F A)).Reachable w q := hp.1.trans (reachable_edge hpq)
      refine ⟨hq, hp.2.trans (reachable_edge (mk_mem_EU.mpr ⟨(mk_mem_EU.mp hpq).1, hB p hp.1,
        hB q hq⟩))⟩) hr
  exact this.2

lemma conn_of_root {U : Finset V} {y : V} (hy : y ∈ U)
    (h : ∀ v ∈ U, (gr (EU F U)).Reachable v y) : Conn F U :=
  fun a ha b hb => (h a ha).trans (h b hb).symm

/-- Every vertex of `U` other than the root reaches a neighbour of the root without it. -/
lemma exists_nbr {U : Finset V} {y : V} (hC : Conn F U) (hy : y ∈ U) {w : V} (hw : w ∈ U.erase y) :
    ∃ c, (gr (EU F (U.erase y))).Reachable w c ∧ s(y, c) ∈ F := by
  by_contra hno
  push_neg at hno
  have := reach_closed (F := EU F U) (R := fun z => (gr (EU F (U.erase y))).Reachable w z)
    (by rfl) (fun p q hpq hne hp => by
      obtain ⟨hF, hpU, hqU⟩ := mk_mem_EU.mp hpq
      have hpU' : p ∈ U.erase y := reach_in hp hw
      by_cases hqy : q = y
      · subst hqy; exact absurd (by rw [Sym2.eq_swap]; exact hF) (hno p hp)
      · exact hp.trans (reachable_edge (mk_mem_EU.mpr ⟨hF, hpU', Finset.mem_erase.mpr ⟨hqy, hqU⟩⟩)))
    (hC w (Finset.mem_of_mem_erase hw) y hy)
  exact Finset.notMem_erase y U (reach_in this hw)

/-- **The cut-vertex case.** -/
theorem root_split {U : Finset V} {y : V} (hC : Conn F U) (hy : y ∈ U)
    (hnc : ¬ Conn F (U.erase y)) :
    ∃ U₁ U₂ : Finset V, y ∈ U₁ ∧ y ∈ U₂ ∧ U₁.card < U.card ∧ U₂.card < U.card ∧
      U₁.card + U₂.card = U.card + 1 ∧ Conn F U₁ ∧ Conn F U₂ ∧ EU F U = EU F U₁ ∪ EU F U₂ ∧
      (∀ v, v ∈ U₁ → v ∈ U₂ → v = y) := by
  set U' := U.erase y
  unfold Conn at hnc
  push_neg at hnc
  obtain ⟨a, ha, b, hb, hab⟩ := hnc
  set C := U'.filter fun z => (gr (EU F U')).Reachable a z with hCdef
  have mem_C : ∀ {z}, z ∈ C ↔ z ∈ U' ∧ (gr (EU F U')).Reachable a z := by
    intro z; rw [hCdef, Finset.mem_filter]
  have hyC : y ∉ C := fun h => Finset.notMem_erase y U (mem_C.mp h).1
  have hCU' : C ⊆ U' := Finset.filter_subset _ _
  have hCU : C ⊆ U := hCU'.trans (Finset.erase_subset _ _)
  have haC : a ∈ C := mem_C.mpr ⟨ha, by rfl⟩
  have hbC : b ∉ C := fun h => hab (mem_C.mp h).2
  set U₁ := insert y C
  set U₂ := U \ C
  have hU₁ : U₁ ⊆ U := Finset.insert_subset hy hCU
  have hU₂ : U₂ ⊆ U := Finset.sdiff_subset
  have hyU₂ : y ∈ U₂ := Finset.mem_sdiff.mpr ⟨hy, hyC⟩
  have hsep : ∀ v, v ∈ U₁ → v ∈ U₂ → v = y := by
    intro v h1 h2
    rcases Finset.mem_insert.mp h1 with h | h
    · exact h
    · exact absurd h (Finset.mem_sdiff.mp h2).2
  -- no edge leaves `C` except to `y`
  have hclosed : ∀ p q, s(p, q) ∈ F → p ∈ C → q ∈ U → q ≠ y → q ∈ C := by
    intro p q hpq hp hq hqy
    have hq' : q ∈ U' := Finset.mem_erase.mpr ⟨hqy, hq⟩
    exact mem_C.mpr ⟨hq', (mem_C.mp hp).2.trans
      (reachable_edge (mk_mem_EU.mpr ⟨hpq, (mem_C.mp hp).1, hq'⟩))⟩
  refine ⟨U₁, U₂, Finset.mem_insert_self _ _, hyU₂, ?_, ?_, ?_, ?_, ?_, ?_, hsep⟩
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU₁, fun h => by
      have : b ∈ U₁ := h ▸ Finset.mem_of_mem_erase hb
      rcases Finset.mem_insert.mp this with h' | h'
      · exact Finset.ne_of_mem_erase hb h'
      · exact hbC h'⟩)
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU₂, fun h => by
      have : a ∈ U₂ := h ▸ Finset.mem_of_mem_erase ha
      exact (Finset.mem_sdiff.mp this).2 haC⟩)
  · have hun : U₁ ∪ U₂ = U := by
      ext v; simp only [U₁, U₂, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ((rfl | h) | h)
        exacts [hy, hCU h, h.1]
      · intro h; by_cases hv : v ∈ C
        · exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨h, hv⟩
    have hin : U₁ ∩ U₂ = {y} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => hsep v h.1 h.2, fun h => h ▸ ⟨Finset.mem_insert_self _ _, hyU₂⟩⟩
    have := Finset.card_union_add_card_inter U₁ U₂
    rw [hun, hin, Finset.card_singleton] at this
    omega
  · refine conn_of_root (Finset.mem_insert_self _ _) (fun v hv => ?_)
    rcases Finset.mem_insert.mp hv with rfl | hvC
    · rfl
    · obtain ⟨c, hrc, hyc⟩ := exists_nbr hC hy (hCU' hvC)
      have hsub : ∀ z, (gr (EU F U')).Reachable v z → z ∈ U₁ := fun z hz =>
        Finset.mem_insert_of_mem (mem_C.mpr ⟨reach_in hz (hCU' hvC), (mem_C.mp hvC).2.trans hz⟩)
      exact (reach_sub hrc hsub).trans (reachable_edge (mk_mem_EU.mpr ⟨by rw [Sym2.eq_swap]; exact hyc,
        hsub c hrc, Finset.mem_insert_self _ _⟩))
  · refine conn_of_root hyU₂ (fun v hv => ?_)
    by_cases hvy : v = y
    · subst hvy; rfl
    have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
    have hvU' : v ∈ U' := Finset.mem_erase.mpr ⟨hvy, (Finset.mem_sdiff.mp hv).1⟩
    obtain ⟨c, hrc, hyc⟩ := exists_nbr hC hy hvU'
    have hsub : ∀ z, (gr (EU F U')).Reachable v z → z ∈ U₂ := fun z hz => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (reach_in hz hvU'), fun hzC => hvC ?_⟩
      exact mem_C.mpr ⟨hvU', (mem_C.mp hzC).2.trans hz.symm⟩
    exact (reach_sub hrc hsub).trans (reachable_edge (mk_mem_EU.mpr ⟨by rw [Sym2.eq_swap]; exact hyc,
      hsub c hrc, hyU₂⟩))
  · ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ p q =>
        obtain ⟨hF, hp, hq⟩ := mk_mem_EU.mp he
        rw [Finset.mem_union, mk_mem_EU, mk_mem_EU]
        by_cases hpC : p ∈ C
        · by_cases hqy : q = y
          · exact Or.inl ⟨hF, Finset.mem_insert_of_mem hpC, hqy ▸ Finset.mem_insert_self _ _⟩
          · exact Or.inl ⟨hF, Finset.mem_insert_of_mem hpC,
              Finset.mem_insert_of_mem (hclosed p q hF hpC hq hqy)⟩
        · by_cases hqC : q ∈ C
          · by_cases hpy : p = y
            · exact Or.inl ⟨hF, hpy ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hqC⟩
            · exact absurd (hclosed q p (by rw [Sym2.eq_swap]; exact hF) hqC hp hpy) hpC
          · exact Or.inr ⟨hF, Finset.mem_sdiff.mpr ⟨hp, hpC⟩, Finset.mem_sdiff.mpr ⟨hq, hqC⟩⟩
    · intro he
      rcases Finset.mem_union.mp he with h | h
      exacts [EU_mono hU₁ h, EU_mono hU₂ h]

end LeanAportes.GallaiTwoDegenerate

end
