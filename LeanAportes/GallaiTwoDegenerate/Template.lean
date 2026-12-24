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

public import LeanAportes.GallaiTwoDegenerate.LemmaOne

@[expose] public section

/-! # The proof template: removing a path that isolates two vertices -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `F` has no triangle components. -/
def NoTri (F : Finset (Sym2 V)) : Prop := ∀ a b c, ¬ IsTri F a b c

/-- The edges of `F` admit a decomposition into at most `⌊n/2⌋` paths, where `n` is the number
of non-isolated vertices. -/
def Good (F : Finset (Sym2 V)) : Prop := ∃ D, IsDec F D ∧ D.length ≤ (vs F).card / 2

/-- Induction hypothesis: every proper subset without triangle components is good. -/
def IHyp (F : Finset (Sym2 V)) : Prop := ∀ F' ⊆ F, F' ≠ F → NoTri F' → Good F'

open Classical in
/-- The edges of the triangle components of `F`. -/
noncomputable def trs (F : Finset (Sym2 V)) : Finset (Sym2 V) :=
  F.filter fun e => ∃ a b c, IsTri F a b c ∧ e ∈ tri a b c

lemma mem_trs {F : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ trs F ↔ e ∈ F ∧ ∃ a b c, IsTri F a b c ∧ e ∈ tri a b c := by
  classical
  simp only [trs, Finset.mem_filter]

lemma trs_subset (F : Finset (Sym2 V)) : trs F ⊆ F := fun _ h => (mem_trs.mp h).1

lemma deg_eq_of_forall {F₁ F : Finset (Sym2 V)} {v : V} (hsub : F₁ ⊆ F)
    (h : ∀ f ∈ F, v ∈ f → f ∈ F₁) : deg F₁ v = deg F v := by
  unfold deg; congr 1
  ext f; simp only [Finset.mem_filter]
  exact ⟨fun hf => ⟨hsub hf.1, hf.2⟩, fun hf => ⟨h f hf.1 hf.2, hf.2⟩⟩

lemma IsTri.vert_deg {F : Finset (Sym2 V)} {a b c v : V} (h : IsTri F a b c)
    (hv : v = a ∨ v = b ∨ v = c) : deg F v = 2 := by
  rcases hv with rfl | rfl | rfl
  exacts [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]

lemma not_mem_vs_trs {F : Finset (Sym2 V)} {v : V} (hv : deg F v ≠ 2) : v ∉ vs (trs F) := by
  intro h
  obtain ⟨e, he, hve⟩ := mem_vs.mp h
  obtain ⟨-, a, b, c, habc, hea⟩ := mem_trs.mp he
  exact hv (habc.vert_deg (vert_of_mem_tri hea hve))

lemma edge_at_trs {F : Finset (Sym2 V)} {v : V} {f : Sym2 V} (hv : v ∈ vs (trs F)) (hf : f ∈ F)
    (hvf : v ∈ f) : f ∈ trs F := by
  obtain ⟨e, he, hve⟩ := mem_vs.mp hv
  obtain ⟨-, a, b, c, habc, hea⟩ := mem_trs.mp he
  have hv' := vert_of_mem_tri hea hve
  exact mem_trs.mpr ⟨hf, a, b, c, habc, habc.mem_tri_of_vert hf (by
    rcases hv' with h | h | h <;> rw [h] at hvf <;> simp [hvf])⟩

lemma deg_sdiff_trs {F : Finset (Sym2 V)} {v : V} (hv : v ∉ vs (trs F)) :
    deg (F \ trs F) v = deg F v :=
  deg_eq_of_forall Finset.sdiff_subset fun f hf hvf =>
    Finset.mem_sdiff.mpr ⟨hf, fun h => hv (mem_vs.mpr ⟨f, h, hvf⟩)⟩

lemma deg_trs_of_mem {F : Finset (Sym2 V)} {v : V} (hv : v ∈ vs (trs F)) :
    deg (trs F) v = deg F v :=
  deg_eq_of_forall (trs_subset F) fun _ hf hvf => edge_at_trs hv hf hvf

lemma isTri_trs {F : Finset (Sym2 V)} {a b c : V} (h : IsTri F a b c) : IsTri (trs F) a b c := by
  have hsub : tri a b c ⊆ trs F := fun f hf => mem_trs.mpr ⟨h.2.2.2.1 hf, a, b, c, h, hf⟩
  have hin : ∀ v, (v = a ∨ v = b ∨ v = c) → v ∈ vs (trs F) := by
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact mem_vs.mpr ⟨s(v, b), hsub (by simp [tri]), Sym2.mem_mk_left _ _⟩
    · exact mem_vs.mpr ⟨s(a, v), hsub (by simp [tri]), Sym2.mem_mk_right _ _⟩
    · exact mem_vs.mpr ⟨s(a, v), hsub (by simp [tri]), Sym2.mem_mk_right _ _⟩
  refine ⟨h.1, h.2.1, h.2.2.1, hsub, ?_, ?_, ?_⟩
  · rw [deg_trs_of_mem (hin a (Or.inl rfl))]; exact h.2.2.2.2.1
  · rw [deg_trs_of_mem (hin b (Or.inr (Or.inl rfl)))]; exact h.2.2.2.2.2.1
  · rw [deg_trs_of_mem (hin c (Or.inr (Or.inr rfl)))]; exact h.2.2.2.2.2.2

lemma allTri_trs (F : Finset (Sym2 V)) : AllTri (trs F) := by
  intro e he
  obtain ⟨-, a, b, c, habc, hea⟩ := mem_trs.mp he
  exact ⟨a, b, c, isTri_trs habc, hea⟩

lemma noTri_sdiff_trs (F : Finset (Sym2 V)) : NoTri (F \ trs F) := by
  intro a b c habc
  have hsub : tri a b c ⊆ F \ trs F := habc.2.2.2.1
  have hout : ∀ v u, s(v, u) ∈ tri a b c → v ∉ vs (trs F) := by
    intro v u hvu hv
    have := hsub hvu
    exact (Finset.mem_sdiff.mp this).2 (edge_at_trs hv (Finset.mem_sdiff.mp this).1
      (Sym2.mem_mk_left _ _))
  have ha := hout a b (by simp [tri])
  have hb := hout b c (by simp [tri])
  have hc : c ∉ vs (trs F) := by
    have := hout c a (by simp [tri, Sym2.eq_swap]); exact this
  have hF : IsTri F a b c := by
    refine ⟨habc.1, habc.2.1, habc.2.2.1, fun f hf => (Finset.mem_sdiff.mp (hsub hf)).1, ?_, ?_, ?_⟩
    · rw [← deg_sdiff_trs ha]; exact habc.2.2.2.2.1
    · rw [← deg_sdiff_trs hb]; exact habc.2.2.2.2.2.1
    · rw [← deg_sdiff_trs hc]; exact habc.2.2.2.2.2.2
  have h1 : s(a, b) ∈ F \ trs F := hsub (by simp [tri])
  exact (Finset.mem_sdiff.mp h1).2 (mem_trs.mpr ⟨(Finset.mem_sdiff.mp h1).1, a, b, c, hF,
    by simp [tri]⟩)

lemma vs_card_trs (F : Finset (Sym2 V)) :
    (vs (F \ trs F)).card + (vs (trs F)).card = (vs F).card := by
  have hU : F = (F \ trs F) ∪ trs F := (Finset.sdiff_union_of_subset (trs_subset F)).symm
  have hD : Disjoint (vs (F \ trs F)) (vs (trs F)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨f, hf, hvf⟩ := mem_vs.mp hv
    exact (Finset.mem_sdiff.mp hf).2 (edge_at_trs hv' (Finset.mem_sdiff.mp hf).1 hvf)
  conv_rhs => rw [hU, vs_union]
  rw [Finset.card_union_of_disjoint hD]

/-- **Template.** Remove a path `P` and, if needed, the edges of a path `w :: q` that later
extends the path of the decomposition ending at `w`. If removing them leaves at least two
vertices isolated, then `F` is good. -/
theorem template {F : Finset (Sym2 V)} (hIH : IHyp F) (hNT : NoTri F) {P : List V} (hP : IsP P)
    (hPF : ∀ e ∈ pedges P, e ∈ F) (w : V) (q : List V) (hXF : ∀ e ∈ pedges (w :: q), e ∈ F)
    (hXP : ∀ e ∈ pedges (w :: q), e ∉ pedges P) (hq : (w :: q).Nodup)
    (htri : ∀ t ∈ w :: q, t ∉ P →
      deg (F \ ((pedges P).toFinset ∪ (pedges (w :: q)).toFinset)) t ≠ 2)
    (hcount : (vs (F \ ((pedges P).toFinset ∪ (pedges (w :: q)).toFinset))).card + 2 ≤
      (vs F).card)
    (hext : q = [] ∨ (deg (F \ ((pedges P).toFinset ∪ (pedges (w :: q)).toFinset)) w = 1 ∧
      ∀ y ∈ q, ¬ (gr (F \ ((pedges P).toFinset ∪ (pedges (w :: q)).toFinset))).Reachable w y)) :
    Good F := by
  set X := (pedges (w :: q)).toFinset with hXdef
  set F₁ := F \ ((pedges P).toFinset ∪ X) with hF₁
  set H := F₁ \ trs F₁ with hHdef
  have hF₁F : F₁ ⊆ F := Finset.sdiff_subset
  -- the triangle components of `F₁` touch `P`
  have hmeet₁ : ∀ a b c, IsTri F₁ a b c → a ∈ P ∨ b ∈ P ∨ c ∈ P := by
    intro a b c habc
    by_contra hcon
    simp only [not_or] at hcon
    have hsame : ∀ v, (v = a ∨ v = b ∨ v = c) → deg F₁ v = deg F v := by
      intro v hv
      have hvP : v ∉ P := by rcases hv with rfl | rfl | rfl <;> tauto
      have hvX : v ∉ w :: q := fun h => htri v h hvP (habc.vert_deg hv)
      refine deg_eq_of_forall hF₁F fun f hf hvf => ?_
      refine Finset.mem_sdiff.mpr ⟨hf, fun h => ?_⟩
      rcases Finset.mem_union.mp h with h | h
      · exact hvP (mem_of_mem_pedges (List.mem_toFinset.mp h) hvf)
      · exact hvX (mem_of_mem_pedges (List.mem_toFinset.mp h) hvf)
    refine hNT a b c ⟨habc.1, habc.2.1, habc.2.2.1, habc.2.2.2.1.trans hF₁F, ?_, ?_, ?_⟩
    · rw [← hsame a (Or.inl rfl)]; exact habc.2.2.2.2.1
    · rw [← hsame b (Or.inr (Or.inl rfl))]; exact habc.2.2.2.2.2.1
    · rw [← hsame c (Or.inr (Or.inr rfl))]; exact habc.2.2.2.2.2.2
  have hmeet : ∀ a b c, IsTri (trs F₁) a b c → a ∈ P ∨ b ∈ P ∨ c ∈ P := by
    intro a b c habc
    obtain ⟨-, a', b', c', h', hab⟩ := mem_trs.mp (habc.2.2.2.1 (by simp [tri] : s(a, b) ∈ _))
    have heq : tri a b c = tri a' b' c' :=
      habc.eq_of_mem (isTri_trs h') (vert_of_mem_tri hab (Sym2.mem_mk_left _ _))
    have hv : ∀ v, (v = a' ∨ v = b' ∨ v = c') → v = a ∨ v = b ∨ v = c := by
      intro v hv
      rcases hv with h | h | h <;> rw [h]
      · exact vert_of_mem_tri (heq ▸ (by simp [tri] : s(a', b') ∈ tri a' b' c'))
          (Sym2.mem_mk_left _ _)
      · exact vert_of_mem_tri (heq ▸ (by simp [tri] : s(a', b') ∈ tri a' b' c'))
          (Sym2.mem_mk_right _ _)
      · exact vert_of_mem_tri (heq ▸ (by simp [tri] : s(b', c') ∈ tri a' b' c'))
          (Sym2.mem_mk_right _ _)
    have key : ∀ v, (v = a' ∨ v = b' ∨ v = c') → v ∈ P → a ∈ P ∨ b ∈ P ∨ c ∈ P := by
      intro v hv0 hvP
      rcases hv v hv0 with h | h | h <;> rw [h] at hvP <;> tauto
    rcases hmeet₁ a' b' c' h' with h | h | h
    · exact key a' (Or.inl rfl) h
    · exact key b' (Or.inr (Or.inl rfl)) h
    · exact key c' (Or.inr (Or.inr rfl)) h
  have hdisjT : ∀ e ∈ trs F₁, e ∉ pedges P := by
    intro e he hP'
    have := (Finset.mem_sdiff.mp (trs_subset F₁ he)).2
    exact this (Finset.mem_union_left _ (List.mem_toFinset.mpr hP'))
  obtain ⟨DP, hDP, hlenP⟩ := lemma1 _ (trs F₁) P rfl (allTri_trs F₁) hP hdisjT hmeet
  -- the remaining part `H`
  have hHF : H ⊆ F := Finset.sdiff_subset.trans hF₁F
  have hHne : H ≠ F := by
    obtain ⟨a, b, l, rfl⟩ : ∃ a b l, P = a :: b :: l := by
      rcases P with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp [IsP] at hP
      · simp [IsP] at hP
      · exact ⟨a, b, l, rfl⟩
    intro h
    have he : s(a, b) ∈ F := hPF _ (by simp)
    rw [← h] at he
    have := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).2
    exact this (Finset.mem_union_left _ (List.mem_toFinset.mpr (by simp)))
  obtain ⟨DH, hDH, hlenH⟩ := hIH H hHF hHne (noTri_sdiff_trs F₁)
  -- the extension
  obtain ⟨DH', hDH', hlenH'⟩ : ∃ D', IsDec (H ∪ X) D' ∧ D'.length = DH.length := by
    rcases hext with rfl | ⟨hw, hreach⟩
    · refine ⟨DH, ?_, rfl⟩
      have : X = ∅ := by simp [hXdef]
      rw [this, Finset.union_empty]; exact hDH
    · have hw' : deg H w = 1 := by
        rw [hHdef, deg_sdiff_trs (not_mem_vs_trs (by omega))]; exact hw
      exact hDH.extend hw' q hq
        (fun y hy hr => hreach y hy (hr.mono (gr_mono Finset.sdiff_subset)))
        (fun e he heH => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp heH).1).2
          (Finset.mem_union_right _ (List.mem_toFinset.mpr he)))
  have hdisj : Disjoint (H ∪ X) ((pedges P).toFinset ∪ trs F₁) := by
    rw [Finset.disjoint_left]
    intro e he he'
    rcases Finset.mem_union.mp he with he | he
    · have h1 := Finset.mem_sdiff.mp he
      rcases Finset.mem_union.mp he' with h | h
      · exact (Finset.mem_sdiff.mp h1.1).2 (Finset.mem_union_left _ h)
      · exact h1.2 h
    · rcases Finset.mem_union.mp he' with h | h
      · exact hXP e (List.mem_toFinset.mp he) (List.mem_toFinset.mp h)
      · exact (Finset.mem_sdiff.mp (trs_subset F₁ h)).2 (Finset.mem_union_right _ he)
  have hD := hDH'.append hDP hdisj
  have hset : (H ∪ X) ∪ ((pedges P).toFinset ∪ trs F₁) = F := by
    ext e
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact hHF h
        · exact hXF e (List.mem_toFinset.mp h)
      · rcases Finset.mem_union.mp h with h | h
        · exact hPF e (List.mem_toFinset.mp h)
        · exact hF₁F (trs_subset F₁ h)
    · intro h
      by_cases h1 : e ∈ (pedges P).toFinset
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
      by_cases h2 : e ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      by_cases h3 : e ∈ trs F₁
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h3)
      have : e ∈ F₁ := Finset.mem_sdiff.mpr ⟨h, by simp only [Finset.mem_union, not_or]; tauto⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨this, h3⟩))
  rw [hset] at hD
  refine ⟨_, hD, ?_⟩
  have h1 : (vs H).card + (vs (trs F₁)).card = (vs F₁).card := vs_card_trs F₁
  rw [List.length_append]
  omega

end LeanAportes.GallaiTwoDegenerate

end
