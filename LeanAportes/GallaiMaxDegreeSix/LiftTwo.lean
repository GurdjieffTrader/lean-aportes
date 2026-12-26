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

public import LeanAportes.GallaiMaxDegreeSix.TwoAuxEdges

@[expose] public section

/-! # Closing with two lifted vertices (Lemma 2.6 with `|S| = 2`, in the minimal counterexample) -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma mem_vs_Ed {k : Bool} {T : List V} (hT : OkT k T) {w : V} (hw : w ∈ T) : w ∈ vs (Ed k T).toFinset := by
  cases k
  · exact (IsDec.single (show IsP T from hT)).vmem (List.mem_singleton_self _) hw
  · have hd := cyc_deg hT.1 hT.2.1 w
    rw [if_pos hw] at hd
    obtain ⟨f, hf, hwf⟩ : ∃ f ∈ cyc T, w ∈ f := by
      have : 0 < (cyc T).countP (fun f => decide (w ∈ f)) := by unfold dg at hd; omega
      obtain ⟨f, hf, hwf⟩ := List.countP_pos_iff.mp this
      exact ⟨f, hf, by simpa using hwf⟩
    exact mem_vs.mpr ⟨f, List.mem_toFinset.mpr (by simpa [Ed_true] using hf), hwf⟩

lemma reach_of_vs_cc {G : Finset (Sym2 V)} {a x : V} (hx : x ∈ vs (cc G a)) : (gr G).Reachable a x := by
  obtain ⟨e, he, hxe⟩ := mem_vs.mp hx
  exact (mem_cc.mp he).2 x hxe

lemma cc_eq_of_vs {G : Finset (Sym2 V)} {a x : V} (hx : x ∈ vs (cc G a)) : cc G x = cc G a := by
  have hr := reach_of_vs_cc hx
  ext e
  simp only [mem_cc]
  exact and_congr_right fun _ => forall₂_congr fun w _ =>
    ⟨fun h' => hr.trans h', fun h' => hr.symm.trans h'⟩

namespace MinCE6

variable {F : Finset (Sym2 V)}

/-- The common count: if `F − E(H)` falls within `G − E(X)` and the decomposition of `H` meets the bound, there is
no counterexample. -/
theorem no_red_G (h : MinCE6 F) {G Y H : Finset (Sym2 V)} {D : List (List V)} (hHF : H ⊆ F) (hD : IsDec H D)
    (hne : H.Nonempty) (hout : F \ H ⊆ Y)
    (hl : 2 * D.length + (vs Y).card ≤ 2 + (vs G).card) (hiso : (vs G).card + 2 ≤ (vs F).card) :
    False := by
  refine h.no_red hHF hD hne ?_
  have := Finset.card_le_card (vs_mono hout)
  omega

lemma sym2_ne {a b c d : V} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h; rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases h1 with h | h <;> contradiction
  · rcases h2 with h | h <;> contradiction

theorem close2 (h : MinCE6 F) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F)
    {x₁ w₁ y₁ x₂ w₂ y₂ : V}
    (h1a : s(x₁, w₁) ∈ F) (h1b : s(w₁, y₁) ∈ F) (h1aT : s(x₁, w₁) ∉ Ed k T) (h1bT : s(w₁, y₁) ∉ Ed k T)
    (hxy1 : x₁ ≠ y₁) (h1F : s(x₁, y₁) ∈ F → s(x₁, y₁) ∈ Ed k T) (hw1T : w₁ ∈ T)
    (h2a : s(x₂, w₂) ∈ F) (h2b : s(w₂, y₂) ∈ F) (h2aT : s(x₂, w₂) ∉ Ed k T) (h2bT : s(w₂, y₂) ∉ Ed k T)
    (hxy2 : x₂ ≠ y₂) (h2F : s(x₂, y₂) ∈ F → s(x₂, y₂) ∈ Ed k T) (hw2T : w₂ ∈ T)
    (hww : w₁ ≠ w₂) (hw2x1 : w₂ ≠ x₁) (hw2y1 : w₂ ≠ y₁) (hw1x2 : w₁ ≠ x₂) (hw1y2 : w₁ ≠ y₂)
    (hne : s(x₁, y₁) ≠ s(x₂, y₂))
    (hw1 : w₁ ∉ vs (liftE (liftE F (Ed k T).toFinset x₁ w₁ y₁) ∅ x₂ w₂ y₂))
    (hw2 : w₂ ∉ vs (liftE (liftE F (Ed k T).toFinset x₁ w₁ y₁) ∅ x₂ w₂ y₂))
    (hok : Ok6 (liftE (liftE F (Ed k T).toFinset x₁ w₁ y₁) ∅ x₂ w₂ y₂))
    (hiso : (vs (liftE (liftE F (Ed k T).toFinset x₁ w₁ y₁) ∅ x₂ w₂ y₂)).card + 2 ≤ (vs F).card)
    (hnexc : k = false → ∀ c : List V, c.length = 5 → (∀ f ∈ cyc c, f ∈ F ∧ f ∉ Ed k T) →
      w₁ ∈ c → w₂ ∈ c → (∀ t ∈ c, t ≠ w₁ → t ≠ w₂ → ∀ f ∈ F, t ∈ f → f ∈ cyc c ∨ f ∈ Ed k T) →
      ¬ Exc T c) : False := by
  set E := (Ed k T).toFinset with hE
  set G1 := liftE F E x₁ w₁ y₁ with hG1
  set G := liftE G1 ∅ x₂ w₂ y₂ with hG
  have h1aE : s(x₁, w₁) ∉ E := fun h' => h1aT (List.mem_toFinset.mp h')
  have h1bE : s(w₁, y₁) ∉ E := fun h' => h1bT (List.mem_toFinset.mp h')
  have h2aE : s(x₂, w₂) ∉ E := fun h' => h2aT (List.mem_toFinset.mp h')
  have h2bE : s(w₂, y₂) ∉ E := fun h' => h2bT (List.mem_toFinset.mp h')
  -- desigualdades entre aristas
  have n1 : s(x₂, w₂) ≠ s(w₁, y₁) := sym2_ne (Or.inr hw2y1) (Or.inr hww.symm)
  have n2 : s(x₂, w₂) ≠ s(x₁, w₁) := sym2_ne (Or.inr hww.symm) (Or.inr hw2x1)
  have n3 : s(w₂, y₂) ≠ s(w₁, y₁) := sym2_ne (Or.inl hww.symm) (Or.inl hw2y1)
  have n4 : s(w₂, y₂) ≠ s(x₁, w₁) := sym2_ne (Or.inl hw2x1) (Or.inl hww.symm)
  have n5 : s(x₁, y₁) ≠ s(w₂, y₂) := sym2_ne (Or.inl (Ne.symm hw2x1)) (Or.inr (Ne.symm hw2y1))
  have n6 : s(x₁, y₁) ≠ s(x₂, w₂) := sym2_ne (Or.inr (Ne.symm hw2y1)) (Or.inl (Ne.symm hw2x1))
  have n7 : s(x₁, w₁) ≠ s(x₂, y₂) := sym2_ne (Or.inr hw1y2) (Or.inr hw1x2)
  have n8 : s(w₁, y₁) ≠ s(x₂, y₂) := sym2_ne (Or.inl hw1x2) (Or.inl hw1y2)
  have memG : ∀ f, f ∈ G ↔ f = s(x₂, y₂) ∨ (f ≠ s(w₂, y₂) ∧ f ≠ s(x₂, w₂) ∧
      (f = s(x₁, y₁) ∨ (f ≠ s(w₁, y₁) ∧ f ≠ s(x₁, w₁) ∧ f ∈ F ∧ f ∉ E))) := fun f => by
    rw [hG, mem_liftE, hG1, mem_liftE]; simp
  have h2aG1 : s(x₂, w₂) ∈ G1 := mem_liftE.mpr (Or.inr ⟨n1, n2, h2a, h2aE⟩)
  have h2bG1 : s(w₂, y₂) ∈ G1 := mem_liftE.mpr (Or.inr ⟨n3, n4, h2b, h2bE⟩)
  have hGlt : G.card < F.card := (liftE_card_lt h2aG1 h2bG1 (by simp) (by simp) hxy2).trans
    (liftE_card_lt h1a h1b h1aE h1bE hxy1)
  have hxy1G : s(x₁, y₁) ∈ G := (memG _).mpr (Or.inr ⟨n5, n6, Or.inl rfl⟩)
  have hxy2G : s(x₂, y₂) ∈ G := (memG _).mpr (Or.inl rfl)
  have hx1F : s(x₁, y₁) ∉ F \ E := fun h' => (Finset.mem_sdiff.mp h').2 (List.mem_toFinset.mpr
    (h1F (Finset.mem_sdiff.mp h').1))
  have hx2F : s(x₂, y₂) ∉ F \ E := fun h' => (Finset.mem_sdiff.mp h').2 (List.mem_toFinset.mpr
    (h2F (Finset.mem_sdiff.mp h').1))
  -- an edge of `G` other than the auxiliary ones is in `F − E`
  have genuine : ∀ f ∈ G, f ≠ s(x₁, y₁) → f ≠ s(x₂, y₂) → f ∈ F ∧ f ∉ E := by
    intro f hf h1 h2
    rcases (memG f).mp hf with h' | ⟨-, -, h' | ⟨-, -, hfF, hfE⟩⟩
    · exact absurd h' h2
    · exact absurd h' h1
    · exact ⟨hfF, hfE⟩
  -- an edge of `F − E` that is not from the lifted paths is in `G`
  have inG : ∀ f ∈ F, f ∉ E → f ≠ s(x₁, w₁) → f ≠ s(w₁, y₁) → f ≠ s(x₂, w₂) → f ≠ s(w₂, y₂) → f ∈ G :=
    fun f hfF hfE a b c d => (memG f).mpr (Or.inr ⟨d, c, Or.inr ⟨b, a, hfF, hfE⟩⟩)
  have hHne : ∀ X : Finset (Sym2 V), s(x₁, w₁) ∈ X → (E ∪ X).Nonempty :=
    fun X hX => ⟨_, Finset.mem_union_right _ hX⟩
  by_cases hr : (gr G).Reachable x₁ x₂
  · -- case A: a single component with both auxiliary edges
    set C := cc G x₁ with hCdef
    have hCG : C ⊆ G := comp_subset _ _
    have h1C : s(x₁, y₁) ∈ C := edge_mem_comp hxy1G (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl
    have h2C : s(x₂, y₂) ∈ C := edge_mem_comp hxy2G (Sym2.mem_mk_left _ _) hr
    have hw1C : w₁ ∉ vs C := fun h' => hw1 (vs_mono hCG h')
    have hw2C : w₂ ∉ vs C := fun h' => hw2 (vs_mono hCG h')
    have hCg := h.ih C (lt_of_le_of_lt (Finset.card_le_card hCG) hGlt) (hok.mono hCG) (conn_cc _ _)
    set S := sub1 (sub1 C x₁ y₁ w₁) x₂ y₂ w₂ with hSdef
    have hS : ∀ f ∈ S, f ∈ F ∧ f ∉ E := by
      intro f hf
      simp only [hSdef, sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with ⟨hne2, (⟨hne1, hfC⟩ | rfl | rfl)⟩ | rfl | rfl
      · exact genuine f (hCG hfC) hne1 hne2
      · exact ⟨h1a, h1aE⟩
      · exact ⟨h1b, h1bE⟩
      · exact ⟨h2a, h2aE⟩
      · exact ⟨h2b, h2bE⟩
    have m1 : s(x₁, w₁) ∈ S := mem_sub1_of (by simp [sub1]) n7
    have m2 : s(w₁, y₁) ∈ S := mem_sub1_of (by simp [sub1]) n8
    have m3 : s(x₂, w₂) ∈ S := by simp [hSdef, sub1]
    have m4 : s(w₂, y₂) ∈ S := by simp [hSdef, sub1]
    obtain ⟨D, hD, hl⟩ := core2 hT hCg h1C h2C hne hxy1 hxy2 hw1C hw2C hww hw1T
      (fun f hf hfS => (hS f hfS).2 (List.mem_toFinset.mpr hf))
      (fun hk c h5 hcS hw1c hw2c => by
        have hcS' : ∀ f ∈ cyc c, f ∈ S := fun f hf => by rw [hSdef, ← hcS]; exact List.mem_toFinset.mpr hf
        refine hnexc hk c h5 (fun f hf => ⟨(hS f (hcS' f hf)).1,
          fun hm => (hS f (hcS' f hf)).2 (List.mem_toFinset.mpr hm)⟩) hw1c hw2c ?_
        intro t htc htw1 htw2 f hfF htf
        by_cases hfE : f ∈ E
        · exact Or.inr (List.mem_toFinset.mp hfE)
        have toC : f ∈ S → f ∈ cyc c := fun h' => by rw [hSdef, ← hcS] at h'; exact List.mem_toFinset.mp h'
        by_cases hl1 : f = s(x₁, w₁)
        · exact Or.inl (toC (hl1 ▸ m1))
        by_cases hl2 : f = s(w₁, y₁)
        · exact Or.inl (toC (hl2 ▸ m2))
        by_cases hl3 : f = s(x₂, w₂)
        · exact Or.inl (toC (hl3 ▸ m3))
        by_cases hl4 : f = s(w₂, y₂)
        · exact Or.inl (toC (hl4 ▸ m4))
        have hfG := inG f hfF hfE hl1 hl2 hl3 hl4
        -- `t` is a vertex of the component
        obtain ⟨z, M, hzM⟩ : ∃ z M, c = z :: M := by
          rcases c with _ | ⟨z, M⟩
          · simp at h5
          · exact ⟨z, M, rfl⟩
        obtain ⟨e, he, hte⟩ := exists_edge_of_mem (p := z :: M ++ [z]) (by subst hzM; simp at h5 ⊢)
          (List.mem_append_left _ (hzM ▸ htc))
        have heS : e ∈ S := hcS' e (by rw [hzM, cyc_cons]; exact he)
        have htC : t ∈ vs C := by
          simp only [hSdef, sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton] at heS
          rcases heS with ⟨-, (⟨-, heC⟩ | rfl | rfl)⟩ | rfl | rfl
          · exact mem_vs.mpr ⟨e, heC, hte⟩
          · rcases Sym2.mem_iff.mp hte with rfl | rfl
            exacts [mem_vs.mpr ⟨_, h1C, Sym2.mem_mk_left _ _⟩, absurd rfl htw1]
          · rcases Sym2.mem_iff.mp hte with rfl | rfl
            exacts [absurd rfl htw1, mem_vs.mpr ⟨_, h1C, Sym2.mem_mk_right _ _⟩]
          · rcases Sym2.mem_iff.mp hte with rfl | rfl
            exacts [mem_vs.mpr ⟨_, h2C, Sym2.mem_mk_left _ _⟩, absurd rfl htw2]
          · rcases Sym2.mem_iff.mp hte with rfl | rfl
            exacts [absurd rfl htw2, mem_vs.mpr ⟨_, h2C, Sym2.mem_mk_right _ _⟩]
        have hfC : f ∈ C := by
          have := edge_mem_comp hfG htf (SimpleGraph.Reachable.rfl (G := gr G) (u := t))
          rwa [cc_eq_of_vs htC] at this
        have hf1 : f ≠ s(x₁, y₁) := fun e' => hfE (List.mem_toFinset.mpr (by rw [e'] at hfF ⊢; exact h1F hfF))
        have hf2 : f ≠ s(x₂, y₂) := fun e' => hfE (List.mem_toFinset.mpr (by rw [e'] at hfF ⊢; exact h2F hfF))
        have hfS : f ∈ S := by
          simp only [hSdef, sub1, Finset.mem_union, Finset.mem_erase]
          exact Or.inl ⟨hf2, Or.inl ⟨hf1, hfC⟩⟩
        exact Or.inl (toC hfS))
    refine h.no_red_G (G := G) (Y := G \ C)
      (Finset.union_subset (fun f hf => hTF f (List.mem_toFinset.mp hf)) fun f hf => (hS f hf).1)
      hD (hHne S m1) ?_ ?_ hiso
    · intro f hf
      obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
      have hfE : f ∉ E := fun h' => hfH (Finset.mem_union_left _ h')
      have hfS : f ∉ S := fun h' => hfH (Finset.mem_union_right _ h')
      have hfG := inG f hfF hfE (fun e => hfS (e ▸ m1)) (fun e => hfS (e ▸ m2)) (fun e => hfS (e ▸ m3))
        (fun e => hfS (e ▸ m4))
      refine Finset.mem_sdiff.mpr ⟨hfG, fun hfC => ?_⟩
      by_cases e1 : f = s(x₁, y₁)
      · exact hx1F (e1 ▸ Finset.mem_sdiff.mpr ⟨hfF, hfE⟩)
      by_cases e2 : f = s(x₂, y₂)
      · exact hx2F (e2 ▸ Finset.mem_sdiff.mpr ⟨hfF, hfE⟩)
      exact hfS (mem_sub1_of (mem_sub1_of hfC e1) e2)
    · have e1 : (vs G).card = (vs C).card + (vs (G \ C)).card := vs_split G x₁
      omega
  · -- case B: two components
    set C₁ := cc G x₁ with hC1def
    have hC1G : C₁ ⊆ G := comp_subset _ _
    have h1C : s(x₁, y₁) ∈ C₁ := edge_mem_comp hxy1G (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl
    have h2C1 : s(x₂, y₂) ∉ C₁ := fun h' => hr ((mem_cc.mp h').2 x₂ (Sym2.mem_mk_left _ _))
    have hx2R : x₂ ∈ vs (G \ C₁) := mem_vs.mpr ⟨_, Finset.mem_sdiff.mpr ⟨hxy2G, h2C1⟩, Sym2.mem_mk_left _ _⟩
    set C₂ := cc (G \ C₁) x₂ with hC2def
    have hC2R : C₂ ⊆ G \ C₁ := comp_subset _ _
    have hC2G : C₂ ⊆ G := hC2R.trans Finset.sdiff_subset
    have h2C : s(x₂, y₂) ∈ C₂ := edge_mem_comp (Finset.mem_sdiff.mpr ⟨hxy2G, h2C1⟩) (Sym2.mem_mk_left _ _)
      SimpleGraph.Reachable.rfl
    have hC12 : ∀ f ∈ C₂, f ∉ C₁ := fun f hf => (Finset.mem_sdiff.mp (hC2R hf)).2
    have hw1C : w₁ ∉ vs C₁ := fun h' => hw1 (vs_mono hC1G h')
    have hw2C : w₂ ∉ vs C₂ := fun h' => hw2 (vs_mono hC2G h')
    have hC1g := h.ih C₁ (lt_of_le_of_lt (Finset.card_le_card hC1G) hGlt) (hok.mono hC1G) (conn_cc _ _)
    have hC2g := h.ih C₂ (lt_of_le_of_lt (Finset.card_le_card hC2G) hGlt) (hok.mono hC2G) (conn_cc _ _)
    set S₁ := sub1 C₁ x₁ y₁ w₁ with hS1def
    set S₂ := sub1 C₂ x₂ y₂ w₂ with hS2def
    have hS1 : ∀ f ∈ S₁, f ∈ F ∧ f ∉ E := by
      intro f hf
      simp only [hS1def, sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with ⟨hne1, hfC⟩ | rfl | rfl
      · exact genuine f (hC1G hfC) hne1 (fun e => h2C1 (e ▸ hfC))
      · exact ⟨h1a, h1aE⟩
      · exact ⟨h1b, h1bE⟩
    have hS2 : ∀ f ∈ S₂, f ∈ F ∧ f ∉ E := by
      intro f hf
      simp only [hS2def, sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with ⟨hne2, hfC⟩ | rfl | rfl
      · exact genuine f (hC2G hfC) (fun e => hC12 f hfC (e ▸ h1C)) hne2
      · exact ⟨h2a, h2aE⟩
      · exact ⟨h2b, h2bE⟩
    -- the edges of the lifted paths are not in `G`
    have hy2C : y₂ ∈ vs C₂ := mem_vs.mpr ⟨_, h2C, Sym2.mem_mk_right _ _⟩
    have hx2C : x₂ ∈ vs C₂ := mem_vs.mpr ⟨_, h2C, Sym2.mem_mk_left _ _⟩
    have hy1C : y₁ ∈ vs C₁ := mem_vs.mpr ⟨_, h1C, Sym2.mem_mk_right _ _⟩
    have hx1C : x₁ ∈ vs C₁ := mem_vs.mpr ⟨_, h1C, Sym2.mem_mk_left _ _⟩
    have o1 : s(x₁, w₁) ∉ G := fun hm => by
      rcases (memG _).mp hm with e | ⟨-, -, e | ⟨-, e, -⟩⟩
      · exact n7 e
      · exact hw1C (by rw [Sym2.eq_iff] at e; rcases e with ⟨-, e⟩ | ⟨-, e⟩ <;> [exact e ▸ hy1C; exact e ▸ hx1C])
      · exact e rfl
    have o2 : s(w₁, y₁) ∉ G := fun hm => by
      rcases (memG _).mp hm with e | ⟨-, -, e | ⟨e, -, -⟩⟩
      · exact n8 e
      · exact hw1C (by rw [Sym2.eq_iff] at e; rcases e with ⟨e, -⟩ | ⟨e, -⟩ <;> [exact e ▸ hx1C; exact e ▸ hy1C])
      · exact e rfl
    have o3 : s(x₂, w₂) ∉ G := fun hm => by
      rcases (memG _).mp hm with e | ⟨-, e, -⟩
      · exact hw2C (by rw [Sym2.eq_iff] at e; rcases e with ⟨-, e⟩ | ⟨-, e⟩ <;> [exact e ▸ hy2C; exact e ▸ hx2C])
      · exact e rfl
    have o4 : s(w₂, y₂) ∉ G := fun hm => by
      rcases (memG _).mp hm with e | ⟨e, -, -⟩
      · exact hw2C (by rw [Sym2.eq_iff] at e; rcases e with ⟨e, -⟩ | ⟨e, -⟩ <;> [exact e ▸ hx2C; exact e ▸ hy2C])
      · exact e rfl
    obtain ⟨D₁, hD₁, hl₁⟩ := core1 hT hC1g h1C hxy1 hw1C hw1T
      (fun f hf hfS => (hS1 f hfS).2 (List.mem_toFinset.mpr hf))
    have hdis12 : Disjoint (E ∪ S₁) S₂ := by
      rw [Finset.disjoint_left]
      intro f hf hf2
      rcases Finset.mem_union.mp hf with hfE | hf1
      · exact (hS2 f hf2).2 hfE
      · simp only [hS1def, hS2def, sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton] at hf1 hf2
        rcases hf1 with ⟨-, hfC1⟩ | rfl | rfl <;> rcases hf2 with ⟨-, hfC2⟩ | e | e
        · exact hC12 f hfC2 hfC1
        · exact o3 (e ▸ hC1G hfC1)
        · exact o4 (e ▸ hC1G hfC1)
        · exact o1 (hC2G hfC2)
        · exact n2 e.symm
        · exact n4 e.symm
        · exact o2 (hC2G hfC2)
        · exact n1 e.symm
        · exact n3 e.symm
    obtain ⟨D, hD, hl⟩ := absorb1_6 hD₁ hC2g h2C hxy2 hw2C
      (vs_mono Finset.subset_union_left (mem_vs_Ed hT hw2T)) hdis12
    have m1 : s(x₁, w₁) ∈ S₁ := by simp [hS1def, sub1]
    have m2 : s(w₁, y₁) ∈ S₁ := by simp [hS1def, sub1]
    have m3 : s(x₂, w₂) ∈ S₂ := by simp [hS2def, sub1]
    have m4 : s(w₂, y₂) ∈ S₂ := by simp [hS2def, sub1]
    refine h.no_red_G (G := G) (Y := (G \ C₁) \ C₂)
      (Finset.union_subset (Finset.union_subset (fun f hf => hTF f (List.mem_toFinset.mp hf))
        fun f hf => (hS1 f hf).1) fun f hf => (hS2 f hf).1)
      hD ⟨_, Finset.mem_union_left _ (Finset.mem_union_right _ m1)⟩ ?_ ?_ hiso
    · intro f hf
      obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
      have hfE : f ∉ E := fun h' => hfH (Finset.mem_union_left _ (Finset.mem_union_left _ h'))
      have hf1 : f ∉ S₁ := fun h' => hfH (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
      have hf2 : f ∉ S₂ := fun h' => hfH (Finset.mem_union_right _ h')
      have hfG := inG f hfF hfE (fun e => hf1 (e ▸ m1)) (fun e => hf1 (e ▸ m2)) (fun e => hf2 (e ▸ m3))
        (fun e => hf2 (e ▸ m4))
      have hfFE : f ∈ F \ E := Finset.mem_sdiff.mpr ⟨hfF, hfE⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hfG, fun hfC => ?_⟩, fun hfC => ?_⟩
      · by_cases e1 : f = s(x₁, y₁)
        · exact hx1F (e1 ▸ hfFE)
        · exact hf1 (mem_sub1_of hfC e1)
      · by_cases e2 : f = s(x₂, y₂)
        · exact hx2F (e2 ▸ hfFE)
        · exact hf2 (mem_sub1_of hfC e2)
    · have e1 : (vs G).card = (vs C₁).card + (vs (G \ C₁)).card := vs_split G x₁
      have e2 : (vs (G \ C₁)).card = (vs C₂).card + (vs ((G \ C₁) \ C₂)).card := vs_split (G \ C₁) x₂
      omega

end MinCE6

end LeanAportes.GallaiTwoDegenerate
