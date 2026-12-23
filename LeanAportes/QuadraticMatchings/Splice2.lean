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

public import LeanAportes.QuadraticMatchings.Splice

@[expose] public section

/-! The splicing lemma itself. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {V : Type*} [DecidableEq V]

lemma subset_verts {M : Finset (Finset V)} {e : Finset V} (he : e ∈ M) : e ⊆ verts M :=
  fun _ hx => mem_verts.mpr ⟨e, he, hx⟩

lemma deg_eq_zero {F : Finset (Finset V)} {v : V} (h : ∀ e ∈ F, v ∉ e) : deg F v = 0 := by
  rw [deg, card_eq_zero, filter_eq_empty_iff]; exact h

lemma subset_union_of_cross {A B e : Finset V} (hAB : Disjoint A B) (he : #e = 2)
    (hA : #(e ∩ A) = 1) (hB : #(e ∩ B) = 1) : e ⊆ A ∪ B := by
  have h1 : e ∩ (A ∪ B) = e := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [inter_union_distrib_left,
      card_union_of_disjoint (hAB.mono inter_subset_right inter_subset_right), hA, hB, he]
  intro x hx
  have : x ∈ e ∩ (A ∪ B) := by rw [h1]; exact hx
  exact (mem_inter.mp this).2

/-- Lemma 3.3 of Dvořák and Fink: a spanning cycle of `B` through a matching `P'` on the
`B`-ends of a nonempty cross matching `N`, and spanning cycles of `A` through any matching on the
`A`-ends, give a spanning cycle of `A ∪ B` through `N`. -/
theorem splice {G : SimpleGraph V} {A B : Finset V} (hAB : Disjoint A B)
    {RA RB N : Finset (Finset V)}
    (hN : IsMatching N) (hNA : ∀ e ∈ N, #(e ∩ A) = 1) (hNB : ∀ e ∈ N, #(e ∩ B) = 1)
    (hNne : N.Nonempty)
    (hRAU : ∀ e ∈ RA, ¬ e ⊆ verts N) (hRBT : ∀ e ∈ RB, ¬ e ⊆ verts N)
    {P' : Finset (Finset V)} (hP' : IsMatching P') (hP'v : verts P' = verts N ∩ B)
    (hB : Ext G B (RB ∪ P'))
    (hA : ∀ P'' : Finset (Finset V), IsMatching P'' → verts P'' = verts N ∩ A →
      Ext G A (RA ∪ P'')) :
    Ext G (A ∪ B) (RA ∪ RB ∪ N) := by
  classical
  obtain ⟨FB, hFB⟩ := hB
  set T := verts N ∩ B with hT
  have hP'sub : P' ⊆ FB := subset_union_right.trans hFB.sub
  -- pairing of the `B`-ends along the components of `FB \ P'`
  have hsubB : ∀ f ∈ FB \ P', f ⊆ B := fun f hf => hFB.sub_W f (mem_sdiff.mp hf).1
  have hTSB : TwoSets (FB \ P') := fun f hf => hFB.two_sets f (mem_sdiff.mp hf).1
  have hdegB : ∀ v ∈ B, deg (FB \ P') v = if v ∈ verts P' then 1 else 2 := by
    intro v hv
    rw [deg_sdiff hP'sub, hFB.two v hv, deg_matching hP' v]; split_ifs <;> rfl
  obtain ⟨PT, hPTm, hPTv, hPTL⟩ := exists_pairing (Linked (FB \ P')) (Linked.refl _)
    (fun _ _ h => h.symm) (fun _ _ _ h₁ h₂ => h₁.trans h₂) T (by
      intro t _
      have he := even_card_odd_deg hTSB (closed_comp hsubB t)
      convert he using 2
      ext v
      simp only [comp, mem_filter]
      constructor
      · rintro ⟨hvT, hL⟩
        have hvB := (mem_inter.mp hvT).2
        have hvP : v ∈ verts P' := by rw [hP'v]; exact hvT
        refine ⟨⟨hvB, hL⟩, ?_⟩
        rw [hdegB v hvB, ite_eq_left hvP]; exact odd_one
      · rintro ⟨⟨hvB, hL⟩, hodd⟩
        refine ⟨?_, hL⟩
        by_contra hvT
        have hvP : v ∉ verts P' := by rw [hP'v]; exact hvT
        rw [hdegB v hvB, ite_eq_right hvP] at hodd
        exact absurd hodd (by decide))
  -- the partner map from `B`-ends to `A`-ends
  have hpart : ∀ b ∈ T, ∃ a, a ∈ A ∧ ∃ e ∈ N, b ∈ e ∧ a ∈ e := by
    intro b hb
    obtain ⟨e, he, hbe⟩ := mem_verts.mp (mem_inter.mp hb).1
    obtain ⟨a, ha⟩ := card_eq_one.mp (hNA e he)
    have : a ∈ e ∩ A := by rw [ha]; exact mem_singleton_self a
    exact ⟨a, (mem_inter.mp this).2, e, he, hbe, (mem_inter.mp this).1⟩
  choose! ν hνA hνe using hpart
  have hN_eq : ∀ e ∈ N, ∀ f ∈ N, ∀ x ∈ e, x ∈ f → e = f := by
    intro e he f hf x hxe hxf
    by_contra hne
    exact disjoint_left.mp (hN.2 e he f hf hne) hxe hxf
  have hinj : Set.InjOn ν T := by
    intro b hb b' hb' hbb
    obtain ⟨e, he, hbe, hνe1⟩ := hνe b hb
    obtain ⟨e', he', hbe', hνe2⟩ := hνe b' hb'
    have hee : e = e' := hN_eq e he e' he' _ hνe1 (hbb ▸ hνe2)
    subst hee
    exact card_le_one.mp (hNB e he).le b (mem_inter.mpr ⟨hbe, (mem_inter.mp hb).2⟩) b'
      (mem_inter.mpr ⟨hbe', (mem_inter.mp hb').2⟩)
  have himage : T.image ν = verts N ∩ A := by
    ext a
    simp only [mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨e, he, _, hνe1⟩ := hνe b hb
      exact mem_inter.mpr ⟨mem_verts.mpr ⟨e, he, hνe1⟩, hνA b hb⟩
    · intro ha
      obtain ⟨e, he, hae⟩ := mem_verts.mp (mem_inter.mp ha).1
      obtain ⟨b, hb⟩ := card_eq_one.mp (hNB e he)
      have hbeB : b ∈ e ∩ B := by rw [hb]; exact mem_singleton_self b
      have hbT : b ∈ T := mem_inter.mpr ⟨mem_verts.mpr ⟨e, he, (mem_inter.mp hbeB).1⟩,
        (mem_inter.mp hbeB).2⟩
      refine ⟨b, hbT, ?_⟩
      obtain ⟨e', he', hbe', hνe1⟩ := hνe b hbT
      have hee : e = e' := hN_eq e he e' he' b (mem_inter.mp hbeB).1 hbe'
      subst hee
      exact card_le_one.mp (hNA e he).le _ (mem_inter.mpr ⟨hνe1, hνA b hbT⟩) a
        (mem_inter.mpr ⟨hae, (mem_inter.mp ha).2⟩)
  -- the matching on the `A`-ends
  set P'' := PT.image (image ν) with hP''def
  have hpT : ∀ p ∈ PT, p ⊆ T := fun p hp => hPTv ▸ subset_verts hp
  have hP''m : IsMatching P'' := by
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
      rw [card_image_of_injOn (hinj.mono (hpT p hp)), hPTm.1 p hp]
    · intro f hf f' hf' hff
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hf'
      have hpp : p ≠ p' := by rintro rfl; exact hff rfl
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      obtain ⟨b', hb', hbb⟩ := mem_image.mp hx'
      have := hinj (hpT p' hp' hb') (hpT p hp hb) hbb
      subst this
      exact disjoint_left.mp (hPTm.2 p hp p' hp' hpp) hb hb'
  have hP''v : verts P'' = verts N ∩ A := by
    rw [← himage, ← hPTv]
    ext x
    simp only [mem_verts, hP''def, mem_image]
    constructor
    · rintro ⟨f, ⟨p, hp, rfl⟩, hx⟩
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact ⟨b, ⟨p, hp, hb⟩, rfl⟩
    · rintro ⟨b, ⟨p, hp, hb⟩, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, mem_image_of_mem ν hb⟩
  obtain ⟨FA, hFA⟩ := hA P'' hP''m hP''v
  have hP''sub : P'' ⊆ FA := subset_union_right.trans hFA.sub
  -- the spliced cycle
  refine ⟨(FA \ P'') ∪ N ∪ (FB \ P'), ?_⟩
  have hNAB : ∀ e ∈ N, e ⊆ A ∪ B := fun e he =>
    subset_union_of_cross hAB (hN.1 e he) (hNA e he) (hNB e he)
  have hmeetB : ∀ e ∈ N, ∃ x ∈ e, x ∈ B := by
    intro e he
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hNB e he]; exact one_pos : 0 < #(e ∩ B))
    exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  have hmeetA : ∀ e ∈ N, ∃ x ∈ e, x ∈ A := by
    intro e he
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hNA e he]; exact one_pos : 0 < #(e ∩ A))
    exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  have hd1 : Disjoint (FA \ P'') N := by
    rw [disjoint_left]
    intro e he heN
    obtain ⟨x, hx, hxB⟩ := hmeetB e heN
    exact disjoint_left.mp hAB (hFA.sub_W e (mem_sdiff.mp he).1 hx) hxB
  have hd2 : Disjoint ((FA \ P'') ∪ N) (FB \ P') := by
    rw [disjoint_left]
    intro e he heB
    rcases mem_union.mp he with he | heN
    · obtain ⟨x, hx⟩ : e.Nonempty := card_pos.mp (by rw [hFA.two_sets e (mem_sdiff.mp he).1]; omega)
      exact disjoint_left.mp hAB (hFA.sub_W e (mem_sdiff.mp he).1 hx) (hsubB e heB hx)
    · obtain ⟨x, hx, hxA⟩ := hmeetA e heN
      exact disjoint_left.mp hAB hxA (hsubB e heB hx)
  have hRAP : ∀ e ∈ RA, e ∉ P'' := by
    intro e he heP
    exact hRAU e he ((subset_verts heP).trans (by rw [hP''v]; exact inter_subset_left))
  have hRBP : ∀ e ∈ RB, e ∉ P' := by
    intro e he heP
    exact hRBT e he ((subset_verts heP).trans (by rw [hP'v]; exact inter_subset_left))
  have hlinkA : ∀ a ∈ A, ∀ a' ∈ A, Linked ((FA \ P'') ∪ N ∪ (FB \ P')) a a' := by
    have key : ∀ u w, Step FA u w → Linked ((FA \ P'') ∪ N ∪ (FB \ P')) u w := by
      rintro u w ⟨e, he, hu, hw⟩
      by_cases heP : e ∈ P''
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp heP
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
        obtain ⟨b', hb', rfl⟩ := mem_image.mp hw
        have hL : Linked (FB \ P') b b' := hPTL p hp b hb b' hb'
        obtain ⟨e1, he1, hb1, hν1⟩ := hνe b (hpT p hp hb)
        obtain ⟨e2, he2, hb2, hν2⟩ := hνe b' (hpT p hp hb')
        have hN1 : e1 ∈ (FA \ P'') ∪ N ∪ (FB \ P') := mem_union_left _ (mem_union_right _ he1)
        have hN2 : e2 ∈ (FA \ P'') ∪ N ∪ (FB \ P') := mem_union_left _ (mem_union_right _ he2)
        exact (Linked.of_mem hN1 hν1 hb1).trans
          ((hL.mono subset_union_right).trans (Linked.of_mem hN2 hb2 hν2))
      · exact Linked.of_mem (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨he, heP⟩))) hu hw
    have hmono : ∀ a a', Linked FA a a' → Linked ((FA \ P'') ∪ N ∪ (FB \ P')) a a' := by
      intro a a' h
      induction h with
      | refl => exact Linked.refl _ _
      | tail _ hs ih => exact ih.trans (key _ _ hs)
    intro a ha a' ha'
    exact hmono a a' (hFA.conn a ha a' ha')
  have hP'ne : P'.Nonempty := by
    obtain ⟨e, he⟩ := hNne
    obtain ⟨x, hx, hxB⟩ := hmeetB e he
    have : x ∈ verts P' := by rw [hP'v]; exact mem_inter.mpr ⟨mem_verts.mpr ⟨e, he, hx⟩, hxB⟩
    obtain ⟨f, hf, _⟩ := mem_verts.mp this
    exact ⟨f, hf⟩
  have hreachA : ∀ z ∈ A ∪ B, ∃ a ∈ A, Linked ((FA \ P'') ∪ N ∪ (FB \ P')) z a := by
    intro z hz
    rcases mem_union.mp hz with hzA | hzB
    · exact ⟨z, hzA, Linked.refl _ _⟩
    · obtain ⟨e, heP, w, hwe, hL⟩ := hFB.linked_to_removed hP'sub hP'ne hzB
      have hwT : w ∈ T := by
        have h := mem_verts.mpr ⟨e, heP, hwe⟩; rw [hP'v] at h; exact h
      obtain ⟨e1, he1, hw1, hν1⟩ := hνe w hwT
      exact ⟨ν w, hνA w hwT, (hL.mono subset_union_right).trans
        (Linked.of_mem (mem_union_left _ (mem_union_right _ he1)) hw1 hν1)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [mem_union, mem_sdiff] at he
    rcases he with (⟨he, _⟩ | he) | ⟨he, _⟩
    · exact hFA.two_sets e he
    · exact hN.1 e he
    · exact hFB.two_sets e he
  · intro e he
    simp only [mem_union, mem_sdiff] at he
    rcases he with (⟨he, _⟩ | he) | ⟨he, _⟩
    · exact (hFA.sub_W e he).trans subset_union_left
    · exact hNAB e he
    · exact (hFB.sub_W e he).trans subset_union_right
  · intro e he
    simp only [mem_union] at he
    rcases he with (he | he) | he
    · exact mem_union_left _ (mem_union_left _
        (mem_sdiff.mpr ⟨hFA.sub (mem_union_left _ he), hRAP e he⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hFB.sub (mem_union_left _ he), hRBP e he⟩)
    · exact mem_union_left _ (mem_union_right _ he)
  · intro e he heR
    simp only [mem_union, not_or] at heR
    simp only [mem_union, mem_sdiff] at he
    rcases he with (⟨he, heP⟩ | he) | ⟨he, heP⟩
    · exact hFA.short e he (by simp [heR.1.1, heP])
    · exact absurd he heR.2
    · exact hFB.short e he (by simp [heR.1.2, heP])
  · intro v hv
    rw [deg_union hd2, deg_union hd1]
    rcases mem_union.mp hv with hvA | hvB
    · have hvB : v ∉ B := disjoint_left.mp hAB hvA
      rw [deg_sdiff hP''sub, hFA.two v hvA, deg_matching hP''m, deg_matching hN,
        deg_eq_zero (fun e he hve => hvB (hsubB e he hve)), hP''v]
      by_cases hvN : v ∈ verts N
      · rw [ite_eq_left (mem_inter.mpr ⟨hvN, hvA⟩), ite_eq_left hvN]
      · rw [ite_eq_right (fun h => hvN (mem_inter.mp h).1), ite_eq_right hvN]
    · have hvA : v ∉ A := fun h => disjoint_left.mp hAB h hvB
      rw [deg_eq_zero (fun e he hve => hvA (hFA.sub_W e (mem_sdiff.mp he).1 hve)),
        hdegB v hvB, deg_matching hN, hP'v]
      by_cases hvN : v ∈ verts N
      · rw [ite_eq_left (mem_inter.mpr ⟨hvN, hvB⟩), ite_eq_left hvN]
      · rw [ite_eq_right (fun h => hvN (mem_inter.mp h).1), ite_eq_right hvN]
  · intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := hreachA x hx
    obtain ⟨a', ha', hya⟩ := hreachA y hy
    exact hxa.trans ((hlinkA a ha a' ha').trans hya.symm)

end LeanAportes.QuadraticMatchings
