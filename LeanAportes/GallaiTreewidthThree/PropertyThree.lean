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

public import LeanAportes.GallaiTreewidthThree.OddExtension

@[expose] public section

/-! # Property 3

If `N(u) = {a, b, c}` and `N(v) = {a, b, d}` for two non-adjacent terminals, `a` has odd degree. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma sym2_ne_l {p q r t : V} (h1 : p ≠ r) (h2 : p ≠ t) : s(p, q) ≠ s(r, t) := by
  intro h; rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
  · exact h1 h
  · exact h2 h

lemma sym2_ne_r {p q r t : V} (h1 : q ≠ r) (h2 : q ≠ t) : s(p, q) ≠ s(r, t) := by
  intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
  · exact h2 h
  · exact h1 h

lemma deg_del2 {F : Finset (Sym2 V)} {u v a : V} (hau : s(a, u) ∈ F) (hav : s(a, v) ∈ F) (hua : u ≠ a)
    (hva : v ≠ a) (huv : u ≠ v) : deg (del2 F u v) a + 2 = deg F a := by
  have h1 := deg_erase_add hau a
  have h2 := deg_erase_add (Finset.mem_erase.mpr ⟨(show s(a, v) ≠ s(a, u) from sym2_ne_r hva huv.symm), hav⟩) a
  rw [if_pos (Sym2.mem_mk_left _ _)] at h1 h2
  have heq : deg (del2 F u v) a = deg ((F.erase s(a, u)).erase s(a, v)) a := by
    unfold deg
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_del2, Finset.mem_erase]
    constructor
    · rintro ⟨⟨heF, heu, hev⟩, hae⟩
      exact ⟨⟨fun h => hev (h ▸ Sym2.mem_mk_right _ _), fun h => heu (h ▸ Sym2.mem_mk_right _ _), heF⟩, hae⟩
    · rintro ⟨⟨hne2, hne1, heF⟩, hae⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hae
      refine ⟨⟨heF, fun h => ?_, fun h => ?_⟩, hae⟩
      · rcases Sym2.mem_iff.mp h with h | h
        · exact hua h
        · exact hne1 (by rw [h])
      · rcases Sym2.mem_iff.mp h with h | h
        · exact hva h
        · exact hne2 (by rw [h])
  omega

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Case `ac` is not an edge: lift `a u c`. -/
theorem prop3_lift (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c d : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hNu : nb F u = {a, b, c}) (hNv : nb F v = {a, b, d})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hacT : s(a, c) ∈ Te) (hacF : s(a, c) ∉ F) (heven : deg F a % 2 = 0) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨haV, hbV, hdV⟩ := mem3 hNv
  have hu_ : ∀ w, w ∈ nb F u ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNu]; simp
  have hv_ : ∀ w, w ∈ nb F v ↔ w = a ∨ w = b ∨ w = d := by intro w; rw [hNv]; simp
  have hll := h.loopless
  have hne : ∀ {p q : V}, q ∈ nb F p → q ≠ p := fun hq => h.nb_ne hq
  have hne' : ∀ {p q r : V}, q ∈ nb F p → s(p, r) ∉ F → q ≠ r := by
    intro p q r hq hpr hqr; subst hqr; exact hpr (mem_nb.mp hq)
  have hnvu : s(v, u) ∉ F := by rw [Sym2.eq_swap]; exact hnuv
  set G := insert s(a, c) (del2 F u v) with hG
  have hGu : ∀ e ∈ G, u ∉ e := by
    intro e he; rw [hG, Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [Sym2.mem_iff, not_or]; exact ⟨(hne haN).symm, (hne hcN).symm⟩
    · exact (mem_del2.mp he).2.1
  have hGv : ∀ e ∈ G, v ∉ e := by
    intro e he; rw [hG, Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [Sym2.mem_iff, not_or]; exact ⟨(hne haV).symm, (hne' hcN hnuv).symm⟩
    · exact (mem_del2.mp he).2.2
  have hvsG : ∀ x ∈ vs (cc G a), x ≠ u ∧ x ≠ v := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_vs.mp hx
    exact ⟨fun h' => hGu e (comp_subset G a he) (h' ▸ hxe), fun h' => hGv e (comp_subset G a he) (h' ▸ hxe)⟩
  have hdeg : deg G a % 2 = 1 := by
    have h1 := deg_del2 (u := u) (v := v) (by rw [Sym2.eq_swap]; exact mem_nb.mp haN)
      (by rw [Sym2.eq_swap]; exact mem_nb.mp haV) (hne haN).symm (hne haV).symm huv
    have h2 := deg_insert_of_notMem (F := del2 F u v) (fun h' => hacF (del2_sub h')) a
    simp only [Sym2.mem_mk_left, if_true] at h2
    rw [hG, h2]; omega
  have hcF : c ∈ vs F := mem_vs.mpr ⟨_, mem_nb.mp hcN, Sym2.mem_mk_right _ _⟩
  have haF : a ∈ vs F := mem_vs.mpr ⟨_, mem_nb.mp haN, Sym2.mem_mk_right _ _⟩
  have hCF : vs (cc G a) ⊆ vs F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_vs.mp hx
    have heG := comp_subset G a he
    rw [hG, Finset.mem_insert] at heG
    rcases heG with rfl | heG
    · rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact haF
      · exact hcF
    · exact mem_vs.mpr ⟨e, del2_sub heG, hxe⟩
  have hQ : IsP [u, b, v, d] := by
    have hub : u ≠ b := (hne hbN).symm
    have hud : u ≠ d := (hne' hdV hnvu).symm
    have hbv : b ≠ v := hne hbV
    have hvd : v ≠ d := (hne hdV).symm
    exact ⟨by simp [hub, huv, hud, hbv, hbd, hvd], by simp⟩
  have hQe : pedges [u, b, v, d] = [s(u, b), s(b, v), s(v, d)] := rfl
  have hCe : ∀ e ∈ cc G a, u ∉ e ∧ v ∉ e := fun e he => ⟨hGu e (comp_subset G a he), hGv e (comp_subset G a he)⟩
  refine h.odd_red hT (G := G) (w := c) (z1 := u) (z2 := v) ?_ hdeg (Finset.mem_insert_self _ _) hac
    (fun h' => (hvsG u h').1 rfl) (fun h' => (hvsG v h').2 rfl) huv
    (mem_vs.mpr ⟨_, mem_nb.mp haN, Sym2.mem_mk_left _ _⟩) (mem_vs.mpr ⟨_, mem_nb.mp haV, Sym2.mem_mk_left _ _⟩)
    hCF hQ ?_ ?_ ?_
  · intro e he; rw [hG, Finset.mem_insert] at he
    rcases he with rfl | he
    · exact hacT
    · exact hFT (del2_sub he)
  · intro e he hH
    rw [hQe] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [sub1, Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hH
    rcases he with rfl | rfl | rfl
    · rcases hH with h' | ⟨-, h'⟩ | h' | h'
      · exact sym2_ne_l (Ne.symm (hne haN)) huv h'
      · exact (hCe _ h').1 (Sym2.mem_mk_left _ _)
      · exact sym2_ne_r hab.symm (hne hbN) h'
      · exact sym2_ne_r (hne hbN) hbc h'
    · rcases hH with h' | ⟨-, h'⟩ | h' | h'
      · exact sym2_ne_l hab.symm (hne hbV) h'
      · exact (hCe _ h').2 (Sym2.mem_mk_right _ _)
      · exact sym2_ne_l hab.symm (hne hbN) h'
      · exact sym2_ne_l (hne hbN) hbc h'
    · rcases hH with h' | ⟨-, h'⟩ | h' | h'
      · exact sym2_ne_r had.symm (hne hdV) h'
      · exact (hCe _ h').2 (Sym2.mem_mk_left _ _)
      · exact sym2_ne_l (Ne.symm (hne haV)) huv.symm h'
      · exact sym2_ne_l huv.symm (Ne.symm (hne' hcN hnuv)) h'
  · intro e he
    simp only [sub1, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      List.mem_toFinset] at he
    rcases he with (rfl | ⟨hne1, he⟩ | rfl | rfl) | he
    · rw [Sym2.eq_swap]; exact mem_nb.mp haV
    · have := comp_subset G a he
      rw [hG, Finset.mem_insert] at this
      rcases this with h' | h'
      · exact absurd h' hne1
      · exact del2_sub h'
    · rw [Sym2.eq_swap]; exact mem_nb.mp haN
    · exact mem_nb.mp hcN
    · rw [hQe] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact mem_nb.mp hbN
      · rw [Sym2.eq_swap]; exact mem_nb.mp hbV
      · exact mem_nb.mp hdV
  · intro f hf x hxf hxX
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    have hH1 : s(a, v) ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪ (pedges [u, b, v, d]).toFinset := by simp
    have hH2 : s(a, u) ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪ (pedges [u, b, v, d]).toFinset := by simp [sub1]
    have hH3 : s(u, c) ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪ (pedges [u, b, v, d]).toFinset := by simp [sub1]
    have hHQ : ∀ g ∈ pedges [u, b, v, d], g ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪
        (pedges [u, b, v, d]).toFinset := fun g hg => Finset.mem_union_right _ (List.mem_toFinset.mpr hg)
    have hfu : u ∉ f := by
      intro huf
      obtain ⟨y, rfl, hy⟩ := edge_at hfF huf
      rcases (hu_ y).mp hy with hy' | hy' | hy' <;> rw [hy'] at hfH
      · exact hfH (by rw [show s(u, a) = s(a, u) from Sym2.eq_swap]; exact hH2)
      · exact hfH (hHQ _ (by rw [hQe]; simp))
      · exact hfH hH3
    have hfv : v ∉ f := by
      intro hvf
      obtain ⟨y, rfl, hy⟩ := edge_at hfF hvf
      rcases (hv_ y).mp hy with hy' | hy' | hy' <;> rw [hy'] at hfH
      · exact hfH (by rw [show s(v, a) = s(a, v) from Sym2.eq_swap]; exact hH1)
      · exact hfH (hHQ _ (by rw [hQe]; simp [Sym2.eq_iff]))
      · exact hfH (hHQ _ (by rw [hQe]; simp))
    simp only [Finset.mem_insert] at hxX
    rcases hxX with rfl | rfl | hxC
    · exact hfu hxf
    · exact hfv hxf
    · obtain ⟨e, he, hxe⟩ := mem_vs.mp hxC
      have hfG : f ∈ G := Finset.mem_insert_of_mem (mem_del2.mpr ⟨hfF, hfu, hfv⟩)
      have hfC : f ∈ cc G a := edge_mem_comp hfG hxf ((mem_cc.mp he).2 x hxe)
      refine hfH (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
      simp only [sub1, Finset.mem_union, Finset.mem_erase]
      exact Or.inl ⟨fun h' => hacF (h' ▸ hfF), hfC⟩

/-- Case `ac` and `ad` edges: remove `ad` and treat `ac` as lifted over `u`. -/
theorem prop3_both (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c d : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hNu : nb F u = {a, b, c}) (hNv : nb F v = {a, b, d})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hacF : s(a, c) ∈ F) (hadF : s(a, d) ∈ F) (heven : deg F a % 2 = 0) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨haV, hbV, hdV⟩ := mem3 hNv
  have hu_ : ∀ w, w ∈ nb F u ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNu]; simp
  have hv_ : ∀ w, w ∈ nb F v ↔ w = a ∨ w = b ∨ w = d := by intro w; rw [hNv]; simp
  have hne : ∀ {p q : V}, q ∈ nb F p → q ≠ p := fun hq => h.nb_ne hq
  have hne' : ∀ {p q r : V}, q ∈ nb F p → s(p, r) ∉ F → q ≠ r := by
    intro p q r hq hpr hqr; subst hqr; exact hpr (mem_nb.mp hq)
  have hnvu : s(v, u) ∉ F := by rw [Sym2.eq_swap]; exact hnuv
  have hau : a ≠ u := hne haN
  have hav : a ≠ v := hne haV
  have hbu : b ≠ u := hne hbN
  have hbv : b ≠ v := hne hbV
  have hcu : c ≠ u := hne hcN
  have hcv : c ≠ v := hne' hcN hnuv
  have hdv : d ≠ v := hne hdV
  have hdu : d ≠ u := hne' hdV hnvu
  set G := (del2 F u v).erase s(a, d) with hG
  have hadD : s(a, d) ∈ del2 F u v := mem_del2.mpr ⟨hadF, by rw [Sym2.mem_iff, not_or]; exact ⟨hau.symm, hdu.symm⟩,
    by rw [Sym2.mem_iff, not_or]; exact ⟨hav.symm, hdv.symm⟩⟩
  have hacG : s(a, c) ∈ G := Finset.mem_erase.mpr ⟨sym2_ne_r hac.symm hcd, mem_del2.mpr ⟨hacF,
    by rw [Sym2.mem_iff, not_or]; exact ⟨hau.symm, hcu.symm⟩, by rw [Sym2.mem_iff, not_or]; exact ⟨hav.symm, hcv.symm⟩⟩⟩
  have hGd : ∀ e ∈ G, e ∈ del2 F u v := fun e he => Finset.mem_of_mem_erase he
  have hCe : ∀ e ∈ cc G a, u ∉ e ∧ v ∉ e := fun e he =>
    ⟨(mem_del2.mp (hGd e (comp_subset G a he))).2.1, (mem_del2.mp (hGd e (comp_subset G a he))).2.2⟩
  have hdeg : deg G a % 2 = 1 := by
    have h1 := deg_del2 (u := u) (v := v) (by rw [Sym2.eq_swap]; exact mem_nb.mp haN)
      (by rw [Sym2.eq_swap]; exact mem_nb.mp haV) hau.symm hav.symm huv
    have h2 := deg_erase_add hadD a
    rw [if_pos (Sym2.mem_mk_left _ _)] at h2
    rw [hG]; omega
  have hCF : vs (cc G a) ⊆ vs F := vs_mono (fun e he => del2_sub (hGd e (comp_subset G a he)))
  have hQ : IsP [u, b, v, d, a, c] := by
    exact ⟨by simp [hbu.symm, huv, hdu.symm, hau.symm, hcu.symm, hbv, hbd, hab.symm, hbc, hdv.symm, hav.symm,
      hcv.symm, had.symm, hcd.symm, hac], by simp⟩
  have hQe : pedges [u, b, v, d, a, c] = [s(u, b), s(b, v), s(v, d), s(d, a), s(a, c)] := rfl
  have hCad : s(d, a) ∉ cc G a := fun h' => (Finset.mem_erase.mp (comp_subset G a h')).1 Sym2.eq_swap
  refine h.odd_red hT (G := G) (w := c) (z1 := u) (z2 := v) ?_ hdeg hacG hac
    (fun h' => by obtain ⟨e, he, hue⟩ := mem_vs.mp h'; exact (hCe e he).1 hue)
    (fun h' => by obtain ⟨e, he, hve⟩ := mem_vs.mp h'; exact (hCe e he).2 hve) huv
    (mem_vs.mpr ⟨_, mem_nb.mp haN, Sym2.mem_mk_left _ _⟩) (mem_vs.mpr ⟨_, mem_nb.mp haV, Sym2.mem_mk_left _ _⟩)
    hCF hQ ?_ ?_ ?_
  · intro e he; exact hFT (del2_sub (hGd e he))
  · intro e he hH
    rw [hQe] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [sub1, Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hH
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rcases hH with h' | ⟨-, h'⟩ | h' | h'
      · exact sym2_ne_l hau.symm huv h'
      · exact (hCe _ h').1 (Sym2.mem_mk_left _ _)
      · exact sym2_ne_r hab.symm hbu h'
      · exact sym2_ne_r hbu hbc h'
    · rcases hH with h' | ⟨-, h'⟩ | h' | h'
      · exact sym2_ne_l hab.symm hbv h'
      · exact (hCe _ h').2 (Sym2.mem_mk_right _ _)
      · exact sym2_ne_l hab.symm hbu h'
      · exact sym2_ne_l hbu hbc h'
    · rcases hH with h' | ⟨-, h'⟩ | h' | h'
      · exact sym2_ne_r had.symm hdv h'
      · exact (hCe _ h').2 (Sym2.mem_mk_left _ _)
      · exact sym2_ne_l hav.symm huv.symm h'
      · exact sym2_ne_l huv.symm hcv.symm h'
    · rcases hH with h' | ⟨-, h'⟩ | h' | h'
      · exact sym2_ne_l had.symm hdv h'
      · exact hCad h'
      · exact sym2_ne_l had.symm hdu h'
      · exact sym2_ne_l hdu hcd.symm h'
    · rcases hH with h' | ⟨h1, -⟩ | h' | h'
      · exact sym2_ne_r hac.symm hcv h'
      · exact h1 rfl
      · exact sym2_ne_r hac.symm hcu h'
      · exact sym2_ne_l hau hac h'
  · intro e he
    simp only [sub1, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      List.mem_toFinset] at he
    rcases he with (rfl | ⟨-, he⟩ | rfl | rfl) | he
    · rw [Sym2.eq_swap]; exact mem_nb.mp haV
    · exact del2_sub (hGd _ (comp_subset G a he))
    · rw [Sym2.eq_swap]; exact mem_nb.mp haN
    · exact mem_nb.mp hcN
    · rw [hQe] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact mem_nb.mp hbN
      · rw [Sym2.eq_swap]; exact mem_nb.mp hbV
      · exact mem_nb.mp hdV
      · rw [Sym2.eq_swap]; exact hadF
      · exact hacF
  · intro f hf x hxf hxX
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    have hH1 : s(a, v) ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪ (pedges [u, b, v, d, a, c]).toFinset := by simp
    have hH2 : s(a, u) ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪ (pedges [u, b, v, d, a, c]).toFinset := by
      simp [sub1]
    have hH3 : s(u, c) ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪ (pedges [u, b, v, d, a, c]).toFinset := by
      simp [sub1]
    have hHQ : ∀ g ∈ pedges [u, b, v, d, a, c], g ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪
        (pedges [u, b, v, d, a, c]).toFinset := fun g hg => Finset.mem_union_right _ (List.mem_toFinset.mpr hg)
    have hfu : u ∉ f := by
      intro huf
      obtain ⟨y, rfl, hy⟩ := edge_at hfF huf
      rcases (hu_ y).mp hy with hy' | hy' | hy' <;> rw [hy'] at hfH
      · exact hfH (by rw [show s(u, a) = s(a, u) from Sym2.eq_swap]; exact hH2)
      · exact hfH (hHQ _ (by rw [hQe]; simp))
      · exact hfH hH3
    have hfv : v ∉ f := by
      intro hvf
      obtain ⟨y, rfl, hy⟩ := edge_at hfF hvf
      rcases (hv_ y).mp hy with hy' | hy' | hy' <;> rw [hy'] at hfH
      · exact hfH (by rw [show s(v, a) = s(a, v) from Sym2.eq_swap]; exact hH1)
      · exact hfH (hHQ _ (by rw [hQe]; simp [Sym2.eq_iff]))
      · exact hfH (hHQ _ (by rw [hQe]; simp))
    simp only [Finset.mem_insert] at hxX
    rcases hxX with rfl | rfl | hxC
    · exact hfu hxf
    · exact hfv hxf
    · obtain ⟨e, he, hxe⟩ := mem_vs.mp hxC
      by_cases hfad : f = s(a, d)
      · subst hfad; exact hfH (hHQ _ (by rw [hQe]; simp [Sym2.eq_iff]))
      by_cases hfac : f = s(a, c)
      · subst hfac; exact hfH (hHQ _ (by rw [hQe]; simp))
      have hfG : f ∈ G := Finset.mem_erase.mpr ⟨hfad, mem_del2.mpr ⟨hfF, hfu, hfv⟩⟩
      have hfC : f ∈ cc G a := edge_mem_comp hfG hxf ((mem_cc.mp he).2 x hxe)
      refine hfH (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
      simp only [sub1, Finset.mem_union, Finset.mem_erase]
      exact Or.inl ⟨hfac, hfC⟩

/-- Property 3: a common neighbour of two terminals with two common neighbours has odd degree. -/
theorem prop3 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c d : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hNu : nb F u = {a, b, c}) (hNv : nb F v = {a, b, d})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcu : IsClq Te (nb F u)) (hcv : IsClq Te (nb F v)) : deg F a % 2 = 1 := by
  by_contra hodd
  have heven : deg F a % 2 = 0 := by omega
  obtain ⟨haN, -, hcN⟩ := mem3 hNu
  obtain ⟨haV, -, hdV⟩ := mem3 hNv
  by_cases hacF : s(a, c) ∈ F
  · by_cases hadF : s(a, d) ∈ F
    · exact h.prop3_both hT hFT huv hnuv hNu hNv hab hac hbc had hbd hcd hacF hadF heven
    · exact h.prop3_lift hT hFT huv.symm (by rw [Sym2.eq_swap]; exact hnuv) hNv hNu hab had hbd hac hbc
        (hcv a haV d hdV had) hadF heven
  · exact h.prop3_lift hT hFT huv hnuv hNu hNv hab hac hbc had hbd (hcu a haN c hcN hac) hacF heven

end MinCE

end LeanAportes.GallaiTwoDegenerate
