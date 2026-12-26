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

public import LeanAportes.GallaiMaxDegreeSix.ConfigLiftOne

@[expose] public section

/-! # Closing with paths extended to `u` and `v` lifted -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma deg_sub1_ne {C : Finset (Sym2 V)} {x y w t : V} (hx : t ≠ x) (hy : t ≠ y) (hw : t ≠ w) :
    deg (sub1 C x y w) t = deg C t := by
  unfold deg sub1
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(⟨-, he⟩ | rfl | rfl), hte⟩
    · exact ⟨he, hte⟩
    · rcases Sym2.mem_iff.mp hte with h' | h' <;> contradiction
    · rcases Sym2.mem_iff.mp hte with h' | h' <;> contradiction
  · rintro ⟨he, hte⟩
    refine ⟨Or.inl ⟨fun e' => ?_, he⟩, hte⟩
    subst e'; rcases Sym2.mem_iff.mp hte with h' | h' <;> contradiction

lemma deg_sub1_all {C : Finset (Sym2 V)} {x y w : V} (hxy : s(x, y) ∈ C) (hne : x ≠ y) (hw : w ∉ vs C) {t : V}
    (htw : t ≠ w) : deg (sub1 C x y w) t = deg C t := by
  by_cases htx : t = x
  · subst htx; exact deg_sub1 hxy hne hw
  by_cases hty : t = y
  · subst hty; rw [sub1_swap]; exact deg_sub1 (by rwa [Sym2.eq_swap]) (Ne.symm hne) hw
  exact deg_sub1_ne htx hty htw

lemma split_closed2 {G X Y : Finset (Sym2 V)} (hXG : X ⊆ G) (hYG : Y ⊆ G) (hclX : ∀ t ∈ vs X, cc G t ⊆ X)
    (hclY : ∀ t ∈ vs Y, cc G t ⊆ Y) (hXY : Disjoint (vs X) (vs Y)) :
    (vs G).card = (vs X).card + (vs Y).card + (vs ((G \ X) \ Y)).card := by
  have hcl : ∀ t ∈ vs (X ∪ Y), cc G t ⊆ X ∪ Y := fun t ht => by
    rw [vs_union] at ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (hclX t ht).trans Finset.subset_union_left
    · exact (hclY t ht).trans Finset.subset_union_right
  rw [split_closed (Finset.union_subset hXG hYG) hcl, vs_union, Finset.card_union_of_disjoint hXY,
    sdiff_sdiff_left]

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

/-- `ext3` with the guarantee that the first vertex is always extended. -/
theorem ext3_ne {C : Finset (Sym2 V)} {D : List (List V)} (h : IsDec C D) {a b c z : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : deg C a % 2 = 1) (hb : deg C b % 2 = 1) (hc : deg C c % 2 = 1)
    (hz : z ∉ vs C) : ∃ w ∈ [a, b, c], w ≠ a ∧ ∃ C' D', IsDec C' D' ∧ D'.length = D.length ∧ C ⊆ C' ∧
      (∀ x ∈ [a, b, c], x ≠ w → s(z, x) ∈ C') ∧ (∀ f ∈ C', f ∉ C → ∃ x ∈ [a, b, c], x ≠ w ∧ f = s(z, x)) := by
  rcases ext_three h hab hac hbc ha hb hc hz with ⟨D', hD', hl⟩ | ⟨D', hD', hl⟩
  · refine ⟨c, by simp, hac.symm, _, D', hD', hl, fun f hf => by simp [hf], fun x hx hxc => ?_, fun f hf hfC => ?_⟩
    · simp at hx; rcases hx with rfl | rfl | rfl <;> simp_all
    · simp only [Finset.mem_insert] at hf
      rcases hf with rfl | rfl | hf
      · exact ⟨a, by simp, hac, rfl⟩
      · exact ⟨b, by simp, hbc, rfl⟩
      · exact absurd hf hfC
  · refine ⟨b, by simp, hab.symm, _, D', hD', hl, fun f hf => by simp [hf], fun x hx hxb => ?_, fun f hf hfC => ?_⟩
    · simp at hx; rcases hx with rfl | rfl | rfl <;> simp_all
    · simp only [Finset.mem_insert] at hf
      rcases hf with rfl | rfl | hf
      · exact ⟨a, by simp, hab, rfl⟩
      · exact ⟨c, by simp, hbc.symm, rfl⟩
      · exact absurd hf hfC

/-- Three neighbors of `u` of degree 5 after lifting `v`: two are extended to `u`, the third goes in the element
`uc u P B`, and `v` is lifted through `x v y`. -/
theorem closeULg (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) {B : List V} {x y w0 : V}
    (hw0 : Su.head? = some w0) (hT : ∀ a ∈ Su, a ≠ w0 → IsP (a :: (P ++ B))) (hTF : ∀ e ∈ pedges (P ++ B), e ∈ F)
    (hxv : s(x, v) ∈ F) (hvy : s(v, y) ∈ F) (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) (hxv' : x ≠ v)
    (hyv' : y ≠ v) (hxB : s(x, v) ∉ pedges (P ++ B)) (hyB : s(v, y) ∉ pedges (P ++ B))
    (hxyF : s(x, y) ∈ F → s(x, y) ∈ pedges (P ++ B))
    (hEv : ∀ f ∈ F, v ∈ f → f ∈ pedges (P ++ B) ∨ f = s(x, v) ∨ f = s(v, y))
    (hSuB : ∀ a ∈ Su, s(u, a) ∉ pedges (P ++ B))
    (hdeg : s(x, y) ∈ F ∨ deg (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)) x < 6 ∨
      deg (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)) y < 6)
    (hS5 : ∀ a ∈ Su, deg (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)) a = 5) : False := by
  set E0 := F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset with hE0
  set G2 := liftE F E0 x v y with hG2
  have hdPB : (P ++ B).head? = some u := by
    have hd := c.hd
    rcases P with _ | ⟨a, P⟩
    · simp at hd
    · simpa using hd
  have mE0 : ∀ f, f ∈ E0 ↔ (f ∈ F ∧ u ∈ f) ∨ f ∈ pedges (P ++ B) := fun f => by
    simp [hE0, Finset.mem_filter]
  have hxvE : s(x, v) ∉ E0 := fun h' => by
    rcases (mE0 _).mp h' with ⟨-, h''⟩ | h''
    · rcases Sym2.mem_iff.mp h'' with h3 | h3; exacts [hxu h3.symm, c.huv h3]
    · exact hxB h''
  have hvyE : s(v, y) ∉ E0 := fun h' => by
    rcases (mE0 _).mp h' with ⟨-, h''⟩ | h''
    · rcases Sym2.mem_iff.mp h'' with h3 | h3; exacts [c.huv h3, hyu h3.symm]
    · exact hyB h''
  have hxyR : s(x, y) ∈ F → s(x, y) ∈ E0 := fun h' => (mE0 _).mpr (Or.inr (hxyF h'))
  have hxyG : s(x, y) ∈ G2 := mem_liftE.mpr (Or.inl rfl)
  have hun : u ∉ vs G2 := fun h' => by
    obtain ⟨f, hf, huf⟩ := mem_vs.mp h'
    rcases mem_liftE.mp hf with rfl | ⟨-, -, hfF, hfE⟩
    · rcases Sym2.mem_iff.mp huf with h3 | h3; exacts [hxu h3.symm, hyu h3.symm]
    · exact hfE ((mE0 f).mpr (Or.inl ⟨hfF, huf⟩))
  have hvn : v ∉ vs G2 := fun h' => by
    obtain ⟨f, hf, hvf⟩ := mem_vs.mp h'
    rcases mem_liftE.mp hf with rfl | ⟨h1, h2, hfF, hfE⟩
    · rcases Sym2.mem_iff.mp hvf with h3 | h3; exacts [hxv' h3.symm, hyv' h3.symm]
    · rcases hEv f hfF hvf with h'' | h'' | h''
      exacts [hfE ((mE0 f).mpr (Or.inr h'')), h2 h'', h1 h'']
  have hok : Ok6 G2 := by
    refine ok6_of c.h.ok (loopless_liftE c.h.ok.1 hxy) (deg_liftE_le hxv hvy hxvE hvyE hxy hxyR)
      fun a b hab habF => ?_
    rcases mem_liftE.mp hab with e | ⟨-, -, hF', -⟩
    · rcases hdeg with h' | h' | h'
      · exact absurd (e ▸ h') habF
      · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [deg_liftE_of_ne hxv hvy hxvE hvyE hxy hxyR hxv']; exact h'
        · right; rw [deg_liftE_of_ne hxv hvy hxvE hvyE hxy hxyR hxv']; exact h'
      · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [deg_liftE_of_ne hxv hvy hxvE hvyE hxy hxyR hyv']; exact h'
        · left; rw [deg_liftE_of_ne hxv hvy hxvE hvyE hxy hxyR hyv']; exact h'
    · exact absurd hF' habF
  have hlt : G2.card < F.card := liftE_card_lt hxv hvy hxvE hvyE hxy
  have hiso : (vs G2).card + 2 ≤ (vs F).card :=
    vs_sdiff_two_of c.huv c.u_vs c.v_vs (vs_liftE_sub hxv hvy) hun hvn
  have hd5 : ∀ a ∈ Su, deg G2 a = 5 := fun a ha => by
    rw [deg_liftE_of_ne hxv hvy hxvE hvyE hxy hxyR (c.su_ne_v ha)]; exact hS5 a ha
  obtain ⟨Y, D, hYG, hD, hl, hSY, hcl⟩ := c.h.comps_dec hok hlt Su fun a ha => by
    have h5 := hd5 a ha
    exact ⟨vs_of_deg_ne (by omega), not_kg_of_deg (x := a) (by rw [deg_cc]; omega)⟩
  have hdY : ∀ a ∈ Su, deg Y a = 5 := fun a ha => by rw [deg_closed hYG hcl (hSY a ha)]; exact hd5 a ha
  have huY : u ∉ vs Y := fun h' => hun (vs_mono hYG h')
  have hvY : v ∉ vs Y := fun h' => hvn (vs_mono hYG h')
  obtain ⟨u1, u2, u3, rfl⟩ : ∃ u1 u2 u3, Su = [u1, u2, u3] := by
    rcases Su with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩ <;> simp at hS3; exact ⟨a, b, d, rfl⟩
  have hn := c.nSu
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or] at hn
  have hw0' : u1 = w0 := by simpa using hw0
  -- edges of the element
  have mT : ∀ uc e, e ∈ Ed false (uc :: (P ++ B)) ↔ e = s(uc, u) ∨ e ∈ pedges (P ++ B) := fun uc e => by
    rw [Ed_false, pedges_cons_head hdPB, List.mem_cons]
  have hPB : ∀ e ∈ pedges P, e ∈ pedges (P ++ B) := fun e he => pedges_prefix P B he
  -- an edge of `F` outside the element, the extended paths and the lifted edges is in `G2`
  have key : ∀ uc ∈ [u1, u2, u3], ∀ f ∈ F, f ∉ Ed false (uc :: (P ++ B)) →
      (∀ a ∈ [u1, u2, u3], a ≠ uc → f ≠ s(u, a)) → f ≠ s(x, v) → f ≠ s(v, y) → f ∈ G2 ∧ f ≠ s(x, y) := by
    intro uc huc f hf hfT hfa hf1 hf2
    have hfPB : f ∉ pedges (P ++ B) := fun h' => hfT ((mT uc f).mpr (Or.inr h'))
    have hfu : u ∉ f := fun hu => by
      rcases c.edge_u hf hu with h' | ⟨a, ha, rfl⟩
      · exact hfPB (hPB _ h')
      · by_cases hac : a = uc
        · subst hac; exact hfT ((mT a _).mpr (Or.inl Sym2.eq_swap))
        · exact hfa a ha hac rfl
    refine ⟨mem_liftE.mpr (Or.inr ⟨hf2, hf1, hf, fun h' => ?_⟩), fun e => hfPB (e ▸ hxyF (e ▸ hf))⟩
    rcases (mE0 f).mp h' with ⟨-, h''⟩ | h''
    exacts [hfu h'', hfPB h'']
  -- the element shares no edges with what is in `G2`, with the lifted edges or with the extended paths
  have disT : ∀ uc ∈ [u1, u2, u3], ∀ f ∈ Ed false (uc :: (P ++ B)),
      (f ∈ G2 → f = s(x, y)) ∧ f ≠ s(x, v) ∧ f ≠ s(v, y) ∧ ∀ a ∈ [u1, u2, u3], a ≠ uc → f ≠ s(u, a) := by
    intro uc huc f hf
    rcases (mT uc f).mp hf with rfl | hf'
    · refine ⟨fun h' => ?_, fun e => ?_, fun e => ?_, fun a ha hac e => ?_⟩
      · exact (hun (mem_vs.mpr ⟨_, h', Sym2.mem_mk_right _ _⟩)).elim
      · rcases Sym2.eq_iff.mp e with ⟨-, h3⟩ | ⟨-, h3⟩; exacts [c.huv h3, hxu h3.symm]
      · rcases Sym2.eq_iff.mp e with ⟨-, h3⟩ | ⟨-, h3⟩; exacts [hyu h3.symm, c.huv h3]
      · rcases Sym2.eq_iff.mp e with ⟨h3, -⟩ | ⟨h3, -⟩
        exacts [c.su_ne_u huc h3, hac h3.symm]
    · refine ⟨fun h' => ?_, fun e => hxB (e ▸ hf'), fun e => hyB (e ▸ hf'), fun a ha hac e => hSuB a ha (e ▸ hf')⟩
      rcases mem_liftE.mp h' with h'' | ⟨-, -, -, hfE⟩
      exacts [h'', absurd ((mE0 f).mpr (Or.inr hf')) hfE]
  by_cases hxY : x ∈ vs Y
  · -- the auxiliary edge is in the region: it is subdivided
    have hxyY : s(x, y) ∈ Y := hcl x hxY (edge_mem_comp hxyG (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl)
    obtain ⟨D1, hD1, hl1⟩ := hD.subdivide hxyY hxy hvY
    set C0 := (Y.erase s(x, y)) ∪ {s(x, v), s(v, y)} with hC0
    have hC0s : C0 = sub1 Y x y v := rfl
    have hdC0 : ∀ a ∈ [u1, u2, u3], deg C0 a = 5 := fun a ha => by
      rw [hC0s, deg_sub1_all hxyY hxy hvY (c.su_ne_v ha)]; exact hdY a ha
    have huC0 : u ∉ vs C0 := fun h' => by
      obtain ⟨f, hf, huf⟩ := mem_vs.mp h'
      simp only [hC0, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with ⟨-, hf⟩ | rfl | rfl
      · exact huY (mem_vs.mpr ⟨f, hf, huf⟩)
      · rcases Sym2.mem_iff.mp huf with h3 | h3; exacts [hxu h3.symm, c.huv h3]
      · rcases Sym2.mem_iff.mp huf with h3 | h3; exacts [c.huv h3, hyu h3.symm]
    obtain ⟨uc, huc, hucw, C', D', hD', hl', hC0C', hC', hC'C0⟩ := ext3_ne hD1 hn.1.1 hn.1.2 hn.2.1
      (Cfg.odd5 (hdC0 u1 (by simp))) (Cfg.odd5 (hdC0 u2 (by simp))) (Cfg.odd5 (hdC0 u3 (by simp))) huC0
    have hmemC' : ∀ f ∈ C', (f ∈ Y ∧ f ≠ s(x, y)) ∨ f = s(x, v) ∨ f = s(v, y) ∨
        ∃ a ∈ [u1, u2, u3], a ≠ uc ∧ f = s(u, a) := fun f hf => by
      by_cases hf0 : f ∈ C0
      · simp only [hC0, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf0
        rcases hf0 with ⟨h1, h2⟩ | rfl | rfl
        exacts [Or.inl ⟨h2, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
      · exact Or.inr (Or.inr (Or.inr (hC'C0 f hf hf0)))
    refine c.h.close_Y (k := false) (hT uc huc (by simpa [← hw0'] using hucw)) (fun e he => ?_) (G := G2) (Y := Y) (H := C') (fun f hf => ?_) hD'
      (by omega) (fun f hf hfH => ?_) (fun h' => absurd h' (by simp)) (fun f hf => ?_)
      (split_closed hYG hcl) hiso
    · rcases (mT uc e).mp he with rfl | he'
      · rw [Sym2.eq_swap]; exact c.Su_F huc
      · exact hTF e he'
    · rcases hmemC' f hf with ⟨hfY, hne⟩ | rfl | rfl | ⟨a, ha, -, rfl⟩
      · rcases mem_liftE.mp (hYG hfY) with e | ⟨-, -, hF', -⟩
        exacts [absurd e hne, hF']
      · exact hxv
      · exact hvy
      · exact c.Su_F ha
    · obtain ⟨hG, hx1, hx2, hx3⟩ := disT uc huc f hf
      rcases hmemC' f hfH with ⟨hfY, hne⟩ | rfl | rfl | ⟨a, ha, hac, rfl⟩
      exacts [hne (hG (hYG hfY)), hx1 rfl, hx2 rfl, hx3 a ha hac rfl]
    · obtain ⟨hfF, hfX⟩ := Finset.mem_sdiff.mp hf
      have hfT : f ∉ Ed false (uc :: (P ++ B)) := fun h' => hfX (Finset.mem_union_left _ (List.mem_toFinset.mpr h'))
      have hfH : f ∉ C' := fun h' => hfX (Finset.mem_union_right _ h')
      obtain ⟨hfG, hfxy⟩ := key uc huc f hfF hfT (fun a ha hac e => hfH (e ▸ hC' a ha hac))
        (fun e => hfH (hC0C' (by simp [hC0, e]))) (fun e => hfH (hC0C' (by simp [hC0, e])))
      exact Finset.mem_sdiff.mpr ⟨hfG, fun hfY => hfH (hC0C' (by simp [hC0, hfY, hfxy]))⟩
  · -- the auxiliary edge is in another component `X`: core with the element
    set X := cc G2 x with hXdef
    have hXG : X ⊆ G2 := comp_subset _ _
    have hxyX : s(x, y) ∈ X := edge_mem_comp hxyG (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl
    have hvX : v ∉ vs X := fun h' => hvn (vs_mono hXG h')
    have hXg := c.h.ih X (lt_of_le_of_lt (Finset.card_le_card hXG) hlt) (hok.mono hXG) (conn_cc _ _)
    have hclX : ∀ t ∈ vs X, cc G2 t ⊆ X := fun t ht => by rw [cc_eq_of_vs ht]
    have hXYv : Disjoint (vs X) (vs Y) := by
      rw [Finset.disjoint_left]
      intro t htX htY
      have := hcl t htY
      rw [cc_eq_of_vs htX] at this
      exact hxY (vs_mono this (self_mem_vs_comp (vs_mono (Finset.singleton_subset_iff.mpr hxyG)
        (mem_vs.mpr ⟨_, Finset.mem_singleton_self _, Sym2.mem_mk_left _ _⟩))))
    have hXY : ∀ f ∈ X, f ∉ Y := fun f hfX hfY => by
      obtain ⟨t, ht⟩ : ∃ t, t ∈ f := ⟨f.out.1, Sym2.out_fst_mem f⟩
      exact Finset.disjoint_left.mp hXYv (mem_vs.mpr ⟨f, hfX, ht⟩) (mem_vs.mpr ⟨f, hfY, ht⟩)
    obtain ⟨uc, huc, hucw, C', D', hD', hl', hYC', hC', hC'Y⟩ := ext3_ne hD hn.1.1 hn.1.2 hn.2.1
      (Cfg.odd5 (hdY u1 (by simp))) (Cfg.odd5 (hdY u2 (by simp))) (Cfg.odd5 (hdY u3 (by simp))) huY
    have hTok : OkT false (uc :: (P ++ B)) := hT uc huc (by simpa [← hw0'] using hucw)
    obtain ⟨D0, hD0, hl0⟩ := core1 hTok hXg hxyX hxy hvX
      (by rw [List.mem_cons]; exact Or.inr (List.mem_append_left _ c.v_mem)) (fun f hf hfS => by
        obtain ⟨hG, hx1, hx2, -⟩ := disT uc huc f hf
        simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hfS
        rcases hfS with ⟨hne, hfX⟩ | rfl | rfl
        exacts [hne (hG (hXG hfX)), hx1 rfl, hx2 rfl])
    have hmemC' : ∀ f ∈ C', f ∈ Y ∨ ∃ a ∈ [u1, u2, u3], a ≠ uc ∧ f = s(u, a) := fun f hf => by
      by_cases hfY : f ∈ Y
      exacts [Or.inl hfY, Or.inr (hC'Y f hf hfY)]
    have hdis : Disjoint ((Ed false (uc :: (P ++ B))).toFinset ∪ sub1 X x y v) C' := by
      rw [Finset.disjoint_left]
      intro f hf hfC
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨hG, -, -, hx3⟩ := disT uc huc f (List.mem_toFinset.mp hf)
        rcases hmemC' f hfC with hfY | ⟨a, ha, hac, rfl⟩
        · have := hG (hYG hfY); subst this
          exact hXY _ hxyX hfY
        · exact hx3 a ha hac rfl
      · simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hmemC' f hfC with hfY | ⟨a, ha, hac, rfl⟩
        · rcases hf with ⟨-, hfX⟩ | rfl | rfl
          · exact hXY f hfX hfY
          · exact hvY (mem_vs.mpr ⟨_, hfY, Sym2.mem_mk_right _ _⟩)
          · exact hvY (mem_vs.mpr ⟨_, hfY, Sym2.mem_mk_left _ _⟩)
        · rcases hf with ⟨-, hfX⟩ | e | e
          · exact hun (vs_mono hXG (mem_vs.mpr ⟨_, hfX, Sym2.mem_mk_left _ _⟩))
          · rcases Sym2.eq_iff.mp e with ⟨h3, -⟩ | ⟨h3, -⟩; exacts [hxu h3.symm, c.huv h3]
          · rcases Sym2.eq_iff.mp e with ⟨h3, -⟩ | ⟨h3, -⟩; exacts [c.huv h3, hyu h3.symm]
    have hDall := hD0.append hD' hdis
    have hHF : ((Ed false (uc :: (P ++ B))).toFinset ∪ sub1 X x y v) ∪ C' ⊆ F := by
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · rcases Finset.mem_union.mp hf with hf | hf
        · rcases (mT uc f).mp (List.mem_toFinset.mp hf) with rfl | he'
          · rw [Sym2.eq_swap]; exact c.Su_F huc
          · exact hTF f he'
        · simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with ⟨hne, hfX⟩ | rfl | rfl
          · rcases mem_liftE.mp (hXG hfX) with e | ⟨-, -, hF', -⟩
            exacts [absurd e hne, hF']
          · exact hxv
          · exact hvy
      · rcases hmemC' f hf with hfY | ⟨a, ha, -, rfl⟩
        · rcases mem_liftE.mp (hYG hfY) with e | ⟨-, -, hF', -⟩
          · subst e; exact absurd hfY (hXY _ hxyX)
          · exact hF'
        · exact c.Su_F ha
    refine c.h.no_red_G (G := G2) (Y := (G2 \ X) \ Y) hHF hDall
      ⟨s(uc, u), Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr
        ((mT uc _).mpr (Or.inl rfl))))⟩ (fun f hf => ?_) ?_ hiso
    · obtain ⟨hfF, hfX⟩ := Finset.mem_sdiff.mp hf
      have hfT : f ∉ Ed false (uc :: (P ++ B)) := fun h' =>
        hfX (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr h')))
      have hfS : f ∉ sub1 X x y v := fun h' => hfX (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
      have hfH : f ∉ C' := fun h' => hfX (Finset.mem_union_right _ h')
      obtain ⟨hfG, hfxy⟩ := key uc huc f hfF hfT (fun a ha hac e => hfH (e ▸ hC' a ha hac))
        (fun e => hfS (by simp [sub1, e])) (fun e => hfS (by simp [sub1, e]))
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hfG, fun hfX' => hfS ?_⟩, fun hfY => hfH (hYC' hfY)⟩
      simp [sub1, hfX', hfxy]
    · rw [split_closed2 hXG hYG hclX hcl hXYv, List.length_append]; omega

theorem closeUL (c : Cfg F u v P Su Tv) (hS3 : Su.length = 3) {B : List V} {x y : V}
    (hT : ∀ a ∈ Su, IsP (a :: (P ++ B))) (hTF : ∀ e ∈ pedges (P ++ B), e ∈ F)
    (hxv : s(x, v) ∈ F) (hvy : s(v, y) ∈ F) (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) (hxv' : x ≠ v)
    (hyv' : y ≠ v) (hxB : s(x, v) ∉ pedges (P ++ B)) (hyB : s(v, y) ∉ pedges (P ++ B))
    (hxyF : s(x, y) ∈ F → s(x, y) ∈ pedges (P ++ B))
    (hEv : ∀ f ∈ F, v ∈ f → f ∈ pedges (P ++ B) ∨ f = s(x, v) ∨ f = s(v, y))
    (hSuB : ∀ a ∈ Su, s(u, a) ∉ pedges (P ++ B))
    (hdeg : s(x, y) ∈ F ∨ deg (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)) x < 6 ∨
      deg (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)) y < 6)
    (hS5 : ∀ a ∈ Su, deg (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)) a = 5) : False := by
  obtain ⟨w0, hw0⟩ : ∃ w0, Su.head? = some w0 := by
    rcases Su with _ | ⟨a, l⟩
    · simp at hS3
    · exact ⟨a, rfl⟩
  exact c.closeULg hS3 hw0 (fun a ha _ => hT a ha) hTF hxv hvy hxy hxu hyu hxv' hyv' hxB hyB hxyF hEv hSuB hdeg hS5

end Cfg

end LeanAportes.GallaiTwoDegenerate
