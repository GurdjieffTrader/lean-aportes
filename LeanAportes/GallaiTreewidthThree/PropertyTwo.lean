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

public import LeanAportes.GallaiTreewidthThree.PropertyThree

@[expose] public section

/-! # Property 2

Two non-adjacent terminals do not have all three neighbours in common. First Claim 8: those three neighbours form
a triangle; then two edges are lifted over the path `u a b c v`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Edge inequality from the vertex inequalities of the context. -/
macro "sne" : tactic => `(tactic| (intro h'; rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | exact absurd h1 (by assumption) | exact absurd h1.symm (by assumption) | exact absurd h2 (by assumption) | exact absurd h2.symm (by assumption)))

lemma deg_cc_of_reach {G : Finset (Sym2 V)} {a b : V} (hr : (gr G).Reachable a b) : deg (cc G a) b = deg G b := by
  unfold deg
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hbe⟩; exact ⟨comp_subset G a he, hbe⟩
  · rintro ⟨he, hbe⟩; exact ⟨edge_mem_comp he hbe hr, hbe⟩

lemma mem_vs_cc_of_reach {G : Finset (Sym2 V)} {a b : V} (hr : (gr G).Reachable a b) (hab : a ≠ b) :
    b ∈ vs (cc G a) := by
  obtain ⟨k, hkG, -⟩ := reach_to_nbr hr hab
  exact mem_vs.mpr ⟨_, edge_mem_comp hkG (Sym2.mem_mk_right _ _) hr, Sym2.mem_mk_right _ _⟩

/-- In a K5 minus one edge only one edge is missing. -/
lemma k5m_one_missing {p q r s t x y w : V} (h : D5 p q r s t) (hx : x ∈ vs (k5m p q r s t))
    (hy : y ∈ vs (k5m p q r s t)) (hw : w ∈ vs (k5m p q r s t)) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (h1 : s(x, y) ∉ k5m p q r s t) (h2 : s(x, w) ∉ k5m p q r s t) : False := by
  have m : ∀ {z}, z ∈ vs (k5m p q r s t) → z = p ∨ z = q ∨ z = r ∨ z = s ∨ z = t := by
    intro z hz; have := mem_vs_k5m hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
  have e1 : s(x, y) = s(p, q) := by
    by_contra hne; exact h1 (mem_k5m_of h (m hx) (m hy) hxy hne)
  have e2 : s(x, w) = s(p, q) := by
    by_contra hne; exact h2 (mem_k5m_of h (m hx) (m hw) hxw hne)
  rw [← e2] at e1
  rcases Sym2.eq_iff.mp e1 with ⟨-, h'⟩ | ⟨h', -⟩
  · exact hyw h'
  · exact hxw h'

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- If two non-adjacent terminals have neighbours `{x, y, z}`, in `G - u - v` the neighbour `x` reaches `y` or `z`:
otherwise the edges `ux` and `xv` form a two-edge cut. -/
theorem cut3 (h : MinCE F) {u v x y z : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hNu : nb F u = {x, y, z})
    (hNv : nb F v = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (gr (del2 F u v)).Reachable x y ∨ (gr (del2 F u v)).Reachable x z := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hxN, hyN, hzN⟩ := mem3 hNu
  obtain ⟨hxV, hyV, hzV⟩ := mem3 hNv
  have hu_ : ∀ w, w ∈ nb F u ↔ w = x ∨ w = y ∨ w = z := by intro w; rw [hNu]; simp
  have hv_ : ∀ w, w ∈ nb F v ↔ w = x ∨ w = y ∨ w = z := by intro w; rw [hNv]; simp
  have hne : ∀ {p q : V}, q ∈ nb F p → q ≠ p := fun hq => h.nb_ne hq
  have hxu : x ≠ u := hne hxN
  have hxv : x ≠ v := hne hxV
  have hyu : y ≠ u := hne hyN
  have hyv : y ≠ v := hne hyV
  set R := (F.erase s(x, u)).erase s(x, v) with hR
  have hmR : ∀ f ∈ F, f ≠ s(x, u) → f ≠ s(x, v) → f ∈ R := by
    intro f hf h1 h2; rw [hR]; exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hf⟩⟩
  have hRF : ∀ f ∈ R, f ∈ F ∧ f ≠ s(x, u) ∧ f ≠ s(x, v) := by
    intro f hf; rw [hR] at hf
    obtain ⟨h2, hf⟩ := Finset.mem_erase.mp hf
    obtain ⟨h1, hf⟩ := Finset.mem_erase.mp hf
    exact ⟨hf, h1, h2⟩
  refine h.claim4 (a := x) (b := u) (c := x) (d := v) hR (by rw [Sym2.eq_swap]; exact mem_nb.mp hxN)
    (by rw [Sym2.eq_swap]; exact mem_nb.mp hxV) SimpleGraph.Reachable.rfl ?_ ?_ huv hnuv
  · have h1 : s(u, y) ∈ R := hmR _ (mem_nb.mp hyN) (sym2_ne_r hxy.symm hyu) (sym2_ne_l (Ne.symm hxu) huv)
    have h2 : s(y, v) ∈ R := hmR _ (by rw [Sym2.eq_swap]; exact mem_nb.mp hyV)
      (sym2_ne_l hxy.symm hyu) (sym2_ne_l hxy.symm hyv)
    exact (reach_of_edge h1).trans (reach_of_edge h2)
  · intro hr
    have key := reach_inv (R := R)
      (X := fun w => w = u ∨ w = v ∨ (gr (del2 F u v)).Reachable y w ∨ (gr (del2 F u v)).Reachable z w)
      (fun p q he hp => by
        obtain ⟨heF, h1, h2⟩ := hRF _ he
        by_cases hpu : p = u
        · subst hpu
          rcases (hu_ q).mp (mem_nb.mpr heF) with rfl | rfl | rfl
          · exact absurd Sym2.eq_swap h1
          · exact Or.inr (Or.inr (Or.inl SimpleGraph.Reachable.rfl))
          · exact Or.inr (Or.inr (Or.inr SimpleGraph.Reachable.rfl))
        by_cases hpv : p = v
        · subst hpv
          rcases (hv_ q).mp (mem_nb.mpr heF) with rfl | rfl | rfl
          · exact absurd Sym2.eq_swap h2
          · exact Or.inr (Or.inr (Or.inl SimpleGraph.Reachable.rfl))
          · exact Or.inr (Or.inr (Or.inr SimpleGraph.Reachable.rfl))
        by_cases hqu : q = u
        · exact Or.inl hqu
        by_cases hqv : q = v
        · exact Or.inr (Or.inl hqv)
        have hD : s(p, q) ∈ del2 F u v := mem_del2.mpr ⟨heF, by rw [Sym2.mem_iff, not_or]; exact ⟨Ne.symm hpu, Ne.symm hqu⟩,
          by rw [Sym2.mem_iff, not_or]; exact ⟨Ne.symm hpv, Ne.symm hqv⟩⟩
        rcases hp with h' | h' | h' | h'
        · exact absurd h' hpu
        · exact absurd h' hpv
        · exact Or.inr (Or.inr (Or.inl (h'.trans (reach_of_edge hD))))
        · exact Or.inr (Or.inr (Or.inr (h'.trans (reach_of_edge hD))))) hr (Or.inl rfl)
    rcases key with h' | h' | h' | h'
    · exact hxu h'
    · exact hxv h'
    · exact hno.1 h'.symm
    · exact hno.2 h'.symm

/-- Claim 8, case with `ac` an edge: if `a` has odd degree, `G - u - v` with `ac` subdivided by `u`, the path
ending at `a` extended to `v` and the path `u b v c a` reduce `G`. -/
theorem claim8_odd (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hNu : nb F u = {a, b, c}) (hNv : nb F v = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hacF : s(a, c) ∈ F) (hodd : deg F a % 2 = 1) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨haV, hbV, hcV⟩ := mem3 hNv
  have hu_ : ∀ w, w ∈ nb F u ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNu]; simp
  have hv_ : ∀ w, w ∈ nb F v ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNv]; simp
  have hne : ∀ {p q : V}, q ∈ nb F p → q ≠ p := fun hq => h.nb_ne hq
  have hau : a ≠ u := hne haN
  have hav : a ≠ v := hne haV
  have hbu : b ≠ u := hne hbN
  have hbv : b ≠ v := hne hbV
  have hcu : c ≠ u := hne hcN
  have hcv : c ≠ v := hne hcV
  set G := del2 F u v with hG
  have hacG : s(a, c) ∈ G := mem_del2.mpr ⟨hacF,
    by rw [Sym2.mem_iff, not_or]; exact ⟨hau.symm, hcu.symm⟩, by rw [Sym2.mem_iff, not_or]; exact ⟨hav.symm, hcv.symm⟩⟩
  have hCe : ∀ e ∈ cc G a, u ∉ e ∧ v ∉ e := fun e he =>
    ⟨(mem_del2.mp (comp_subset G a he)).2.1, (mem_del2.mp (comp_subset G a he)).2.2⟩
  have hdeg : deg G a % 2 = 1 := by
    have h1 := deg_del2 (u := u) (v := v) (by rw [Sym2.eq_swap]; exact mem_nb.mp haN)
      (by rw [Sym2.eq_swap]; exact mem_nb.mp haV) hau.symm hav.symm huv
    rw [hG]; omega
  have hCF : vs (cc G a) ⊆ vs F := vs_mono (fun e he => del2_sub (comp_subset G a he))
  have hQ : IsP [u, b, v, c, a] := by
    exact ⟨by simp [hbu.symm, huv, hcu.symm, hau.symm, hbv, hbc, hab.symm, hcv.symm, hav.symm, hac, hac.symm], by simp⟩
  have hQe : pedges [u, b, v, c, a] = [s(u, b), s(b, v), s(v, c), s(c, a)] := rfl
  refine h.odd_red hT (G := G) (w := c) (z1 := u) (z2 := v) ?_ hdeg hacG hac
    (fun h' => by obtain ⟨e, he, hue⟩ := mem_vs.mp h'; exact (hCe e he).1 hue)
    (fun h' => by obtain ⟨e, he, hve⟩ := mem_vs.mp h'; exact (hCe e he).2 hve) huv
    (mem_vs.mpr ⟨_, mem_nb.mp haN, Sym2.mem_mk_left _ _⟩) (mem_vs.mpr ⟨_, mem_nb.mp haV, Sym2.mem_mk_left _ _⟩)
    hCF hQ ?_ ?_ ?_
  · intro e he; exact hFT (del2_sub he)
  · intro e he hH
    rw [hQe] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [sub1, Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hH
    rcases he with rfl | rfl | rfl | rfl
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
      · exact sym2_ne_r hac.symm hcv h'
      · exact (hCe _ h').2 (Sym2.mem_mk_left _ _)
      · exact sym2_ne_l hav.symm huv.symm h'
      · exact sym2_ne_l huv.symm hcv.symm h'
    · rcases hH with h' | ⟨h1, -⟩ | h' | h'
      · exact sym2_ne_l hac.symm hcv h'
      · exact h1 Sym2.eq_swap
      · exact sym2_ne_l hac.symm hcu h'
      · exact sym2_ne_r hau hac h'
  · intro e he
    simp only [sub1, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      List.mem_toFinset] at he
    rcases he with (rfl | ⟨-, he⟩ | rfl | rfl) | he
    · rw [Sym2.eq_swap]; exact mem_nb.mp haV
    · exact del2_sub (comp_subset G a he)
    · rw [Sym2.eq_swap]; exact mem_nb.mp haN
    · exact mem_nb.mp hcN
    · rw [hQe] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact mem_nb.mp hbN
      · rw [Sym2.eq_swap]; exact mem_nb.mp hbV
      · exact mem_nb.mp hcV
      · rw [Sym2.eq_swap]; exact hacF
  · intro f hf x hxf hxX
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    have hHQ : ∀ g ∈ pedges [u, b, v, c, a], g ∈ insert s(a, v) (sub1 (cc G a) a c u) ∪
        (pedges [u, b, v, c, a]).toFinset := fun g hg => Finset.mem_union_right _ (List.mem_toFinset.mpr hg)
    have hfu : u ∉ f := by
      intro huf
      obtain ⟨y, rfl, hy⟩ := edge_at hfF huf
      rcases (hu_ y).mp hy with hy' | hy' | hy' <;> rw [hy'] at hfH
      · exact hfH (by rw [show s(u, a) = s(a, u) from Sym2.eq_swap]; simp [sub1])
      · exact hfH (hHQ _ (by rw [hQe]; simp))
      · exact hfH (by simp [sub1])
    have hfv : v ∉ f := by
      intro hvf
      obtain ⟨y, rfl, hy⟩ := edge_at hfF hvf
      rcases (hv_ y).mp hy with hy' | hy' | hy' <;> rw [hy'] at hfH
      · exact hfH (by rw [show s(v, a) = s(a, v) from Sym2.eq_swap]; simp)
      · exact hfH (hHQ _ (by rw [hQe]; simp [Sym2.eq_iff]))
      · exact hfH (hHQ _ (by rw [hQe]; simp))
    simp only [Finset.mem_insert] at hxX
    rcases hxX with rfl | rfl | hxC
    · exact hfu hxf
    · exact hfv hxf
    · obtain ⟨e, he, hxe⟩ := mem_vs.mp hxC
      by_cases hfac : f = s(a, c)
      · subst hfac; exact hfH (hHQ _ (by rw [hQe]; simp [Sym2.eq_iff]))
      have hfG : f ∈ G := mem_del2.mpr ⟨hfF, hfu, hfv⟩
      have hfC : f ∈ cc G a := edge_mem_comp hfG hxf ((mem_cc.mp he).2 x hxe)
      refine hfH (Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_))
      simp only [sub1, Finset.mem_union, Finset.mem_erase]
      exact Or.inl ⟨hfac, hfC⟩

/-- Claim 8, case with no edges among `a`, `b` and `c`: the component of `a` in `G - u - v` is good, and with the
two paths extended to `v` and `u` and the path `b v c u a`, `G` is reduced. -/
theorem claim8_indep (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c : V} (huv : u ≠ v) (hNu : nb F u = {a, b, c}) (hNv : nb F v = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habF : s(a, b) ∉ F) (hacF : s(a, c) ∉ F)
    (hoa : deg F a % 2 = 1) (hob : deg F b % 2 = 1)
    (hrb : (gr (del2 F u v)).Reachable a b) (hrc : (gr (del2 F u v)).Reachable a c) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨haV, hbV, hcV⟩ := mem3 hNv
  have hu_ : ∀ w, w ∈ nb F u ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNu]; simp
  have hv_ : ∀ w, w ∈ nb F v ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNv]; simp
  have hne : ∀ {p q : V}, q ∈ nb F p → q ≠ p := fun hq => h.nb_ne hq
  have hau : a ≠ u := hne haN
  have hav : a ≠ v := hne haV
  have hbu : b ≠ u := hne hbN
  have hbv : b ≠ v := hne hbV
  have hcu : c ≠ u := hne hcN
  have hcv : c ≠ v := hne hcV
  set G := del2 F u v with hG
  set C := cc G a with hC
  have hCG : C ⊆ G := comp_subset G a
  have hCe : ∀ e ∈ C, u ∉ e ∧ v ∉ e := fun e he => ⟨(mem_del2.mp (hCG he)).2.1, (mem_del2.mp (hCG he)).2.2⟩
  have hCF : C ⊆ F := fun e he => del2_sub (hCG he)
  have huC : u ∉ vs C := fun h' => by obtain ⟨e, he, hue⟩ := mem_vs.mp h'; exact (hCe e he).1 hue
  have hvC : v ∉ vs C := fun h' => by obtain ⟨e, he, hve⟩ := mem_vs.mp h'; exact (hCe e he).2 hve
  have huF : u ∈ vs F := mem_vs.mpr ⟨_, mem_nb.mp haN, Sym2.mem_mk_left _ _⟩
  have hvF : v ∈ vs F := mem_vs.mpr ⟨_, mem_nb.mp haV, Sym2.mem_mk_left _ _⟩
  have hdG : ∀ {w}, w ∈ nb F u → w ∈ nb F v → deg G w + 2 = deg F w := fun hw hw' =>
    deg_del2 (by rw [Sym2.eq_swap]; exact mem_nb.mp hw) (by rw [Sym2.eq_swap]; exact mem_nb.mp hw')
      (hne hw).symm (hne hw').symm huv
  have hdCa : deg C a % 2 = 1 := by rw [hC, deg_cc]; have := hdG haN haV; omega
  have hdCb : deg C b % 2 = 1 := by rw [hC, deg_cc_of_reach hrb]; have := hdG hbN hbV; omega
  have hlt : (vs C).card < (vs F).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (vs_mono hCF)).mpr ⟨u, huF, huC⟩)
  have IH := h.ih C hlt ⟨Wv, Te, hT, hCF.trans hFT⟩ (conn_cc _ _)
  rcases IH with hg | hk | hk
  swap
  · have := hk.deg_even a; omega
  swap
  · obtain ⟨p, q, r, s', t, h5, hC5⟩ := hk
    have haC : a ∈ vs C := vs_of_deg_ne (by omega)
    have hbC : b ∈ vs C := mem_vs_cc_of_reach hrb hab
    have hcC : c ∈ vs C := mem_vs_cc_of_reach hrc hac
    rw [hC5] at haC hbC hcC
    exact k5m_one_missing h5 haC hbC hcC hab hac hbc (fun h' => habF (hCF (hC5 ▸ h')))
      (fun h' => hacF (hCF (hC5 ▸ h')))
  obtain ⟨D, hD, hl⟩ := hg
  obtain ⟨D1, hD1, hl1⟩ := ext_odd hD hdCa hvC
  have havC : s(a, v) ∉ C := fun h' => (hCe _ h').2 (Sym2.mem_mk_right _ _)
  have hdb1 : deg (insert s(a, v) C) b % 2 = 1 := by
    rw [deg_insert_of_notMem havC]
    have : b ∉ s(a, v) := by rw [Sym2.mem_iff, not_or]; exact ⟨hab.symm, hbv⟩
    rw [if_neg this]; omega
  have hu1 : u ∉ vs (insert s(a, v) C) := by
    intro h'
    obtain ⟨e, he, hue⟩ := mem_vs.mp h'
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hue with h'' | h''
      · exact hau h''.symm
      · exact huv h''
    · exact (hCe e he).1 hue
  obtain ⟨D2, hD2, hl2⟩ := ext_odd hD1 hdb1 hu1
  have hR : IsP [b, v, c, u, a] := by
    exact ⟨by simp [hbv, hbc, hbu, hab.symm, hcv.symm, huv.symm, hav.symm, hcu, hac.symm, hau.symm], by simp⟩
  have hRe : pedges [b, v, c, u, a] = [s(b, v), s(v, c), s(c, u), s(u, a)] := rfl
  set H1 := insert s(b, u) (insert s(a, v) C) with hH1
  have hdisj : Disjoint H1 (pedges [b, v, c, u, a]).toFinset := by
    rw [Finset.disjoint_right]
    intro e he he'
    rw [List.mem_toFinset, hRe] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rw [hH1, Finset.mem_insert, Finset.mem_insert] at he'
    rcases he with rfl | rfl | rfl | rfl
    · rcases he' with h' | h' | h'
      · exact sym2_ne_r hbv.symm huv.symm h'
      · exact sym2_ne_l hab.symm hbv h'
      · exact (hCe _ h').2 (Sym2.mem_mk_right _ _)
    · rcases he' with h' | h' | h'
      · exact sym2_ne_l hbv.symm huv.symm h'
      · exact sym2_ne_r hac.symm hcv h'
      · exact (hCe _ h').2 (Sym2.mem_mk_left _ _)
    · rcases he' with h' | h' | h'
      · exact sym2_ne_l hbc.symm hcu h'
      · exact sym2_ne_l hac.symm hcv h'
      · exact (hCe _ h').1 (Sym2.mem_mk_right _ _)
    · rcases he' with h' | h' | h'
      · exact sym2_ne_r hab hau h'
      · exact sym2_ne_l hau.symm huv h'
      · exact (hCe _ h').1 (Sym2.mem_mk_left _ _)
  have hD3 := hD2.append (IsDec.single hR) hdisj
  have hHQ : ∀ g ∈ pedges [b, v, c, u, a], g ∈ H1 ∪ (pedges [b, v, c, u, a]).toFinset :=
    fun g hg => Finset.mem_union_right _ (List.mem_toFinset.mpr hg)
  have hHF : H1 ∪ (pedges [b, v, c, u, a]).toFinset ⊆ F := by
    intro e he
    rw [Finset.mem_union, hH1, Finset.mem_insert, Finset.mem_insert, List.mem_toFinset, hRe] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | he) | (rfl | rfl | rfl | rfl)
    · exact mem_nb.mp ((hu_ b).mpr (Or.inr (Or.inl rfl))) |> fun h' => by rw [Sym2.eq_swap]; exact h'
    · rw [Sym2.eq_swap]; exact mem_nb.mp haV
    · exact hCF he
    · rw [Sym2.eq_swap]; exact mem_nb.mp hbV
    · exact mem_nb.mp hcV
    · rw [Sym2.eq_swap]; exact mem_nb.mp hcN
    · exact mem_nb.mp haN
  have hX : insert u (insert v (vs C)) ⊆ vs F :=
    Finset.insert_subset huF (Finset.insert_subset hvF ((vs_mono hCF)))
  have hXc : (insert u (insert v (vs C))).card = (vs C).card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvC]
    simp only [Finset.mem_insert, not_or]; exact ⟨huv, huC⟩
  have hb := iso_bound (H := H1 ∪ (pedges [b, v, c, u, a]).toFinset) hX (by
    intro f hf x hxf hxX
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    have hfu : u ∉ f := by
      intro huf
      obtain ⟨y, rfl, hy⟩ := edge_at hfF huf
      rcases (hu_ y).mp hy with hy' | hy' | hy' <;> rw [hy'] at hfH
      · exact hfH (hHQ _ (by rw [hRe]; simp))
      · exact hfH (by rw [show s(u, b) = s(b, u) from Sym2.eq_swap]; simp [hH1])
      · exact hfH (hHQ _ (by rw [hRe]; simp [Sym2.eq_iff]))
    have hfv : v ∉ f := by
      intro hvf
      obtain ⟨y, rfl, hy⟩ := edge_at hfF hvf
      rcases (hv_ y).mp hy with hy' | hy' | hy' <;> rw [hy'] at hfH
      · exact hfH (by rw [show s(v, a) = s(a, v) from Sym2.eq_swap]; simp [hH1])
      · exact hfH (hHQ _ (by rw [hRe]; simp [Sym2.eq_iff]))
      · exact hfH (hHQ _ (by rw [hRe]; simp))
    simp only [Finset.mem_insert] at hxX
    rcases hxX with rfl | rfl | hxC
    · exact hfu hxf
    · exact hfv hxf
    · obtain ⟨e, he, hxe⟩ := mem_vs.mp hxC
      have hfG : f ∈ G := mem_del2.mpr ⟨hfF, hfu, hfv⟩
      have hfC : f ∈ C := edge_mem_comp hfG hxf ((mem_cc.mp he).2 x hxe)
      exact hfH (Finset.mem_union_left _ (by rw [hH1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hfC))))
  have hne' : D2 ++ [[b, v, c, u, a]] ≠ [] := by simp
  exact h.no_red hHF hD3 hne' (by simp only [List.length_append, List.length_singleton]; omega)

/-- Claim 8: the three common neighbours form a triangle; here, when `ab` is missing. -/
theorem claim8 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hNu : nb F u = {a, b, c}) (hNv : nb F v = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcl : IsClq Te (nb F u)) (habF : s(a, b) ∉ F) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  have hperm : ∀ {x y z : V}, ({x, y, z} : Finset V) = {a, b, c} → x ≠ y → x ≠ z → y ≠ z → nb F u = {x, y, z} ∧
      nb F v = {x, y, z} := fun he _ _ _ => ⟨hNu.trans he.symm, hNv.trans he.symm⟩
  have e1 : ({a, c, b} : Finset V) = {a, b, c} := by ext w; simp; tauto
  have e2 : ({b, c, a} : Finset V) = {a, b, c} := by ext w; simp; tauto
  have e3 : ({b, a, c} : Finset V) = {a, b, c} := by ext w; simp; tauto
  have e4 : ({c, a, b} : Finset V) = {a, b, c} := by ext w; simp; tauto
  have habT : s(a, b) ∈ Te := hcl a haN b hbN hab
  have hoa : deg F a % 2 = 1 := by
    by_contra hev
    obtain ⟨h1, h2⟩ := hperm e1 hac hab hbc.symm
    exact h.prop3_lift hT hFT huv hnuv h1 h2 hac hab hbc.symm hab hbc.symm habT habF (by omega)
  have hob : deg F b % 2 = 1 := by
    by_contra hev
    obtain ⟨h1, h2⟩ := hperm e2 hbc hab.symm hac.symm
    exact h.prop3_lift hT hFT huv hnuv h1 h2 hbc hab.symm hac.symm hab.symm hac.symm
      (by rw [Sym2.eq_swap]; exact habT) (by rw [Sym2.eq_swap]; exact habF) (by omega)
  have cA := h.cut3 huv hnuv hNu hNv hab hac hbc
  have cB := h.cut3 huv hnuv (hperm e3 hab.symm hbc hac).1 (hperm e3 hab.symm hbc hac).2 hab.symm hbc hac
  have cC := h.cut3 huv hnuv (hperm e4 hac.symm hbc.symm hab).1 (hperm e4 hac.symm hbc.symm hab).2 hac.symm
    hbc.symm hab
  have hrb : (gr (del2 F u v)).Reachable a b := by
    rcases cA with h' | h'
    · exact h'
    · rcases cB with h'' | h''
      · exact h''.symm
      · exact h'.trans h''.symm
  have hrc : (gr (del2 F u v)).Reachable a c := by
    rcases cC with h' | h'
    · exact h'.symm
    · exact hrb.trans h'.symm
  by_cases hacF : s(a, c) ∈ F
  · exact h.claim8_odd hT hFT huv hnuv hNu hNv hab hac hbc hacF hoa
  by_cases hbcF : s(b, c) ∈ F
  · obtain ⟨h1, h2⟩ := hperm e3 hab.symm hbc hac
    exact h.claim8_odd hT hFT huv hnuv h1 h2 hab.symm hbc hac hbcF hob
  exact h.claim8_indep hT hFT huv hNu hNv hab hac hbc habF hacF hoa hob hrb hrc

/-- Property 2: two non-adjacent terminals do not have all three neighbours in common. -/
theorem prop2 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v a b c : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hNu : nb F u = {a, b, c}) (hNv : nb F v = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcl : IsClq Te (nb F u)) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨haV, hbV, hcV⟩ := mem3 hNv
  have hu_ : ∀ w, w ∈ nb F u ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNu]; simp
  have hv_ : ∀ w, w ∈ nb F v ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNv]; simp
  have hne : ∀ {p q : V}, q ∈ nb F p → q ≠ p := fun hq => h.nb_ne hq
  have hau : a ≠ u := hne haN
  have hav : a ≠ v := hne haV
  have hbu : b ≠ u := hne hbN
  have hbv : b ≠ v := hne hbV
  have hcu : c ≠ u := hne hcN
  have hcv : c ≠ v := hne hcV
  have e1 : ({a, c, b} : Finset V) = {a, b, c} := by ext w; simp; tauto
  have e2 : ({b, c, a} : Finset V) = {a, b, c} := by ext w; simp; tauto
  have habF : s(a, b) ∈ F := by
    by_contra h'; exact h.claim8 hT hFT huv hnuv hNu hNv hab hac hbc hcl h'
  have hacF : s(a, c) ∈ F := by
    by_contra h'
    exact h.claim8 hT hFT huv hnuv (hNu.trans e1.symm) (hNv.trans e1.symm) hac hab hbc.symm
      hcl h'
  have hbcF : s(b, c) ∈ F := by
    by_contra h'
    exact h.claim8 hT hFT huv hnuv (hNu.trans e2.symm) (hNv.trans e2.symm) hbc hab.symm hac.symm
      hcl h'
  have hdiag : ∀ w, s(w, w) ∉ F := fun w hw => h.loopless _ hw (Sym2.mk_isDiag_iff.mpr rfl)
  set P : List V := [u, a, b, c, v] with hPdef
  have hP : IsP P := ⟨by simp [hPdef, hau.symm, hbu.symm, hcu.symm, huv, hab, hac, hav, hbc, hbv, hcv], by simp [hPdef]⟩
  have hPe : pedges P = [s(u, a), s(a, b), s(b, c), s(c, v)] := rfl
  have hPF : ∀ e ∈ pedges P, e ∈ F := by
    intro e he; rw [hPe] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_nb.mp haN
    · exact habF
    · exact hbcF
    · rw [Sym2.eq_swap]; exact mem_nb.mp hcV
  have nP : ∀ {e : Sym2 V}, e ≠ s(u, a) → e ≠ s(a, b) → e ≠ s(b, c) → e ≠ s(c, v) → e ∉ pedges P := by
    intro e h1 h2 h3 h4 he; rw [hPe] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h' | h' | h' | h' <;> contradiction
  have hxvP : s(a, v) ∉ pedges P := nP (by sne) (by sne) (by sne) (by sne)
  have hvyP : s(v, b) ∉ pedges P := nP (by sne) (by sne) (by sne) (by sne)
  have hauP : s(b, u) ∉ pedges P := nP (by sne) (by sne) (by sne) (by sne)
  have hubP : s(u, c) ∉ pedges P := nP (by sne) (by sne) (by sne) (by sne)
  have hxyF : s(a, b) ∈ F → s(a, b) ∈ pedges P := fun _ => by rw [hPe]; simp
  have hbcP : s(b, c) ∈ F → s(b, c) ∈ pedges P := fun _ => by rw [hPe]; simp
  have hne' : s(b, c) ≠ s(a, b) := by sne
  set L := lift2 F P a v b b u c with hL
  have habL : s(a, b) ∈ L := mem_lift2.mpr (Or.inl rfl)
  have hbcL : s(b, c) ∈ L := mem_lift2.mpr (Or.inr (Or.inl rfl))
  have hnk3 : ¬ IsK3 (cc L a) := by
    intro hk
    have hrb : (gr L).Reachable a b := reach_of_edge habL
    have hrc : (gr L).Reachable a c := hrb.trans (reach_of_edge hbcL)
    obtain ⟨t, hta, htb, hct⟩ := tri_eq_of_mem hk (edge_mem_comp habL (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl) hab
    have hbcC : s(b, c) ∈ cc L a := edge_mem_comp hbcL (Sym2.mem_mk_left _ _) hrb
    have htc : t = c := by
      rw [hct] at hbcC
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hbcC
      rcases hbcC with h' | h' | h' <;> rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact h2.symm | exact absurd h1 (by assumption) | exact absurd h1.symm (by assumption) | exact absurd h2 (by assumption) | exact absurd h2.symm (by assumption)
    rw [htc] at hct
    have hS : ∀ p q, s(p, q) ∈ F → p ∈ ({u, v, a, b, c} : Finset V) → q ∈ ({u, v, a, b, c} : Finset V) := by
      intro p q hpq hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      have inS : q = a ∨ q = b ∨ q = c → q = u ∨ q = v ∨ q = a ∨ q = b ∨ q = c := fun h3 => Or.inr (Or.inr h3)
      rcases hp with hp | hp | hp
      · rw [hp] at hpq; exact inS ((hu_ q).mp (mem_nb.mpr hpq))
      · rw [hp] at hpq; exact inS ((hv_ q).mp (mem_nb.mpr hpq))
      by_cases hqu : q = u
      · exact Or.inl hqu
      by_cases hqv : q = v
      · exact Or.inr (Or.inl hqv)
      have hpu : p ≠ u := by rcases hp with h' | h' | h' <;> rw [h'] <;> assumption
      have hpv : p ≠ v := by rcases hp with h' | h' | h' <;> rw [h'] <;> assumption
      have huf : u ∉ s(p, q) := by rw [Sym2.mem_iff, not_or]; exact ⟨Ne.symm hpu, Ne.symm hqu⟩
      have hvf : v ∉ s(p, q) := by rw [Sym2.mem_iff, not_or]; exact ⟨Ne.symm hpv, Ne.symm hqv⟩
      have hrp : (gr L).Reachable a p := by
        rcases hp with h' | h' | h'
        · rw [h']
        · rw [h']; exact hrb
        · rw [h']; exact hrc
      have hmem : s(p, q) ∈ tri a b c := by
        by_cases hPq : s(p, q) ∈ pedges P
        · rw [hPe] at hPq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hPq
          rcases hPq with h' | h' | h' | h'
          · exact absurd (h' ▸ Sym2.mem_mk_left _ _) huf
          · rw [h']; simp [tri]
          · rw [h']; simp [tri]
          · exact absurd (h' ▸ Sym2.mem_mk_right _ _) hvf
        have hfL : s(p, q) ∈ L := mem_lift2.mpr (Or.inr (Or.inr
          ⟨fun h' => hvf (h' ▸ Sym2.mem_mk_right _ _), fun h' => hvf (h' ▸ Sym2.mem_mk_left _ _),
            fun h' => huf (h' ▸ Sym2.mem_mk_right _ _), fun h' => huf (h' ▸ Sym2.mem_mk_left _ _), hpq, hPq⟩))
        rw [← hct]; exact edge_mem_comp hfL (Sym2.mem_mk_left _ _) hrp
      have hq : q ∈ s(p, q) := Sym2.mem_mk_right _ _
      apply inS
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h' | h' <;> rw [h'] at hq <;> rcases Sym2.mem_iff.mp hq with h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr h'')
      · exact Or.inl h''
      · exact Or.inr (Or.inr h'')
    have huF : u ∈ vs F := mem_vs.mpr ⟨_, mem_nb.mp haN, Sym2.mem_mk_left _ _⟩
    have hsub : vs F ⊆ {u, v, a, b, c} := fun w hw =>
      reach_inv (R := F) (X := (· ∈ ({u, v, a, b, c} : Finset V))) hS (h.conn u huF w hw) (by simp)
    have h6 := h.six
    have h5 : ({u, v, a, b, c} : Finset V).card ≤ 5 := Finset.card_le_five
    have := Finset.card_le_card hsub
    omega
  refine h.lift_two hT hP hPF (x := a) (v := v) (y := b) (a := b) (u := u) (b := c) (by simp [hPdef])
    (by simp [hPdef]) (by rw [Sym2.eq_swap]; exact mem_nb.mp haV) (mem_nb.mp hbV)
    (by rw [Sym2.eq_swap]; exact mem_nb.mp hbN) (mem_nb.mp hcN) hxvP hvyP hauP hubP hab hbc hxyF hbcP
    (Or.inr hnk3) hne' ?_ ?_ ?_ huv
  · intro f hf
    rcases mem_lift2.mp hf with rfl | rfl | ⟨-, -, -, -, hfF, -⟩
    · exact hFT habF
    · exact hFT hbcF
    · exact hFT hfF
  · intro hvG
    obtain ⟨f, hf, hvf⟩ := mem_vs.mp hvG
    rcases mem_lift2.mp hf with rfl | rfl | ⟨h1, h2, -, -, hfF, hfP⟩
    · rcases Sym2.mem_iff.mp hvf with h' | h'
      · exact hav h'.symm
      · exact hbv h'.symm
    · rcases Sym2.mem_iff.mp hvf with h' | h'
      · exact hbv h'.symm
      · exact hcv h'.symm
    · obtain ⟨w, rfl, hw⟩ := edge_at hfF hvf
      rcases (hv_ w).mp hw with rfl | rfl | rfl
      · exact h1 Sym2.eq_swap
      · exact h2 rfl
      · exact hfP (by rw [hPe, Sym2.eq_swap]; simp)
  · intro huG
    obtain ⟨f, hf, huf⟩ := mem_vs.mp huG
    rcases mem_lift2.mp hf with rfl | rfl | ⟨-, -, h3, h4, hfF, hfP⟩
    · rcases Sym2.mem_iff.mp huf with h' | h'
      · exact hau h'.symm
      · exact hbu h'.symm
    · rcases Sym2.mem_iff.mp huf with h' | h'
      · exact hbu h'.symm
      · exact hcu h'.symm
    · obtain ⟨w, rfl, hw⟩ := edge_at hfF huf
      rcases (hu_ w).mp hw with rfl | rfl | rfl
      · exact hfP (by rw [hPe]; simp)
      · exact h3 Sym2.eq_swap
      · exact h4 rfl

end MinCE

end LeanAportes.GallaiTwoDegenerate
