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

public import LeanAportes.GallaiTreewidthThree.TerminalStructure

@[expose] public section

/-! # Closing Theorem 3.2

The terminals of the underlying 3-tree pairwise share exactly two neighbours (Claim 5 and Properties 1 and 2).
If there is no pair common to all of them, every vertex is a terminal or lies in a 4-clique `X` of common
neighbours, and the graph is odd (Lovász). If there is one, the 3-tree is double-centred and the even vertices
induce a forest (Pyber). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma third {s : Finset V} (hs : s.card = 3) {p q : V} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) :
    ∃ c, c ≠ p ∧ c ≠ q ∧ s = {p, q, c} := by
  have h1 : ((s.erase p).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), Finset.card_erase_of_mem hp, hs]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
  have hcm : c ∈ (s.erase p).erase q := by rw [hc]; exact Finset.mem_singleton_self c
  obtain ⟨hcq, hcm⟩ := Finset.mem_erase.mp hcm
  obtain ⟨hcp, hcs⟩ := Finset.mem_erase.mp hcm
  refine ⟨c, hcp, hcq, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hcs
  · rw [hs, Finset.card_insert_of_notMem (by simp [hpq, hcp.symm]), Finset.card_pair hcq.symm]

namespace MinCE

variable {F : Finset (Sym2 V)}

section Term

variable (h : MinCE F) {W : Finset V} {T : Finset (Sym2 V)} (hT : KTree 3 W T) (hFT : F ⊆ T)
  (hterm : ∀ u ∈ W, 3 + 1 ≤ W.card → deg T u = 3 → u ∈ vs F) (hW6 : 6 ≤ W.card)
include h hT hFT hterm hW6

lemma term_card {u : V} (huW : u ∈ W) (hdu : deg T u = 3) : (nb F u).card = 3 := by
  rw [← deg_eq_card_nb]; exact h.claim5 hT hFT hterm huW hdu

lemma term_nbr {u : V} (huW : u ∈ W) (hdu : deg T u = 3) : nbr T u = nb F u := by
  have hsub : nb F u ⊆ nbr T u := fun w hw => mem_nbr.mpr ⟨h.nb_ne hw, hFT (mem_nb.mp hw)⟩
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [← deg_eq_card_nbr (fun e he => (hT.edge e he).2), hdu, term_card h hT hFT hterm hW6 huW hdu]

lemma term_clq {u : V} (huW : u ∈ W) (hdu : deg T u = 3) : IsClq T (nb F u) := by
  rw [← term_nbr h hT hFT hterm hW6 huW hdu]
  exact (hT.remove (by omega) huW hdu).2

lemma term_nonadj {u v : V} (huW : u ∈ W) (hdu : deg T u = 3) (hdv : deg T v = 3) (huv : u ≠ v) :
    s(u, v) ∉ F := fun h' => hT.nonadj (by omega) huW hdu hdv huv (hFT h')

lemma two_common {u v : V} (huW : u ∈ W) (hvW : v ∈ W) (hdu : deg T u = 3) (hdv : deg T v = 3) (huv : u ≠ v) :
    ∃ p q, p ≠ q ∧ p ∈ nb F u ∧ p ∈ nb F v ∧ q ∈ nb F u ∧ q ∈ nb F v :=
  h.prop1 hT hFT huv (term_nonadj h hT hFT hterm hW6 huW hdu hdv huv) (term_card h hT hFT hterm hW6 huW hdu)
    (term_card h hT hFT hterm hW6 hvW hdv) (term_clq h hT hFT hterm hW6 huW hdu) (term_clq h hT hFT hterm hW6 hvW hdv)

lemma pair {u v : V} (huW : u ∈ W) (hvW : v ∈ W) (hdu : deg T u = 3) (hdv : deg T v = 3) (huv : u ≠ v) :
    ∃ p q c d, p ≠ q ∧ c ≠ p ∧ c ≠ q ∧ d ≠ p ∧ d ≠ q ∧ c ≠ d ∧ nb F u = {p, q, c} ∧ nb F v = {p, q, d} := by
  obtain ⟨p, q, hpq, hpu, hpv, hqu, hqv⟩ := two_common h hT hFT hterm hW6 huW hvW hdu hdv huv
  obtain ⟨c, hcp, hcq, hNu⟩ := third (term_card h hT hFT hterm hW6 huW hdu) hpu hqu hpq
  obtain ⟨d, hdp, hdq, hNv⟩ := third (term_card h hT hFT hterm hW6 hvW hdv) hpv hqv hpq
  refine ⟨p, q, c, d, hpq, hcp, hcq, hdp, hdq, ?_, hNu, hNv⟩
  rintro rfl
  exact h.prop2 hT hFT huv (term_nonadj h hT hFT hterm hW6 huW hdu hdv huv) hNu hNv hpq hcp.symm hcq.symm
    (term_clq h hT hFT hterm hW6 huW hdu)

lemma common_odd {u v x : V} (huW : u ∈ W) (hvW : v ∈ W) (hdu : deg T u = 3) (hdv : deg T v = 3) (huv : u ≠ v)
    (hxu : x ∈ nb F u) (hxv : x ∈ nb F v) : deg F x % 2 = 1 := by
  obtain ⟨p, q, c, d, hpq, hcp, hcq, hdp, hdq, hcd, hNu, hNv⟩ := pair h hT hFT hterm hW6 huW hvW hdu hdv huv
  have hnuv := term_nonadj h hT hFT hterm hW6 huW hdu hdv huv
  have hcu := term_clq h hT hFT hterm hW6 huW hdu
  have hcv := term_clq h hT hFT hterm hW6 hvW hdv
  rw [hNu] at hxu; rw [hNv] at hxv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
  have hx : x = p ∨ x = q := by
    rcases hxu with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · rcases hxv with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · exact absurd (h1.symm.trans h2) hcd
  rcases hx with rfl | rfl
  · exact h.prop3 hT hFT huv hnuv hNu hNv hpq hcp.symm hcq.symm hdp.symm hdq.symm hcd hcu hcv
  · have e1 : nb F u = {x, p, c} := by rw [hNu]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e2 : nb F v = {x, p, d} := by rw [hNv]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact h.prop3 hT hFT huv hnuv e1 e2 hpq.symm hcq.symm hcp.symm hdq.symm hdp.symm hcd hcu hcv

set_option maxHeartbeats 1000000 in
/-- Case with no common pair: `p` is not a neighbour of the third terminal. -/
theorem case_odd {u1 u2 u3 p q c d : V} (hu1 : u1 ∈ W) (hu2 : u2 ∈ W) (hu3 : u3 ∈ W) (hd1 : deg T u1 = 3)
    (hd2 : deg T u2 = 3) (hd3 : deg T u3 = 3) (h12 : u1 ≠ u2) (hpq : p ≠ q) (hcp : c ≠ p) (hcq : c ≠ q)
    (hdp : d ≠ p) (hdq : d ≠ q) (hcd : c ≠ d) (hN1 : nb F u1 = {p, q, c}) (hN2 : nb F u2 = {p, q, d})
    (hp3 : p ∉ nb F u3) : False := by
  have m1 : ∀ {z}, z ∈ nb F u1 ↔ z = p ∨ z = q ∨ z = c := by intro z; rw [hN1]; simp
  have m2 : ∀ {z}, z ∈ nb F u2 ↔ z = p ∨ z = q ∨ z = d := by intro z; rw [hN2]; simp
  have h13 : u1 ≠ u3 := by rintro rfl; exact hp3 (m1.mpr (Or.inl rfl))
  have h23 : u2 ≠ u3 := by rintro rfl; exact hp3 (m2.mpr (Or.inl rfl))
  -- Two common neighbours with `u1` and with `u2`, without `p`: `q`, `c` and `d` are neighbours of `u3`.
  obtain ⟨r, s', hrs, hr1, hr3, hs1, hs3⟩ := two_common h hT hFT hterm hW6 hu1 hu3 hd1 hd3 h13
  have hr : r = q ∨ r = c := by
    rcases m1.mp hr1 with h' | h' | h'
    · exact absurd (h' ▸ hr3) hp3
    · exact Or.inl h'
    · exact Or.inr h'
  have hs : s' = q ∨ s' = c := by
    rcases m1.mp hs1 with h' | h' | h'
    · exact absurd (h' ▸ hs3) hp3
    · exact Or.inl h'
    · exact Or.inr h'
  have hq3 : q ∈ nb F u3 := by
    rcases hr with rfl | rfl
    · exact hr3
    · rcases hs with rfl | rfl
      · exact hs3
      · exact absurd rfl hrs
  have hc3 : c ∈ nb F u3 := by
    rcases hr with rfl | rfl
    · rcases hs with rfl | rfl
      · exact absurd rfl hrs
      · exact hs3
    · exact hr3
  obtain ⟨r2, s2, hrs2, hr21, hr23, hs21, hs23⟩ := two_common h hT hFT hterm hW6 hu2 hu3 hd2 hd3 h23
  have hd3' : d ∈ nb F u3 := by
    have hr2 : r2 = q ∨ r2 = d := by
      rcases m2.mp hr21 with h' | h' | h'
      · exact absurd (h' ▸ hr23) hp3
      · exact Or.inl h'
      · exact Or.inr h'
    have hs2 : s2 = q ∨ s2 = d := by
      rcases m2.mp hs21 with h' | h' | h'
      · exact absurd (h' ▸ hs23) hp3
      · exact Or.inl h'
      · exact Or.inr h'
    rcases hr2 with rfl | rfl
    · rcases hs2 with rfl | rfl
      · exact absurd rfl hrs2
      · exact hs23
    · exact hr23
  have hN3 : nb F u3 = {q, c, d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hq3
      · exact hc3
      · exact hd3'
    · rw [term_card h hT hFT hterm hW6 hu3 hd3, Finset.card_insert_of_notMem (by simp [hcq.symm, hdq.symm]),
        Finset.card_pair hcd]
  have m3 : ∀ {z}, z ∈ nb F u3 ↔ z = q ∨ z = c ∨ z = d := by intro z; rw [hN3]; simp
  set X : Finset V := {p, q, c, d} with hX
  have mX : ∀ {z}, z ∈ X ↔ z = p ∨ z = q ∨ z = c ∨ z = d := by intro z; rw [hX]; simp
  have hvsW : vs F ⊆ W := fun w hw => by
    obtain ⟨e, he, hwe⟩ := mem_vs.mp hw
    exact (hT.edge e (hFT he)).1 w hwe
  have hnbW : ∀ {u z}, z ∈ nb F u → z ∈ W := fun hz =>
    hvsW (mem_vs.mpr ⟨_, mem_nb.mp hz, Sym2.mem_mk_right _ _⟩)
  have hpm : p ∈ nb F u1 := m1.mpr (Or.inl rfl)
  have hqm : q ∈ nb F u1 := m1.mpr (Or.inr (Or.inl rfl))
  have hcm : c ∈ nb F u1 := m1.mpr (Or.inr (Or.inr rfl))
  have hdm : d ∈ nb F u2 := m2.mpr (Or.inr (Or.inr rfl))
  have hXW : X ⊆ W := by
    intro z hz
    rcases mX.mp hz with rfl | rfl | rfl | rfl
    · exact hnbW hpm
    · exact hnbW hqm
    · exact hnbW hcm
    · exact hnbW hdm
  have hX4 : X.card = 4 := by
    rw [hX, Finset.card_insert_of_notMem (by simp [hpq, hcp.symm, hdp.symm]),
      Finset.card_insert_of_notMem (by simp [hcq.symm, hdq.symm]), Finset.card_pair hcd]
  have cl1 := term_clq h hT hFT hterm hW6 hu1 hd1
  have cl2 := term_clq h hT hFT hterm hW6 hu2 hd2
  have cl3 := term_clq h hT hFT hterm hW6 hu3 hd3
  have hXc : IsClq T X := by
    intro x hx y hy hxy
    have hpm2 : p ∈ nb F u2 := m2.mpr (Or.inl rfl)
    have hqm2 : q ∈ nb F u2 := m2.mpr (Or.inr (Or.inl rfl))
    rcases mX.mp hx with hx' | hx' | hx' | hx' <;> rcases mX.mp hy with hy' | hy' | hy' | hy' <;>
      first
      | exact absurd (hx'.trans hy'.symm) hxy
      | (rw [hx', hy'] at hxy ⊢
         first
         | exact cl1 _ hpm _ hqm hxy | exact cl1 _ hpm _ hcm hxy | exact cl1 _ hqm _ hpm hxy
         | exact cl1 _ hqm _ hcm hxy | exact cl1 _ hcm _ hpm hxy | exact cl1 _ hcm _ hqm hxy
         | exact cl2 _ hpm2 _ hdm hxy | exact cl2 _ hqm2 _ hdm hxy | exact cl2 _ hdm _ hpm2 hxy
         | exact cl2 _ hdm _ hqm2 hxy | exact cl3 _ hc3 _ hd3' hxy | exact cl3 _ hd3' _ hc3 hxy)
  have s1 : nb F u1 ⊆ X := fun z hz => by
    rw [mX]; rcases m1.mp hz with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  have s2 : nb F u2 ⊆ X := fun z hz => by
    rw [mX]; rcases m2.mp hz with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr h'))
  have s3 : nb F u3 ⊆ X := fun z hz => by
    rw [mX]; rcases m3.mp hz with h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h'))
  -- Every terminal has its neighbours in `X`.
  have hP : ∀ u ∈ W, deg T u = 3 → u ∉ X → nbr T u ⊆ X := by
    intro u huW hdu _
    rw [term_nbr h hT hFT hterm hW6 huW hdu]
    intro y hyu
    by_contra hyX
    have hu1' : u ≠ u1 := by rintro rfl; exact hyX (s1 hyu)
    have hu2' : u ≠ u2 := by rintro rfl; exact hyX (s2 hyu)
    have hu3' : u ≠ u3 := by rintro rfl; exact hyX (s3 hyu)
    set A := (nb F u).filter (· ∈ X) with hA
    have hA2 : A.card ≤ 2 := by
      have hsub : A ⊆ (nb F u).erase y := fun z hz => by
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h' => hyX (h' ▸ hz2), hz1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hyu, term_card h hT hFT hterm hW6 huW hdu] at this
      omega
    -- If two distinct elements of `A` are in the neighbourhood of `ui`, all of `A` is.
    have allin : ∀ {w : V}, w ∈ W → deg T w = 3 → u ≠ w → nb F w ⊆ X → ∀ z ∈ A, z ∈ nb F w := by
      intro w hwW hdw huw hwX z hz
      obtain ⟨r, s', hrs, hru, hrw, hsu, hsw⟩ := two_common h hT hFT hterm hW6 huW hwW hdu hdw huw
      have hrA : r ∈ A := Finset.mem_filter.mpr ⟨hru, hwX hrw⟩
      have hsA : s' ∈ A := Finset.mem_filter.mpr ⟨hsu, hwX hsw⟩
      have hEq : ({r, s'} : Finset V) = A := by
        apply Finset.eq_of_subset_of_card_le
        · intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hrA
          · exact hsA
        · rw [Finset.card_pair hrs]; exact hA2
      rw [← hEq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hrw
      · exact hsw
    have onlyq : ∀ z ∈ A, z = q := by
      intro z hz
      have z1 := m1.mp (allin hu1 hd1 hu1' s1 z hz)
      have z2 := m2.mp (allin hu2 hd2 hu2' s2 z hz)
      have z3 := m3.mp (allin hu3 hd3 hu3' s3 z hz)
      rcases z3 with h' | h' | h'
      · exact h'
      · rcases z2 with h'' | h'' | h''
        · exact absurd (h'.symm.trans h'') hcp
        · exact h''
        · exact absurd (h'.symm.trans h'') hcd
      · rcases z1 with h'' | h'' | h''
        · exact absurd (h'.symm.trans h'') hdp
        · exact h''
        · exact absurd (h'.symm.trans h'') hcd.symm
    obtain ⟨r, s', hrs, hru, hr3, hsu, hs3⟩ := two_common h hT hFT hterm hW6 huW hu3 hdu hd3 hu3'
    exact hrs ((onlyq r (Finset.mem_filter.mpr ⟨hru, s3 hr3⟩)).trans
      (onlyq s' (Finset.mem_filter.mpr ⟨hsu, s3 hs3⟩)).symm)
  have hcov := hT.cover hXW hX4 hXc hP
  have hodd : ∀ v ∈ vs F, deg F v % 2 = 1 := by
    intro v hv
    rcases hcov v (hvsW hv) with hvX | hdv
    · rcases mX.mp hvX with rfl | rfl | rfl | rfl
      · exact common_odd h hT hFT hterm hW6 hu1 hu2 hd1 hd2 h12 hpm (m2.mpr (Or.inl rfl))
      · exact common_odd h hT hFT hterm hW6 hu1 hu2 hd1 hd2 h12 hqm (m2.mpr (Or.inr (Or.inl rfl)))
      · exact common_odd h hT hFT hterm hW6 hu1 hu3 hd1 hd3 h13 hcm hc3
      · exact common_odd h hT hFT hterm hW6 hu2 hu3 hd2 hd3 h23 hdm hd3'
    · rw [h.claim5 hT hFT hterm (hvsW hv) hdv]
  obtain ⟨D, hD, hlen⟩ := lovasz F (fun w hw => h.loopless _ hw (Sym2.mk_isDiag_iff.mpr rfl)) hodd
  exact h.bad ⟨D, hD, by omega⟩

end Term

/-- The minimal counterexample does not exist. -/
theorem final (h : MinCE F) : False := by
  obtain ⟨W, T, hT, hFT, hterm⟩ := pkt_min h.pkt
  have hvsW : vs F ⊆ W := fun w hw => by
    obtain ⟨e, he, hwe⟩ := mem_vs.mp hw
    exact (hT.edge e (hFT he)).1 w hwe
  have hW6 : 6 ≤ W.card := h.six.trans (Finset.card_le_card hvsW)
  obtain ⟨u1, hu1, u2, hu2, h12, hd1, hd2⟩ := hT.two_terms (by omega)
  by_cases hpair : ∃ a b, a ≠ b ∧ ∀ t ∈ W, deg T t = 3 → a ∈ nb F t ∧ b ∈ nb F t
  · obtain ⟨a, b, hab, hall⟩ := hpair
    obtain ⟨ha1, hb1⟩ := hall u1 hu1 hd1
    have hnbW : ∀ {u z}, z ∈ nb F u → z ∈ W := fun hz =>
      hvsW (mem_vs.mpr ⟨_, mem_nb.mp hz, Sym2.mem_mk_right _ _⟩)
    have habT : s(a, b) ∈ T := term_clq h hT hFT hterm hW6 hu1 hd1 a ha1 b hb1 hab
    have hP : ∀ u ∈ W, deg T u = 3 → u ≠ a → u ≠ b → s(u, a) ∈ T ∧ s(u, b) ∈ T := fun u hu hdu _ _ =>
      ⟨hFT (mem_nb.mp (hall u hu hdu).1), hFT (mem_nb.mp (hall u hu hdu).2)⟩
    have oa := common_odd h hT hFT hterm hW6 hu1 hu2 hd1 hd2 h12 ha1 (hall u2 hu2 hd2).1
    have ob := common_odd h hT hFT hterm hW6 hu1 hu2 hd1 hd2 h12 hb1 (hall u2 hu2 hd2).2
    apply h.bad
    refine good_of_pyber h.loopless (fun X hXne hXev => ?_)
    have haX : a ∉ X := fun h' => by have := (hXev a h').2; omega
    have hbX : b ∉ X := fun h' => by have := (hXev b h').2; omega
    obtain ⟨v, hv, hc⟩ := hT.dc_forest (hnbW ha1) (hnbW hb1) habT hP (fun x hx => hvsW (hXev x hx).1) hXne haX hbX
    refine ⟨v, hv, le_trans (Finset.card_le_card ?_) hc⟩
    intro y hy
    obtain ⟨hyX, hy'⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyX, hFT hy'⟩
  · obtain ⟨p, q, c, d, hpq, hcp, hcq, hdp, hdq, hcd, hN1, hN2⟩ := pair h hT hFT hterm hW6 hu1 hu2 hd1 hd2 h12
    have h3 : ∃ t ∈ W, deg T t = 3 ∧ (p ∉ nb F t ∨ q ∉ nb F t) := by
      by_contra hc
      exact hpair ⟨p, q, hpq, fun t ht hdt => ⟨by_contra fun h1 => hc ⟨t, ht, hdt, Or.inl h1⟩,
        by_contra fun h1 => hc ⟨t, ht, hdt, Or.inr h1⟩⟩⟩
    obtain ⟨u3, hu3, hd3, hp3 | hq3⟩ := h3
    · exact case_odd h hT hFT hterm hW6 hu1 hu2 hu3 hd1 hd2 hd3 h12 hpq hcp hcq hdp hdq hcd hN1 hN2 hp3
    · have e1 : nb F u1 = {q, p, c} := by rw [hN1]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have e2 : nb F u2 = {q, p, d} := by rw [hN2]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact case_odd h hT hFT hterm hW6 hu1 hu2 hu3 hd1 hd2 hd3 h12 hpq.symm hcq hcp hdq hdp hcd e1 e2 hq3

end MinCE

/-- Theorem 3.2 of Botler, Sambinelli, Coelho and Lee: every connected graph that is a subgraph of a 3-tree is
Gallai, a triangle or a K5 minus one edge. -/
theorem tw3_gallai : ∀ n : ℕ, ∀ F : Finset (Sym2 V), (vs F).card = n → PKT 3 F → Conn F →
    Good F ∨ IsK3 F ∨ IsK5m F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hp hc
  by_contra hno
  simp only [not_or] at hno
  exact MinCE.final ⟨hp, hc, hno.1, hno.2.1, hno.2.2, fun G hG hpG hcG => ih _ (hn ▸ hG) G rfl hpG hcG⟩

end LeanAportes.GallaiTwoDegenerate
