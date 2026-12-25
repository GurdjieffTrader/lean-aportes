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

public import LeanAportes.GallaiTreewidthThree.ClaimSix

@[expose] public section

/-! # Property 1: Claim 7

With `yz` an edge: the neighbours of `v` are in the same component of `G - v`, `b` and `c` have degree at least 2,
and the neighbours of `u` are in the same component of `G - u`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma two_le_deg_of {F : Finset (Sym2 V)} {n w1 w2 : V} (h1 : s(n, w1) ∈ F) (h2 : s(n, w2) ∈ F) (hne : w1 ≠ w2) :
    2 ≤ deg F n := by
  rw [deg_eq_card_nb]
  have hsub : ({w1, w2} : Finset V) ⊆ nb F n := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_nb.mpr h1
    · exact mem_nb.mpr h2
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at this
  exact this

lemma ext_right1 {F : Finset (Sym2 V)} {p : List V} {a x y : V} (hp : p.Nodup) (hpF : ∀ e ∈ pedges p, e ∈ F)
    (hh : p.head? = some a) (hl : p.getLast? = some x) (hy : y ∉ p) (hxy : s(x, y) ∈ F) :
    (p ++ [y]).Nodup ∧ (∀ e ∈ pedges (p ++ [y]), e ∈ F) ∧ (p ++ [y]).head? = some a ∧
      (p ++ [y]).getLast? = some y := by
  have hE : pedges (p ++ [y]) = pedges p ++ [s(x, y)] := by rw [pedges_app hl rfl]; rfl
  refine ⟨?_, ?_, ?_, glast _ _⟩
  · rw [List.nodup_append]
    refine ⟨hp, List.nodup_singleton y, ?_⟩
    intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb; subst hab; exact hy ha
  · intro e he
    rw [hE] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hpF e he
    · exact hxy
  · rcases p with _ | ⟨b, p⟩
    · simp at hh
    · simpa using hh

/-- Another neighbour of the end `x` of `P'`, distinct from `v`. -/
lemma end_nbr {F : Finset (Sym2 V)} {S T : Finset V} {p : List V} {a x u v : V} (hst : STPath F S T p a x)
    (hpv : v ∉ p) (huv : u ≠ v) (hua : s(u, a) ∈ F) (hax : a = x → True) :
    ∃ w, w ≠ v ∧ s(x, w) ∈ F := by
  by_cases hxa : a = x
  · subst hxa; exact ⟨u, huv, by rw [Sym2.eq_swap]; exact hua⟩
  · have h2 : 2 ≤ p.length := by
      rcases p with _ | ⟨c, _ | ⟨d, l⟩⟩
      · exact absurd rfl hst.ne
      · have h1 := hst.head; have h2 := hst.last
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
        exact absurd (h1.symm.trans h2) hxa
      · simp
    obtain ⟨e, he, hxe⟩ := wexists_edge_of_mem ⟨hst.nodup, h2⟩ (List.mem_of_getLast? hst.last)
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    refine ⟨w, fun h' => hpv (h' ▸ mem_of_mem_pedges he (Sym2.mem_mk_right _ _)), hst.edges _ he⟩

lemma STPath.rev {R : Finset (Sym2 V)} {S T : Finset V} {p : List V} {a x : V} (h : STPath R S T p a x) :
    STPath R T S p.reverse x a :=
  ⟨by simpa using h.ne, List.nodup_reverse.mpr h.nodup,
    fun e he => h.edges e (by rw [pedges_reverse, List.mem_reverse] at he; exact he),
    by rw [List.head?_reverse]; exact h.last, by rw [List.getLast?_reverse]; exact h.head, h.ht, h.hs,
    fun w hw hwT => h.onlyT w (List.mem_reverse.mp hw) hwT, fun w hw hwS => h.onlyS w (List.mem_reverse.mp hw) hwS⟩

namespace MinCE

variable {F : Finset (Sym2 V)}

lemma reach_mono {R S : Finset (Sym2 V)} (hRS : R ⊆ S) {a b : V} (h : (gr R).Reachable a b) :
    (gr S).Reachable a b := h.mono (gr_mono hRS)

/-- If `n` does not reach another neighbour of `u` in `G - u`, the edge `nu` is a cut edge. -/
lemma cut_of_isolated (h : MinCE F) {u n : V} (hn : s(n, u) ∈ F) (hdn : 2 ≤ deg F n) (hdu : 2 ≤ deg F u)
    (hiso : ∀ w, s(w, u) ∈ F → w ≠ n → ¬ (gr (F.filter (u ∉ ·))).Reachable n w) : False := by
  refine h.claim2 hn ?_ hdn hdu
  intro hr
  have hnu : n ≠ u := fun h' => h.loopless _ hn (by rw [h']; exact Sym2.mk_isDiag_iff.mpr rfl)
  obtain ⟨w, hw, hrw⟩ := reach_to_nbr hr hnu
  have hwF : s(w, u) ∈ F := Finset.mem_of_mem_erase hw
  have hwn : w ≠ n := by rintro rfl; exact (Finset.mem_erase.mp hw).1 rfl
  exact hiso w hwF hwn (reach_mono (fun e he => by
    simp only [Finset.mem_filter, Finset.mem_erase] at he ⊢; exact ⟨he.1.2, he.2⟩) hrw)

/-- Claim 7 for `v`: `x` and `y` are reachable from each other in `G - v`. -/
theorem v_ncut (h : MinCE F) {Te : Finset (Sym2 V)} {u v : V} (t : TP F Te u v) {p : List V} {a x : V}
    (hst : STPath F (nb F u) (nb F v) p a x) (hpv : v ∉ p) {y z : V} (hNv : nb F v = {x, y, z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hyzF : s(y, z) ∈ F) :
    (gr (F.filter (v ∉ ·))).Reachable x y := by
  by_contra hno
  obtain ⟨hxN, hyN, hzN⟩ := mem3 hNv
  have hzy : (gr (F.filter (v ∉ ·))).Reachable z y := by
    refine reach_of_edge ?_
    simp only [Finset.mem_filter, Sym2.mem_iff, not_or]
    exact ⟨by rw [Sym2.eq_swap]; exact hyzF, fun h' => h.nb_ne hzN h'.symm, fun h' => h.nb_ne hyN h'.symm⟩
  obtain ⟨w, hwv, hxw⟩ := end_nbr hst hpv t.huv (mem_nb.mp hst.hs)
    (fun _ => trivial)
  refine h.cut_of_isolated (by rw [Sym2.eq_swap]; exact mem_nb.mp hxN)
    (two_le_deg_of (by rw [Sym2.eq_swap]; exact mem_nb.mp hxN) hxw (Ne.symm hwv))
    (by rw [deg_eq_card_nb, t.hdv]; omega) ?_
  intro w' hw' hw'x hr
  have hw'N : w' ∈ nb F v := mem_nb.mpr (by rw [Sym2.eq_swap]; exact hw')
  rw [hNv] at hw'N
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw'N
  rcases hw'N with rfl | rfl | rfl
  · exact hw'x rfl
  · exact hno hr
  · exact hno (hr.trans hzy)

/-- If `b` has degree 1, case of the path `Q'` from `w0 ∈ {y, z}` to `t0 ∈ {a, c}` in `G - v`. -/
theorem deg_b_aux (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v) {p : List V} {a x : V} (hst : STPath F (nb F u) (nb F v) p a x) (hpu : u ∉ p)
    (hpv : v ∉ p) {b c : V} (hNu : nb F u = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t0 t1 w0 w1 : V} (hNu2 : nb F u = {t1, b, t0}) (ht1b : t1 ≠ b) (ht10 : t1 ≠ t0) (hbt0 : b ≠ t0)
    (hNv : nb F v = {x, w0, w1}) (hxw0 : x ≠ w0) (hxw1 : x ≠ w1) (hw01 : w0 ≠ w1) (hwwF : s(w0, w1) ∈ F)
    (hbd : ∀ q, s(b, q) ∈ F → q = u) {q : List V}
    (hq : STPath (F.filter (v ∉ ·)) {w0, w1} {t0, t1} q w0 t0) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨ht1N, -, ht0N⟩ := mem3 hNu2
  obtain ⟨hxN, hw0N, hw1N⟩ := mem3 hNv
  have hqF : ∀ e ∈ pedges q, e ∈ F := fun e he => (Finset.mem_filter.mp (hq.edges e he)).1
  have hbq : b ∉ q := by
    intro hb
    obtain ⟨l, r, hl, hr, hlr⟩ := interior_nbrs hq.nodup hq.head hq.last hb
      (fun h' => by
        have := hbd v (by rw [h', Sym2.eq_swap]; exact mem_nb.mp hw0N)
        exact t.huv this.symm)
      (fun h' => hbt0 h')
    exact hlr ((hbd l (by rw [Sym2.eq_swap]; exact hqF _ hl)).trans (hbd r (hqF _ hr)).symm)
  have huq : u ∉ q := by
    intro hu
    obtain ⟨l, r, hl, hr, hlr⟩ := interior_nbrs hq.nodup hq.head hq.last hu
      (fun h' => nb_ne' t.symm hw0N h'.symm) (fun h' => h.nb_ne ht0N h'.symm)
    have hlN : l ∈ nb F u := mem_nb.mpr (by rw [Sym2.eq_swap]; exact hqF _ hl)
    have hrN : r ∈ nb F u := mem_nb.mpr (hqF _ hr)
    have hlq := mem_of_mem_pedges hl (Sym2.mem_mk_left _ _)
    have hrq := mem_of_mem_pedges hr (Sym2.mem_mk_right _ _)
    have hT' : ∀ n ∈ q, n ∈ nb F u → n ∈ ({t0, t1} : Finset V) := by
      intro n hn hnN
      rw [hNu2] at hnN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnN ⊢
      rcases hnN with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hn hbq
      · exact Or.inl rfl
    exact hlr ((hq.onlyT l hlq (hT' l hlq hlN)).trans (hq.onlyT r hrq (hT' r hrq hrN)).symm)
  have hvq : v ∉ q := avoid_of_edges hq.nodup (fun e he => (Finset.mem_filter.mp (hq.edges e he)).2) hq.head
    (h.nb_ne hw0N)
  have hw1q : w1 ∉ q := fun h' => hw01 (hq.onlyS w1 h' (by simp)).symm
  have ht1q : t1 ∉ q := fun h' => ht10 (hq.onlyT t1 h' (by simp))
  by_cases hxw : s(x, w0) ∈ F
  · -- with `P'`: `u a P' x w0 w1 v`, lifting `b u c` and `x v w0`
    have hw0p : w0 ∉ p := fun h' => hxw0 (hst.onlyT w0 h' hw0N).symm
    have hw1p : w1 ∉ p := fun h' => hxw1 (hst.onlyT w1 h' hw1N).symm
    obtain ⟨hr, hrF, hrh, hrl, hxwr, -⟩ := ext_right hst.nodup hst.edges hst.head hst.last hw0p hw1p hw01 hxw hwwF
    have hu' : u ∉ p ++ [w0, w1] := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hpu, fun h' => nb_ne' t.symm hw0N h'.symm, fun h' => nb_ne' t.symm hw1N h'.symm⟩
    have hv' : v ∉ p ++ [w0, w1] := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hpv, fun h' => h.nb_ne hw0N h'.symm, fun h' => h.nb_ne hw1N h'.symm⟩
    obtain ⟨hP, hPF, hPu, hPv, hau, hwv, hsub⟩ := wrap_path hr hrF hrh hrl hu' hv' t.huv (mem_nb.mp haN)
      (by rw [Sym2.eq_swap]; exact mem_nb.mp hw1N)
    have hNu' : nb F u = {b, c, a} := by
      rw [hNu]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact h.lift_use hT hFT hP hPF hPu hPv t.huv t.hnuv hNu' hNv hbc (Ne.symm hab) (Ne.symm hac) hxw0 hxw1 hw01
      hau hwv (fun _ => hsub _ hxwr) (fun h' => absurd (hbd c h') (h.nb_ne hcN))
      (nab_of t hbN hcN hbc) t.hcu t.hcv
  · -- with `Q'`: `u t0 Q'⁻¹ w0 w1 v`, lifting `t1 u b` and `x v w0`
    have hqr : q.reverse.Nodup := List.nodup_reverse.mpr hq.nodup
    have hqrF : ∀ e ∈ pedges q.reverse, e ∈ F := by
      intro e he; rw [pedges_reverse, List.mem_reverse] at he; exact hqF e he
    have hqrh : q.reverse.head? = some t0 := by rw [List.head?_reverse]; exact hq.last
    have hqrl : q.reverse.getLast? = some w0 := by rw [List.getLast?_reverse]; exact hq.head
    obtain ⟨hr, hrF, hrh, hrl⟩ := ext_right1 hqr hqrF hqrh hqrl (by rw [List.mem_reverse]; exact hw1q) hwwF
    have hu' : u ∉ q.reverse ++ [w1] := by
      simp only [List.mem_append, List.mem_reverse, List.mem_singleton, not_or]
      exact ⟨huq, fun h' => nb_ne' t.symm hw1N h'.symm⟩
    have hv' : v ∉ q.reverse ++ [w1] := by
      simp only [List.mem_append, List.mem_reverse, List.mem_singleton, not_or]
      exact ⟨hvq, fun h' => h.nb_ne hw1N h'.symm⟩
    obtain ⟨hP, hPF, hPu, hPv, hut0, hwv, -⟩ := wrap_path hr hrF hrh hrl hu' hv' t.huv (mem_nb.mp ht0N)
      (by rw [Sym2.eq_swap]; exact mem_nb.mp hw1N)
    exact h.lift_use hT hFT hP hPF hPu hPv t.huv t.hnuv hNu2 hNv ht1b ht10 hbt0 hxw0 hxw1 hw01 hut0 hwv
      (fun h' => absurd h' hxw)
      (fun h' => absurd (hbd t1 (by rw [Sym2.eq_swap]; exact h')) (h.nb_ne ht1N))
      (fun ⟨_, h2⟩ => t.huv (hbd v (by rw [Sym2.eq_swap]; exact h2)).symm) t.hcu t.hcv

lemma path_avoid_edges {p : List V} {v : V} (hpv : v ∉ p) : ∀ e ∈ pedges p, v ∉ e :=
  fun e he hve => hpv (mem_of_mem_pedges he hve)

lemma only_nbr {n u : V} (hu : s(n, u) ∈ F) (hd : ¬ 2 ≤ deg F n) : ∀ q, s(n, q) ∈ F → q = u := by
  intro q hq
  by_contra hqu
  exact hd (two_le_deg_of hq hu hqu)

/-- Claim 7, first part for `u`: `b` has degree at least 2. -/
theorem deg_b (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v) {p : List V} {a x : V} (hst : STPath F (nb F u) (nb F v) p a x) (hpu : u ∉ p)
    (hpv : v ∉ p) {b c y z : V} (hNu : nb F u = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNv : nb F v = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hyzF : s(y, z) ∈ F) :
    2 ≤ deg F b := by
  by_contra hd
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  have hbd := only_nbr (by rw [Sym2.eq_swap]; exact mem_nb.mp hbN) hd
  have hxy' := h.v_ncut t hst hpv hNv hxy hxz hyz hyzF
  have hax : (gr (F.filter (v ∉ ·))).Reachable a x :=
    reach_in_path (fun e he => Finset.mem_filter.mpr ⟨hst.edges e he, path_avoid_edges hpv e he⟩)
      (List.mem_of_mem_head? hst.head) (List.mem_of_getLast? hst.last)
  obtain ⟨q, w0, t0, hq⟩ := st_path (S := {y, z}) (T := {a, c}) (by simp) (by simp) (hax.trans hxy').symm
  have hw0 := hq.hs
  have ht0 := hq.ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw0 ht0
  have hNu2 : nb F u = {c, b, a} := by rw [hNu]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hNv2 : nb F v = {x, z, y} := by rw [hNv]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hzy : s(z, y) ∈ F := by rw [Sym2.eq_swap]; exact hyzF
  rcases hw0 with hw | hw <;> rcases ht0 with ht | ht <;> rw [hw, ht] at hq
  · exact h.deg_b_aux hT hFT t hst hpu hpv hNu hab hac hbc hNu2 (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab)
      hNv hxy hxz hyz hyzF hbd hq
  · exact h.deg_b_aux hT hFT t hst hpu hpv hNu hab hac hbc hNu hab hac hbc hNv hxy hxz hyz hyzF hbd
      (by rw [Finset.pair_comm a c] at hq; exact hq)
  · exact h.deg_b_aux hT hFT t hst hpu hpv hNu hab hac hbc hNu2 (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab)
      hNv2 hxz hxy (Ne.symm hyz) hzy hbd (by rw [Finset.pair_comm y z] at hq; exact hq)
  · exact h.deg_b_aux hT hFT t hst hpu hpv hNu hab hac hbc hNu hab hac hbc hNv2 hxz hxy (Ne.symm hyz) hzy hbd
      (by rw [Finset.pair_comm y z, Finset.pair_comm a c] at hq; exact hq)

/-- Claim 7 for `u`: `b` and `c` reach `a` in `G - u`. -/
theorem u_ncut (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v) {p : List V} {a x : V} (hst : STPath F (nb F u) (nb F v) p a x) (hpu : u ∉ p)
    (hpv : v ∉ p) {b c y z : V} (hNu : nb F u = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNv : nb F v = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hyzF : s(y, z) ∈ F) :
    (gr (F.filter (u ∉ ·))).Reachable b a ∧ (gr (F.filter (u ∉ ·))).Reachable c a := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨hxN, -, -⟩ := mem3 hNv
  have hdu : 2 ≤ deg F u := by rw [deg_eq_card_nb, t.hdu]; omega
  have hdb := h.deg_b hT hFT t hst hpu hpv hNu hab hac hbc hNv hxy hxz hyz hyzF
  have hNu' : nb F u = {a, c, b} := by rw [hNu]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hdc := h.deg_b hT hFT t hst hpu hpv hNu' hac hab (Ne.symm hbc) hNv hxy hxz hyz hyzF
  have hda : 2 ≤ deg F a := by
    obtain ⟨w, hwu, haw⟩ := end_nbr hst.rev (by simpa using hpu) t.huv.symm (mem_nb.mp hxN)
      (fun _ => trivial)
    exact two_le_deg_of haw (by rw [Sym2.eq_swap]; exact mem_nb.mp haN) hwu
  have key : ∀ n ∈ nb F u, 2 ≤ deg F n → ∃ m ∈ nb F u, m ≠ n ∧ (gr (F.filter (u ∉ ·))).Reachable n m := by
    intro n hn hdn
    by_contra hno
    simp only [not_exists, not_and] at hno
    exact h.cut_of_isolated (by rw [Sym2.eq_swap]; exact mem_nb.mp hn) hdn hdu
      (fun w hw hwn hr => hno w (mem_nb.mpr (by rw [Sym2.eq_swap]; exact hw)) hwn hr)
  have pick : ∀ n ∈ nb F u, 2 ≤ deg F n → ∀ m1 m2, nb F u = {n, m1, m2} →
      (gr (F.filter (u ∉ ·))).Reachable n m1 ∨ (gr (F.filter (u ∉ ·))).Reachable n m2 := by
    intro n hn hdn m1 m2 hS
    obtain ⟨m, hm, hmn, hr⟩ := key n hn hdn
    rw [hS] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact absurd rfl hmn
    · exact Or.inl hr
    · exact Or.inr hr
  have hA := pick a haN hda b c hNu
  have hB := pick b hbN hdb a c (by rw [hNu]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hC := pick c hcN hdc a b (by rw [hNu]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  rcases hA with hA | hA
  · refine ⟨hA.symm, ?_⟩
    rcases hC with hC | hC
    · exact hC
    · exact hC.trans hA.symm
  · refine ⟨?_, hA.symm⟩
    rcases hB with hB | hB
    · exact hB
    · exact hB.trans hA.symm

end MinCE

end LeanAportes.GallaiTwoDegenerate
