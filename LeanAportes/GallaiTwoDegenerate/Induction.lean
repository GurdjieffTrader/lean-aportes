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

public import LeanAportes.GallaiTwoDegenerate.ClaimTwoCut

@[expose] public section

/-! # The complete Claim 2, the final assembly and the induction -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace C2

variable {F : Finset (Sym2 V)} {v x w z : V}

/-- `w` or `z` has degree 3. -/
lemma wz3 (h : C2 F v x w z) : deg F w = 3 ∨ deg F z = 3 := by
  have hwK := h.mem_K_of (mem_vs.mpr ⟨_, h.xw, Sym2.mem_mk_right _ _⟩) h.wv h.xw'.symm
  obtain ⟨e, he, -⟩ := mem_vs.mp hwK
  obtain ⟨t, ht1, ht2⟩ := h.hc.td _ h.K_sub ⟨e, he⟩
  have htK := deg_pos_iff.mp ht1
  have htv : t ≠ v := fun e => h.v_not_K (e ▸ htK)
  have htx : t ≠ x := fun e => h.x_not_K (e ▸ htK)
  have h3 := h.deg3 (vs_mono h.K_sub htK) htv
  have h4 := deg_sdiff_add h.K_sub t
  have h5 := h.degK htv htx
  have : 0 < deg (F \ delv F {v, x}) t := by omega
  obtain ⟨e', he', hte'⟩ := mem_vs.mp (deg_pos_iff.mp this)
  obtain ⟨heF, heK⟩ := Finset.mem_sdiff.mp he'
  rcases h.outK heF heK with rfl | rfl | rfl
  · exact absurd hte' (not_mem_mk htx htv)
  · left
    rcases Sym2.mem_iff.mp hte' with h6 | h6
    · exact absurd h6 htx
    · rw [← h6]; omega
  · right
    rcases Sym2.mem_iff.mp hte' with h6 | h6
    · exact absurd h6 htx
    · rw [← h6]; omega

/-- The case where `J` has an even number of vertices. -/
theorem even {J I : Finset (Sym2 V)} (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I)
    (hw : w ∈ vs J) (hz : z ∈ vs I) (hev : (vs J).card % 2 = 0) : False := by
  obtain ⟨-, hdJ⟩ := h.deg_split hs hw hz
  obtain ⟨a, b, hab, hwa, hwb, hall⟩ := nbrs hdJ
  have hJF := h.J_sub hs
  have haJ : a ∈ vs J := mem_vs.mpr ⟨_, hwa, Sym2.mem_mk_right _ _⟩
  have hbJ : b ∈ vs J := mem_vs.mpr ⟨_, hwb, Sym2.mem_mk_right _ _⟩
  have haw : a ≠ w := (h.hc.ne_of_mem (hJF hwa)).symm
  have hbw : b ≠ w := (h.hc.ne_of_mem (hJF hwb)).symm
  have haL : a ∈ vs (delv J {w}) :=
    deg_pos_iff.mp (by have := h.memL hs hz haJ haw; omega)
  have hbL : b ∈ vs (delv J {w}) :=
    deg_pos_iff.mp (by have := h.memL hs hz hbJ hbw; omega)
  have hall' : ∀ e ∈ J, w ∈ e → e = s(w, b) ∨ e = s(w, a) := fun e he hwe =>
    (hall e he hwe).symm
  by_cases hr : (gr (delv J {w})).Reachable a b
  · rcases h.nbr3 hs hz hwa hall with h3 | h3
    · exact h.case22 hs hw hz hab hwa hwb hall h3 hr
    · exact h.case22 hs hw hz hab.symm hwb hwa hall' h3 hr.symm
  · have hs2 := split_comp (delv J {w}) a
    have ha1 := mem_vs_comp haL
    have hb2 := mem_vs_rest hbL hr
    have hcJ := card_J hall hwa hs2 ha1 hb2
    by_cases hodd : (vs (comp (delv J {w}) a)).card % 2 = 1
    · exact h.case21 hs hw hz hab hwa hwb hall hs2 ha1 hb2 hodd hev
    · exact h.case21 hs hw hz hab.symm hwb hwa hall' hs2.symm hb2 ha1 (by omega) hev

/-- **Claim 2**: the context `C2` is impossible. -/
theorem false (h : C2 F v x w z) : False := by
  by_cases hr : (gr (delv F {v, x})).Reachable w z
  · rcases h.wz3 with h3 | h3
    · exact h.case1 h3 hr
    · exact h.symm.case1 h3 hr.symm
  · have hwK := h.mem_K_of (mem_vs.mpr ⟨_, h.xw, Sym2.mem_mk_right _ _⟩) h.wv h.xw'.symm
    have hzK := h.mem_K_of (mem_vs.mpr ⟨_, h.xz, Sym2.mem_mk_right _ _⟩) h.zv h.xz'.symm
    have hs := split_comp (delv F {v, x}) w
    have hw := mem_vs_comp hwK
    have hz := mem_vs_rest hzK hr
    by_cases hJe : (vs (comp (delv F {v, x}) w)).card % 2 = 0
    · exact h.even hs hw hz hJe
    · by_cases hIe : (vs (delv F {v, x} \ comp (delv F {v, x}) w)).card % 2 = 0
      · exact h.symm.even hs.symm hz hw hIe
      · exact h.case2odd hs hw hz (by omega) (by omega)

end C2

/-! ## Assembly -/

lemma deg_del1 {G : Finset (Sym2 V)} {u t : V} (htu : t ≠ u) :
    deg G t = deg (delv G {u}) t + if s(t, u) ∈ G then 1 else 0 := by
  have := deg_delv (F := G) (W := {u}) (x := t) (by simpa using htu)
  rwa [card_filter_single] at this

lemma not_vs_del {G : Finset (Sym2 V)} (u : V) : u ∉ vs (delv G {u}) :=
  deg_eq_zero_iff.mp (deg_delv_of_mem (Finset.mem_singleton_self _))

lemma two_more {F : Finset (Sym2 V)} (hc : Ctx F) {x v : V} (hd : deg F x = 3)
    (hxv : s(x, v) ∈ F) : ∃ w z, w ≠ z ∧ w ≠ v ∧ z ≠ v ∧ s(x, w) ∈ F ∧ s(x, z) ∈ F := by
  have hxv' : x ≠ v := hc.ne_of_mem hxv
  have h1 := deg_delv_single (F := F) hxv' hxv
  obtain ⟨w, z, hwz, hw, hz, -⟩ := nbrs (G := delv F {v}) (u := x) (by omega)
  have hwv : w ≠ v := fun e => (mem_delv.mp hw).2 v (Finset.mem_singleton_self _)
    (by rw [← e]; exact Sym2.mem_mk_right _ _)
  have hzv : z ≠ v := fun e => (mem_delv.mp hz).2 v (Finset.mem_singleton_self _)
    (by rw [← e]; exact Sym2.mem_mk_right _ _)
  exact ⟨w, z, hwz, hwv, hzv, delv_subset _ _ hw, delv_subset _ _ hz⟩

lemma nbr_of {F : Finset (Sym2 V)} {x v w z t : V}
    (hx3 : ∀ e ∈ F, x ∈ e → e = s(x, v) ∨ e = s(x, w) ∨ e = s(x, z)) (h : s(t, x) ∈ F)
    (htv : t ≠ v) (htx : t ≠ x) : t = w ∨ t = z := by
  rcases hx3 _ h (Sym2.mem_mk_right _ _) with h1 | h1 | h1 <;>
    rcases Sym2.eq_iff.mp h1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    first | exact absurd h2 htx | exact absurd h2 htv | exact Or.inl h2 | exact Or.inr h2

/-- The two neighbours `w`, `z` of `x` reach `v` without passing through `x`. -/
lemma reach_nbr {F : Finset (Sym2 V)} (hc : Ctx F) {v x y w z : V} (hdv : deg F v = 2)
    (hvx : s(v, x) ∈ F) (hvy : s(v, y) ∈ F) (hxy : x ≠ y) (hdx : deg F x = 3)
    (hxw : s(x, w) ∈ F) (hxz : s(x, z) ∈ F) (hwz : w ≠ z) (hwv : w ≠ v) (hzv : z ≠ v) :
    (gr (delv F {x})).Reachable w v ∧ (gr (delv F {x})).Reachable z v := by
  have hv : Low F v := ⟨mem_vs.mpr ⟨_, hvx, Sym2.mem_mk_left _ _⟩, by omega⟩
  have hr := claim3 hc hv hvx hvy hxy
  obtain ⟨p, hnd, hpx, hpy, hpF, -⟩ := exists_shortest hr
  obtain ⟨c, r, hpe⟩ := head_form hpx hpy hxy
  have hxc : s(x, c) ∈ pedges p := by rw [hpe]; simp [pedges_cons_cons]
  have hxcF := hpF _ hxc
  have hcv : c ≠ v := fun e => (mem_delv.mp hxcF).2 v (Finset.mem_singleton_self _)
    (by rw [← e]; exact Sym2.mem_mk_right _ _)
  rw [hpe] at hnd hpy
  have hnd' : (c :: r).Nodup := hnd.of_cons
  have hxr : x ∉ c :: r := (List.nodup_cons.mp hnd).1
  have hlast : (c :: r).getLast? = some y := by simpa using hpy
  have hF' : ∀ e ∈ pedges (c :: r), e ∈ delv F {x} := fun e he => by
    have he' : e ∈ pedges p := by rw [hpe, pedges_cons_cons]; exact List.mem_cons_of_mem _ he
    exact mem_delv_single (delv_subset _ _ (hpF e he')) fun hxe => hxr (mem_of_mem_pedges he hxe)
  have hcy := reachable_of_list hnd' rfl hlast hF'
  have hyv : s(y, v) ∈ delv F {x} := mem_delv_single (by rw [Sym2.eq_swap]; exact hvy)
    (not_mem_mk hxy (hc.ne_of_mem hvx).symm)
  have hcv' := hcy.trans (reachable_edge hyv)
  have hx3 := edges_three hdx (by rw [Sym2.eq_swap]; exact hvx) hxw hxz (Ne.symm hwv) hwz
    (Ne.symm hzv)
  rcases hx3 _ (delv_subset _ _ hxcF) (Sym2.mem_mk_left _ _) with h1 | h1 | h1
  · exact absurd (Sym2.congr_right.mp h1) hcv
  · rw [Sym2.congr_right.mp h1] at hcv'
    exact ⟨hcv', claim4 hc hdv hvx hdx hxz hxw hwz.symm hzv hwv hcv'⟩
  · rw [Sym2.congr_right.mp h1] at hcv'
    exact ⟨claim4 hc hdv hvx hdx hxw hxz hwz hwv hzv hcv', hcv'⟩

lemma no3 {F : Finset (Sym2 V)} (hc : Ctx F) {v x y w z : V} (hdv : deg F v = 2)
    (hvx : s(v, x) ∈ F) (hvy : s(v, y) ∈ F) (hxy : x ≠ y) (hdx : deg F x = 3)
    (hxw : s(x, w) ∈ F) (hxz : s(x, z) ∈ F) (hwz : w ≠ z) (hwv : w ≠ v) (hzv : z ≠ v) :
    deg F w ≠ 3 ∧ deg F z ≠ 3 := by
  obtain ⟨hrw, hrz⟩ := reach_nbr hc hdv hvx hvy hxy hdx hxw hxz hwz hwv hzv
  exact ⟨fun hdw => case1 hc hdv hvx hdx hxz hxw hwz.symm hzv hwv hdw hrw,
    fun hdz => case1 hc hdv hvx hdx hxw hxz hwz hwv hzv hdz hrz⟩

/-- No minimal counterexample exists. -/
theorem ctx_false {F : Finset (Sym2 V)} (hc : Ctx F) : False := by
  obtain ⟨v, hv⟩ := hc.exists_low
  obtain ⟨x, hvx, hdx⟩ := hc.exists_x hv
  have hxv : x ≠ v := (hc.ne_of_mem hvx).symm
  obtain ⟨w, z, hwz, hwv, hzv, hxw, hxz⟩ := two_more hc hdx (by rw [Sym2.eq_swap]; exact hvx)
  have hdv : deg F v = 2 := by
    have h1 := deg_pos_iff.mpr hv.1
    have h2 := hv.2
    by_contra hne
    exact C2.false ⟨hc, by omega, hvx, hdx, hxw, hxz, hwz, hwv, hzv⟩
  obtain ⟨y, hyx, hvy⟩ := other_nbr hdv hvx
  have hxy : x ≠ y := hyx.symm
  have hyv : y ≠ v := (hc.ne_of_mem hvy).symm
  obtain ⟨hw3, hz3⟩ := no3 hc hdv hvx hvy hxy hdx hxw hxz hwz hwv hzv
  have hw4 : 4 ≤ deg F w := by
    have := hc.deg3 hv (mem_vs.mpr ⟨_, hxw, Sym2.mem_mk_right _ _⟩) hwv; omega
  have hz4 : 4 ≤ deg F z := by
    have := hc.deg3 hv (mem_vs.mpr ⟨_, hxz, Sym2.mem_mk_right _ _⟩) hzv; omega
  have hy3 := hc.deg3 hv (mem_vs.mpr ⟨_, hvy, Sym2.mem_mk_right _ _⟩) hyv
  have hv2 := edges_two hdv hvx hvy hxy
  have hx3 := edges_three hdx (by rw [Sym2.eq_swap]; exact hvx) hxw hxz (Ne.symm hwv) hwz
    (Ne.symm hzv)
  have hF1 : delv F {v} ⊆ F := delv_subset _ _
  have hF2 : delv (delv F {v}) {x} ⊆ F := (delv_subset _ _).trans hF1
  have hnv : ∀ t, t ≠ x → t ≠ y → s(t, v) ∉ F := fun t htx hty ht => by
    rcases hv2 _ ht (Sym2.mem_mk_right _ _) with h1 | h1 <;>
      rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> grind
  have hrw := (reach_nbr hc hdv hvx hvy hxy hdx hxw hxz hwz hwv hzv).1
  have hrz := (reach_nbr hc hdv hvx hvy hxy hdx hxw hxz hwz hwv hzv).2
  have hwx : w ≠ x := (hc.ne_of_mem hxw).symm
  by_cases hdy3 : deg F y = 3
  · -- `y` of degree 3: a common vertex `a` of `x` and `y`
    obtain ⟨y1, y2, h12, h1v, h2v, hy1, hy2⟩ := two_more hc hdy3 (by rw [Sym2.eq_swap]; exact hvy)
    obtain ⟨hy13, hy23⟩ := no3 hc hdv hvy hvx hxy.symm hdy3 hy1 hy2 h12 h1v h2v
    have hy14 : 4 ≤ deg F y1 := by
      have := hc.deg3 hv (mem_vs.mpr ⟨_, hy1, Sym2.mem_mk_right _ _⟩) h1v; omega
    have hy24 : 4 ≤ deg F y2 := by
      have := hc.deg3 hv (mem_vs.mpr ⟨_, hy2, Sym2.mem_mk_right _ _⟩) h2v; omega
    have hwy : w ≠ y := fun e => by rw [e] at hw4; omega
    have hzy : z ≠ y := fun e => by rw [e] at hz4; omega
    have hy3' := edges_three hdy3 (by rw [Sym2.eq_swap]; exact hvy) hy1 hy2 (Ne.symm h1v) h12
      (Ne.symm h2v)
    have hF3 : delv (delv (delv F {v}) {x}) {y} ⊆ F := (delv_subset _ _).trans hF2
    have hne : (delv (delv (delv F {v}) {x}) {y}).Nonempty := by
      have d1 := deg_del1 (G := F) hwv
      have d2 := deg_del1 (G := delv F {v}) hwx
      have d3 := deg_del1 (G := delv (delv F {v}) {x}) hwy
      have : 0 < deg (delv (delv (delv F {v}) {x}) {y}) w := by
        split_ifs at d1 d2 d3 <;> omega
      obtain ⟨e, he, -⟩ := mem_vs.mp (deg_pos_iff.mp this)
      exact ⟨e, he⟩
    obtain ⟨t, ht1, ht2⟩ := hc.td _ hF3 hne
    have htL := deg_pos_iff.mp ht1
    have hty : t ≠ y := fun e => not_vs_del y (e ▸ htL)
    have htx : t ≠ x := fun e => not_vs_del x (e ▸ vs_mono (delv_subset _ _) htL)
    have htv : t ≠ v := fun e => not_vs_del v
      (e ▸ vs_mono ((delv_subset _ _).trans (delv_subset _ _)) htL)
    have h3 := hc.deg3 hv (vs_mono hF3 htL) htv
    have d1 := deg_del1 (G := F) htv
    have d2 := deg_del1 (G := delv F {v}) htx
    have d3 := deg_del1 (G := delv (delv F {v}) {x}) hty
    rw [if_neg (hnv t htx hty)] at d1
    by_cases hx' : s(t, x) ∈ delv F {v} <;> by_cases hy' : s(t, y) ∈ delv (delv F {v}) {x}
    · have hyt : s(y, t) ∈ F := by rw [Sym2.eq_swap]; exact hF2 hy'
      rcases nbr_of hx3 (hF1 hx') htv htx with rfl | rfl
      · exact case21 hc hvx hvy hxy hdv hdx hxz hxw hwz.symm hzv hwv hdy3 hyt hzy
      · exact case21 hc hvx hvy hxy hdv hdx hxw hxz hwz hwv hzv hdy3 hyt hwy
    · rw [if_pos hx'] at d2; rw [if_neg hy'] at d3
      rcases nbr_of hx3 (hF1 hx') htv htx with rfl | rfl <;> omega
    · rw [if_neg hx'] at d2; rw [if_pos hy'] at d3
      rcases nbr_of hy3' (hF2 hy') htv hty with rfl | rfl <;> omega
    · rw [if_neg hx'] at d2; rw [if_neg hy'] at d3
      omega
  · -- `y` of degree at least 4: `y` is a neighbour of `x` and has degree 4
    have hy4 : 4 ≤ deg F y := by omega
    have hne : (delv (delv F {v}) {x}).Nonempty := by
      have d1 := deg_del1 (G := F) hwv
      have d2 := deg_del1 (G := delv F {v}) hwx
      have : 0 < deg (delv (delv F {v}) {x}) w := by
        split_ifs at d1 d2 <;> omega
      obtain ⟨e, he, -⟩ := mem_vs.mp (deg_pos_iff.mp this)
      exact ⟨e, he⟩
    obtain ⟨t, ht1, ht2⟩ := hc.td _ hF2 hne
    have htL := deg_pos_iff.mp ht1
    have htx : t ≠ x := fun e => not_vs_del x (e ▸ htL)
    have htv : t ≠ v := fun e => not_vs_del v (e ▸ vs_mono (delv_subset _ _) htL)
    have h3 := hc.deg3 hv (vs_mono hF2 htL) htv
    have d1 := deg_del1 (G := F) htv
    have d2 := deg_del1 (G := delv F {v}) htx
    by_cases hv' : s(t, v) ∈ F <;> by_cases hx' : s(t, x) ∈ delv F {v}
    · have hty : t = y := by
        by_contra hty; exact hnv t htx hty hv'
      have hxy' : s(x, y) ∈ F := by rw [← hty, Sym2.eq_swap]; exact hF1 hx'
      have hdy4 : deg F y = 4 := by
        rw [if_pos hv'] at d1; rw [if_pos hx'] at d2
        rw [← hty]; rw [← hty] at hy4; omega
      rcases nbr_of hx3 (hF1 hx') htv htx with htw | htz
      · have hyw : y = w := hty.symm.trans htw
        exact case22 hc hdv hvx hvy hxy hdx hxy' hxz (fun e => hwz (hyw.symm.trans e)) hzv hdy4
          hrz
      · have hyz : y = z := hty.symm.trans htz
        exact case22 hc hdv hvx hvy hxy hdx hxy' hxw
          (fun e => hwz (e.symm.trans hyz)) hwv hdy4 hrw
    · have hty : t = y := by
        by_contra hty; exact hnv t htx hty hv'
      rw [if_pos hv'] at d1; rw [if_neg hx'] at d2
      rw [hty] at d1 d2 ht2; omega
    · rw [if_neg hv'] at d1; rw [if_pos hx'] at d2
      rcases nbr_of hx3 (hF1 hx') htv htx with rfl | rfl <;> omega
    · rw [if_neg hv'] at d1; rw [if_neg hx'] at d2
      omega

/-! ## The induction -/

theorem main_ind : ∀ (n : ℕ) (F : Finset (Sym2 V)), F.card = n → Loopless F → TwoDeg F →
    NoTri F → Good F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn hll htd hnt
    by_contra hbad
    refine ctx_false (F := F) ⟨hll, htd, hnt, ?_, hbad⟩
    intro F' hF' hne hnt'
    exact ih F'.card (hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF', hne⟩)) F'
      rfl (fun e he => hll e (hF' he)) (fun G hG hGn => htd G (hG.trans hF') hGn) hnt'

/-- **Theorem 1 of Anto and Basavaraju**, in edge-set form. -/
theorem good_of_twoDeg {F : Finset (Sym2 V)} (hll : Loopless F) (htd : TwoDeg F)
    (hnt : NoTri F) : Good F :=
  main_ind _ F rfl hll htd hnt

end LeanAportes.GallaiTwoDegenerate

end
