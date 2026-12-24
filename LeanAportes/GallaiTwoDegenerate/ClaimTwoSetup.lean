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

public import LeanAportes.GallaiTwoDegenerate.FinalCases

@[expose] public section

/-! # Claim 2, first part: the context, the components and two cases -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## Components -/

open Classical in
/-- The edges of `K` in the component of `a`. -/
noncomputable def comp (K : Finset (Sym2 V)) (a : V) : Finset (Sym2 V) :=
  K.filter fun e => ∃ t ∈ e, (gr K).Reachable a t

lemma mem_comp {K : Finset (Sym2 V)} {a : V} {e : Sym2 V} :
    e ∈ comp K a ↔ e ∈ K ∧ ∃ t ∈ e, (gr K).Reachable a t := by
  classical
  simp only [comp, Finset.mem_filter]

lemma comp_sub {K : Finset (Sym2 V)} {a : V} : comp K a ⊆ K := fun _ he => (mem_comp.mp he).1

lemma reach_all {K : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ K) {s t : V} (hs : s ∈ e)
    (ht : t ∈ e) : (gr K).Reachable s t := by
  obtain ⟨p, q⟩ := e
  rcases Sym2.mem_iff.mp hs with rfl | rfl <;> rcases Sym2.mem_iff.mp ht with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact reachable_edge he
  · exact reachable_edge (Sym2.eq_swap ▸ he)
  · exact SimpleGraph.Reachable.refl _

lemma reach_vs_comp {K : Finset (Sym2 V)} {a t : V} (ht : t ∈ vs (comp K a)) :
    (gr K).Reachable a t := by
  obtain ⟨e, he, hte⟩ := mem_vs.mp ht
  obtain ⟨heK, s, hse, hrs⟩ := mem_comp.mp he
  exact hrs.trans (reach_all heK hse hte)

lemma mem_comp_of {K : Finset (Sym2 V)} {a t : V} {e : Sym2 V} (he : e ∈ K) (hte : t ∈ e)
    (hr : (gr K).Reachable a t) : e ∈ comp K a := mem_comp.mpr ⟨he, t, hte, hr⟩

lemma not_reach_rest {K : Finset (Sym2 V)} {a t : V} (ht : t ∈ vs (K \ comp K a)) :
    ¬ (gr K).Reachable a t := by
  intro hr
  obtain ⟨e, he, hte⟩ := mem_vs.mp ht
  exact (Finset.mem_sdiff.mp he).2 (mem_comp_of (Finset.mem_sdiff.mp he).1 hte hr)

lemma mem_vs_comp {K : Finset (Sym2 V)} {a : V} (ha : a ∈ vs K) : a ∈ vs (comp K a) := by
  obtain ⟨e, he, hae⟩ := mem_vs.mp ha
  exact mem_vs.mpr ⟨e, mem_comp_of he hae (SimpleGraph.Reachable.refl _), hae⟩

lemma mem_vs_rest {K : Finset (Sym2 V)} {a b : V} (hb : b ∈ vs K)
    (hab : ¬ (gr K).Reachable a b) : b ∈ vs (K \ comp K a) := by
  obtain ⟨e, he, hbe⟩ := mem_vs.mp hb
  refine mem_vs.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, fun hc => hab ?_⟩, hbe⟩
  obtain ⟨-, s, hse, hrs⟩ := mem_comp.mp hc
  exact hrs.trans (reach_all he hse hbe)

/-- `K` split into `J` and `I` with no common vertices. -/
structure Split (K J I : Finset (Sym2 V)) : Prop where
  union : J ∪ I = K
  disjV : ∀ t, t ∈ vs J → t ∉ vs I

lemma split_comp (K : Finset (Sym2 V)) (a : V) : Split K (comp K a) (K \ comp K a) :=
  ⟨Finset.union_sdiff_of_subset comp_sub, fun _ h1 h2 => not_reach_rest h2 (reach_vs_comp h1)⟩

namespace Split

variable {K J I : Finset (Sym2 V)}

lemma subJ (hs : Split K J I) : J ⊆ K := fun e he => hs.union ▸ Finset.mem_union_left _ he

lemma subI (hs : Split K J I) : I ⊆ K := fun e he => hs.union ▸ Finset.mem_union_right _ he

lemma disj (hs : Split K J I) : Disjoint J I := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨p, q⟩ := e
  exact hs.disjV p (mem_vs.mpr ⟨_, h1, Sym2.mem_mk_left _ _⟩) (mem_vs.mpr ⟨_, h2, Sym2.mem_mk_left _ _⟩)

lemma symm (hs : Split K J I) : Split K I J :=
  ⟨by rw [Finset.union_comm]; exact hs.union, fun t h1 h2 => hs.disjV t h2 h1⟩

lemma card (hs : Split K J I) : (vs K).card = (vs J).card + (vs I).card := by
  rw [← hs.union, vs_union, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hs.disjV)]

lemma not_reach (hs : Split K J I) {s t : V} (hs' : s ∈ vs I) (ht : t ∈ vs J) :
    ¬ (gr K).Reachable s t := by
  intro hr
  have := reach_closed (F := K) (R := fun u => u ∈ vs I) hs' ?_ hr
  · exact hs.disjV t ht this
  · intro p q hpq _ hp
    rw [← hs.union] at hpq
    rcases Finset.mem_union.mp hpq with h | h
    · exact absurd hp (hs.disjV p (mem_vs.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩))
    · exact mem_vs.mpr ⟨_, h, Sym2.mem_mk_right _ _⟩

end Split

/-! ## Combining three pieces and an explicit decomposition -/

lemma noTri_sub {F J : Finset (Sym2 V)} (hc : Ctx F) (hJ : J ⊆ F)
    (h : ∀ s t, s ∈ vs J → t ∈ vs J → (∃ e ∈ F, e ∉ J ∧ s ∈ e) → (∃ e ∈ F, e ∉ J ∧ t ∈ e) →
      s = t) : NoTri J := by
  have key := noTri_sdiff hc (Finset.sdiff_subset (s := F) (t := J)) fun s t hst hs' ht' hds hdt => by
    rw [Finset.sdiff_sdiff_eq_self hJ] at hds hdt
    refine hst (h s t (deg_pos_iff.mp (by omega)) (deg_pos_iff.mp (by omega)) ?_ ?_)
    · obtain ⟨e, he, hse⟩ := hs'
      exact ⟨e, (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2, hse⟩
    · obtain ⟨e, he, hte⟩ := ht'
      exact ⟨e, (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2, hte⟩
  rwa [Finset.sdiff_sdiff_eq_self hJ] at key

lemma good_of_3 {F A B C M : Finset (Sym2 V)} {DM : List (List V)} (hc : Ctx F) (hA : A ⊆ F)
    (hB : B ⊆ F) (hC : C ⊆ F) (hAt : NoTri A) (hBt : NoTri B) (hCt : NoTri C) (hAne : A ≠ F)
    (hBne : B ≠ F) (hCne : C ≠ F) (hM : IsDec M DM) (hAB : Disjoint A B)
    (hABC : Disjoint (A ∪ B) C) (hABCM : Disjoint (A ∪ B ∪ C) M) (hU : A ∪ B ∪ C ∪ M = F)
    (hcnt : (vs A).card / 2 + (vs B).card / 2 + (vs C).card / 2 + DM.length ≤ (vs F).card / 2) :
    False := by
  obtain ⟨DA, hDA, hlA⟩ := hc.ih A hA hAne hAt
  obtain ⟨DB, hDB, hlB⟩ := hc.ih B hB hBne hBt
  obtain ⟨DC, hDC, hlC⟩ := hc.ih C hC hCne hCt
  have hD := ((hDA.append hDB hAB).append hDC hABC).append hM hABCM
  rw [hU] at hD
  exact hc.bad ⟨_, hD, by simp only [List.length_append]; omega⟩

lemma not_mem_path_of {G : Finset (Sym2 V)} {p : List V} {t : V} (hp : 2 ≤ p.length)
    (hpF : ∀ e ∈ pedges p, e ∈ G) (ht : t ∉ vs G) : t ∉ p := fun htp => by
  obtain ⟨e, he, hte⟩ := exists_edge_of_mem hp htp
  exact ht (mem_vs.mpr ⟨e, hpF e he, hte⟩)

lemma head_form {p : List V} {a b : V} (ha : p.head? = some a) (hb : p.getLast? = some b)
    (hab : a ≠ b) : ∃ c r, p = a :: c :: r := by
  rcases p with _ | ⟨d, _ | ⟨c, r⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp at ha; exact ⟨c, r, by rw [ha]⟩

/-! ## The context of Claim 2 -/

/-- `v` of degree 1 with neighbour `x` of degree 3, and neighbours `v`, `w`, `z` of `x`. -/
structure C2 (F : Finset (Sym2 V)) (v x w z : V) : Prop where
  hc : Ctx F
  dv : deg F v = 1
  vx : s(v, x) ∈ F
  dx : deg F x = 3
  xw : s(x, w) ∈ F
  xz : s(x, z) ∈ F
  wz : w ≠ z
  wv : w ≠ v
  zv : z ≠ v

namespace C2

variable {F : Finset (Sym2 V)} {v x w z : V}

lemma symm (h : C2 F v x w z) : C2 F v x z w :=
  ⟨h.hc, h.dv, h.vx, h.dx, h.xz, h.xw, h.wz.symm, h.zv, h.wv⟩

lemma xv (h : C2 F v x w z) : x ≠ v := (h.hc.ne_of_mem h.vx).symm
lemma xw' (h : C2 F v x w z) : x ≠ w := h.hc.ne_of_mem h.xw
lemma xz' (h : C2 F v x w z) : x ≠ z := h.hc.ne_of_mem h.xz

lemma edges_x (h : C2 F v x w z) : ∀ e ∈ F, x ∈ e → e = s(x, v) ∨ e = s(x, w) ∨ e = s(x, z) :=
  edges_three h.dx (by rw [Sym2.eq_swap]; exact h.vx) h.xw h.xz (Ne.symm h.wv) h.wz (Ne.symm h.zv)

lemma edges_v (h : C2 F v x w z) : ∀ e ∈ F, v ∈ e → e = s(v, x) := edges_one h.dv h.vx

lemma mem_K (_h : C2 F v x w z) {e : Sym2 V} :
    e ∈ delv F {v, x} ↔ e ∈ F ∧ v ∉ e ∧ x ∉ e := by
  rw [mem_delv]; simp

lemma K_sub (_h : C2 F v x w z) : delv F {v, x} ⊆ F := delv_subset _ _

lemma outK (h : C2 F v x w z) {e : Sym2 V} (he : e ∈ F) (hK : e ∉ delv F {v, x}) :
    e = s(x, v) ∨ e = s(x, w) ∨ e = s(x, z) := by
  rw [h.mem_K] at hK
  by_cases hve : v ∈ e
  · left; rw [h.edges_v e he hve, Sym2.eq_swap]
  · refine h.edges_x e he ?_
    by_contra hxe
    exact hK ⟨he, hve, hxe⟩

lemma v_not_K (h : C2 F v x w z) : v ∉ vs (delv F {v, x}) := fun hv => by
  obtain ⟨e, he, hve⟩ := mem_vs.mp hv
  exact (h.mem_K.mp he).2.1 hve

lemma x_not_K (h : C2 F v x w z) : x ∉ vs (delv F {v, x}) := fun hx => by
  obtain ⟨e, he, hxe⟩ := mem_vs.mp hx
  exact (h.mem_K.mp he).2.2 hxe

lemma low_v (h : C2 F v x w z) : Low F v :=
  ⟨mem_vs.mpr ⟨_, h.vx, Sym2.mem_mk_left _ _⟩, by rw [h.dv]; omega⟩

lemma deg3 (h : C2 F v x w z) {t : V} (ht : t ∈ vs F) (htv : t ≠ v) : 3 ≤ deg F t :=
  h.hc.deg3 h.low_v ht htv

lemma degK (h : C2 F v x w z) {t : V} (htv : t ≠ v) (htx : t ≠ x) :
    deg F t ≤ deg (delv F {v, x}) t + 1 := by
  have h1 := deg_sdiff_add h.K_sub t
  have h2 : deg (F \ delv F {v, x}) t ≤ 1 := by
    unfold deg
    calc _ ≤ ({s(x, t)} : Finset (Sym2 V)).card := Finset.card_le_card (by
            intro e he
            obtain ⟨he, hte⟩ := mem_filter_at.mp he
            obtain ⟨heF, heK⟩ := Finset.mem_sdiff.mp he
            rw [Finset.mem_singleton]
            rcases h.outK heF heK with rfl | rfl | rfl
            · exact absurd hte (not_mem_mk htx htv)
            · rcases Sym2.mem_iff.mp hte with h1 | h1
              · exact absurd h1 htx
              · rw [h1]
            · rcases Sym2.mem_iff.mp hte with h1 | h1
              · exact absurd h1 htx
              · rw [h1])
      _ = 1 := Finset.card_singleton _
  omega

lemma mem_K_of (h : C2 F v x w z) {t : V} (ht : t ∈ vs F) (htv : t ≠ v) (htx : t ≠ x) :
    t ∈ vs (delv F {v, x}) :=
  deg_pos_iff.mp (by have := h.deg3 ht htv; have := h.degK htv htx; omega)

lemma card_vs (h : C2 F v x w z) : (vs F).card = (vs (delv F {v, x})).card + 2 := by
  have heq : vs F = insert v (insert x (vs (delv F {v, x}))) := by
    ext t
    simp only [Finset.mem_insert]
    constructor
    · intro ht
      by_cases htv : t = v
      · left; exact htv
      · by_cases htx : t = x
        · right; left; exact htx
        · right; right; exact h.mem_K_of ht htv htx
    · rintro (h1 | h1 | ht)
      · rw [h1]; exact mem_vs.mpr ⟨_, h.vx, Sym2.mem_mk_left _ _⟩
      · rw [h1]; exact mem_vs.mpr ⟨_, h.vx, Sym2.mem_mk_right _ _⟩
      · exact vs_mono h.K_sub ht
  have hv' : v ∉ insert x (vs (delv F {v, x})) := by
    rw [Finset.mem_insert, not_or]; exact ⟨h.xv.symm, h.v_not_K⟩
  rw [heq, Finset.card_insert_eq_ite, if_neg hv', Finset.card_insert_eq_ite, if_neg h.x_not_K]

/-! ## A partition of `K` with `w` on one side and `z` on the other -/

variable {J I : Finset (Sym2 V)}

lemma J_sub (_h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) : J ⊆ F :=
  hs.subJ.trans (delv_subset _ _)

lemma touch (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hz : z ∈ vs I) {s : V}
    {e : Sym2 V} (hsJ : s ∈ vs J) (he : e ∈ F) (heJ : e ∉ J) (hse : s ∈ e) :
    s = w ∧ e = s(x, w) := by
  have hsK : s ∈ vs (delv F {v, x}) := vs_mono hs.subJ hsJ
  by_cases heK : e ∈ delv F {v, x}
  · rw [← hs.union] at heK
    rcases Finset.mem_union.mp heK with h1 | h1
    · exact absurd h1 heJ
    · exact absurd (mem_vs.mpr ⟨_, h1, hse⟩) (hs.disjV s hsJ)
  · have hsv : s ≠ v := fun h' => h.v_not_K (h' ▸ hsK)
    have hsx : s ≠ x := fun h' => h.x_not_K (h' ▸ hsK)
    rcases h.outK he heK with rfl | rfl | rfl
    · exact absurd hse (not_mem_mk hsx hsv)
    · rcases Sym2.mem_iff.mp hse with h1 | h1
      · exact absurd h1 hsx
      · exact ⟨h1, rfl⟩
    · rcases Sym2.mem_iff.mp hse with h1 | h1
      · exact absurd h1 hsx
      · exact absurd (by rw [h1]; exact hz) (hs.disjV s hsJ)

lemma noTriJ (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hz : z ∈ vs I) : NoTri J :=
  noTri_sub h.hc (h.J_sub hs) fun _ _ hs' ht' ⟨_, he, heJ, hse⟩ ⟨_, he', heJ', hte⟩ =>
    (h.touch hs hz hs' he heJ hse).1.trans (h.touch hs hz ht' he' heJ' hte).1.symm

lemma degJ_eq (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hz : z ∈ vs I) {t : V}
    (ht : t ∈ vs J) (htw : t ≠ w) : deg J t = deg F t :=
  deg_eq_of_forall (h.J_sub hs) fun e he hte => by
    by_contra heJ
    exact htw (h.touch hs hz ht he heJ hte).1

lemma degJ_w (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hz : z ∈ vs I)
    (hw : w ∈ vs J) : deg J w + 1 = deg F w := by
  have h1 := deg_sdiff_add (h.J_sub hs) w
  have hxwJ : s(x, w) ∉ J := fun hJ => h.x_not_K (vs_mono hs.subJ (mem_vs.mpr ⟨_, hJ,
    Sym2.mem_mk_left _ _⟩))
  have h2 : deg (F \ J) w = 1 := by
    refine deg_one_of (a := x) (Finset.mem_sdiff.mpr ⟨by rw [Sym2.eq_swap]; exact h.xw,
      by rw [Sym2.eq_swap]; exact hxwJ⟩) fun e he hwe => ?_
    obtain ⟨heF, heJ⟩ := Finset.mem_sdiff.mp he
    rw [(h.touch hs hz hw heF heJ hwe).2, Sym2.eq_swap]
  omega

end C2

end LeanAportes.GallaiTwoDegenerate

end
