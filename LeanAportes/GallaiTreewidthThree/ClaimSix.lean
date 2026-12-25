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

public import LeanAportes.GallaiTreewidthThree.PropertyOneTools

@[expose] public section

/-! # Property 1: Claim 6 and the edge `bc` or `yz`

`TP F Te u v`: two non-adjacent terminals `u`, `v`, of degree 3, whose neighbourhoods are cliques of the 3-tree and
which have at most one common neighbour. Claim 6 says that in `G - u - v` the neighbours of `u` and of `v` are not
all in the same component. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `G - u - v`, as a set of edges. -/
def del2 (F : Finset (Sym2 V)) (u v : V) : Finset (Sym2 V) := F.filter fun e => u ∉ e ∧ v ∉ e

lemma mem_del2 {F : Finset (Sym2 V)} {u v : V} {e : Sym2 V} : e ∈ del2 F u v ↔ e ∈ F ∧ u ∉ e ∧ v ∉ e := by
  simp [del2]

lemma del2_comm (F : Finset (Sym2 V)) (u v : V) : del2 F u v = del2 F v u := by
  ext e; simp only [mem_del2]; tauto

lemma del2_sub {F : Finset (Sym2 V)} {u v : V} : del2 F u v ⊆ F := Finset.filter_subset _ _

lemma vert_cases {p : List V} {w : V} (hp : p.Nodup) (hw : w ∈ p) : p = [w] ∨ ∃ e ∈ pedges p, w ∈ e := by
  by_cases h2 : 2 ≤ p.length
  · exact Or.inr (wexists_edge_of_mem ⟨hp, h2⟩ hw)
  · left
    rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at hw
    · rw [List.mem_singleton] at hw; rw [hw]
    · simp at h2

lemma avoid_of_edges {p : List V} {c u : V} (hp : p.Nodup) (hR : ∀ e ∈ pedges p, u ∉ e) (hh : p.head? = some c)
    (hc : c ≠ u) : u ∉ p := by
  intro hu
  rcases vert_cases hp hu with h' | ⟨e, he, hue⟩
  · rw [h'] at hh; simp only [List.head?_cons, Option.some.injEq] at hh; exact hc hh.symm
  · exact hR e he hue

lemma glast_cons2 {p : List V} {x b c : V} (hl : p.getLast? = some x) : (c :: b :: p).getLast? = some x := by
  rcases p.eq_nil_or_concat with rfl | ⟨p0, y, rfl⟩
  · simp at hl
  · simp only [List.concat_eq_append] at hl ⊢
    rw [glast, Option.some.injEq] at hl
    subst hl
    rw [← List.cons_append, ← List.cons_append]; exact glast _ _

lemma wrap_path {F : Finset (Sym2 V)} {p : List V} {u v c z : V} (hp : p.Nodup) (hpF : ∀ e ∈ pedges p, e ∈ F)
    (hh : p.head? = some c) (hl : p.getLast? = some z) (hu : u ∉ p) (hv : v ∉ p) (huv : u ≠ v)
    (huc : s(u, c) ∈ F) (hzv : s(z, v) ∈ F) :
    IsP (u :: (p ++ [v])) ∧ (∀ e ∈ pedges (u :: (p ++ [v])), e ∈ F) ∧ (u :: (p ++ [v])).head? = some u ∧
      (u :: (p ++ [v])).getLast? = some v ∧ s(u, c) ∈ pedges (u :: (p ++ [v])) ∧
      s(z, v) ∈ pedges (u :: (p ++ [v])) ∧ ∀ e ∈ pedges p, e ∈ pedges (u :: (p ++ [v])) := by
  obtain ⟨p0, rfl⟩ : ∃ p0, p = c :: p0 := by
    rcases p with _ | ⟨a, p0⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨p0, by rw [hh]⟩
  have hE : pedges (u :: ((c :: p0) ++ [v])) = s(u, c) :: (pedges (c :: p0) ++ [s(z, v)]) := by
    show s(u, c) :: pedges ((c :: p0) ++ [v]) = _
    rw [pedges_app hl rfl]; rfl
  have hnd : (u :: ((c :: p0) ++ [v])).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hp, List.nodup_singleton v, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hu, huv⟩
    · intro a ha b hb hab; rw [List.mem_singleton] at hb; subst hb; subst hab; exact hv ha
  refine ⟨⟨hnd, by simp⟩, ?_, rfl, glast' _ _ _, by rw [hE]; simp, by rw [hE]; simp,
    fun e he => by rw [hE]; simp [he]⟩
  intro e he
  rw [hE] at he
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at he
  rcases he with rfl | he | rfl
  · exact huc
  · exact hpF e he
  · exact hzv

lemma ext_right {F : Finset (Sym2 V)} {p : List V} {a x y z : V} (hp : p.Nodup) (hpF : ∀ e ∈ pedges p, e ∈ F)
    (hh : p.head? = some a) (hl : p.getLast? = some x) (hy : y ∉ p) (hz : z ∉ p) (hyz : y ≠ z)
    (hxy : s(x, y) ∈ F) (hyzF : s(y, z) ∈ F) :
    (p ++ [y, z]).Nodup ∧ (∀ e ∈ pedges (p ++ [y, z]), e ∈ F) ∧ (p ++ [y, z]).head? = some a ∧
      (p ++ [y, z]).getLast? = some z ∧ s(x, y) ∈ pedges (p ++ [y, z]) ∧
      ∀ e ∈ pedges p, e ∈ pedges (p ++ [y, z]) := by
  have hE : pedges (p ++ [y, z]) = pedges p ++ [s(x, y), s(y, z)] := by rw [pedges_app hl rfl]; rfl
  have hnd : (p ++ [y, z]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hp, by simp [hyz], ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hy ha
    · exact hz ha
  refine ⟨hnd, ?_, ?_, ?_, by rw [hE]; simp, fun e he => by rw [hE]; simp [he]⟩
  · intro e he
    rw [hE] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · exact hpF e he
    · exact hxy
    · exact hyzF
  · rcases p with _ | ⟨b, p⟩
    · simp at hh
    · simpa using hh
  · rw [show p ++ [y, z] = (p ++ [y]) ++ [z] by simp]; exact glast _ _

lemma ext_left {F : Finset (Sym2 V)} {p : List V} {a b c : V} (hp : p.Nodup) (hpF : ∀ e ∈ pedges p, e ∈ F)
    (hh : p.head? = some a) (hb : b ∉ p) (hc : c ∉ p) (hbc : b ≠ c) (hba : s(b, a) ∈ F) (hcb : s(c, b) ∈ F) :
    (c :: b :: p).Nodup ∧ (∀ e ∈ pedges (c :: b :: p), e ∈ F) ∧ s(b, a) ∈ pedges (c :: b :: p) ∧
      ∀ e ∈ pedges p, e ∈ pedges (c :: b :: p) := by
  have hE : pedges (c :: b :: p) = s(c, b) :: s(b, a) :: pedges p := by
    rw [show pedges (c :: b :: p) = s(c, b) :: pedges (b :: p) from rfl, pedges_cons_head hh]
  refine ⟨?_, ?_, by rw [hE]; simp, fun e he => by rw [hE]; simp [he]⟩
  · simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨Ne.symm hbc, hc⟩, hb, hp⟩
  · intro e he
    rw [hE] at he
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact hcb
    · exact hba
    · exact hpF e he

lemma interior_nbrs {p : List V} {s t w : V} (hp : p.Nodup) (hh : p.head? = some s) (hl : p.getLast? = some t)
    (hw : w ∈ p) (hws : w ≠ s) (hwt : w ≠ t) : ∃ l r, s(l, w) ∈ pedges p ∧ s(w, r) ∈ pedges p ∧ l ≠ r := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
  rcases A.eq_nil_or_concat with rfl | ⟨A0, l, rfl⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh; exact absurd hh hws
  rcases B with _ | ⟨r, B0⟩
  · simp only [List.concat_eq_append] at hl
    rw [glast, Option.some.injEq] at hl; exact absurd hl hwt
  simp only [List.concat_eq_append] at hp ⊢
  refine ⟨l, r, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.singleton_append]; exact mem_pedges_mid _ _ _ _
  · exact mem_pedges_mid _ _ _ _
  · intro hlr
    subst hlr
    rw [List.nodup_append] at hp
    exact hp.2.2 l (by simp) l (by simp) rfl

lemma split3 {S : Finset V} (hS : S.card = 3) {w : V} (hw : w ∈ S) :
    ∃ b c, S = {w, b, c} ∧ w ≠ b ∧ w ≠ c ∧ b ≠ c := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨b, c, rfl, hab, hac, hbc⟩
  · exact ⟨a, c, by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, Ne.symm hab, hbc, hac⟩
  · exact ⟨a, b, by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, Ne.symm hac, Ne.symm hbc,
      hab⟩

lemma nonclq3 {F : Finset (Sym2 V)} {S : Finset V} (hS : S.card = 3) (hn : ¬ IsClq F S) :
    ∃ a b c, S = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s(a, b) ∉ F := by
  simp only [IsClq, not_forall] at hn
  obtain ⟨a, ha, b, hb, hab, habF⟩ := hn
  obtain ⟨b', c', hS', h1, h2, h3⟩ := split3 hS ha
  rw [hS'] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨a, b, c', hS', h1, h2, h3, habF⟩
  · exact ⟨a, b, b', by rw [hS']; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h2, h1,
      Ne.symm h3, habF⟩

/-- Two non-adjacent terminals of degree 3, with neighbourhoods that are cliques of the 3-tree and at most one
common neighbour. -/
structure TP (F Te : Finset (Sym2 V)) (u v : V) : Prop where
  huv : u ≠ v
  hnuv : s(u, v) ∉ F
  hdu : (nb F u).card = 3
  hdv : (nb F v).card = 3
  hcu : IsClq Te (nb F u)
  hcv : IsClq Te (nb F v)
  hcom : ∀ p q, p ∈ nb F u → p ∈ nb F v → q ∈ nb F u → q ∈ nb F v → p = q

lemma TP.symm {F Te : Finset (Sym2 V)} {u v : V} (t : TP F Te u v) : TP F Te v u :=
  ⟨t.huv.symm, by rw [Sym2.eq_swap]; exact t.hnuv, t.hdv, t.hdu, t.hcv, t.hcu,
    fun p q h1 h2 h3 h4 => t.hcom p q h2 h1 h4 h3⟩

namespace MinCE

variable {F : Finset (Sym2 V)}

lemma nb_ne {u w : V} (h : MinCE F) (hw : w ∈ nb F u) : w ≠ u := by
  rintro rfl; exact h.loopless _ (mem_nb.mp hw) (Sym2.mk_isDiag_iff.mpr rfl)

lemma nb_ne' {Te : Finset (Sym2 V)} {u v w : V} (t : TP F Te u v) (hw : w ∈ nb F u) : w ≠ v := by
  rintro rfl; exact t.hnuv (mem_nb.mp hw)

/-- A path that touches the neighbourhoods of `u` and of `v` only at its ends, without passing through `u` or
`v`. -/
theorem pmin (h : MinCE F) {Te : Finset (Sym2 V)} {u v : V} (t : TP F Te u v) :
    ∃ p a x, STPath F (nb F u) (nb F v) p a x ∧ u ∉ p ∧ v ∉ p ∧
      ∀ w, w ∈ nb F u → w ∈ nb F v → a = x := by
  by_cases hc : ∃ w, w ∈ nb F u ∧ w ∈ nb F v
  · obtain ⟨w, h1, h2⟩ := hc
    refine ⟨[w], w, w, ⟨by simp, by simp, by simp [pedges], rfl, rfl, h1, h2,
      fun w' hw' _ => List.mem_singleton.mp hw', fun w' hw' _ => List.mem_singleton.mp hw'⟩, ?_, ?_,
      fun _ _ _ => rfl⟩
    · rw [List.mem_singleton]; exact fun h' => h.nb_ne h1 h'.symm
    · rw [List.mem_singleton]; exact fun h' => h.nb_ne h2 h'.symm
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [t.hdu]; omega : 0 < (nb F u).card)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [t.hdv]; omega : 0 < (nb F v).card)
    have hr := h.conn a (mem_vs.mpr ⟨_, mem_nb.mp ha, Sym2.mem_mk_right _ _⟩) x
      (mem_vs.mpr ⟨_, mem_nb.mp hx, Sym2.mem_mk_right _ _⟩)
    obtain ⟨p, s', t', hst⟩ := st_path ha hx hr
    refine ⟨p, s', t', hst, ?_, ?_, fun w h1 h2 => absurd ⟨w, h1, h2⟩ hc⟩
    · intro hu
      obtain ⟨l, r, hl, hr', hlr⟩ := interior_nbrs hst.nodup hst.head hst.last hu
        (fun h' => h.nb_ne hst.hs h'.symm) (fun h' => MinCE.nb_ne' t.symm hst.ht h'.symm)
      have hlN : l ∈ nb F u := mem_nb.mpr (by rw [Sym2.eq_swap]; exact hst.edges _ hl)
      have hrN : r ∈ nb F u := mem_nb.mpr (hst.edges _ hr')
      exact hlr ((hst.onlyS l (mem_of_mem_pedges hl (Sym2.mem_mk_left _ _)) hlN).trans
        (hst.onlyS r (mem_of_mem_pedges hr' (Sym2.mem_mk_right _ _)) hrN).symm)
    · intro hv
      obtain ⟨l, r, hl, hr', hlr⟩ := interior_nbrs hst.nodup hst.head hst.last hv
        (fun h' => MinCE.nb_ne' t hst.hs h'.symm) (fun h' => h.nb_ne hst.ht h'.symm)
      have hlN : l ∈ nb F v := mem_nb.mpr (by rw [Sym2.eq_swap]; exact hst.edges _ hl)
      have hrN : r ∈ nb F v := mem_nb.mpr (hst.edges _ hr')
      exact hlr ((hst.onlyT l (mem_of_mem_pedges hl (Sym2.mem_mk_left _ _)) hlN).trans
        (hst.onlyT r (mem_of_mem_pedges hr' (Sym2.mem_mk_right _ _)) hrN).symm)

lemma nab_of {Te : Finset (Sym2 V)} {u v a b : V} (t : TP F Te u v) (ha : a ∈ nb F u) (hb : b ∈ nb F u)
    (hab : a ≠ b) : ¬ (s(v, a) ∈ F ∧ s(v, b) ∈ F) :=
  fun ⟨h1, h2⟩ => hab (t.hcom a b ha (mem_nb.mpr h1) hb (mem_nb.mpr h2))

lemma mem3 {S : Finset V} {a b c : V} (h : S = {a, b, c}) : a ∈ S ∧ b ∈ S ∧ c ∈ S := by
  subst h; simp

theorem c6_case1 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v) {a b c x y z : V} (hNu : nb F u = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hNv : nb F v = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (habF : s(a, b) ∉ F)
    (hxyF : s(x, y) ∉ F) (hr : (gr (del2 F u v)).Reachable c z) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨hxN, hyN, hzN⟩ := mem3 hNv
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  obtain ⟨l, hnd, hch, hlast⟩ := exists_nodup_chain hr
  have hpe := pedges_sub_of_chain hch
  have hu : u ∉ c :: l := avoid_of_edges hnd (fun e he => (mem_del2.mp (hpe e he)).2.1) rfl (h.nb_ne hcN)
  have hv : v ∉ c :: l := avoid_of_edges hnd (fun e he => (mem_del2.mp (hpe e he)).2.2) rfl (nb_ne' t hcN)
  have hl : (c :: l).getLast? = some z := by rw [← hlast]; exact List.getLast?_eq_some_getLast (List.cons_ne_nil c l)
  obtain ⟨hP, hPF, hPu, hPv, hcu, hzv, -⟩ := wrap_path hnd (fun e he => del2_sub (hpe e he)) rfl hl hu hv t.huv
    (mem_nb.mp hcN) (by rw [Sym2.eq_swap]; exact mem_nb.mp hzN)
  exact h.lift_use hT hFT hP hPF hPu hPv t.huv t.hnuv hNu hNv hab hac hbc hxy hxz hyz hcu hzv
    (fun h' => absurd h' hxyF) (fun h' => absurd h' habF) (nab_of t haN hbN hab) t.hcu t.hcv

theorem c6_case2 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v) {a b c : V} (hNu : nb F u = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (habF : s(a, b) ∉ F) (hcv : IsClq F (nb F v))
    (hr : ∃ x ∈ nb F v, (gr (del2 F u v)).Reachable c x) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨x0, hx0, hr⟩ := hr
  obtain ⟨p, s', x, hst⟩ := st_path (Finset.mem_singleton_self c) hx0 hr
  have hs' : s' = c := Finset.mem_singleton.mp hst.hs
  subst hs'
  obtain ⟨y, z, hNv, hxy, hxz, hyz⟩ := split3 t.hdv hst.ht
  obtain ⟨hxN, hyN, hzN⟩ := mem3 hNv
  have hpe := hst.edges
  have hu : u ∉ p := avoid_of_edges hst.nodup (fun e he => (mem_del2.mp (hpe e he)).2.1) hst.head (h.nb_ne hcN)
  have hv : v ∉ p := avoid_of_edges hst.nodup (fun e he => (mem_del2.mp (hpe e he)).2.2) hst.head (nb_ne' t hcN)
  have hy : y ∉ p := fun h' => hxy (hst.onlyT y h' hyN).symm
  have hz : z ∉ p := fun h' => hxz (hst.onlyT z h' hzN).symm
  obtain ⟨hq, hqF, hqh, hql, hxyq, -⟩ := ext_right hst.nodup (fun e he => del2_sub (hpe e he)) hst.head hst.last
    hy hz hyz (hcv x hxN y hyN hxy) (hcv y hyN z hzN hyz)
  have hu' : u ∉ p ++ [y, z] := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hu, fun h' => nb_ne' t.symm hyN h'.symm, fun h' => nb_ne' t.symm hzN h'.symm⟩
  have hv' : v ∉ p ++ [y, z] := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hv, fun h' => h.nb_ne hyN h'.symm, fun h' => h.nb_ne hzN h'.symm⟩
  obtain ⟨hP, hPF, hPu, hPv, hcu, hzv, hsub⟩ := wrap_path hq hqF hqh hql hu' hv' t.huv
    (mem_nb.mp hcN) (by rw [Sym2.eq_swap]; exact mem_nb.mp hzN)
  exact h.lift_use hT hFT hP hPF hPu hPv t.huv t.hnuv hNu hNv hab hac hbc hxy hxz hyz hcu hzv
    (fun _ => hsub _ hxyq) (fun h' => absurd h' habF) (nab_of t haN hbN hab) t.hcu t.hcv

theorem c6_case3 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v) (hcu : IsClq F (nb F u)) (hcv : IsClq F (nb F v)) : False := by
  obtain ⟨p, a, x, hst, hpu, hpv, hax⟩ := h.pmin t
  obtain ⟨b, c, hNu, hab, hac, hbc⟩ := split3 t.hdu hst.hs
  obtain ⟨y, z, hNv, hxy, hxz, hyz⟩ := split3 t.hdv hst.ht
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨hxN, hyN, hzN⟩ := mem3 hNv
  have hb : b ∉ p := fun h' => hab (hst.onlyS b h' hbN).symm
  have hc : c ∉ p := fun h' => hac (hst.onlyS c h' hcN).symm
  have hy : y ∉ p := fun h' => hxy (hst.onlyT y h' hyN).symm
  have hz : z ∉ p := fun h' => hxz (hst.onlyT z h' hzN).symm
  have hnc : ∀ w, w ∈ nb F u → w ≠ a → w ∉ nb F v := by
    intro w hw hwa hwv
    have := hax w hw hwv
    subst this
    exact hwa (t.hcom w a hw hwv haN hst.ht)
  obtain ⟨hq, hqF, hqh, hql, hxyq, hsub1⟩ := ext_right hst.nodup hst.edges hst.head hst.last hy hz hyz
    (hcv x hxN y hyN hxy) (hcv y hyN z hzN hyz)
  have hbq : b ∉ p ++ [y, z] := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨hb, fun h' => hnc b hbN (Ne.symm hab) (h' ▸ hyN), fun h' => hnc b hbN (Ne.symm hab) (h' ▸ hzN)⟩
  have hcq : c ∉ p ++ [y, z] := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨hc, fun h' => hnc c hcN (Ne.symm hac) (h' ▸ hyN), fun h' => hnc c hcN (Ne.symm hac) (h' ▸ hzN)⟩
  obtain ⟨hq2, hq2F, hbaq, hsub2⟩ := ext_left hq hqF hqh hbq hcq hbc (hcu b hbN a haN (Ne.symm hab))
    (hcu c hcN b hbN (Ne.symm hbc))
  have hu' : u ∉ c :: b :: (p ++ [y, z]) := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h' => h.nb_ne hcN h'.symm, fun h' => h.nb_ne hbN h'.symm, hpu,
      fun h' => nb_ne' t.symm hyN h'.symm, fun h' => nb_ne' t.symm hzN h'.symm⟩
  have hv' : v ∉ c :: b :: (p ++ [y, z]) := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h' => nb_ne' t hcN h'.symm, fun h' => nb_ne' t hbN h'.symm, hpv,
      fun h' => h.nb_ne hyN h'.symm, fun h' => h.nb_ne hzN h'.symm⟩
  obtain ⟨hP, hPF, hPu, hPv, hcu', hzv, hsub⟩ := wrap_path hq2 hq2F rfl (glast_cons2 hql) hu' hv' t.huv
    (mem_nb.mp hcN) (by rw [Sym2.eq_swap]; exact mem_nb.mp hzN)
  exact h.lift_use hT hFT hP hPF hPu hPv t.huv t.hnuv hNu hNv hab hac hbc hxy hxz hyz hcu' hzv
    (fun _ => hsub _ (hsub2 _ hxyq)) (fun _ => by rw [Sym2.eq_swap]; exact hsub _ hbaq) (nab_of t haN hbN hab)
    t.hcu t.hcv

/-- Claim 6: the neighbours of `u` and of `v` are not all in the same component of `G - u - v`. -/
theorem claim6 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v)
    (hall : ∀ p ∈ nb F u ∪ nb F v, ∀ q ∈ nb F u ∪ nb F v, (gr (del2 F u v)).Reachable p q) : False := by
  by_cases hcu : IsClq F (nb F u) <;> by_cases hcv : IsClq F (nb F v)
  · exact h.c6_case3 hT hFT t hcu hcv
  · obtain ⟨x, y, z, hNv, hxy, hxz, hyz, hxyF⟩ := nonclq3 t.hdv hcv
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [t.hdu]; omega : 0 < (nb F u).card)
    refine h.c6_case2 hT hFT t.symm hNv hxy hxz hyz hxyF hcu ⟨a, ha, ?_⟩
    rw [del2_comm]
    exact hall z (Finset.mem_union_right _ (mem3 hNv).2.2) a (Finset.mem_union_left _ ha)
  · obtain ⟨a, b, c, hNu, hab, hac, hbc, habF⟩ := nonclq3 t.hdu hcu
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [t.hdv]; omega : 0 < (nb F v).card)
    exact h.c6_case2 hT hFT t hNu hab hac hbc habF hcv
      ⟨x, hx, hall c (Finset.mem_union_left _ (mem3 hNu).2.2) x (Finset.mem_union_right _ hx)⟩
  · obtain ⟨a, b, c, hNu, hab, hac, hbc, habF⟩ := nonclq3 t.hdu hcu
    obtain ⟨x, y, z, hNv, hxy, hxz, hyz, hxyF⟩ := nonclq3 t.hdv hcv
    exact h.c6_case1 hT hFT t hNu hab hac hbc hNv hxy hxz hyz habF hxyF
      (hall c (Finset.mem_union_left _ (mem3 hNu).2.2) z (Finset.mem_union_right _ (mem3 hNv).2.2))

/-- With the shortest path `P'` from `a` to `x`: `bc` or `yz` is an edge. -/
theorem bc_or_yz (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v) {p : List V} {a x : V} (hst : STPath F (nb F u) (nb F v) p a x) (hpu : u ∉ p)
    (hpv : v ∉ p) {b c y z : V} (hNu : nb F u = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNv : nb F v = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : s(b, c) ∈ F ∨ s(y, z) ∈ F := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨hxN, hyN, hzN⟩ := mem3 hNv
  obtain ⟨hP, hPF, hPu, hPv, hau, hxv, -⟩ := wrap_path hst.nodup hst.edges hst.head hst.last hpu hpv t.huv
    (mem_nb.mp haN) (by rw [Sym2.eq_swap]; exact mem_nb.mp hxN)
  have hNu' : nb F u = {b, c, a} := by rw [hNu]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hNv' : nb F v = {y, z, x} := by rw [hNv]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact h.lift_use hT hFT hP hPF hPu hPv t.huv t.hnuv hNu' hNv' hbc (Ne.symm hab) (Ne.symm hac) hyz
    (Ne.symm hxy) (Ne.symm hxz) hau hxv (fun h' => absurd h' hno.2) (fun h' => absurd h' hno.1)
    (nab_of t hbN hcN hbc) t.hcu t.hcv

end MinCE

end LeanAportes.GallaiTwoDegenerate
