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

public import LeanAportes.GallaiTwoDegenerate.ClaimsThreeFour

@[expose] public section

/-! # The final cases: the neighbour of degree 3 and the degrees of `y` -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## Tools -/

lemma eq_of_mem_mem {a b : V} {e : Sym2 V} (hne : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) :
    e = s(a, b) := by
  revert ha hb
  refine Sym2.ind (fun p q => ?_) e
  intro ha hb
  rcases Sym2.mem_iff.mp ha with h1 | h1 <;> rcases Sym2.mem_iff.mp hb with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]
  · exact absurd (h1.trans h2.symm) hne

lemma pedges_suffix : ∀ (l m : List V) {e : Sym2 V}, e ∈ pedges m → e ∈ pedges (l ++ m)
  | [], _, _, h => h
  | a :: l, m, e, h => by
    have ih := pedges_suffix l m h
    rcases hlm : l ++ m with _ | ⟨c, r⟩
    · rw [hlm] at ih; simp at ih
    · rw [List.cons_append, hlm, pedges_cons_cons]
      rw [hlm] at ih
      exact List.mem_cons_of_mem _ ih

lemma mem_pedges_snoc {l : List V} {a b : V} (h : l.getLast? = some a) {e : Sym2 V} :
    e ∈ pedges (l ++ [b]) ↔ e ∈ pedges l ∨ e = s(a, b) := by
  obtain ⟨l₀, rfl⟩ : ∃ l₀, l = l₀ ++ [a] := by
    have hne : l ≠ [] := by rintro rfl; simp at h
    refine ⟨l.dropLast, ?_⟩
    have := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_some_getLast hne] at h
    simp at h
    rw [← h]; exact this.symm
  rw [List.append_assoc, List.singleton_append, pedges_join, List.mem_append]
  simp

lemma mem_pedges_cons {l : List V} {a b : V} (hl : l.head? = some a) {e : Sym2 V} :
    e ∈ pedges (b :: l) ↔ e = s(b, a) ∨ e ∈ pedges l := by
  obtain ⟨l', rfl⟩ : ∃ l', l = a :: l' := by
    rcases l with _ | ⟨c, l'⟩
    · simp at hl
    · simp at hl; exact ⟨l', by rw [hl]⟩
  rw [pedges_cons_cons, List.mem_cons]

lemma not_mem_of_delv_path {F : Finset (Sym2 V)} {x : V} {p : List V} (hp : 2 ≤ p.length)
    (hpF : ∀ e ∈ pedges p, e ∈ delv F {x}) : x ∉ p := by
  intro hx
  obtain ⟨e, he, hxe⟩ := exists_edge_of_mem hp hx
  exact (mem_delv.mp (hpF e he)).2 x (Finset.mem_singleton_self _) hxe

lemma mem_delv_single {F : Finset (Sym2 V)} {x : V} {e : Sym2 V} (he : e ∈ F) (hxe : x ∉ e) :
    e ∈ delv F {x} :=
  mem_delv.mpr ⟨he, fun t ht => by rw [Finset.mem_singleton] at ht; rw [ht]; exact hxe⟩

lemma deg_delv_single {F : Finset (Sym2 V)} {x t : V} (htx : t ≠ x) (h : s(t, x) ∈ F) :
    deg (delv F {x}) t + 1 = deg F t := by
  have := deg_delv (F := F) (W := {x}) (x := t) (by simpa using htx)
  rw [card_filter_single, if_pos h] at this
  omega

lemma iso_of {F A B : Finset (Sym2 V)} {t : V} (h : ∀ e ∈ F, t ∈ e → e ∈ A ∨ e ∈ B) :
    t ∉ vs (F \ (A ∪ B)) :=
  not_mem_vs_sdiff fun e he hte => by
    rcases h e he hte with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h

lemma deg_rest {F A B : Finset (Sym2 V)} (hA : A ⊆ F) (hB : B ⊆ F) (hd : Disjoint A B) (t : V) :
    deg (F \ (A ∪ B)) t + deg A t + deg B t = deg F t := by
  have := deg_sdiff_add (Finset.union_subset hA hB) t
  rw [deg_union hd] at this
  omega

lemma disj_of {P X : List V} (h : ∀ e ∈ pedges X, e ∉ pedges P) :
    Disjoint (pedges P).toFinset (pedges X).toFinset :=
  Finset.disjoint_left.mpr fun e h1 h2 => h e (List.mem_toFinset.mp h2) (List.mem_toFinset.mp h1)

lemma toFinset_sub {F : Finset (Sym2 V)} {P : List V} (h : ∀ e ∈ pedges P, e ∈ F) :
    (pedges P).toFinset ⊆ F := fun e he => h e (List.mem_toFinset.mp he)

/-- `front_ext` for any set of edges without loops. -/
lemma front_ext' {G : Finset (Sym2 V)} (hll : Loopless G) {u v : V} {p : List V} (hnd : p.Nodup)
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hF : ∀ e ∈ pedges p, e ∈ G)
    (hlen : p.length = (gr G).dist u v + 1) (huv : u ≠ v) (hlow : deg G u ≤ 2) :
    ∃ fu : List V, fu.length ≤ 1 ∧ (∀ t ∈ fu, t ∉ p ∧ s(t, u) ∈ G) ∧
      ∀ e ∈ G, u ∈ e → e ∈ pedges (fu ++ p) := by
  obtain ⟨b, r, rfl⟩ : ∃ b r, p = u :: b :: r := by
    rcases p with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at hu
    · simp at hu hv; exact absurd (hu.symm.trans hv) huv
    · simp at hu; exact ⟨b, r, by rw [hu]⟩
  have hub : s(u, b) ∈ G := hF _ (by simp)
  have hpos : 0 < deg G u := deg_pos_iff.mpr (mem_vs.mpr ⟨_, hub, Sym2.mem_mk_left _ _⟩)
  rcases (by omega : deg G u = 1 ∨ deg G u = 2) with h1 | h2
  · refine ⟨[], by simp, by simp, fun e he hue => ?_⟩
    rw [edges_one h1 hub e he hue]; simp
  · obtain ⟨w, hwb, huw⟩ := other_nbr h2 hub
    refine ⟨[w], by simp, fun t ht => ?_, fun e he hue => ?_⟩
    · rw [List.mem_singleton] at ht
      rw [ht]
      refine ⟨fun hw => ?_, by rwa [Sym2.eq_swap]⟩
      rcases List.mem_cons.mp hw with h | hw
      · exact hll _ huw (Sym2.mk_isDiag_iff.mpr h.symm)
      rcases List.mem_cons.mp hw with h | hw
      · exact hwb h
      obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hw
      have heq : u :: b :: (r₁ ++ w :: r₂) = (u :: b :: r₁) ++ w :: r₂ := by simp
      rw [heq] at hnd hu hv hF hlen
      exact no_shortcut hnd hu hv hF hlen (by simp) huw
    · rcases edges_two h2 hub huw (Ne.symm hwb) e he hue with rfl | rfl
      · rw [List.singleton_append, pedges_cons_cons]
        exact List.mem_cons_of_mem _ (by simp)
      · rw [List.singleton_append, pedges_cons_cons]
        exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)

/-! ## Case 1: a neighbour of `x` of degree 3 -/

theorem case1 {F : Finset (Sym2 V)} (hc : Ctx F) {v x w z : V} (hdv : deg F v = 2)
    (hvx : s(v, x) ∈ F) (hdx : deg F x = 3) (hxw : s(x, w) ∈ F) (hxz : s(x, z) ∈ F)
    (hwz : w ≠ z) (hwv : w ≠ v) (hzv : z ≠ v) (hdz : deg F z = 3)
    (hrz : (gr (delv F {x})).Reachable z v) : False := by
  have hxv : x ≠ v := (hc.ne_of_mem hvx).symm
  have hxz' : x ≠ z := hc.ne_of_mem hxz
  have hll : Loopless (delv F {x}) := fun e he => hc.ll e (delv_subset _ _ he)
  have hG1F : delv F {x} ⊆ F := delv_subset _ _
  have hnoxG1 : ∀ e ∈ delv F {x}, x ∉ e := fun e he =>
    (mem_delv.mp he).2 x (Finset.mem_singleton_self _)
  have hdz1 : deg (delv F {x}) z = 2 := by
    have := deg_delv_single (Ne.symm hxz') (by rwa [Sym2.eq_swap]); omega
  have hdv1 : deg (delv F {x}) v = 1 := by
    have := deg_delv_single (Ne.symm hxv) hvx; omega
  obtain ⟨p, hnd, hpz, hpv, hpF, hlen⟩ := exists_shortest hrz
  obtain ⟨fu, hfu1, hfu2, hfu3⟩ := front_ext' hll hnd hpz hpv hpF hlen hzv hdz1.le
  have hp2 := two_le_length hpz hpv hzv
  obtain ⟨b, r, hrev⟩ : ∃ b r, p.reverse = v :: b :: r := by
    have hh : p.reverse.head? = some v := by rw [List.head?_reverse]; exact hpv
    rcases hpr : p.reverse with _ | ⟨a, _ | ⟨b, r⟩⟩
    · rw [hpr] at hh; simp at hh
    · have := congrArg List.length hpr; simp at this; omega
    · rw [hpr] at hh; simp at hh; exact ⟨b, r, by rw [hh]⟩
  have hvb : s(v, b) ∈ pedges p := by
    have : s(v, b) ∈ pedges p.reverse := by rw [hrev]; simp
    rw [pedges_reverse] at this; exact List.mem_reverse.mp this
  have hvedges : ∀ e ∈ delv F {x}, v ∈ e → e = s(v, b) := edges_one hdv1 (hpF _ hvb)
  have hxL : x ∉ fu ++ p := by
    intro hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnoxG1 _ (hfu2 x hx).2 (Sym2.mem_mk_left _ _)
    · exact not_mem_of_delv_path hp2 hpF hx
  have hLnd : (fu ++ p).Nodup := List.nodup_append.mpr
    ⟨nodup_le_one hfu1, hnd, fun a ha b hb hab => (hfu2 a ha).1 (hab ▸ hb)⟩
  have hLlast : (fu ++ p).getLast? = some v := by simp [List.getLast?_append, hpv]
  have hLF : ∀ e ∈ pedges (fu ++ p), e ∈ delv F {x} :=
    front_edges hpz hfu1 (fun t ht => (hfu2 t ht).2) hpF
  have hLx : ∀ e ∈ pedges (fu ++ p), x ∉ e := fun e he => hnoxG1 e (hLF e he)
  have hPe : ∀ e, e ∈ pedges (fu ++ p ++ [x]) ↔ e ∈ pedges (fu ++ p) ∨ e = s(v, x) :=
    fun e => mem_pedges_snoc hLlast
  have hPP : IsP (fu ++ p ++ [x]) := by
    refine ⟨List.nodup_append.mpr ⟨hLnd, List.nodup_singleton _, fun a ha b hb hab => ?_⟩, ?_⟩
    · rw [List.mem_singleton] at hb; rw [hab, hb] at ha; exact hxL ha
    · simp only [List.length_append, List.length_singleton]; omega
  have hPF : ∀ e ∈ pedges (fu ++ p ++ [x]), e ∈ F := fun e he => by
    rcases (hPe e).mp he with h | h
    · exact hG1F (hLF e h)
    · rw [h]; exact hvx
  have hXe : pedges (x :: [z]) = [s(x, z)] := by simp
  have hzR : z ∉ vs (F \ ((pedges (fu ++ p ++ [x])).toFinset ∪ (pedges (x :: [z])).toFinset)) :=
    iso_of fun e he hze => by
      by_cases hxe : x ∈ e
      · right; rw [List.mem_toFinset, hXe, List.mem_singleton]
        exact eq_of_mem_mem hxz' hxe hze
      · left; rw [List.mem_toFinset]
        exact (hPe e).mpr (Or.inl (hfu3 e (mem_delv_single he hxe) hze))
  have hvR : v ∉ vs (F \ ((pedges (fu ++ p ++ [x])).toFinset ∪ (pedges (x :: [z])).toFinset)) :=
    iso_of fun e he hve => by
      left; rw [List.mem_toFinset]
      by_cases hxe : x ∈ e
      · exact (hPe e).mpr (Or.inr (by rw [Sym2.eq_swap]; exact eq_of_mem_mem hxv hxe hve))
      · refine (hPe e).mpr (Or.inl ?_)
        rw [hvedges e (mem_delv_single he hxe) hve]
        exact pedges_suffix fu p hvb
  have hx3 := edges_three hdx (by rwa [Sym2.eq_swap]) hxw hxz (Ne.symm hwv) hwz (Ne.symm hzv)
  refine hc.bad (template hc.ih hc.nt hPP hPF x [z] ?_ ?_ (by simp [hxz']) ?_ ?_ (Or.inr ⟨?_, ?_⟩))
  · intro e he; rw [hXe, List.mem_singleton] at he; rw [he]; exact hxz
  · intro e he heP
    rw [hXe, List.mem_singleton] at he
    rw [he] at heP
    rcases (hPe _).mp heP with h | h
    · exact hLx _ h (Sym2.mem_mk_left _ _)
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hxv h1
      · exact hzv h2
  · intro t ht htP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h
    · exact absurd (by rw [h]; simp) htP
    · exact absurd (by
        rw [h]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_head? hpz))) htP
  · exact card_vs_add_two Finset.sdiff_subset hzv (mem_vs.mpr ⟨_, hxz, Sym2.mem_mk_right _ _⟩)
      (mem_vs.mpr ⟨_, hvx, Sym2.mem_mk_left _ _⟩) hzR hvR
  · apply deg_one_of (a := w)
    · rw [Finset.mem_sdiff]
      refine ⟨hxw, ?_⟩
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, hXe, List.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => hwz (Sym2.congr_right.mp h)⟩
      rcases (hPe _).mp h with h | h
      · exact hLx _ h (Sym2.mem_mk_left _ _)
      · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hxv h1
        · exact hwv h2
    · intro e he hxe
      rw [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_toFinset, hXe,
        List.mem_singleton, not_or] at he
      rcases hx3 e he.1 hxe with h | h | h
      · exact absurd ((hPe e).mpr (Or.inr (by rw [h, Sym2.eq_swap]))) he.2.1
      · exact h
      · exact absurd h he.2.2
  · intro t ht
    rw [List.mem_singleton] at ht
    rw [ht]
    exact not_reachable_of_not_mem_vs hzR hxz'

/-! ## Case 2.1: `y` of degree 3 with a common neighbour `z` of `x` and `y` -/

theorem case21 {F : Finset (Sym2 V)} (hc : Ctx F) {v x y z w : V} (hvx : s(v, x) ∈ F)
    (hvy : s(v, y) ∈ F) (hxy : x ≠ y) (hdv : deg F v = 2) (hdx : deg F x = 3)
    (hxw : s(x, w) ∈ F) (hxz : s(x, z) ∈ F) (hwz : w ≠ z) (hwv : w ≠ v) (hzv : z ≠ v)
    (hdy : deg F y = 3) (hyz : s(y, z) ∈ F) (hwy : w ≠ y) : False := by
  have hxv : x ≠ v := (hc.ne_of_mem hvx).symm
  have hyv : y ≠ v := (hc.ne_of_mem hvy).symm
  have hxw' : x ≠ w := hc.ne_of_mem hxw
  have hxz' : x ≠ z := hc.ne_of_mem hxz
  have hyz' : y ≠ z := hc.ne_of_mem hyz
  have hPP : IsP [y, z, x, w] := ⟨by
    simp [hyz', hxy.symm, hwy.symm, hxz'.symm, hwz.symm, hxw'], by simp⟩
  have hPF : ∀ e ∈ pedges [y, z, x, w], e ∈ F := by
    intro e he
    simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hyz
    · rw [Sym2.eq_swap]; exact hxz
    · exact hxw
  have hXF : ∀ e ∈ pedges (y :: [v, x]), e ∈ F := by
    intro e he
    simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [Sym2.eq_swap]; exact hvy
    · exact hvx
  have hvP : v ∉ [y, z, x, w] := by simp [hyv.symm, hzv.symm, hxv.symm, hwv.symm]
  have hXP : ∀ e ∈ pedges (y :: [v, x]), e ∉ pedges [y, z, x, w] := by
    intro e he heP
    have hve : v ∈ e := by
      simp only [pedges_cons_cons, pedges_single, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl
      · exact Sym2.mem_mk_right _ _
      · exact Sym2.mem_mk_left _ _
    exact hvP (mem_of_mem_pedges heP hve)
  have hvR : v ∉ vs (F \ ((pedges [y, z, x, w]).toFinset ∪ (pedges (y :: [v, x])).toFinset)) :=
    iso_of fun e he hve => by
      right; rw [List.mem_toFinset]
      rcases edges_two hdv hvx hvy hxy e he hve with rfl | rfl
      · simp
      · simp [Sym2.eq_swap]
  have hxR : x ∉ vs (F \ ((pedges [y, z, x, w]).toFinset ∪ (pedges (y :: [v, x])).toFinset)) :=
    iso_of fun e he hxe => by
      rcases edges_three hdx (by rwa [Sym2.eq_swap]) hxw hxz (Ne.symm hwv) hwz (Ne.symm hzv) e he
        hxe with rfl | rfl | rfl
      · right; rw [List.mem_toFinset]; simp [Sym2.eq_swap]
      · left; rw [List.mem_toFinset]; simp
      · left; rw [List.mem_toFinset]; simp [Sym2.eq_swap]
  refine hc.bad (template hc.ih hc.nt hPP hPF y [v, x] hXF hXP
    (by simp [hyv, hxy.symm, hxv, Ne.symm hxv]) ?_ ?_ (Or.inr ⟨?_, ?_⟩))
  · intro t ht htP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h
    · exact absurd (by rw [h]; simp) htP
    · rw [h, deg_eq_zero_iff.mpr hvR]; omega
    · exact absurd (by rw [h]; simp) htP
  · exact card_vs_add_two Finset.sdiff_subset hxv (mem_vs.mpr ⟨_, hvx, Sym2.mem_mk_right _ _⟩)
      (mem_vs.mpr ⟨_, hvx, Sym2.mem_mk_left _ _⟩) hxR hvR
  · have h1 := deg_rest (toFinset_sub hPF) (toFinset_sub hXF) (disj_of hXP) y
    have h2 : pdeg [y, z, x, w] y = 1 := pdeg_head hPP.1
    have h3 : pdeg (y :: [v, x]) y = 1 := pdeg_head (by simp [hyv, hxy.symm, hxv, Ne.symm hxv])
    unfold pdeg at h2 h3
    omega
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h
    · rw [h]; exact not_reachable_of_not_mem_vs hvR hyv
    · rw [h]; exact not_reachable_of_not_mem_vs hxR hxy.symm

/-! ## Case 2.2: `y` of degree 4 adjacent to `x` -/

theorem case22 {F : Finset (Sym2 V)} (hc : Ctx F) {v x y z : V} (hdv : deg F v = 2)
    (hvx : s(v, x) ∈ F) (hvy : s(v, y) ∈ F) (hxy : x ≠ y) (hdx : deg F x = 3)
    (hxy' : s(x, y) ∈ F) (hxz : s(x, z) ∈ F) (hyz : y ≠ z) (hzv : z ≠ v) (hdy : deg F y = 4)
    (hrz : (gr (delv F {x})).Reachable z v) : False := by
  have hxv : x ≠ v := (hc.ne_of_mem hvx).symm
  have hyv : y ≠ v := (hc.ne_of_mem hvy).symm
  have hxz' : x ≠ z := hc.ne_of_mem hxz
  have hnoxG1 : ∀ e ∈ delv F {x}, x ∉ e := fun e he =>
    (mem_delv.mp he).2 x (Finset.mem_singleton_self _)
  have hdv1 : deg (delv F {x}) v = 1 := by
    have := deg_delv_single (Ne.symm hxv) hvx; omega
  have hvyG : s(v, y) ∈ delv F {x} := mem_delv_single hvy (not_mem_mk hxv hxy)
  have hvedges : ∀ e ∈ delv F {x}, v ∈ e → e = s(v, y) := edges_one hdv1 hvyG
  obtain ⟨p, hnd, hpz, hpv, hpF, hlen⟩ := exists_shortest hrz
  have hp2 := two_le_length hpz hpv hzv
  have hxp : x ∉ p := not_mem_of_delv_path hp2 hpF
  -- the path ends in `y v` and has at least three vertices
  obtain ⟨c, r, hrev⟩ : ∃ c r, p.reverse = v :: y :: c :: r := by
    have hh : p.reverse.head? = some v := by rw [List.head?_reverse]; exact hpv
    have hh' : p.reverse.getLast? = some z := by rw [List.getLast?_reverse]; exact hpz
    rcases hpr : p.reverse with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · rw [hpr] at hh; simp at hh
    · have := congrArg List.length hpr; simp at this; omega
    · rw [hpr] at hh hh'; simp at hh hh'
      have hvb : s(v, b) ∈ pedges p := by
        have : s(v, b) ∈ pedges p.reverse := by rw [hpr, hh]; simp
        rw [pedges_reverse] at this; exact List.mem_reverse.mp this
      have := Sym2.congr_right.mp (hvedges _ (hpF _ hvb) (Sym2.mem_mk_left _ _))
      exact absurd (hh'.symm.trans this) (Ne.symm hyz)
    · rw [hpr] at hh; simp at hh
      have hvb : s(v, b) ∈ pedges p := by
        have : s(v, b) ∈ pedges p.reverse := by rw [hpr, hh]; simp
        rw [pedges_reverse] at this; exact List.mem_reverse.mp this
      have := Sym2.congr_right.mp (hvedges _ (hpF _ hvb) (Sym2.mem_mk_left _ _))
      exact ⟨c, r, by rw [hh, this]⟩
  have hpform : p = r.reverse ++ [c, y, v] := by
    have := congrArg List.reverse hrev
    rw [List.reverse_reverse] at this
    rw [this]; simp
  have hyp : y ∈ p := by rw [hpform]; simp
  have hvp : v ∈ p := by rw [hpform]; simp
  have hvyp : s(v, y) ∈ pedges p := by
    rw [hpform, show r.reverse ++ [c, y, v] = (r.reverse ++ [c]) ++ y :: [v] by simp,
      pedges_join]
    simp [Sym2.eq_swap]
  have hPP : IsP (x :: p) := ⟨List.nodup_cons.mpr ⟨hxp, hnd⟩, by simp; omega⟩
  have hPe : ∀ e, e ∈ pedges (x :: p) ↔ e = s(x, z) ∨ e ∈ pedges p := fun e => mem_pedges_cons hpz
  have hPF : ∀ e ∈ pedges (x :: p), e ∈ F := fun e he => by
    rcases (hPe e).mp he with h | h
    · rw [h]; exact hxz
    · exact delv_subset _ _ (hpF e h)
  have hXe : ∀ e, e ∈ pedges (y :: [x, v]) ↔ e = s(y, x) ∨ e = s(x, v) := by
    intro e; simp
  have hXF : ∀ e ∈ pedges (y :: [x, v]), e ∈ F := fun e he => by
    rcases (hXe e).mp he with h | h
    · rw [h, Sym2.eq_swap]; exact hxy'
    · rw [h, Sym2.eq_swap]; exact hvx
  have hXP : ∀ e ∈ pedges (y :: [x, v]), e ∉ pedges (x :: p) := by
    intro e he heP
    have hxe : x ∈ e := by
      rcases (hXe e).mp he with h | h
      · rw [h]; exact Sym2.mem_mk_right _ _
      · rw [h]; exact Sym2.mem_mk_left _ _
    rcases (hPe e).mp heP with h | h
    · rcases (hXe e).mp he with h' | h' <;> rw [h'] at h <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hxy h1.symm
      · exact hyz h1
      · exact hzv h2.symm
      · exact hxz' h1
    · exact hnoxG1 e (hpF e h) hxe
  have hxR : x ∉ vs (F \ ((pedges (x :: p)).toFinset ∪ (pedges (y :: [x, v])).toFinset)) :=
    iso_of fun e he hxe => by
      rcases edges_three hdx (by rwa [Sym2.eq_swap]) hxy' hxz (Ne.symm hyv) hyz (Ne.symm hzv) e he
        hxe with h | h | h
      · right; rw [List.mem_toFinset]; exact (hXe e).mpr (Or.inr h)
      · right; rw [List.mem_toFinset]; exact (hXe e).mpr (Or.inl (by rw [h, Sym2.eq_swap]))
      · left; rw [List.mem_toFinset]; exact (hPe e).mpr (Or.inl h)
  have hvR : v ∉ vs (F \ ((pedges (x :: p)).toFinset ∪ (pedges (y :: [x, v])).toFinset)) :=
    iso_of fun e he hve => by
      by_cases hxe : x ∈ e
      · right; rw [List.mem_toFinset]
        exact (hXe e).mpr (Or.inr (eq_of_mem_mem hxv hxe hve))
      · left; rw [List.mem_toFinset]
        refine (hPe e).mpr (Or.inr ?_)
        rw [hvedges e (mem_delv_single he hxe) hve]
        exact hvyp
  have hdyR : deg (F \ ((pedges (x :: p)).toFinset ∪ (pedges (y :: [x, v])).toFinset)) y = 1 := by
    have h1 := deg_rest (toFinset_sub hPF) (toFinset_sub hXF) (disj_of hXP) y
    have h2 : pdeg (x :: p) y = 2 := by
      have hform : x :: p = (x :: r.reverse) ++ c :: y :: v :: [] := by rw [hpform]; simp
      rw [hform]
      exact pdeg_mid (by rw [← hform]; exact hPP.1)
    have h3 : pdeg (y :: [x, v]) y = 1 := pdeg_head (by simp [hxy.symm, hyv, hxv, Ne.symm hxv])
    unfold pdeg at h2 h3
    omega
  refine hc.bad (template hc.ih hc.nt hPP hPF y [x, v] hXF hXP
    (by simp [hxy.symm, hyv, hxv, Ne.symm hxv]) ?_ ?_ (Or.inr ⟨hdyR, ?_⟩))
  · intro t ht htP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h
    · exact absurd (by rw [h]; exact List.mem_cons_of_mem _ hyp) htP
    · exact absurd (by rw [h]; exact List.mem_cons_self) htP
    · exact absurd (by rw [h]; exact List.mem_cons_of_mem _ hvp) htP
  · exact card_vs_add_two Finset.sdiff_subset hxv (mem_vs.mpr ⟨_, hvx, Sym2.mem_mk_right _ _⟩)
      (mem_vs.mpr ⟨_, hvx, Sym2.mem_mk_left _ _⟩) hxR hvR
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h
    · rw [h]; exact not_reachable_of_not_mem_vs hxR hxy.symm
    · rw [h]; exact not_reachable_of_not_mem_vs hvR hyv

end LeanAportes.GallaiTwoDegenerate

end
