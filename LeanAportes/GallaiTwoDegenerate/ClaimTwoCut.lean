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

public import LeanAportes.GallaiTwoDegenerate.ClaimTwoOdd

@[expose] public section

/-! # Claim 2, Cases 2.1 and 2.2 -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace C2

variable {F : Finset (Sym2 V)} {v x w z : V} {J I : Finset (Sym2 V)}

/-- Case 2.1: `w` is a cut vertex of `J`; `J1` is the odd part. -/
theorem case21 (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hw : w ∈ vs J)
    (hz : z ∈ vs I) {a b : V} (hab : a ≠ b) (hwa : s(w, a) ∈ J) (hwb : s(w, b) ∈ J)
    (hall : ∀ e ∈ J, w ∈ e → e = s(w, a) ∨ e = s(w, b)) {J1 J2 : Finset (Sym2 V)}
    (hs2 : Split (delv J {w}) J1 J2) (ha : a ∈ vs J1) (hb : b ∈ vs J2)
    (hodd : (vs J1).card % 2 = 1) (hev : (vs J).card % 2 = 0) : False := by
  have hxv := h.xv
  have hxw' := h.xw'
  have hxz' := h.xz'
  have hwz := h.wz
  have hwv := h.wv
  have hzv := h.zv
  have hJF := h.J_sub hs
  have hIF := h.I_sub hs
  have hLJ : delv J {w} ⊆ J := delv_subset _ _
  have hwL : w ∉ vs (delv J {w}) :=
    deg_eq_zero_iff.mp (deg_delv_of_mem (Finset.mem_singleton_self _))
  have hw1 : w ∉ vs J1 := fun h' => hwL (vs_mono hs2.subJ h')
  have hw2 : w ∉ vs J2 := fun h' => hwL (vs_mono hs2.subI h')
  have hwI : w ∉ vs I := hs.disjV w hw
  have hJ1J : J1 ⊆ J := hs2.subJ.trans hLJ
  have hJ2J : J2 ⊆ J := hs2.subI.trans hLJ
  have hBJ : insert s(w, b) J2 ⊆ J := Finset.insert_subset hwb hJ2J
  have haJ : a ∈ vs J := vs_mono hJ1J ha
  have haK : a ∈ vs (delv F {v, x}) := vs_mono hs.subJ haJ
  have hax : a ≠ x := fun e => h.x_not_K (e ▸ haK)
  have hav : a ≠ v := fun e => h.v_not_K (e ▸ haK)
  have haz : a ≠ z := fun e => hs.disjV a haJ (e ▸ hz)
  have haw : a ≠ w := fun e => hw1 (e ▸ ha)
  have hmemL : ∀ e ∈ J, w ∉ e → e ∈ delv J {w} := fun e he hwe =>
    mem_delv.mpr ⟨he, by simpa using hwe⟩
  have t1 : ∀ s, s ∈ vs J1 → ∀ e ∈ F, e ∉ J1 → s ∈ e → s = a := by
    intro s hs1 e he heJ1 hse
    have hsJ : s ∈ vs J := vs_mono hJ1J hs1
    have hsw : s ≠ w := fun e => hw1 (e ▸ hs1)
    by_cases heJ : e ∈ J
    · by_cases hwe : w ∈ e
      · rcases hall e heJ hwe with rfl | rfl
        · rcases Sym2.mem_iff.mp hse with h1 | h1
          · exact absurd h1 hsw
          · exact h1
        · rcases Sym2.mem_iff.mp hse with h1 | h1
          · exact absurd h1 hsw
          · exact absurd (by rw [h1]; exact hb) (hs2.disjV s hs1)
      · have := hmemL e heJ hwe
        rw [← hs2.union, Finset.mem_union] at this
        rcases this with h1 | h1
        · exact absurd h1 heJ1
        · exact absurd (mem_vs.mpr ⟨e, h1, hse⟩) (hs2.disjV s hs1)
    · exact absurd (h.touch hs hz hsJ he heJ hse).1 hsw
  have hvsB : ∀ s, s ∈ vs (insert s(w, b) J2) → s = w ∨ s ∈ vs J2 := by
    intro s hsB
    obtain ⟨e, he, hse⟩ := mem_vs.mp hsB
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hse with h1 | h1
      · left; exact h1
      · right; rw [h1]; exact hb
    · right; exact mem_vs.mpr ⟨e, he, hse⟩
  have t2 : ∀ s, s ∈ vs (insert s(w, b) J2) → ∀ e ∈ F, e ∉ insert s(w, b) J2 → s ∈ e →
      s = w := by
    intro s hsB e he heB hse
    rcases hvsB s hsB with h1 | hs2'
    · exact h1
    · exfalso
      have hsw : s ≠ w := fun e => hw2 (e ▸ hs2')
      have hsJ : s ∈ vs J := vs_mono hJ2J hs2'
      rw [Finset.mem_insert, not_or] at heB
      by_cases heJ : e ∈ J
      · by_cases hwe : w ∈ e
        · rcases hall e heJ hwe with rfl | rfl
          · rcases Sym2.mem_iff.mp hse with h1 | h1
            · exact hsw h1
            · exact hs2.disjV a ha (by rw [← h1]; exact hs2')
          · exact heB.1 rfl
        · have := hmemL e heJ hwe
          rw [← hs2.union, Finset.mem_union] at this
          rcases this with h1 | h1
          · exact hs2.disjV s (mem_vs.mpr ⟨e, h1, hse⟩) hs2'
          · exact heB.2 h1
      · exact hsw (h.touch hs hz hsJ he heJ hse).1
  have hntJ1 : NoTri J1 := noTri_sub h.hc (hJ1J.trans hJF) fun s t hs' ht' ⟨e, he, heJ, hse⟩
    ⟨e', he', heJ', hte⟩ => (t1 s hs' e he heJ hse).trans (t1 t ht' e' he' heJ' hte).symm
  have hntB : NoTri (insert s(w, b) J2) := noTri_sub h.hc (hBJ.trans hJF) fun s t hs' ht'
    ⟨e, he, heJ, hse⟩ ⟨e', he', heJ', hte⟩ =>
      (t2 s hs' e he heJ hse).trans (t2 t ht' e' he' heJ' hte).symm
  have hntI := h.symm.noTriJ hs.symm hw
  have hneK : ∀ S ⊆ delv F {v, x}, S ≠ F := fun S hS e => h.vx_not_K (hS (e ▸ h.vx))
  have hP1 : IsP [a, w, x, z] := ⟨by simp [haw, hax, haz, hxw'.symm, hwz, hxz'], by simp⟩
  have hP2 : IsP [v, x] := ⟨by simp [hxv.symm], by simp⟩
  have hMe : ∀ e, e ∈ (pedges [a, w, x, z]).toFinset ∪ (pedges [v, x]).toFinset ↔
      e = s(a, w) ∨ e = s(w, x) ∨ e = s(x, z) ∨ e = s(v, x) := by
    intro e; simp [pedges_cons_cons, pedges_single, or_assoc]
  have hd12 : Disjoint (pedges [a, w, x, z]).toFinset (pedges [v, x]).toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [pedges_cons_cons, pedges_single, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at h1 h2
    rw [h2] at h1
    rcases h1 with h1 | h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind
  have hDM := (IsDec.single hP1).append (IsDec.single hP2) hd12
  have hw1e : ∀ e ∈ J1, w ∉ e := fun e he hwe => hw1 (mem_vs.mpr ⟨e, he, hwe⟩)
  have hw2e : ∀ e ∈ J2, w ∉ e := fun e he hwe => hw2 (mem_vs.mpr ⟨e, he, hwe⟩)
  have hAB : Disjoint J1 (insert s(w, b) J2) := by
    rw [Finset.disjoint_insert_right]
    exact ⟨fun h' => hw1e _ h' (Sym2.mem_mk_left _ _), hs2.disj⟩
  have hABC : Disjoint (J1 ∪ insert s(w, b) J2) I :=
    Finset.disjoint_of_subset_left (Finset.union_subset hJ1J hBJ) hs.disj
  have hSK : J1 ∪ insert s(w, b) J2 ∪ I ⊆ delv F {v, x} :=
    Finset.union_subset (Finset.union_subset (hJ1J.trans hs.subJ) (hBJ.trans hs.subJ)) hs.subI
  have hABCM : Disjoint (J1 ∪ insert s(w, b) J2 ∪ I)
      ((pedges [a, w, x, z]).toFinset ∪ (pedges [v, x]).toFinset) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hx := (h.mem_K.mp (hSK h1)).2.2
    rcases (hMe e).mp h2 with rfl | rfl | rfl | rfl
    · rw [Finset.mem_union, Finset.mem_union, Finset.mem_insert] at h1
      rcases h1 with (h1 | h1 | h1) | h1
      · exact hw1e _ h1 (Sym2.mem_mk_right _ _)
      · rcases Sym2.eq_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind
      · exact hw2e _ h1 (Sym2.mem_mk_right _ _)
      · exact hwI (mem_vs.mpr ⟨_, h1, Sym2.mem_mk_right _ _⟩)
    · exact hx (Sym2.mem_mk_right _ _)
    · exact hx (Sym2.mem_mk_left _ _)
    · exact hx (Sym2.mem_mk_right _ _)
  have hU : J1 ∪ insert s(w, b) J2 ∪ I ∪
      ((pedges [a, w, x, z]).toFinset ∪ (pedges [v, x]).toFinset) = F := by
    ext e
    rw [Finset.mem_union, hMe]
    constructor
    · rintro (h1 | h1)
      · exact delv_subset _ _ (hSK h1)
      · rcases h1 with rfl | rfl | rfl | rfl
        · rw [Sym2.eq_swap]; exact hJF hwa
        · rw [Sym2.eq_swap]; exact h.xw
        · exact h.xz
        · exact h.vx
    · intro he
      by_cases heK : e ∈ delv F {v, x}
      · rw [← hs.union, Finset.mem_union] at heK
        rcases heK with heJ | heI
        · by_cases hwe : w ∈ e
          · rcases hall e heJ hwe with rfl | rfl
            · right; left; exact Sym2.eq_swap
            · left
              rw [Finset.mem_union, Finset.mem_union, Finset.mem_insert]
              left; right; left; rfl
          · have := hmemL e heJ hwe
            rw [← hs2.union, Finset.mem_union] at this
            left
            rw [Finset.mem_union, Finset.mem_union, Finset.mem_insert]
            rcases this with h1 | h1
            · left; left; exact h1
            · left; right; right; exact h1
        · left; rw [Finset.mem_union]; right; exact heI
      · right
        rcases h.outK he heK with rfl | rfl | rfl
        · right; right; right; exact Sym2.eq_swap
        · right; left; exact Sym2.eq_swap
        · right; right; left; rfl
  have hcB : (vs (insert s(w, b) J2)).card ≤ (vs J2).card + 1 := by
    calc _ ≤ (insert w (vs J2)).card := Finset.card_le_card fun s hsB => by
            rcases hvsB s hsB with h1 | h1
            · rw [h1]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem h1
      _ ≤ _ := Finset.card_insert_le _ _
  have hcJ := card_J hall hwa hs2 ha hb
  have hcF := h.card_vs
  have hcK := hs.card
  refine good_of_3 h.hc (hJ1J.trans hJF) (hBJ.trans hJF) hIF hntJ1 hntB hntI
    (hneK _ (hJ1J.trans hs.subJ)) (hneK _ (hBJ.trans hs.subJ)) (hneK _ hs.subI) hDM hAB hABC
    hABCM hU ?_
  try simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton]
  omega

/-- Case 2.2: `w` is not a cut vertex of `J` and its neighbour `a` has degree 3. -/
theorem case22 (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hw : w ∈ vs J)
    (hz : z ∈ vs I) {a b : V} (hab : a ≠ b) (hwa : s(w, a) ∈ J) (hwb : s(w, b) ∈ J)
    (hall : ∀ e ∈ J, w ∈ e → e = s(w, a) ∨ e = s(w, b)) (hda : deg F a = 3)
    (hr : (gr (delv J {w})).Reachable a b) : False := by
  have hc := h.hc
  have hxv := h.xv
  have hxw' := h.xw'
  have hxz' := h.xz'
  have hwz := h.wz
  have hwv := h.wv
  have hzv := h.zv
  have hxK := h.x_not_K
  have hvK := h.v_not_K
  have hJF := h.J_sub hs
  have hLJ : delv J {w} ⊆ J := delv_subset _ _
  have hLK : delv J {w} ⊆ delv F {v, x} := hLJ.trans hs.subJ
  have hwL : w ∉ vs (delv J {w}) :=
    deg_eq_zero_iff.mp (deg_delv_of_mem (Finset.mem_singleton_self _))
  have hxL : x ∉ vs (delv J {w}) := fun h' => hxK (vs_mono hLK h')
  have hvL : v ∉ vs (delv J {w}) := fun h' => hvK (vs_mono hLK h')
  have haJ : a ∈ vs J := mem_vs.mpr ⟨_, hwa, Sym2.mem_mk_right _ _⟩
  have hbJ : b ∈ vs J := mem_vs.mpr ⟨_, hwb, Sym2.mem_mk_right _ _⟩
  have haK := vs_mono hs.subJ haJ
  have hbK := vs_mono hs.subJ hbJ
  have hax : a ≠ x := fun e => hxK (e ▸ haK)
  have hav : a ≠ v := fun e => hvK (e ▸ haK)
  have hbx : b ≠ x := fun e => hxK (e ▸ hbK)
  have hbv : b ≠ v := fun e => hvK (e ▸ hbK)
  have haw : a ≠ w := (hc.ne_of_mem (hJF hwa)).symm
  have hbw : b ≠ w := (hc.ne_of_mem (hJF hwb)).symm
  have hwI : w ∉ vs I := hs.disjV w hw
  obtain ⟨p, hnd, hpa, hpb, hpF, -⟩ := exists_shortest hr
  have hp2 := two_le_length hpa hpb hab
  have hpL : ∀ e ∈ pedges p, w ∉ e ∧ x ∉ e ∧ v ∉ e := fun e he =>
    ⟨fun hh => hwL (mem_vs.mpr ⟨e, hpF e he, hh⟩), fun hh => hxL (mem_vs.mpr ⟨e, hpF e he, hh⟩),
      fun hh => hvL (mem_vs.mpr ⟨e, hpF e he, hh⟩)⟩
  have hwp : w ∉ p := not_mem_path_of hp2 hpF hwL
  obtain ⟨c, r, hpe⟩ := head_form hpa hpb hab
  have hPe : ∀ e, e ∈ pedges (p ++ [w]) ↔ e ∈ pedges p ∨ e = s(b, w) :=
    fun e => mem_pedges_snoc hpb
  have hPP : IsP (p ++ [w]) := by
    refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a' ha' b' hb' hab' => ?_⟩, ?_⟩
    · rw [List.mem_singleton] at hb'; rw [hab', hb'] at ha'; exact hwp ha'
    · simp only [List.length_append, List.length_singleton]; omega
  have hPF : ∀ e ∈ pedges (p ++ [w]), e ∈ F := fun e he => by
    rcases (hPe e).mp he with h1 | h1
    · exact hJF (hLJ (hpF e h1))
    · rw [h1, Sym2.eq_swap]; exact hJF hwb
  have hXe : ∀ e, e ∈ pedges (a :: [w, x, v]) ↔ e = s(a, w) ∨ e = s(w, x) ∨ e = s(x, v) := by
    intro e; simp [pedges_cons_cons, pedges_single]
  have hXF : ∀ e ∈ pedges (a :: [w, x, v]), e ∈ F := fun e he => by
    rcases (hXe e).mp he with rfl | rfl | rfl
    · rw [Sym2.eq_swap]; exact hJF hwa
    · rw [Sym2.eq_swap]; exact h.xw
    · rw [Sym2.eq_swap]; exact h.vx
  have hXP : ∀ e ∈ pedges (a :: [w, x, v]), e ∉ pedges (p ++ [w]) := by
    intro e he heP
    rcases (hPe e).mp heP with h1 | h1
    · obtain ⟨h2, h3, -⟩ := hpL e h1
      rcases (hXe e).mp he with rfl | rfl | rfl
      · exact h2 (Sym2.mem_mk_right _ _)
      · exact h2 (Sym2.mem_mk_left _ _)
      · exact h3 (Sym2.mem_mk_left _ _)
    · rcases (hXe e).mp he with rfl | rfl | rfl <;>
        rcases Sym2.eq_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind
  have hq : (a :: [w, x, v]).Nodup := by simp [haw, hax, hav, hxw'.symm, hwv, hxv]
  set RR := F \ ((pedges (p ++ [w])).toFinset ∪ (pedges (a :: [w, x, v])).toFinset) with hRR
  have hmemR : ∀ e, e ∈ RR ↔ e ∈ F ∧ e ∉ pedges (p ++ [w]) ∧ e ∉ pedges (a :: [w, x, v]) := by
    intro e
    rw [hRR, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_toFinset, not_or]
  have hvR : v ∉ vs RR := iso_of fun e he hve => by
    right; rw [List.mem_toFinset, hXe, h.edges_v e he hve, Sym2.eq_swap]; simp
  have hwR : w ∉ vs RR := iso_of fun e he hwe => by
    by_cases heK : e ∈ delv F {v, x}
    · rw [← hs.union, Finset.mem_union] at heK
      rcases heK with heJ | heI
      · rcases hall e heJ hwe with rfl | rfl
        · right; rw [List.mem_toFinset, hXe, Sym2.eq_swap]; simp
        · left; rw [List.mem_toFinset, hPe, Sym2.eq_swap]; simp
      · exact absurd (mem_vs.mpr ⟨e, heI, hwe⟩) hwI
    · rcases h.outK he heK with rfl | rfl | rfl
      · exact absurd hwe (not_mem_mk (Ne.symm hxw') hwv)
      · right; rw [List.mem_toFinset, hXe, Sym2.eq_swap]; simp
      · exact absurd hwe (not_mem_mk (Ne.symm hxw') hwz)
  have hxzR : s(x, z) ∈ RR := by
    rw [hmemR]
    refine ⟨h.xz, fun h1 => ?_, fun h1 => ?_⟩
    · rcases (hPe _).mp h1 with h2 | h2
      · exact (hpL _ h2).2.1 (Sym2.mem_mk_left _ _)
      · rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind
    · rcases (hXe _).mp h1 with h2 | h2 | h2 <;>
        rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind
  have hdxR : deg RR x = 1 := deg_one_of hxzR fun e he hxe => by
    rw [hmemR] at he
    rcases h.edges_x e he.1 hxe with rfl | rfl | rfl
    · exact absurd ((hXe _).mpr (Or.inr (Or.inr rfl))) he.2.2
    · exact absurd ((hXe _).mpr (Or.inr (Or.inl Sym2.eq_swap))) he.2.2
    · rfl
  have hdaR : deg RR a = 1 := by
    have := deg_rest (toFinset_sub hPF) (toFinset_sub hXF) (disj_of hXP) a
    rw [← hRR] at this
    have heq : p ++ [w] = a :: c :: (r ++ [w]) := by rw [hpe]; simp
    have h1 : deg (pedges (p ++ [w])).toFinset a = 1 := by
      rw [heq]; exact pdeg_head (heq ▸ hPP.1)
    have h2 : deg (pedges (a :: [w, x, v])).toFinset a = 1 := pdeg_head hq
    omega
  have hnx : ¬ (gr RR).Reachable a x := by
    intro hra
    have hS := reach_closed (F := RR) (R := fun t => t = x ∨ t ∈ vs I) (Or.inl rfl) ?_ hra.symm
    · rcases hS with h1 | h1
      · exact hax h1
      · exact hs.disjV a haJ h1
    · intro p' q hpq _ hp'
      change p' = x ∨ p' ∈ vs I at hp'
      show q = x ∨ q ∈ vs I
      rw [hmemR] at hpq
      rcases hp' with rfl | hpI
      · rcases h.edges_x _ hpq.1 (Sym2.mem_mk_left _ _) with h1 | h1 | h1
        · exact absurd ((hXe _).mpr (Or.inr (Or.inr h1))) hpq.2.2
        · exact absurd ((hXe _).mpr (Or.inr (Or.inl (h1.trans Sym2.eq_swap)))) hpq.2.2
        · right; rw [Sym2.congr_right.mp h1]; exact hz
      · have hpK := vs_mono hs.subI hpI
        by_cases heK : s(p', q) ∈ delv F {v, x}
        · rw [← hs.union, Finset.mem_union] at heK
          rcases heK with h1 | h1
          · exact absurd (mem_vs.mpr ⟨_, h1, Sym2.mem_mk_left _ _⟩) (hs.symm.disjV p' hpI)
          · right; exact mem_vs.mpr ⟨_, h1, Sym2.mem_mk_right _ _⟩
        · rcases h.outK hpq.1 heK with h1 | h1 | h1 <;>
            rcases Sym2.eq_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind
  refine hc.bad (template hc.ih hc.nt hPP hPF a [w, x, v] hXF hXP hq ?_ ?_ (Or.inr ⟨hdaR, ?_⟩))
  · intro t ht htP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact absurd (List.mem_append_left _ (List.mem_of_mem_head? hpa)) htP
    · exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) htP
    · rw [hdxR]; omega
    · rw [deg_eq_zero_iff.mpr hvR]; omega
  · exact card_vs_add_two Finset.sdiff_subset hwv (vs_mono hJF hw)
      (mem_vs.mpr ⟨_, h.vx, Sym2.mem_mk_left _ _⟩) hwR hvR
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact not_reachable_of_not_mem_vs hwR haw
    · exact hnx
    · exact not_reachable_of_not_mem_vs hvR hav

/-- One of the two neighbours of `w` in `J` has degree 3. -/
lemma nbr3 (h : C2 F v x w z) (hs : Split (delv F {v, x}) J I) (hz : z ∈ vs I) {a b : V}
    (hwa : s(w, a) ∈ J) (hall : ∀ e ∈ J, w ∈ e → e = s(w, a) ∨ e = s(w, b)) :
    deg F a = 3 ∨ deg F b = 3 := by
  have hJF := h.J_sub hs
  have hLJ : delv J {w} ⊆ J := delv_subset _ _
  have hwL : w ∉ vs (delv J {w}) :=
    deg_eq_zero_iff.mp (deg_delv_of_mem (Finset.mem_singleton_self _))
  have haJ : a ∈ vs J := mem_vs.mpr ⟨_, hwa, Sym2.mem_mk_right _ _⟩
  have haw : a ≠ w := (h.hc.ne_of_mem (hJF hwa)).symm
  have haL : a ∈ vs (delv J {w}) := deg_pos_iff.mp (by have := h.memL hs hz haJ haw; omega)
  obtain ⟨e, he, -⟩ := mem_vs.mp haL
  obtain ⟨t, ht1, ht2⟩ := h.hc.td _ (hLJ.trans hJF) ⟨e, he⟩
  have htL := deg_pos_iff.mp ht1
  have htJ := vs_mono hLJ htL
  have htw : t ≠ w := fun e => hwL (e ▸ htL)
  have htv : t ≠ v := fun e => h.v_not_K (e ▸ vs_mono hs.subJ htJ)
  have h1 := h.degJ_eq hs hz htJ htw
  have h3 := h.deg3 (vs_mono hJF htJ) htv
  have hd := deg_delv (F := J) (W := {w}) (x := t) (by simpa using htw)
  rw [card_filter_single] at hd
  split_ifs at hd with hm
  · rcases hall _ hm (Sym2.mem_mk_right _ _) with h4 | h4 <;>
      rcases Sym2.eq_iff.mp h4 with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact absurd h5 htw
    · left; rw [← h5]; omega
    · exact absurd h5 htw
    · right; rw [← h5]; omega
  · exfalso; omega

end C2

end LeanAportes.GallaiTwoDegenerate

end
