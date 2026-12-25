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

public import LeanAportes.GallaiTreewidthThree.FreshVertex

@[expose] public section

/-! # Lovász's theorem, normalised

If at most one vertex has positive even degree, there is a path decomposition in which each vertex is an end of as
many paths as the parity of its degree: one if it is odd, none if it is even. In particular, if all positive
degrees are odd, `|V(G)|/2` paths suffice.

Proof by induction on `3|E| - |V|`:
* with an even vertex `y` and a neighbour `x`, remove `xy`, decompose and add `xy` towards `x` with donor `y`;
* with no even vertices and an edge `xy` with `y` of degree 1, remove `xy` and add the path `[x, y]`;
* with no even vertices and `x`, `y` of degree at least 3, exchange `xy` for `zy` with `z` new in `Option V`,
  decompose, remove `z` and add `xy`: as a new path if `y` was left with no ends, or towards `x` with donor `y`
  if it was left with two. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

universe u

variable {V : Type u} [DecidableEq V]

lemma deg_erase_add {F : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ F) (v : V) :
    deg (F.erase e) v + (if v ∈ e then 1 else 0) = deg F v := by
  unfold deg
  rw [Finset.filter_erase]
  split_ifs with hv
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hv⟩)]
    have : 0 < (F.filter fun e => v ∈ e).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
    omega
  · rw [add_zero]
    congr 1
    exact Finset.erase_eq_of_notMem (by simp [hv])

lemma deg_insert_of_notMem {F : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ F) (v : V) :
    deg (insert e F) v = deg F v + (if v ∈ e then 1 else 0) := by
  have := deg_erase_add (Finset.mem_insert_self e F) v
  rw [Finset.erase_insert he] at this
  omega

lemma deg_image_some (F : Finset (Sym2 V)) (v : V) : deg (F.image (Sym2.map some)) (some v) = deg F v := by
  unfold deg
  rw [Finset.filter_image, Finset.card_image_of_injective _ sym2_map_some_inj]
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩; cases h; exact ha
  · intro h; exact ⟨v, h, rfl⟩

lemma deg_image_none (F : Finset (Sym2 V)) : deg (F.image (Sym2.map some)) none = 0 := by
  unfold deg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  obtain ⟨e0, -, rfl⟩ := Finset.mem_image.mp he
  exact none_not_mem_map_some e0

lemma vs_insert_subset [Fintype V] (a b : V) (F : Finset (Sym2 V)) :
    vs (insert s(a, b) F) ⊆ insert a (insert b (vs F)) := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_vs.mp hv
  rcases Finset.mem_insert.mp he with rfl | he
  · rcases Sym2.mem_iff.mp hve with rfl | rfl <;> simp
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_vs.mpr ⟨e, he, hve⟩))

lemma card_vs_le [Fintype V] (F : Finset (Sym2 V)) : (vs F).card ≤ 2 * F.card := by
  refine Finset.induction_on F ?_ ?_
  · simp [vs]
  · intro e F he ih
    induction e using Sym2.ind with
    | h a b =>
      rw [Finset.card_insert_of_notMem he]
      have h1 := Finset.card_le_card (vs_insert_subset a b F)
      have h2 := Finset.card_insert_le a (insert b (vs F))
      have h3 := Finset.card_insert_le b (vs F)
      omega

/-- At most one vertex of positive even degree. -/
def LovC [Fintype V] (F : Finset (Sym2 V)) : Prop :=
  ∀ v ∈ vs F, ∀ w ∈ vs F, deg F v % 2 = 0 → deg F w % 2 = 0 → v = w

lemma sym2_mem_pair {x y v : V} : v ∈ s(x, y) ↔ v = x ∨ v = y := Sym2.mem_iff

theorem lovasz_aux : ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)),
    3 * F.card - (vs F).card < n → (∀ v, s(v, v) ∉ F) → LovC F →
    ∃ D, IsDec F D ∧ ∀ v, ends D v = deg F v % 2 := by
  intro n
  induction n with
  | zero => intro V _ _ F h; omega
  | succ n ih =>
  intro V _ _ F hμ hloop hC
  have hvsle := card_vs_le F
  by_cases hF0 : F = ∅
  · subst hF0
    refine ⟨[], IsDec.empty, fun v => ?_⟩
    simp [ends, deg]
  have hm : 1 ≤ F.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF0)
  -- removing an edge: degrees and vertices
  have erase_facts : ∀ x y, s(x, y) ∈ F →
      x ≠ y ∧ (F.erase s(x, y)).card + 1 = F.card ∧ (vs F).card ≤ (vs (F.erase s(x, y))).card + 2 ∧
      deg F x = deg (F.erase s(x, y)) x + 1 ∧ deg F y = deg (F.erase s(x, y)) y + 1 ∧
      (∀ v, v ≠ x → v ≠ y → deg F v = deg (F.erase s(x, y)) v) ∧
      (∀ v, s(v, v) ∉ F.erase s(x, y)) ∧ insert s(x, y) (F.erase s(x, y)) = F := by
    intro x y he
    have hxy : x ≠ y := fun h => hloop x (h ▸ he)
    have hd := fun v => deg_erase_add he v
    refine ⟨hxy, Finset.card_erase_add_one he, ?_, ?_, ?_, fun v h1 h2 => ?_,
      fun v hv => hloop v (Finset.mem_of_mem_erase hv), Finset.insert_erase he⟩
    · have h1 := Finset.card_le_card (vs_insert_subset x y (F.erase s(x, y)))
      rw [Finset.insert_erase he] at h1
      have h2 := Finset.card_insert_le x (insert y (vs (F.erase s(x, y))))
      have h3 := Finset.card_insert_le y (vs (F.erase s(x, y)))
      omega
    · have := hd x; rw [if_pos (Sym2.mem_mk_left x y)] at this; omega
    · have := hd y; rw [if_pos (Sym2.mem_mk_right x y)] at this; omega
    · have := hd v
      rw [if_neg (by rw [sym2_mem_pair]; tauto)] at this; omega
  by_cases hE : ∃ y ∈ vs F, deg F y % 2 = 0
  · -- an even vertex `y`, with a neighbour `x`
    obtain ⟨y, hyF, hyE⟩ := hE
    obtain ⟨e, he, hye⟩ := mem_vs.mp hyF
    obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hye
    rw [hx, Sym2.eq_swap] at he
    obtain ⟨hxy, hcard, hvs, hdx, hdy, hdv, hloop', hins⟩ := erase_facts x y he
    set F' := F.erase s(x, y) with hF'
    have hxodd : deg F x % 2 = 1 := by
      by_contra hc
      exact hxy (hC x (mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩) y hyF (by omega) hyE)
    have hypos : 0 < deg F y := deg_pos_iff.mpr hyF
    have hevenF' : ∀ v ∈ vs F', deg F' v % 2 = 0 → v = x := by
      intro v hv hve
      by_contra hvx
      by_cases hvy : v = y
      · rw [hvy] at hve; omega
      · have h1 := hdv v hvx hvy
        exact hvy (hC v (vs_mono (Finset.erase_subset _ _) hv) y hyF (by omega) hyE)
    have hC' : LovC F' := fun v hv w hw hve hwe => (hevenF' v hv hve).trans (hevenF' w hw hwe).symm
    obtain ⟨D', hD', hends'⟩ := ih F' (by omega) hloop' hC'
    have hpass : ((vs F').filter fun w => s(x, w) ∈ F' ∧ ends D' w = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w hw ⟨hxw, hw0⟩
      rw [hends'] at hw0
      have := hevenF' w hw hw0
      rw [this] at hxw
      exact hloop' x hxw
    obtain ⟨b, hb, D, hD, -, hendsD⟩ := multi_donor hD' x {y} (by simpa using hxy)
      (by intro b hb; rw [Finset.mem_singleton] at hb; rw [hb]; exact Finset.notMem_erase _ _)
      (by rw [hpass, Finset.sum_singleton, hends']; omega)
    rw [Finset.mem_singleton] at hb
    rw [hb, hins] at hD
    refine ⟨D, hD, fun v => ?_⟩
    have h1 := hendsD v
    rw [hb] at h1
    by_cases hvx : v = x
    · rw [hvx] at h1 ⊢; rw [if_neg hxy, if_pos rfl, hends' x] at h1; omega
    · by_cases hvy : v = y
      · rw [hvy] at h1 ⊢; rw [if_pos rfl, if_neg (Ne.symm hxy), hends' y] at h1; omega
      · rw [if_neg hvy, if_neg hvx, hends' v] at h1; rw [hdv v hvx hvy]; omega
  · -- all positive degrees are odd
    have hodd : ∀ v ∈ vs F, deg F v % 2 = 1 := fun v hv => by
      by_contra hc; exact hE ⟨v, hv, by omega⟩
    have step1 : ∀ x y, s(x, y) ∈ F → deg F y = 1 → ∃ D, IsDec F D ∧ ∀ v, ends D v = deg F v % 2 := by
      intro x y he hy1
      obtain ⟨hxy, hcard, hvs, hdx, hdy, hdv, hloop', hins⟩ := erase_facts x y he
      have hxodd := hodd x (mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩)
      have hevenF' : ∀ v ∈ vs (F.erase s(x, y)), deg (F.erase s(x, y)) v % 2 = 0 → v = x := by
        intro v hv hve
        by_contra hvx
        by_cases hvy : v = y
        · rw [hvy] at hv; have := deg_pos_iff.mpr hv; omega
        · have h1 := hdv v hvx hvy
          have := hodd v (vs_mono (Finset.erase_subset _ _) hv); omega
      obtain ⟨D', hD', hends'⟩ := ih _ (by omega) hloop'
        (fun v hv w hw hve hwe => (hevenF' v hv hve).trans (hevenF' w hw hwe).symm)
      refine ⟨[x, y] :: D', by have := hD'.cons_edge hxy (Finset.notMem_erase s(x, y) F); rwa [hins] at this,
        fun v => ?_⟩
      rw [ends_single, hends' v]
      by_cases hvx : v = x
      · rw [hvx, if_pos rfl, if_neg hxy]; omega
      · by_cases hvy : v = y
        · rw [hvy, if_neg (Ne.symm hxy), if_pos rfl]; omega
        · rw [if_neg hvx, if_neg hvy, hdv v hvx hvy]; omega
    obtain ⟨x, y, he⟩ : ∃ x y, s(x, y) ∈ F := by
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hF0
      induction e using Sym2.ind with
      | h x y => exact ⟨x, y, he⟩
    by_cases hy1 : deg F y = 1
    · exact step1 x y he hy1
    by_cases hx1 : deg F x = 1
    · exact step1 y x (by rwa [Sym2.eq_swap]) hx1
    -- a new vertex `none` in place of `x` in the edge `xy`
    obtain ⟨hxy, hcard, hvs, hdx, hdy, hdv, hloop', hins⟩ := erase_facts x y he
    set G := F.erase s(x, y) with hG
    have hxodd := hodd x (mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩)
    have hyodd := hodd y (mem_vs.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩)
    set F'' : Finset (Sym2 (Option V)) := insert s(none, some y) (G.image (Sym2.map some)) with hF''
    have hnI : s(none, some y) ∉ G.image (Sym2.map some) := by
      intro hm
      obtain ⟨e, -, he⟩ := Finset.mem_image.mp hm
      exact none_not_mem_map_some e (he ▸ Sym2.mem_mk_left _ _)
    have hd'' : ∀ v, deg F'' (some v) = deg G v + if v = y then 1 else 0 := by
      intro v
      rw [hF'', deg_insert_of_notMem hnI, deg_image_some]
      by_cases hvy : v = y <;> simp [hvy]
    have hdn : deg F'' none = 1 := by
      rw [hF'', deg_insert_of_notMem hnI, deg_image_none]; simp
    have hcard'' : F''.card = F.card := by
      rw [hF'', Finset.card_insert_of_notMem hnI, Finset.card_image_of_injective _ sym2_map_some_inj]; omega
    have hvs'' : (vs F).card + 1 ≤ (vs F'').card := by
      have hsub : insert none ((vs F).image some) ⊆ vs F'' := by
        intro w hw
        rw [Finset.mem_insert, Finset.mem_image] at hw
        rcases hw with rfl | ⟨v, hv, rfl⟩
        · exact deg_pos_iff.mp (by rw [hdn]; omega)
        · apply deg_pos_iff.mp
          rw [hd'']
          by_cases hvy : v = y
          · rw [if_pos hvy]; omega
          · rw [if_neg hvy]
            by_cases hvx : v = x
            · rw [hvx]; omega
            · rw [← hdv v hvx hvy]; exact deg_pos_iff.mpr hv
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective V)]
        at this
    have hloop'' : ∀ w, s(w, w) ∉ F'' := by
      intro w hw
      rcases Finset.mem_insert.mp hw with h | h
      · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h1.symm.trans h2) (by simp)
        · exact absurd (h2.symm.trans h1) (by simp)
      · obtain ⟨e0, he0, hee⟩ := Finset.mem_image.mp h
        induction e0 using Sym2.ind with
        | h a b =>
          change s(some a, some b) = s(w, w) at hee
          rcases Sym2.eq_iff.mp hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : a = b := Option.some_injective V (h1.trans h2.symm)
            rw [this] at he0; exact hloop' b he0
          · have : a = b := Option.some_injective V (h1.trans h2.symm)
            rw [this] at he0; exact hloop' b he0
    have hevenF'' : ∀ w ∈ vs F'', deg F'' w % 2 = 0 → w = some x := by
      intro w hw hwe
      cases w with
      | none => rw [hdn] at hwe; omega
      | some v =>
        by_contra hvx'
        have hvx : v ≠ x := fun h => hvx' (h ▸ rfl)
        have hpos : 0 < deg F'' (some v) := deg_pos_iff.mpr hw
        rw [hd''] at hwe hpos
        by_cases hvy : v = y
        · rw [hvy, if_pos rfl] at hwe; omega
        · rw [if_neg hvy, ← hdv v hvx hvy] at hwe hpos
          have := hodd v (deg_pos_iff.mp hpos); omega
    obtain ⟨D'', hD'', hends''⟩ := ih F'' (by omega) hloop''
      (fun v hv w hw hve hwe => (hevenF'' v hv hve).trans (hevenF'' w hw hwe).symm)
    obtain ⟨D, hD, hDv, hDy⟩ := lift_fresh (G := G) (y := y) hD''
    have hDG : ∀ v, v ≠ y → ends D v = deg G v % 2 := fun v hvy => by
      rw [hDv v hvy, hends'' (some v), hd'', if_neg hvy, add_zero]
    have hDy1 : ends D'' (some y) = 1 := by rw [hends'' (some y), hd'', if_pos rfl]; omega
    have hDx : ends D x = 0 := by rw [hDG x hxy]; omega
    rcases hDy with hDy | hDy
    · -- `y` was left with two ends: add `xy` towards `x` with donor `y`
      have hpass : ((vs G).filter fun w => s(x, w) ∈ G ∧ ends D w = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro w hw ⟨hxw, hw0⟩
        have hwy : w ≠ y := by rintro rfl; omega
        have hwx : w ≠ x := by rintro rfl; exact hloop' w hxw
        rw [hDG w hwy, ← hdv w hwx hwy] at hw0
        have := hodd w (vs_mono (Finset.erase_subset _ _) hw); omega
      obtain ⟨b, hb, D₃, hD₃, -, hends₃⟩ := multi_donor hD x {y} (by simpa using hxy)
        (by intro b hb; rw [Finset.mem_singleton] at hb; rw [hb]; exact Finset.notMem_erase _ _)
        (by rw [hpass, Finset.sum_singleton]; omega)
      rw [Finset.mem_singleton] at hb
      rw [hb, hins] at hD₃
      refine ⟨D₃, hD₃, fun v => ?_⟩
      have h1 := hends₃ v
      rw [hb] at h1
      by_cases hvx : v = x
      · rw [hvx] at h1 ⊢; rw [if_neg hxy, if_pos rfl] at h1; omega
      · by_cases hvy : v = y
        · rw [hvy] at h1 ⊢; rw [if_pos rfl, if_neg (Ne.symm hxy)] at h1; omega
        · rw [if_neg hvy, if_neg hvx, hDG v hvy] at h1; rw [hdv v hvx hvy]; omega
    · -- `y` was left with no ends: add the path `[x, y]`
      refine ⟨[x, y] :: D, by have := hD.cons_edge hxy (Finset.notMem_erase s(x, y) F); rwa [hins] at this,
        fun v => ?_⟩
      rw [ends_single]
      by_cases hvx : v = x
      · rw [hvx, if_pos rfl, if_neg hxy]; omega
      · by_cases hvy : v = y
        · rw [hvy, if_neg (Ne.symm hxy), if_pos rfl]; omega
        · rw [if_neg hvx, if_neg hvy, hDG v hvy, hdv v hvx hvy]; omega

/-- Lovász's theorem, normalised: if at most one vertex has positive even degree, each vertex is an end of as
many paths as the parity of its degree. -/
theorem lovasz_norm [Fintype V] (F : Finset (Sym2 V)) (hloop : ∀ v, s(v, v) ∉ F) (hC : LovC F) :
    ∃ D, IsDec F D ∧ ∀ v, ends D v = deg F v % 2 :=
  lovasz_aux _ F (Nat.lt_succ_self _) hloop hC

/-- Lovász's theorem: if all positive degrees are odd, `|V(G)|/2` paths suffice. -/
theorem lovasz [Fintype V] (F : Finset (Sym2 V)) (hloop : ∀ v, s(v, v) ∉ F)
    (hodd : ∀ v ∈ vs F, deg F v % 2 = 1) : ∃ D, IsDec F D ∧ 2 * D.length = (vs F).card := by
  obtain ⟨D, hD, hends⟩ := lovasz_norm F hloop (fun v hv w _ hve _ => by have := hodd v hv; omega)
  refine ⟨D, hD, ?_⟩
  rw [← sum_ends hD.1]
  simp only [hends]
  calc ∑ v, deg F v % 2 = ∑ v, if v ∈ vs F then 1 else 0 := Finset.sum_congr rfl fun v _ => by
        split_ifs with hv
        · exact hodd v hv
        · rw [deg_eq_zero_iff.mpr hv]
    _ = (vs F).card := by rw [Finset.sum_boole]; simp

end LeanAportes.GallaiTwoDegenerate
