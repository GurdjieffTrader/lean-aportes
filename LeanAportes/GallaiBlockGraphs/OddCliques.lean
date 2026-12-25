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

public import LeanAportes.GallaiBlockGraphs.EvenCliques

@[expose] public section

/-! # The complete graph on `2h + 1` vertices in `h + 1` paths

Vertices are `Option (ZMod (2h))`, with `none` as the apex. Path `i < h` is `i + h, none, i, …`:
Walecki's zigzag from `i` with its last vertex `i + h` moved to the front, through the apex. The
`h` edges `{i + h + 1, i + h}` so dropped form the path `h, h + 1, …, 2h`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {h : ℕ}

lemma cast_eq_iff_le [NeZero (2 * h)] {n : ℕ} (hn : n ≤ 2 * h) (u : ZMod (2 * h)) :
    (n : ZMod (2 * h)) = u ↔ (n = u.val ∨ (n = 2 * h ∧ u.val = 0)) := by
  rcases (show n < 2 * h ∨ n = 2 * h by omega) with hlt | rfl
  · rw [cast_eq_iff hlt]; omega
  · rw [ZMod.natCast_self, eq_comm, ZMod.val_eq_zero]
    have := u.val_lt
    constructor
    · rintro rfl; right; simp
    · rintro (h1 | ⟨-, h2⟩)
      · omega
      · exact h2

lemma zz_last (hh : 1 ≤ h) (i : ℕ) : zz h i (2 * h - 1) = ((i + h : ℕ) : ZMod (2 * h)) := by
  rw [show 2 * h - 1 = 2 * (h - 1) + 1 by omega, zz_odd, show h - 1 + 1 = h by omega]
  push_cast; rfl

lemma zz_penult (hh : 1 ≤ h) (i : ℕ) : zz h i (2 * h - 2) = ((h + i + 1 : ℕ) : ZMod (2 * h)) := by
  rw [show 2 * h - 2 = 2 * (h - 1) by omega, zz_even, sub_eq_iff_eq_add, ← Nat.cast_add,
    show h + i + 1 + (h - 1) = i + 2 * h by omega, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma wpath_split (hh : 1 ≤ h) (i : ℕ) :
    wpath h i = (List.range (2 * h - 1)).map (zz h i) ++ [((i + h : ℕ) : ZMod (2 * h))] := by
  unfold wpath
  rw [range_two_mul hh, List.range_succ, List.map_append, List.map_singleton, zz_last hh]

variable (h) in
/-- Path `i`: `i + h`, the apex, then Walecki's zigzag from `i` without its last vertex. -/
def hpath (i : ℕ) : List (Option (ZMod (2 * h))) :=
  some ((i + h : ℕ) : ZMod (2 * h)) :: none :: ((List.range (2 * h - 1)).map (fun t => some (zz h i t)))

variable (h) in
/-- The path `h, h + 1, …, 2h` of the dropped edges. -/
def lpath : List (Option (ZMod (2 * h))) := (List.range (h + 1)).map (fun j => some ((h + j : ℕ) : ZMod (2 * h)))

variable (h) in
def odec : List (List (Option (ZMod (2 * h)))) := lpath h :: (List.range h).map (hpath h)

lemma isP_hpath (hh : 1 ≤ h) (i : ℕ) : IsP (hpath h i) := by
  have hnd := wpath_nodup hh i
  rw [wpath_split hh, List.nodup_append] at hnd
  refine ⟨?_, by simp [hpath]⟩
  unfold hpath
  rw [List.nodup_cons, List.nodup_cons, show (fun t => some (zz h i t)) = some ∘ zz h i from rfl,
    ← List.map_map]
  refine ⟨?_, ?_, hnd.1.map (Option.some_injective _)⟩
  · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map, Option.some.injEq, not_exists,
      not_and]
    intro x hx hxe
    exact hnd.2.2 x (List.mem_map.mpr hx) _ (List.mem_singleton_self _) hxe
  · simp

lemma lpath_inj [NeZero (2 * h)] {j k : ℕ} (hj : j ≤ h) (hk : k ≤ h)
    (he : ((h + j : ℕ) : ZMod (2 * h)) = ((h + k : ℕ) : ZMod (2 * h))) : j = k := by
  rw [cast_eq_iff_le (by omega)] at he
  rcases (show h + k < 2 * h ∨ h + k = 2 * h by omega) with hlt | heq
  · rw [val_cast_of_lt hlt] at he; omega
  · rw [heq, ZMod.natCast_self, ZMod.val_zero] at he; omega

lemma isP_lpath (hh : 1 ≤ h) : IsP (lpath h) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  refine ⟨List.Nodup.map_on (fun j hj k hk hjk => ?_) List.nodup_range, by simp [lpath]; omega⟩
  rw [List.mem_range] at hj hk
  exact lpath_inj (by omega) (by omega) (Option.some_injective _ hjk)

lemma pedges_lpath :
    pedges (lpath h) = (List.range h).map
      (fun j => s(some ((h + j : ℕ) : ZMod (2 * h)), some ((h + (j + 1) : ℕ) : ZMod (2 * h)))) := by
  unfold lpath
  rw [pedges_range_map]

lemma mem_pedges_cons {α : Type*} [DecidableEq α] {a : α} {l : List α} {e : Sym2 α}
    (he : e ∈ pedges l) : e ∈ pedges (a :: l) := by
  cases l with
  | nil => simp at he
  | cons b l => rw [pedges_cons_cons]; exact List.mem_cons_of_mem _ he

lemma mem_hpath_tail (hh : 1 ≤ h) (i : ℕ) {t : ℕ} (ht : t < 2 * h - 2) :
    s(some (zz h i t), some (zz h i (t + 1))) ∈ pedges (hpath h i) := by
  unfold hpath
  refine mem_pedges_cons (mem_pedges_cons ?_)
  rw [show (fun t => some (zz h i t)) = some ∘ zz h i from rfl, ← List.map_map, pedges_map,
    show 2 * h - 1 = (2 * h - 2) + 1 by omega, pedges_range_map]
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩, rfl⟩

lemma mem_hpath_top (i : ℕ) : s(some ((i + h : ℕ) : ZMod (2 * h)), none) ∈ pedges (hpath h i) := by
  simp [hpath]

lemma mem_hpath_apex (hh : 1 ≤ h) (i : ℕ) : s(none, some (i : ZMod (2 * h))) ∈ pedges (hpath h i) := by
  unfold hpath
  rw [show 2 * h - 1 = (2 * h - 2) + 1 by omega, List.range_succ_eq_map]
  simp [zz]

lemma length_hpath (hh : 1 ≤ h) (i : ℕ) : (pedges (hpath h i)).length = 2 * h := by
  rw [length_pedges]; simp [hpath]; omega

lemma length_lpath : (pedges (lpath h)).length = h := by
  rw [length_pedges]; simp [lpath]

/-- **Odd cliques**: the `h + 1` paths of `odec` decompose the complete graph on `2h + 1` vertices. -/
theorem isDec_odec (hh : 1 ≤ h) [NeZero (2 * h)] :
    IsDec (Finset.univ.filter fun e : Sym2 (Option (ZMod (2 * h))) => ¬ e.IsDiag) (odec h) := by
  have hP : ∀ p ∈ odec h, IsP p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact isP_lpath hh
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact isP_hpath hh i
  have hsub : ∀ e ∈ (odec h).flatMap pedges, e ∈ Finset.univ.filter fun e : Sym2 (Option (ZMod (2 * h))) => ¬ e.IsDiag := by
    intro e he
    obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he
    simpa using not_isDiag_of_mem_pedges (hP p hp).1 hep
  have hcov : ∀ e ∈ Finset.univ.filter fun e : Sym2 (Option (ZMod (2 * h))) => ¬ e.IsDiag,
      e ∈ (odec h).flatMap pedges := by
    intro e he
    have hmem : ∀ i < h, ∀ e, e ∈ pedges (hpath h i) → e ∈ (odec h).flatMap pedges := by
      intro i hi e he
      exact List.mem_flatMap.mpr ⟨hpath h i, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨i, List.mem_range.mpr hi, rfl⟩), he⟩
    have hmemL : ∀ e, e ∈ pedges (lpath h) → e ∈ (odec h).flatMap pedges :=
      fun e he => List.mem_flatMap.mpr ⟨lpath h, List.mem_cons_self, he⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff] at he
      -- the apex edges
      have hstar : ∀ v : ZMod (2 * h), s(none, some v) ∈ (odec h).flatMap pedges := by
        intro v
        have hv := v.val_lt
        by_cases hvh : v.val < h
        · refine hmem v.val hvh _ ?_
          have := mem_hpath_apex hh v.val
          rwa [ZMod.natCast_zmod_val] at this
        · refine hmem (v.val - h) (by omega) _ ?_
          have := mem_hpath_top (h := h) (v.val - h)
          rw [show v.val - h + h = v.val by omega, ZMod.natCast_zmod_val, Sym2.eq_swap] at this
          exact this
      cases x with
      | none =>
        cases y with
        | none => exact absurd rfl he
        | some v => exact hstar v
      | some a =>
        cases y with
        | none => rw [Sym2.eq_swap]; exact hstar a
        | some b =>
          have hab : a ≠ b := fun h => he (by rw [h])
          have hw : s(a, b) ∈ allE h := by simp [allE, hab]
          rw [← (isDec_walecki hh).2.2, List.flatMap_map, List.mem_flatMap] at hw
          obtain ⟨i, hi, hwi⟩ := hw
          rw [List.mem_range] at hi
          rw [pedges_wpath hh, List.mem_map] at hwi
          obtain ⟨t, ht, hteq⟩ := hwi
          rw [List.mem_range] at ht
          have hsome : s(some a, some b) = s(some (zz h i t), some (zz h i (t + 1))) := by
            rcases Sym2.eq_iff.mp hteq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, Sym2.eq_swap]
          rw [hsome]
          rcases (show t < 2 * h - 2 ∨ t = 2 * h - 2 by omega) with hlt | rfl
          · exact hmem i hi _ (mem_hpath_tail hh i hlt)
          · refine hmemL _ ?_
            rw [pedges_lpath, List.mem_map]
            refine ⟨i, List.mem_range.mpr hi, ?_⟩
            rw [show 2 * h - 2 + 1 = 2 * h - 1 by omega, zz_penult hh, zz_last hh, Sym2.eq_swap,
              show h + (i + 1) = h + i + 1 by omega, show i + h = h + i by omega]
  have hset : ((odec h).flatMap pedges).toFinset =
      Finset.univ.filter fun e : Sym2 (Option (ZMod (2 * h))) => ¬ e.IsDiag := by
    ext e; rw [List.mem_toFinset]; exact ⟨hsub e, hcov e⟩
  have hlen : ((odec h).flatMap pedges).length =
      (Finset.univ.filter fun e : Sym2 (Option (ZMod (2 * h))) => ¬ e.IsDiag).card := by
    rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_option, ZMod.card,
      Nat.choose_two_right, odec, List.flatMap_cons, List.length_append, length_lpath,
      List.length_flatMap, List.map_map]
    have : (List.map ((fun a => (pedges a).length) ∘ hpath h) (List.range h)) =
        List.replicate h (2 * h) := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      exact length_hpath hh i
    rw [this, List.sum_replicate, smul_eq_mul, show 2 * h + 1 - 1 = 2 * h by omega,
      show (2 * h + 1) * (2 * h) = 2 * (h + h * (2 * h)) by ring, Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨hP, ?_, fun e => ⟨hsub e, hcov e⟩⟩
  apply List.nodup_iff_length_dedup_eq.mpr
  rw [← List.card_toFinset, hset, hlen]

end LeanAportes.GallaiTwoDegenerate

end
