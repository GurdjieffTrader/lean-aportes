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

public import LeanAportes.GallaiBlockGraphs.Ends

@[expose] public section

/-! # Walecki's decomposition of the complete graph on `ZMod (2h)` into `h` Hamiltonian paths

The zigzag `i, i + 1, i - 1, i + 2, i - 2, …, i + h` visits every residue once, and the edges of
the `i`-th zigzag are exactly the pairs `{x, y}` with `x + y ∈ {2i, 2i + 1}`; the argument follows
`PaperLib.SimpleGraph.waleckiPathSubgraph_adj_iff_add_mem` of google-deepmind/formal-papers (tag
v4.36.0, Apache-2.0), rewritten for paths as lists of vertices. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

lemma pedges_range_map {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (f : ℕ → α),
      pedges ((List.range (n + 1)).map f) = (List.range n).map (fun t => s(f t, f (t + 1))) := by
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    have key : ∀ (g : ℕ → α), (List.range (n + 1)).map g = g 0 :: (List.range n).map (g ∘ Nat.succ) := by
      intro g; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, key, pedges_cons_cons, ← key, ih,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp

section walecki

variable (h : ℕ)

/-- The `t`-th vertex of the `i`-th Walecki zigzag on `ZMod (2h)`. -/
def zz (i t : ℕ) : ZMod (2 * h) :=
  if t % 2 = 0 then (i : ZMod (2 * h)) - ((t / 2 : ℕ) : ZMod (2 * h))
  else (i : ZMod (2 * h)) + ((t / 2 + 1 : ℕ) : ZMod (2 * h))

/-- The `i`-th Walecki path. -/
def wpath (i : ℕ) : List (ZMod (2 * h)) := (List.range (2 * h)).map (zz h i)

variable {h}

lemma zz_even (i m : ℕ) : zz h i (2 * m) = (i : ZMod (2 * h)) - (m : ZMod (2 * h)) := by
  simp [zz]

lemma zz_odd (i m : ℕ) : zz h i (2 * m + 1) = (i : ZMod (2 * h)) + ((m + 1 : ℕ) : ZMod (2 * h)) := by
  have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [zz, h1, ite_false, h2]

lemma zz_add_succ (i t : ℕ) :
    zz h i t + zz h i (t + 1) =
      if t % 2 = 0 then (2 * i : ZMod (2 * h)) + 1 else (2 * i : ZMod (2 * h)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [zz_even, show 2 * m + 1 = 2 * m + 1 from rfl, zz_odd]
    simp only [Nat.mul_mod_right, ite_true]; push_cast; ring
  · rw [zz_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, zz_even]
    have : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [this, ite_false]; push_cast; ring

private lemma neg_of_val {u : ZMod (2 * h)} [NeZero (2 * h)] {m : ℕ} (hm : m ≤ 2 * h)
    (hval : u.val = 2 * h - m) : u = -((m : ℕ) : ZMod (2 * h)) := by
  have hsum : u.val + m = 2 * h := by omega
  calc u = ((u.val + m : ℕ) : ZMod (2 * h)) - ((m : ℕ) : ZMod (2 * h)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
    _ = -((m : ℕ) : ZMod (2 * h)) := by rw [hsum]; simp

lemma zz_surj (hh : 1 ≤ h) (i : ℕ) (z : ZMod (2 * h)) : ∃ t < 2 * h, zz h i t = z := by
  have : NeZero (2 * h) := ⟨by omega⟩
  set u : ZMod (2 * h) := z - (i : ZMod (2 * h)) with hu
  have hz : (i : ZMod (2 * h)) + u = z := by rw [hu]; ring
  have hlt : u.val < 2 * h := u.val_lt
  by_cases h0 : u.val = 0
  · refine ⟨0, by omega, ?_⟩
    have : u = 0 := by rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero]
    rw [show (0 : ℕ) = 2 * 0 by rfl, zz_even, ← hz, this]; simp
  · by_cases hle : u.val ≤ h
    · refine ⟨2 * (u.val - 1) + 1, by omega, ?_⟩
      rw [zz_odd, show u.val - 1 + 1 = u.val by omega, ZMod.natCast_zmod_val, hz]
    · refine ⟨2 * (2 * h - u.val), by omega, ?_⟩
      rw [zz_even, sub_eq_add_neg, ← neg_of_val (u := u) (m := 2 * h - u.val) (by omega) (by omega), hz]

lemma length_wpath (i : ℕ) : (wpath h i).length = 2 * h := by simp [wpath]

lemma wpath_nodup (hh : 1 ≤ h) (i : ℕ) : (wpath h i).Nodup := by
  have : NeZero (2 * h) := ⟨by omega⟩
  have hsub : ((wpath h i).dedup).Sublist (wpath h i) := List.dedup_sublist _
  have hcard : ((wpath h i).dedup).length = (wpath h i).length := by
    rw [← List.card_toFinset, length_wpath]
    have : (wpath h i).toFinset = Finset.univ := by
      ext z
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true, wpath, List.mem_map, List.mem_range]
      exact zz_surj hh i z
    rw [this, Finset.card_univ, ZMod.card]
  rw [← hsub.eq_of_length hcard]
  exact List.nodup_dedup _

lemma isP_wpath (hh : 1 ≤ h) (i : ℕ) : IsP (wpath h i) :=
  ⟨wpath_nodup hh i, by rw [length_wpath]; omega⟩

lemma range_two_mul (hh : 1 ≤ h) : List.range (2 * h) = List.range ((2 * h - 1) + 1) := by
  rw [show (2 * h - 1) + 1 = 2 * h by omega]

lemma pedges_wpath (hh : 1 ≤ h) (i : ℕ) :
    pedges (wpath h i) = (List.range (2 * h - 1)).map (fun t => s(zz h i t, zz h i (t + 1))) := by
  unfold wpath
  rw [range_two_mul hh, pedges_range_map]

lemma wpath_head (hh : 1 ≤ h) (i : ℕ) : (wpath h i).head? = some (i : ZMod (2 * h)) := by
  unfold wpath
  rw [range_two_mul hh, List.range_succ_eq_map]
  simp [zz]

lemma wpath_last (hh : 1 ≤ h) (i : ℕ) :
    (wpath h i).getLast? = some ((i : ZMod (2 * h)) + (h : ZMod (2 * h))) := by
  unfold wpath
  rw [range_two_mul hh, List.range_succ, List.map_append, List.getLast?_append]
  simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some_or]
  rw [show 2 * h - 1 = 2 * (h - 1) + 1 by omega, zz_odd, show h - 1 + 1 = h by omega]

private lemma nat_add_eq_of_mod_eq {a b N r : ℕ} (ha : a < N) (hb : b < N)
    (hmod : (a + b) % N = r) : a + b = r ∨ a + b = N + r := by
  have hdiv := Nat.div_add_mod (a + b) N
  rw [hmod] at hdiv
  have hq : (a + b) / N < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  interval_cases hq' : (a + b) / N
  · left; omega
  · right; omega

private lemma mem_of_val_lt [NeZero (2 * h)] (hh : 1 ≤ h) (i : ℕ) (hi : i < h) {x y : ZMod (2 * h)}
    (hlt : (x - (i : ZMod (2 * h))).val < (y - (i : ZMod (2 * h))).val)
    (hsum : x + y = (2 * i : ZMod (2 * h)) ∨ x + y = (2 * i : ZMod (2 * h)) + 1) :
    ∃ t < 2 * h - 1, s(x, y) = s(zz h i t, zz h i (t + 1)) := by
  set u : ZMod (2 * h) := x - (i : ZMod (2 * h)) with hu
  set v : ZMod (2 * h) := y - (i : ZMod (2 * h)) with hv
  have hult : u.val < 2 * h := u.val_lt
  have hvlt : v.val < 2 * h := v.val_lt
  have hx : x = (i : ZMod (2 * h)) + u := by rw [hu]; ring
  have hy : y = (i : ZMod (2 * h)) + v := by rw [hv]; ring
  rcases hsum with h0 | h1
  · have huv : u + v = 0 := by rw [hu, hv, sub_add_sub_comm, h0, ← two_mul, sub_self]
    have hmod : (u.val + v.val) % (2 * h) = 0 := by
      have : (u + v).val = 0 := by rw [huv, ZMod.val_zero]
      rwa [ZMod.val_add] at this
    have hs : u.val + v.val = 2 * h := by
      rcases nat_add_eq_of_mod_eq hult hvlt hmod with _ | _ <;> omega
    refine ⟨2 * (u.val - 1) + 1, by omega, Sym2.eq_iff.mpr (.inl ⟨?_, ?_⟩)⟩
    · rw [zz_odd, show u.val - 1 + 1 = u.val by omega, ZMod.natCast_zmod_val, hx]
    · rw [show 2 * (u.val - 1) + 1 + 1 = 2 * (u.val - 1 + 1) by ring, zz_even, hy, sub_eq_add_neg,
        neg_of_val (u := v) (m := u.val - 1 + 1) (by omega) (by omega)]
  · have huv : u + v = 1 := by
      rw [hu, hv, sub_add_sub_comm, h1, ← two_mul, add_sub_cancel_left]
    have hmod : (u.val + v.val) % (2 * h) = 1 := by
      have : (u + v).val = 1 := by
        rw [huv]; exact ZMod.val_one_eq_one_mod (2 * h) ▸ Nat.mod_eq_of_lt (by omega)
      rwa [ZMod.val_add] at this
    rcases nat_add_eq_of_mod_eq hult hvlt hmod with hs | hs
    · refine ⟨0, by omega, Sym2.eq_iff.mpr (.inl ⟨?_, ?_⟩)⟩
      · have : u = 0 := by rw [← ZMod.natCast_zmod_val u, show u.val = 0 by omega]; simp
        rw [show (0 : ℕ) = 2 * 0 by rfl, zz_even, hx, this]; simp
      · have : v = 1 := by rw [← ZMod.natCast_zmod_val v, show v.val = 1 by omega]; simp
        rw [show (0 + 1 : ℕ) = 2 * 0 + 1 by rfl, zz_odd, hy, this]; simp
    · refine ⟨2 * (u.val - 1), by omega, Sym2.eq_iff.mpr (.inr ⟨?_, ?_⟩)⟩
      · rw [show 2 * (u.val - 1) + 1 = 2 * (u.val - 1) + 1 from rfl, zz_odd,
          show u.val - 1 + 1 = u.val by omega, ZMod.natCast_zmod_val, hx]
      · rw [zz_even, hy, sub_eq_add_neg,
          neg_of_val (u := v) (m := u.val - 1) (by omega) (by omega)]

/-- **Edge-sum classification** of the `i`-th Walecki path. -/
lemma mem_pedges_wpath (hh : 1 ≤ h) {i : ℕ} (hi : i < h) {x y : ZMod (2 * h)} :
    s(x, y) ∈ pedges (wpath h i) ↔
      x ≠ y ∧ (x + y = (2 * i : ZMod (2 * h)) ∨ x + y = (2 * i : ZMod (2 * h)) + 1) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  constructor
  · intro hm
    refine ⟨fun hxy => ?_, ?_⟩
    · subst hxy
      exact not_isDiag_of_mem_pedges (wpath_nodup hh i) hm (Sym2.mk_isDiag_iff.mpr rfl)
    · rw [pedges_wpath hh] at hm
      obtain ⟨t, -, ht⟩ := List.mem_map.mp hm
      have hxy : x + y = zz h i t + zz h i (t + 1) := by
        rcases Sym2.eq_iff.mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, add_comm _ _]
      rw [hxy, zz_add_succ]
      split_ifs
      exacts [.inr rfl, .inl rfl]
  · rintro ⟨hne, hsum⟩
    have hvne : (x - (i : ZMod (2 * h))).val ≠ (y - (i : ZMod (2 * h))).val := fun hv =>
      hne (sub_left_inj.mp (ZMod.val_injective _ hv))
    rw [pedges_wpath hh, List.mem_map]
    rcases Nat.lt_or_gt_of_ne hvne with hlt | hgt
    · obtain ⟨t, ht, he⟩ := mem_of_val_lt hh i hi hlt hsum
      exact ⟨t, List.mem_range.mpr ht, he.symm⟩
    · obtain ⟨t, ht, he⟩ := mem_of_val_lt hh i hi hgt (add_comm x y ▸ hsum)
      exact ⟨t, List.mem_range.mpr ht, by rw [← he, Sym2.eq_swap]⟩

private lemma add_mem_iff_val_div_two [NeZero (2 * h)] {i : ℕ} (hi : i < h) (z : ZMod (2 * h)) :
    (z = (2 * i : ZMod (2 * h)) ∨ z = (2 * i : ZMod (2 * h)) + 1) ↔ z.val / 2 = i := by
  constructor
  · rintro (rfl | rfl)
    · rw [show (2 * i : ZMod (2 * h)) = ((2 * i : ℕ) : ZMod (2 * h)) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega)]; omega
    · rw [show (2 * i : ZMod (2 * h)) + 1 = ((2 * i + 1 : ℕ) : ZMod (2 * h)) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega)]; omega
  · intro hz
    rcases (show z.val = 2 * i ∨ z.val = 2 * i + 1 by omega) with h0 | h1
    · exact .inl (by rw [← ZMod.natCast_zmod_val z, h0]; push_cast; rfl)
    · exact .inr (by rw [← ZMod.natCast_zmod_val z, h1]; push_cast; rfl)

/-- All edges of the complete graph on `ZMod (2h)`. -/
def allE (h : ℕ) [NeZero (2 * h)] : Finset (Sym2 (ZMod (2 * h))) := Finset.univ.filter fun e => ¬ e.IsDiag

/-- **Walecki**: the `h` zigzags decompose the complete graph on `ZMod (2h)`. -/
theorem isDec_walecki (hh : 1 ≤ h) [NeZero (2 * h)] :
    IsDec (allE h) ((List.range h).map (wpath h)) := by
  refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact isP_wpath hh i
  · rw [List.flatMap_map]
    refine List.nodup_flatMap.mpr ⟨fun i _ => pedges_nodup (wpath_nodup hh i), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
    rw [List.mem_range] at hi hj
    intro e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      have h1 := ((mem_pedges_wpath hh hi).mp he1).2
      have h2 := ((mem_pedges_wpath hh hj).mp he2).2
      rw [add_mem_iff_val_div_two hi] at h1
      rw [add_mem_iff_val_div_two hj] at h2
      exact hij (h1.symm.trans h2)
  · induction e using Sym2.ind with
    | _ x y =>
      rw [List.flatMap_map, List.mem_flatMap]
      simp only [allE, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      constructor
      · rintro ⟨i, hi, he⟩
        exact ((mem_pedges_wpath hh (List.mem_range.mp hi)).mp he).1
      · intro hne
        have hlt : (x + y).val / 2 < h := by have := (x + y).val_lt; omega
        refine ⟨(x + y).val / 2, List.mem_range.mpr hlt, (mem_pedges_wpath hh hlt).mpr ⟨hne, ?_⟩⟩
        exact (add_mem_iff_val_div_two hlt (x + y)).mpr rfl

end walecki

end LeanAportes.GallaiTwoDegenerate

end
