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

public import LeanAportes.GallaiBlockGraphs.Walecki

@[expose] public section

/-! # Cliques of even order: `h` paths, every vertex an end exactly once -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

lemma countP_range_one {q : ℕ → Bool} {n m : ℕ} (hm : m < n) (hq : ∀ i < n, q i = true ↔ i = m) :
    (List.range n).countP q = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    by_cases hmn : m < n
    · rw [ih hmn (fun i hi => hq i (by omega))]
      have : q n = false := by
        cases hqn : q n
        · rfl
        · exact absurd ((hq n (by omega)).mp hqn) (by omega)
      simp [this]
    · have hmeq : m = n := by omega
      subst hmeq
      have h0 : (List.range m).countP q = 0 := by
        rw [List.countP_eq_zero]
        intro i hi hqi
        have := (hq i (by have := List.mem_range.mp hi; omega)).mp hqi
        have := List.mem_range.mp hi; omega
      rw [h0]
      simp [(hq m (by omega)).mpr rfl]

lemma countP_range_zero {q : ℕ → Bool} {n : ℕ} (hq : ∀ i < n, q i = false) :
    (List.range n).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro i hi
  simp [hq i (List.mem_range.mp hi)]

variable {h : ℕ}

lemma val_cast_of_lt [NeZero (2 * h)] {n : ℕ} (hn : n < 2 * h) : ((n : ZMod (2 * h))).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

lemma cast_eq_iff [NeZero (2 * h)] {n : ℕ} (hn : n < 2 * h) (u : ZMod (2 * h)) :
    (n : ZMod (2 * h)) = u ↔ n = u.val := by
  constructor
  · rintro rfl; exact (val_cast_of_lt hn).symm
  · rintro rfl; exact ZMod.natCast_zmod_val u

/-- In Walecki's decomposition every vertex is an end of exactly one path. -/
lemma ends_walecki (hh : 1 ≤ h) [NeZero (2 * h)] (u : ZMod (2 * h)) :
    ends ((List.range h).map (wpath h)) u = 1 := by
  unfold ends
  rw [List.countP_map, List.countP_map]
  have hu := u.val_lt
  have e1 : (List.range h).countP ((fun p => decide (p.head? = some u)) ∘ wpath h) =
      (List.range h).countP (fun i : ℕ => decide ((i : ZMod (2 * h)) = u)) :=
    List.countP_congr (fun i _ => by simp [wpath_head hh])
  have e2 : (List.range h).countP ((fun p => decide (p.getLast? = some u)) ∘ wpath h) =
      (List.range h).countP (fun i : ℕ => decide (((i + h : ℕ) : ZMod (2 * h)) = u)) :=
    List.countP_congr (fun i _ => by simp [wpath_last hh])
  rw [e1, e2]
  by_cases hlt : u.val < h
  · rw [countP_range_one (m := u.val) hlt, countP_range_zero]
    · intro i hi
      simp only [decide_eq_false_iff_not]
      rw [cast_eq_iff (by omega)]; omega
    · intro i hi
      simp only [decide_eq_true_eq]
      rw [cast_eq_iff (by omega)]
  · rw [countP_range_zero, countP_range_one (m := u.val - h) (by omega)]
    · intro i hi
      simp only [decide_eq_true_eq]
      rw [cast_eq_iff (by omega)]; omega
    · intro i hi
      simp only [decide_eq_false_iff_not]
      rw [cast_eq_iff (by omega)]; omega

variable {V : Type*} [DecidableEq V]

/-- The edges of the complete graph on `K`. -/
def clq (K : Finset V) : Finset (Sym2 V) := K.sym2.filter fun e => ¬ e.IsDiag

lemma mk_mem_clq {K : Finset V} {a b : V} : s(a, b) ∈ clq K ↔ a ∈ K ∧ b ∈ K ∧ a ≠ b := by
  simp [clq, Finset.mk_mem_sym2_iff, and_assoc]

/-- The image of all edges of a complete graph under an injection onto `K`. -/
lemma map_univ_offDiag {W : Type*} [DecidableEq W] [Fintype W] {K : Finset V} {f : W → V}
    (hf : Function.Injective f) (hK : ∀ u, f u ∈ K) (hsurj : ∀ v ∈ K, ∃ u, f u = v) :
    (Finset.univ.filter (fun e : Sym2 W => ¬ e.IsDiag)).map ⟨Sym2.map f, Sym2.map.injective hf⟩ =
      clq K := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_clq, Finset.mem_map]
    constructor
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he'
        have : s(f u, f v) = s(a, b) := heq
        rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hK u, hK v, fun h => he' (hf h)⟩
        · exact ⟨hK v, hK u, fun h => he' (hf h).symm⟩
    · rintro ⟨ha, hb, hab⟩
      obtain ⟨u, rfl⟩ := hsurj a ha
      obtain ⟨v, rfl⟩ := hsurj b hb
      refine ⟨s(u, v), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      rintro rfl; exact hab rfl

variable [Fintype V]

/-- **Even cliques**: `K` with `2h` vertices splits into `h` paths, each vertex of `K` an end once. -/
theorem clique_even {K : Finset V} (hh : 1 ≤ h) (hK : K.card = 2 * h) :
    ∃ D : List (List V), IsDec (clq K) D ∧ D.length = h ∧ ∀ v, ends D v = if v ∈ K then 1 else 0 := by
  have : NeZero (2 * h) := ⟨by omega⟩
  let e : ZMod (2 * h) ≃ {x // x ∈ K} :=
    Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_coe, hK])
  let f : ZMod (2 * h) → V := fun u => (e u).val
  have hf : Function.Injective f := fun a b hab => e.injective (Subtype.ext hab)
  have hfK : ∀ u, f u ∈ K := fun u => (e u).2
  have hsurj : ∀ v ∈ K, ∃ u, f u = v := fun v hv => ⟨e.symm ⟨v, hv⟩, by simp [f]⟩
  refine ⟨((List.range h).map (wpath h)).map (List.map f), ?_, by simp, fun v => ?_⟩
  · have := (isDec_walecki hh).map hf
    rwa [allE, map_univ_offDiag hf hfK hsurj] at this
  · split_ifs with hv
    · obtain ⟨u, rfl⟩ := hsurj v hv
      rw [ends_map hf, ends_walecki hh]
    · exact ends_map_of_not_mem _ (fun u hu => hv (hu ▸ hfK u))

end LeanAportes.GallaiTwoDegenerate

end
