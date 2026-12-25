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

public import LeanAportes.GallaiBlockGraphs.OddCliques

@[expose] public section

/-! # Odd cliques with prescribed ends

In `odec` the ends are `0` and `h, …, 2h - 1`, each twice. Moving them by a bijection gives, for
any `h + 1` vertices `S` of a clique `K` on `2h + 1` vertices, `h + 1` paths with ends exactly `S`,
each vertex of `S` twice. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {h : ℕ}

lemma head_lpath : (lpath h).head? = some (some ((h : ℕ) : ZMod (2 * h))) := by
  unfold lpath; rw [List.range_succ_eq_map]; simp

lemma last_lpath : (lpath h).getLast? = some (some ((h + h : ℕ) : ZMod (2 * h))) := by
  unfold lpath; rw [List.range_succ, List.map_append]; simp

lemma head_hpath (i : ℕ) : (hpath h i).head? = some (some ((i + h : ℕ) : ZMod (2 * h))) := by
  simp [hpath]

lemma last_hpath (hh : 1 ≤ h) (i : ℕ) :
    (hpath h i).getLast? = some (some ((h + i + 1 : ℕ) : ZMod (2 * h))) := by
  unfold hpath
  rw [List.getLast?_cons_cons, show 2 * h - 1 = (2 * h - 2) + 1 by omega, List.range_succ,
    List.map_append]
  simp [zz_penult hh, List.getLast?_cons]

lemma ends_odec_eq (hh : 1 ≤ h) (v : Option (ZMod (2 * h))) :
    ends (odec h) v = ((if some ((h : ℕ) : ZMod (2 * h)) = v then 1 else 0) +
      (if some ((h + h : ℕ) : ZMod (2 * h)) = v then 1 else 0)) +
      ((List.range h).countP (fun i : ℕ => decide (some ((i + h : ℕ) : ZMod (2 * h)) = v)) +
      (List.range h).countP (fun i : ℕ => decide (some ((h + i + 1 : ℕ) : ZMod (2 * h)) = v))) := by
  rw [odec, ends_cons, head_lpath, last_lpath]
  congr 1
  · simp only [Option.some.injEq]
  · unfold ends
    rw [List.countP_map, List.countP_map]
    congr 1
    · exact List.countP_congr (fun i _ => by simp [head_hpath])
    · exact List.countP_congr (fun i _ => by simp [last_hpath hh])

lemma ends_odec_none (hh : 1 ≤ h) : ends (odec h) none = 0 := by
  rw [ends_odec_eq hh]
  simp

lemma ends_odec_some (hh : 1 ≤ h) [NeZero (2 * h)] (u : ZMod (2 * h)) :
    ends (odec h) (some u) = if u.val = 0 ∨ h ≤ u.val then 2 else 0 := by
  rw [ends_odec_eq hh]
  simp only [Option.some.injEq]
  have hu := u.val_lt
  have c1 : ((h : ℕ) : ZMod (2 * h)) = u ↔ h = u.val := cast_eq_iff (by omega) u
  have c2 : ((h + h : ℕ) : ZMod (2 * h)) = u ↔ u.val = 0 := by
    rw [cast_eq_iff_le (by omega)]; omega
  have q1 : ∀ i < h, decide (((i + h : ℕ) : ZMod (2 * h)) = u) = true ↔ i + h = u.val :=
    fun i hi => by rw [decide_eq_true_eq, cast_eq_iff (by omega)]
  have q2 : ∀ i < h, decide (((h + i + 1 : ℕ) : ZMod (2 * h)) = u) = true ↔
      (h + i + 1 = u.val ∨ (h + i + 1 = 2 * h ∧ u.val = 0)) :=
    fun i hi => by rw [decide_eq_true_eq, cast_eq_iff_le (by omega)]
  rcases (show u.val = 0 ∨ (0 < u.val ∧ u.val < h) ∨ u.val = h ∨ h < u.val by omega) with
    hv | hv | hv | hv
  · rw [if_neg (by rw [c1]; omega), if_pos (c2.mpr hv),
      countP_range_zero (fun i hi => Bool.eq_false_iff.mpr (fun hq => by
        have := (q1 i hi).mp hq; omega)),
      countP_range_one (m := h - 1) (by omega) (fun i hi => by rw [q2 i hi]; omega),
      if_pos (Or.inl hv)]
  · rw [if_neg (by rw [c1]; omega), if_neg (by rw [c2]; omega),
      countP_range_zero (fun i hi => Bool.eq_false_iff.mpr (fun hq => by
        have := (q1 i hi).mp hq; omega)),
      countP_range_zero (fun i hi => Bool.eq_false_iff.mpr (fun hq => by
        have := (q2 i hi).mp hq; omega)),
      if_neg (by omega)]
  · rw [if_pos (c1.mpr hv.symm), if_neg (by rw [c2]; omega),
      countP_range_one (m := 0) (by omega) (fun i hi => by rw [q1 i hi]; omega),
      countP_range_zero (fun i hi => Bool.eq_false_iff.mpr (fun hq => by
        have := (q2 i hi).mp hq; omega)),
      if_pos (Or.inr (by omega))]
  · rw [if_neg (by rw [c1]; omega), if_neg (by rw [c2]; omega),
      countP_range_one (m := u.val - h) (by omega) (fun i hi => by rw [q1 i hi]; omega),
      countP_range_one (m := u.val - h - 1) (by omega) (fun i hi => by rw [q2 i hi]; omega),
      if_pos (Or.inr (by omega))]

variable (h) in
/-- The vertices that end paths of `odec`. -/
def T0 [NeZero (2 * h)] : Finset (Option (ZMod (2 * h))) :=
  (Finset.univ.filter (fun x : ZMod (2 * h) => x.val = 0 ∨ h ≤ x.val)).map Function.Embedding.some

lemma mem_T0_some [NeZero (2 * h)] (u : ZMod (2 * h)) : some u ∈ T0 h ↔ (u.val = 0 ∨ h ≤ u.val) := by
  simp [T0]

lemma none_not_mem_T0 [NeZero (2 * h)] : none ∉ T0 h := by simp [T0]

lemma ends_odec (hh : 1 ≤ h) [NeZero (2 * h)] (v : Option (ZMod (2 * h))) :
    ends (odec h) v = if v ∈ T0 h then 2 else 0 := by
  cases v with
  | none => rw [ends_odec_none hh, if_neg none_not_mem_T0]
  | some u => rw [ends_odec_some hh]; simp only [mem_T0_some]

lemma card_T0 (hh : 1 ≤ h) [NeZero (2 * h)] : (T0 h).card = h + 1 := by
  rw [T0, Finset.card_map]
  have : (Finset.univ.filter (fun x : ZMod (2 * h) => x.val = 0 ∨ h ≤ x.val)).card =
      ((Finset.range (2 * h)).filter (fun n => n = 0 ∨ h ≤ n)).card := by
    refine Finset.card_nbij' (fun x => x.val) (fun n => (n : ZMod (2 * h))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Finset.mem_range] at hx ⊢
      exact ⟨x.val_lt, hx⟩
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_univ,
        true_and] at hn ⊢
      rw [val_cast_of_lt hn.1]; exact hn.2
    · intro x _; simp
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
      exact val_cast_of_lt hn.1
  rw [this, show (Finset.range (2 * h)).filter (fun n => n = 0 ∨ h ≤ n) =
      insert 0 (Finset.Ico h (2 * h)) by ext n; simp; omega,
    Finset.card_insert_of_notMem (by simp), Nat.card_Ico]
  omega

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Odd cliques**: a clique on `2h + 1` vertices splits into `h + 1` paths whose ends are any
prescribed `h + 1` of its vertices, each twice. -/
theorem clique_odd {K S : Finset V} (hh : 1 ≤ h) (hK : K.card = 2 * h + 1) (hS : S ⊆ K)
    (hSc : S.card = h + 1) :
    ∃ D : List (List V), IsDec (clq K) D ∧ D.length = h + 1 ∧
      ∀ v, ends D v = if v ∈ S then 2 else 0 := by
  have : NeZero (2 * h) := ⟨by omega⟩
  let P : Option (ZMod (2 * h)) → Prop := fun u => u ∈ T0 h
  let Q : {x // x ∈ K} → Prop := fun k => k.val ∈ S
  have hQ : Fintype.card {k // Q k} = h + 1 := by
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ K) (· ∈ S)),
      Fintype.card_subtype, ← hSc]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have hP : Fintype.card {u // P u} = h + 1 := by
    rw [Fintype.card_coe, card_T0 hh]
  let e1 : {u // P u} ≃ {k // Q k} := Fintype.equivOfCardEq (by rw [hP, hQ])
  let e2 : {u // ¬ P u} ≃ {k // ¬ Q k} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hP, hQ, Fintype.card_option,
      ZMod.card, Fintype.card_coe, hK])
  let e : Option (ZMod (2 * h)) ≃ {x // x ∈ K} :=
    (Equiv.sumCompl P).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl Q))
  let f : Option (ZMod (2 * h)) → V := fun u => (e u).val
  have hf : Function.Injective f := fun a b hab => e.injective (Subtype.ext hab)
  have hfK : ∀ u, f u ∈ K := fun u => (e u).2
  have hsurj : ∀ v ∈ K, ∃ u, f u = v := fun v hv => ⟨e.symm ⟨v, hv⟩, by simp [f]⟩
  have hfS : ∀ u, f u ∈ S ↔ u ∈ T0 h := by
    intro u
    by_cases hu : u ∈ T0 h
    · have : e u = (e1 ⟨u, hu⟩).val := by
        simp [e, Equiv.sumCompl_symm_apply_of_pos (p := P) hu]
      simp only [f, this, hu, iff_true]
      exact (e1 ⟨u, hu⟩).2
    · have : e u = (e2 ⟨u, hu⟩).val := by
        simp [e, Equiv.sumCompl_symm_apply_of_neg (p := P) hu]
      simp only [f, this, hu, iff_false]
      exact (e2 ⟨u, hu⟩).2
  refine ⟨(odec h).map (List.map f), ?_, by simp [odec], fun v => ?_⟩
  · have := (isDec_odec hh).map hf
    rwa [map_univ_offDiag hf hfK hsurj] at this
  · by_cases hv : v ∈ K
    · obtain ⟨u, rfl⟩ := hsurj v hv
      rw [ends_map hf, ends_odec hh]
      simp only [hfS]
    · rw [ends_map_of_not_mem (f := f) (v := v) _ (fun u hu => hv (by rw [← hu]; exact hfK u)), if_neg (fun h => hv (hS h))]

end LeanAportes.GallaiTwoDegenerate

end
