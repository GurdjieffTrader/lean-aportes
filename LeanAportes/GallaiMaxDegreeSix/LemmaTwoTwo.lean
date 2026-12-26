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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoTwoStatement

@[expose] public section

/-! # Lemma 2.2 of Chu, Fan and Liu

Two cycles with no common edges that meet and share at most five vertices, one of them with a vertex `u` that the
other does not have, decompose into two paths, except when the other cycle has five vertices and all five are in
the first one (the exceptional configuration of Lemma 2.1, with `u` split). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

local notation "fs" => Sym2.map (some : V → Option V)

/-- Two paths that decompose the edges of two cycles. -/
def Two2c (c₁ c₂ : List V) : Prop := ∃ P₁ P₂, IsDec (cyc c₁ ++ cyc c₂).toFinset [P₁, P₂]

/-- The exception of Lemma 2.2, in the weak form that is used. -/
def Exc2 (R c : List V) : Prop := c.length = 5 ∧ 5 ≤ (R.filter (· ∈ c)).length

lemma cyc_map_some (c : List V) : cyc (c.map some) = (cyc c).map fs := by
  rcases c with _ | ⟨z, M⟩
  · rfl
  · rw [List.map_cons, cyc_cons, cyc_cons, ← pedges_map_some]; simp

lemma perm_of_isDec2 {L : List (Sym2 V)} (hL : L.Nodup) {P₁ P₂ : List V} (h : IsDec L.toFinset [P₁, P₂]) :
    (pedges P₁ ++ pedges P₂).Perm L := by
  have hn := h.2.1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hn
  refine (List.perm_ext_iff_of_nodup hn hL).mpr fun e => ?_
  have := h.2.2 e
  simpa using this

lemma count_filter_map_some (R c : List V) :
    ((R.map some).filter (· ∈ c.map some)).length = (R.filter (· ∈ c)).length := by
  rw [List.filter_map, List.length_map]
  congr 2; funext x; simp

theorem lemma22 {u : V} {R c : List V} (hR : (u :: R).Nodup) (hR2 : 2 ≤ R.length) (hc : c.Nodup)
    (hc3 : 3 ≤ c.length) (hu : u ∉ c) (hE : (cyc (u :: R) ++ cyc c).Nodup) (hmeet : ∃ v ∈ R, v ∈ c)
    (hB : (R.filter (· ∈ c)).length ≤ 5) : Two2c (u :: R) c ∨ Exc2 R c := by
  obtain ⟨R0, rk, rfl⟩ : ∃ R0 rk, R = R0 ++ [rk] := by
    rcases R.eq_nil_or_concat with h | ⟨L, b, h⟩
    · subst h; simp at hR2
    · exact ⟨L, b, by simpa using h⟩
  have hurk : u ≠ rk := fun h => by subst h; simp at hR
  set Lp := pedges (u :: (R0 ++ [rk])) with hLp
  have hcy : cyc (u :: (R0 ++ [rk])) = Lp ++ [s(rk, u)] := by
    rw [show u :: (R0 ++ [rk]) = u :: R0 ++ [rk] by simp, cyc_snoc]; simp [hLp]
  rw [hcy] at hE
  set P' : List (Option V) := (u :: (R0 ++ [rk])).map some ++ [none] with hP'
  have hpe : pedges P' = Lp.map fs ++ [s(some rk, none)] := by
    rw [hP', show (u :: (R0 ++ [rk])).map some ++ [none] = (u :: R0).map some ++ [some rk, none] by simp,
      pedges_snoc2, show (u :: R0).map some ++ [some rk] = (u :: (R0 ++ [rk])).map some by simp, pedges_map_some]
  have hP'nd : P'.Nodup := by
    rw [hP']
    refine List.nodup_append.mpr ⟨hR.map (Option.some_injective _), by simp, ?_⟩
    intro a ha b hb hab; simp at hb; subst hb; subst hab; simp at ha
  have hc'nd : (c.map some).Nodup := hc.map (Option.some_injective _)
  have hLL : (Lp ++ cyc c).Nodup := by
    refine (List.nodup_append.mpr ⟨?_, ?_, ?_⟩)
    · exact (List.nodup_append.mp (List.nodup_append.mp hE).1).1
    · exact (List.nodup_append.mp hE).2.1
    · intro a ha b hb hab
      exact (List.nodup_append.mp hE).2.2 a (by simp [ha]) b hb hab
  have hpermE : (pedges P' ++ cyc (c.map some)).Perm ((Lp ++ cyc c).map fs ++ [s(some rk, none)]) := by
    rw [hpe, cyc_map_some, List.map_append]
    rw [List.perm_iff_count]; intro e; simp only [List.count_append]; omega
  have hE' : (pedges P' ++ cyc (c.map some)).Nodup := by
    refine hpermE.nodup_iff.mpr (List.nodup_append.mpr ⟨hLL.map sym2_map_some_inj, by simp, ?_⟩)
    intro a ha b hb hab
    simp at hb; subst hb; subst hab
    obtain ⟨e', -, he⟩ := List.mem_map.mp ha
    exact none_not_mem_map_some e' (he ▸ Sym2.mem_mk_right _ _)
  have hfl : (P'.filter (· ∈ c.map some)).length = ((R0 ++ [rk]).filter (· ∈ c)).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, hP', List.countP_append,
      List.countP_map, List.countP_cons]
    have h1 : ((fun x => decide (x ∈ c.map some)) ∘ some) = fun x => decide (x ∈ c) := by
      funext x; simp
    rw [h1]
    simp [hu]
  obtain ⟨v, hvR, hvc⟩ := hmeet
  rcases lemma21 _ P' (c.map some) rfl hP'nd hc'nd (by simpa using hc3) hE'
      ⟨some v, by rw [hP']; exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hvR)), by simp [hvc]⟩ (by convert hfl.trans_le hB) with ⟨P₁, P₂, hD⟩ | hX
  · left
    have hperm := (perm_of_isDec2 hE' hD).trans hpermE
    have hlen : (u :: (R0 ++ [rk])) ≠ [] := by simp
    have hpd := path_deg hR hlen
    have hh : ∀ w, (if (u :: (R0 ++ [rk])).head? = some w then 1 else 0) = if u = w then 1 else 0 := by
      intro w; simp
    have hg : (u :: (R0 ++ [rk])).getLast? = some rk := by
      rw [← List.cons_append, List.getLast?_append]; simp
    have hl : ∀ w, (if (u :: (R0 ++ [rk])).getLast? = some w then 1 else 0) = if rk = w then 1 else 0 := by
      intro w; rw [hg]; simp
    have hs : ∀ w : V, dg [s(some rk, (none : Option V))] (some w) = if w = rk then 1 else 0 := by
      intro w; rw [dg_single (by simp)]; simp
    have hD1 : dg ((Lp ++ cyc c).map fs ++ [s(some rk, none)]) (some u) = 1 := by
      rw [dg_append, dg_map_some, dg_append, cyc_deg hc hc3, if_neg hu, hs, if_neg hurk]
      have := hpd u
      rw [← hLp] at this
      rw [hh, hl, if_pos rfl, if_neg (Ne.symm hurk), if_pos (List.mem_cons_self ..)] at this
      omega
    have hev : ∀ w : V, w ≠ u → Even (dg ((Lp ++ cyc c).map fs ++ [s(some rk, none)]) (some w)) := by
      intro w hw
      rw [dg_append, dg_map_some, dg_append, cyc_deg hc hc3, hs]
      have := hpd w
      rw [← hLp] at this
      rw [hh, hl, if_neg (Ne.symm hw)] at this
      by_cases h1 : w = rk
      · subst h1
        rw [if_pos rfl, if_pos (by simp)] at this
        rw [if_pos rfl]
        split_ifs <;> exact Nat.even_iff.mpr (by omega)
      · rw [if_neg (Ne.symm h1)] at this
        rw [if_neg h1]
        split_ifs at this ⊢ <;> exact Nat.even_iff.mpr (by omega)
    obtain ⟨Q₁, Q₂, hQ1, hQ2, hQ⟩ := split_lift (L := Lp ++ cyc c) (hD.1 P₁ (by simp)) (hD.1 P₂ (by simp))
      hperm hD1 hev
    refine ⟨Q₁, Q₂, ?_⟩
    rw [hcy]
    refine isDec2_of_perm hE hQ1 hQ2 (hQ.trans ?_)
    rw [List.perm_iff_count]; intro e; simp only [List.count_append]; omega
  · right
    obtain ⟨h5, A, B, p1, p2, p3, p4, p5, hPe, hcp⟩ := hX
    refine ⟨by simpa using h5, ?_⟩
    have hnd5 : [p1, p2, p3, p4, p5].Nodup := by
      have := hP'nd; rw [hPe] at this
      exact nodup_of_count_le this fun x => by cnt
    have hnd' : [p1, p4, p2, p5, p3].Nodup := nodup_of_count_le hnd5 fun y => by cnt
    have hcd : ∀ x ∈ [p1, p2, p3, p4, p5], x ∈ c.map some := by
      intro x hx
      have h2 : dg (cyc [p1, p4, p2, p5, p3]) x = 2 := by
        rw [cyc_deg hnd' (by simp)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rw [if_pos (by tauto)]
      rw [← dg_perm hcp, cyc_deg hc'nd (by simpa using hc3)] at h2
      by_contra hn; rw [if_neg hn] at h2; omega
    have h6 := six_le hnd5 (P := P') (c := c.map some) (fun x hx => ⟨by
      rw [hPe]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp, hcd x hx⟩)
    exact le_trans h6 (le_of_eq (by convert hfl))

end LeanAportes.GallaiTwoDegenerate
