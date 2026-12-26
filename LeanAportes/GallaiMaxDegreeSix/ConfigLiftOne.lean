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

public import LeanAportes.GallaiMaxDegreeSix.ClaimTwoA

@[expose] public section

/-! # Closing with a lifted vertex, in the configuration -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma vs_sdiff_two_of {F G : Finset (Sym2 V)} {u v : V} (huv : u ≠ v) (hu : u ∈ vs F) (hv : v ∈ vs F)
    (hGF : vs G ⊆ vs F) (huG : u ∉ vs G) (hvG : v ∉ vs G) : (vs G).card + 2 ≤ (vs F).card := by
  have hsub : vs G ⊆ ((vs F).erase u).erase v := fun t ht =>
    Finset.mem_erase.mpr ⟨fun e => hvG (e ▸ ht), Finset.mem_erase.mpr ⟨fun e => huG (e ▸ ht), hGF ht⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩), Finset.card_erase_of_mem hu] at this
  have : 2 ≤ (vs F).card := by
    have := Finset.card_le_card (show ({u, v} : Finset V) ⊆ vs F by
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
    rwa [Finset.card_pair huv] at this
  omega

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

/-- Bound on the degree after removing `E`: what remains in `G1` plus the edges to `u` and to `v` not in `E`. -/
lemma deg_sdiff_le (c : Cfg F u v P Su Tv) {t : V} (ht : t ∉ P) (E : Finset (Sym2 V)) :
    deg (F \ E) t ≤ deg (G1 F u v P) t + (if s(u, t) ∈ F ∧ s(u, t) ∉ E then 1 else 0) +
      (if s(v, t) ∈ F ∧ s(v, t) ∉ E then 1 else 0) := by
  have htu : t ≠ u := fun e => ht (e ▸ c.u_mem)
  have htv : t ≠ v := fun e => ht (e ▸ c.v_mem)
  have hsub : (F \ E).filter (fun e => t ∈ e) ⊆ (G1 F u v P).filter (fun e => t ∈ e) ∪
      ((if s(u, t) ∈ F ∧ s(u, t) ∉ E then {s(u, t)} else ∅) ∪
        (if s(v, t) ∈ F ∧ s(v, t) ∉ E then {s(v, t)} else ∅)) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_sdiff] at he
    obtain ⟨⟨heF, heE⟩, hte⟩ := he
    have hP : e ∉ pedges P := fun h' => ht (mem_of_mem_pedges h' hte)
    by_cases hue : u ∈ e
    · obtain ⟨y, rfl⟩ := eq_mk_of_mem hue
      have hy : y = t := by rcases Sym2.mem_iff.mp hte with h' | h'; exacts [absurd h' htu, h'.symm]
      subst hy
      simp [heF, heE]
    · by_cases hve : v ∈ e
      · obtain ⟨y, rfl⟩ := eq_mk_of_mem hve
        have hy : y = t := by rcases Sym2.mem_iff.mp hte with h' | h'; exacts [absurd h' htv, h'.symm]
        subst hy
        simp [heF, heE]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_G1.mpr ⟨heF, hP, hue, hve⟩, hte⟩)
  have := Finset.card_le_card hsub
  refine this.trans ((Finset.card_union_le _ _).trans ?_)
  unfold deg
  have := Finset.card_union_le (if s(u, t) ∈ F ∧ s(u, t) ∉ E then {s(u, t)} else ∅)
    (if s(v, t) ∈ F ∧ s(v, t) ∉ E then {s(v, t)} else ∅)
  split_ifs at this ⊢ <;> simp at this ⊢ <;> omega

/-- `close1` in the configuration: the element `T` covers the edges at `u` and at `v` except the two lifted ones. -/
theorem close1c (c : Cfg F u v P Su Tv) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F)
    {x w y : V} (hwuv : w = u ∨ w = v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxw : s(x, w) ∈ F) (hwy : s(w, y) ∈ F) (hxwT : s(x, w) ∉ Ed k T) (hwyT : s(w, y) ∉ Ed k T) (hxy : x ≠ y)
    (hxyF : s(x, y) ∈ F → s(x, y) ∈ Ed k T) (hwT : w ∈ T)
    (hEu : ∀ f ∈ F, u ∈ f → f ∈ Ed k T ∨ f = s(x, w) ∨ f = s(w, y))
    (hEv : ∀ f ∈ F, v ∈ f → f ∈ Ed k T ∨ f = s(x, w) ∨ f = s(w, y))
    (hdeg : s(x, y) ∈ F ∨ deg (F \ (Ed k T).toFinset) x < 6 ∨ deg (F \ (Ed k T).toFinset) y < 6) : False := by
  set E := (Ed k T).toFinset with hE
  have hxwE : s(x, w) ∉ E := fun h' => hxwT (List.mem_toFinset.mp h')
  have hwyE : s(w, y) ∉ E := fun h' => hwyT (List.mem_toFinset.mp h')
  have hxyR : s(x, y) ∈ F → s(x, y) ∈ E := fun h' => List.mem_toFinset.mpr (hxyF h')
  have hwx : w ≠ x := by rcases hwuv with rfl | rfl <;> [exact Ne.symm hxu; exact Ne.symm hxv]
  have hwy' : w ≠ y := by rcases hwuv with rfl | rfl <;> [exact Ne.symm hyu; exact Ne.symm hyv]
  -- a vertex whose edges are in `E` or are the lifted ones, and that is neither `x` nor `y`, leaves `G2`
  have out : ∀ t, t ≠ x → t ≠ y → (∀ f ∈ F, t ∈ f → f ∈ Ed k T ∨ f = s(x, w) ∨ f = s(w, y)) →
      t ∉ vs (liftE F E x w y) := by
    intro t htx hty hEt h'
    obtain ⟨f, hf, htf⟩ := mem_vs.mp h'
    rcases mem_liftE.mp hf with rfl | ⟨h1, h2, hfF, hfE⟩
    · rcases Sym2.mem_iff.mp htf with rfl | rfl
      exacts [htx rfl, hty rfl]
    · rcases hEt f hfF htf with h'' | h'' | h''
      exacts [hfE (List.mem_toFinset.mpr h''), h2 h'', h1 h'']
  have hun := out u (Ne.symm hxu) (Ne.symm hyu) hEu
  have hvn := out v (Ne.symm hxv) (Ne.symm hyv) hEv
  have hwn : w ∉ vs (liftE F E x w y) := by rcases hwuv with rfl | rfl; exacts [hun, hvn]
  refine c.h.close1 hT hTF hxw hwy hxwT hwyT hxy hxyF hwT hwn ?_ ?_
  · refine ok6_of c.h.ok (loopless_liftE c.h.ok.1 hxy) (deg_liftE_le hxw hwy hxwE hwyE hxy hxyR)
      fun a b hab habF => ?_
    rcases mem_liftE.mp hab with e | ⟨-, -, hF', -⟩
    · rcases hdeg with h' | h' | h'
      · exact absurd (e ▸ h') habF
      · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [deg_liftE_of_ne hxw hwy hxwE hwyE hxy hxyR (Ne.symm hwx)]; exact h'
        · right; rw [deg_liftE_of_ne hxw hwy hxwE hwyE hxy hxyR (Ne.symm hwx)]; exact h'
      · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [deg_liftE_of_ne hxw hwy hxwE hwyE hxy hxyR (Ne.symm hwy')]; exact h'
        · left; rw [deg_liftE_of_ne hxw hwy hxwE hwyE hxy hxyR (Ne.symm hwy')]; exact h'
    · exact absurd hF' habF
  · exact vs_sdiff_two_of c.huv c.u_vs c.v_vs (vs_liftE_sub hxw hwy) hun hvn

end Cfg

end LeanAportes.GallaiTwoDegenerate
