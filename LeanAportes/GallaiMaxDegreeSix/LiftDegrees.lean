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

public import LeanAportes.GallaiMaxDegreeSix.LemmaThreeOneTools

@[expose] public section

/-! # Degrees when lifting a vertex, the class `Ok6` and closing without lifting -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

section lift

variable {F E : Finset (Sym2 V)} {x w y : V}

lemma deg_liftE_eq (hxw : s(x, w) ∈ F) (hwy : s(w, y) ∈ F) (hxwE : s(x, w) ∉ E) (hwyE : s(w, y) ∉ E)
    (hxy : x ≠ y) (hxyR : s(x, y) ∈ F → s(x, y) ∈ E) (t : V) :
    deg (liftE F E x w y) t + (if t ∈ s(x, w) then 1 else 0) + (if t ∈ s(w, y) then 1 else 0) =
      deg (F \ E) t + (if t ∈ s(x, y) then 1 else 0) := by
  have hne : s(w, y) ≠ s(x, w) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact hxy (h1.symm.trans h2.symm)
    · exact hxy h2.symm
  have h1 : s(x, w) ∈ F \ E := Finset.mem_sdiff.mpr ⟨hxw, hxwE⟩
  have h2 : s(w, y) ∈ (F \ E).erase s(x, w) := Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hwy, hwyE⟩⟩
  have h3 : s(x, y) ∉ ((F \ E).erase s(x, w)).erase s(w, y) := fun hm => by
    have := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    exact this.2 (hxyR this.1)
  have e1 := deg_insert_of_notMem h3 t
  have e2 := deg_erase_add h2 t
  have e3 := deg_erase_add h1 t
  unfold liftE
  omega

lemma deg_liftE_of_ne (hxw : s(x, w) ∈ F) (hwy : s(w, y) ∈ F) (hxwE : s(x, w) ∉ E) (hwyE : s(w, y) ∉ E)
    (hxy : x ≠ y) (hxyR : s(x, y) ∈ F → s(x, y) ∈ E) {t : V} (ht : t ≠ w) :
    deg (liftE F E x w y) t = deg (F \ E) t := by
  have := deg_liftE_eq hxw hwy hxwE hwyE hxy hxyR t
  by_cases htx : t = x
  · subst htx; simp [Sym2.mem_iff, ht, hxy] at this; omega
  by_cases hty : t = y
  · subst hty; simp [Sym2.mem_iff, ht, Ne.symm hxy] at this; omega
  · simp [Sym2.mem_iff, ht, htx, hty] at this; omega

lemma deg_liftE_w (hxw : s(x, w) ∈ F) (hwy : s(w, y) ∈ F) (hxwE : s(x, w) ∉ E) (hwyE : s(w, y) ∉ E)
    (hxy : x ≠ y) (hxyR : s(x, y) ∈ F → s(x, y) ∈ E) (hwx : w ≠ x) (hwy' : w ≠ y) :
    deg (liftE F E x w y) w + 2 = deg (F \ E) w := by
  have := deg_liftE_eq hxw hwy hxwE hwyE hxy hxyR w
  simp [Sym2.mem_iff, hwx, hwy'] at this; omega

lemma deg_liftE_le (hxw : s(x, w) ∈ F) (hwy : s(w, y) ∈ F) (hxwE : s(x, w) ∉ E) (hwyE : s(w, y) ∉ E)
    (hxy : x ≠ y) (hxyR : s(x, y) ∈ F → s(x, y) ∈ E) (t : V) : deg (liftE F E x w y) t ≤ deg F t := by
  have h1 := deg_liftE_eq hxw hwy hxwE hwyE hxy hxyR t
  have h2 := deg_mono (Finset.sdiff_subset : F \ E ⊆ F) t
  by_cases htw : t = w
  · subst htw
    simp only [Sym2.mem_mk_right, Sym2.mem_mk_left, if_true] at h1
    split_ifs at h1 <;> omega
  · rw [deg_liftE_of_ne hxw hwy hxwE hwyE hxy hxyR htw]; exact h2

lemma vs_liftE_sub (hxw : s(x, w) ∈ F) (hwy : s(w, y) ∈ F) : vs (liftE F E x w y) ⊆ vs F := by
  intro t ht
  obtain ⟨f, hf, htf⟩ := mem_vs.mp ht
  rcases mem_liftE.mp hf with rfl | ⟨-, -, hfF, -⟩
  · rcases Sym2.mem_iff.mp htf with rfl | rfl
    · exact mem_vs.mpr ⟨_, hxw, Sym2.mem_mk_left _ _⟩
    · exact mem_vs.mpr ⟨_, hwy, Sym2.mem_mk_right _ _⟩
  · exact mem_vs.mpr ⟨f, hfF, htf⟩

lemma loopless_liftE (hF : Loopless F) (hxy : x ≠ y) : Loopless (liftE F E x w y) := by
  intro f hf
  rcases mem_liftE.mp hf with rfl | ⟨-, -, hfF, -⟩
  · simpa using hxy
  · exact hF f hfF

end lift

/-- A graph with degrees bounded by those of `F` and whose new edges touch a vertex of degree less than 6 is in
the class. -/
theorem ok6_of {F G : Finset (Sym2 V)} (hF : Ok6 F) (hll : Loopless G) (hdeg : ∀ t, deg G t ≤ deg F t)
    (hnew : ∀ a b, s(a, b) ∈ G → s(a, b) ∉ F → deg G a < 6 ∨ deg G b < 6) : Ok6 G := by
  refine ⟨hll, fun t => (hdeg t).trans (hF.2.1 t), fun a b hab ha hb => ?_⟩
  by_cases hF' : s(a, b) ∈ F
  · have := hdeg a; have := hdeg b; have := hF.2.1 a; have := hF.2.1 b
    exact hF.2.2 a b hF' (by omega) (by omega)
  · rcases hnew a b hab hF' with h' | h' <;> omega

lemma vs_sdiff_two {F H : Finset (Sym2 V)} {u v : V} (huv : u ≠ v) (hu : u ∈ vs F) (hv : v ∈ vs F)
    (hHu : ∀ f ∈ F, u ∈ f → f ∈ H) (hHv : ∀ f ∈ F, v ∈ f → f ∈ H) : (vs (F \ H)).card + 2 ≤ (vs F).card := by
  have hsub : vs (F \ H) ⊆ ((vs F).erase u).erase v := by
    intro t ht
    obtain ⟨f, hf, htf⟩ := mem_vs.mp ht
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    refine Finset.mem_erase.mpr ⟨fun e => hfH (hHv f hfF (e ▸ htf)),
      Finset.mem_erase.mpr ⟨fun e => hfH (hHu f hfF (e ▸ htf)), mem_vs.mpr ⟨f, hfF, htf⟩⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩), Finset.card_erase_of_mem hu] at this
  have : 2 ≤ (vs F).card := by
    have := Finset.card_le_card (show ({u, v} : Finset V) ⊆ vs F by
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
    rwa [Finset.card_pair huv] at this
  omega

namespace MinCE6

variable {F : Finset (Sym2 V)}

/-- If all the edges at `u` and at `v` are in the element `T`, there is no counterexample. -/
theorem close0 (h : MinCE6 F) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F) {u v : V}
    (huv : u ≠ v) (hu : u ∈ vs F) (hv : v ∈ vs F) (hEu : ∀ f ∈ F, u ∈ f → f ∈ Ed k T)
    (hEv : ∀ f ∈ F, v ∈ f → f ∈ Ed k T) : False := by
  have hiso := vs_sdiff_two (H := (Ed k T).toFinset) huv hu hv (fun f hf hu' => List.mem_toFinset.mpr (hEu f hf hu'))
    (fun f hf hv' => List.mem_toFinset.mpr (hEv f hf hv'))
  cases k
  · have hP : IsP T := hT
    obtain ⟨f0, hf0⟩ := OkT.edge (k := false) hT
    exact h.no_red (fun f hf => hTF f (List.mem_toFinset.mp hf)) (IsDec.single hP)
      ⟨f0, List.mem_toFinset.mpr hf0⟩ (by simp only [List.length_singleton]; omega)
  · obtain ⟨hn, h3, h4⟩ := hT
    exact h.no_red_cyc hn h3 h4 hTF (by simp only [Ed_true] at hiso; omega)

end MinCE6

end LeanAportes.GallaiTwoDegenerate
