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

public import LeanAportes.GallaiMaxDegreeSix.AuxEdgeComponent

@[expose] public section

/-! # Closing with a lifted vertex (Lemma 2.6 with `|S| ≤ 1`, in the minimal counterexample)

`liftE F E x w y`: `F` without the edges of `E`, with the path `x w y` replaced by the auxiliary edge `xy`. If the
element `T` (path or short cycle) goes through `w`, `w` has only the edges `xw` and `wy` in `F − E(T)`, the lifted
graph is in the class and leaves out at least two vertices of `F`, the minimal counterexample is impossible. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

def liftE (F E : Finset (Sym2 V)) (x w y : V) : Finset (Sym2 V) :=
  insert s(x, y) (((F \ E).erase s(x, w)).erase s(w, y))

lemma mem_liftE {F E : Finset (Sym2 V)} {x w y : V} {f : Sym2 V} :
    f ∈ liftE F E x w y ↔ f = s(x, y) ∨ (f ≠ s(w, y) ∧ f ≠ s(x, w) ∧ f ∈ F ∧ f ∉ E) := by
  simp [liftE, and_assoc]

lemma liftE_card_lt {F E : Finset (Sym2 V)} {x w y : V} (hxw : s(x, w) ∈ F) (hwy : s(w, y) ∈ F)
    (hxwE : s(x, w) ∉ E) (hwyE : s(w, y) ∉ E) (hxy : x ≠ y) : (liftE F E x w y).card < F.card := by
  have hne : s(w, y) ≠ s(x, w) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact hxy (h1.symm.trans h2.symm)
    · exact hxy h2.symm
  have h1 : s(x, w) ∈ F \ E := Finset.mem_sdiff.mpr ⟨hxw, hxwE⟩
  have h2 : s(w, y) ∈ (F \ E).erase s(x, w) := Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hwy, hwyE⟩⟩
  calc (liftE F E x w y).card ≤ (((F \ E).erase s(x, w)).erase s(w, y)).card + 1 := Finset.card_insert_le _ _
    _ = (F \ E).card - 1 - 1 + 1 := by rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
    _ < (F \ E).card := by have := Finset.card_pos.mpr ⟨_, h1⟩; have := Finset.card_pos.mpr ⟨_, h2⟩
                           have := Finset.card_erase_of_mem h1; omega
    _ ≤ F.card := Finset.card_le_card Finset.sdiff_subset

lemma OkT.edge {k : Bool} {T : List V} (hT : OkT k T) : ∃ f, f ∈ Ed k T := by
  cases k
  · obtain ⟨hn, hl⟩ := hT
    match T, hl with
    | a :: b :: R, _ => exact ⟨s(a, b), by simp [Ed_false]⟩
  · obtain ⟨hn, h3, -⟩ := hT
    match T, h3 with
    | a :: b :: R, _ => exact ⟨s(a, b), by simp [Ed_true, cyc_cons]⟩

/-- The decomposition of the core: the element and the lifted component. -/
theorem core1 {k : Bool} {T : List V} (hT : OkT k T) {C : Finset (Sym2 V)} {x y w : V} (hC : Good C ∨ Kg C)
    (hxyC : s(x, y) ∈ C) (hxy : x ≠ y) (hwC : w ∉ vs C) (hwT : w ∈ T)
    (hdisj : ∀ f ∈ Ed k T, f ∉ sub1 C x y w) :
    ∃ D, IsDec ((Ed k T).toFinset ∪ sub1 C x y w) D ∧ 2 * D.length ≤ 2 + (vs C).card := by
  cases k
  · have hT' : IsP T := hT
    have hwH : w ∈ vs (pedges T).toFinset := (IsDec.single hT').vmem (List.mem_singleton_self _) hwT
    obtain ⟨D, hD, hl⟩ := absorb1_6 (IsDec.single hT') hC hxyC hxy hwC hwH
      (Finset.disjoint_left.mpr fun f hf hfS => hdisj f (List.mem_toFinset.mp hf) hfS)
    exact ⟨D, hD, by simpa using hl⟩
  · exact absorbT_6 hT.1 hT.2.1 hT.2.2 hC hxyC hxy hwC hwT hdisj

namespace MinCE6

variable {F : Finset (Sym2 V)}

theorem close1 (h : MinCE6 F) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F) {x w y : V}
    (hxw : s(x, w) ∈ F) (hwy : s(w, y) ∈ F) (hxwT : s(x, w) ∉ Ed k T) (hwyT : s(w, y) ∉ Ed k T) (hxy : x ≠ y)
    (hxyF : s(x, y) ∈ F → s(x, y) ∈ Ed k T) (hwT : w ∈ T)
    (hw : w ∉ vs (liftE F (Ed k T).toFinset x w y)) (hok : Ok6 (liftE F (Ed k T).toFinset x w y))
    (hiso : (vs (liftE F (Ed k T).toFinset x w y)).card + 2 ≤ (vs F).card) : False := by
  set E := (Ed k T).toFinset with hE
  set G := liftE F E x w y with hG
  have hxwE : s(x, w) ∉ E := fun h' => hxwT (List.mem_toFinset.mp h')
  have hwyE : s(w, y) ∉ E := fun h' => hwyT (List.mem_toFinset.mp h')
  have hxyG : s(x, y) ∈ G := mem_liftE.mpr (Or.inl rfl)
  set C := cc G x with hCdef
  have hCG : C ⊆ G := comp_subset _ _
  have hxyC : s(x, y) ∈ C := edge_mem_comp hxyG (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl
  have hwC : w ∉ vs C := fun h' => hw (vs_mono hCG h')
  have hlt : C.card < F.card :=
    lt_of_le_of_lt (Finset.card_le_card hCG) (liftE_card_lt hxw hwy hxwE hwyE hxy)
  have hCg := h.ih C hlt (hok.mono hCG) (conn_cc _ _)
  -- the subdivided component is in `F − E`
  have hS : ∀ f ∈ sub1 C x y w, f ∈ F ∧ f ∉ E := by
    intro f hf
    simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with ⟨hne, hfC⟩ | rfl | rfl
    · rcases mem_liftE.mp (hCG hfC) with rfl | ⟨-, -, hfF, hfE⟩
      · exact absurd rfl hne
      · exact ⟨hfF, hfE⟩
    · exact ⟨hxw, hxwE⟩
    · exact ⟨hwy, hwyE⟩
  obtain ⟨D, hD, hl⟩ := core1 hT hCg hxyC hxy hwC hwT
    (fun f hf hfS => (hS f hfS).2 (List.mem_toFinset.mpr hf))
  have hHF : E ∪ sub1 C x y w ⊆ F :=
    Finset.union_subset (fun f hf => hTF f (List.mem_toFinset.mp hf)) fun f hf => (hS f hf).1
  have hne : (E ∪ sub1 C x y w).Nonempty := ⟨s(x, w), Finset.mem_union_right _ (by simp [sub1])⟩
  refine h.no_red hHF hD hne ?_
  -- `F − E(H)` falls within `G − E(C)`
  have hout : F \ (E ∪ sub1 C x y w) ⊆ G \ C := by
    intro f hf
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    have hfE : f ∉ E := fun h' => hfH (Finset.mem_union_left _ h')
    have hfS : f ∉ sub1 C x y w := fun h' => hfH (Finset.mem_union_right _ h')
    have h1 : f ≠ s(x, w) := fun h' => hfS (by rw [h']; simp [sub1])
    have h2 : f ≠ s(w, y) := fun h' => hfS (by rw [h']; simp [sub1])
    have hfG : f ∈ G := mem_liftE.mpr (Or.inr ⟨h2, h1, hfF, hfE⟩)
    refine Finset.mem_sdiff.mpr ⟨hfG, fun hfC => ?_⟩
    by_cases hfxy : f = s(x, y)
    · subst hfxy; exact hfE (List.mem_toFinset.mpr (hxyF hfF))
    · exact hfS (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfxy, hfC⟩))
  have h1 := Finset.card_le_card (vs_mono hout)
  have h2 : (vs G).card = (vs C).card + (vs (G \ C)).card := vs_split G x
  omega

end MinCE6

end LeanAportes.GallaiTwoDegenerate
