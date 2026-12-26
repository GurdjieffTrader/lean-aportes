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

public import LeanAportes.GallaiMaxDegreeSix.TouchingElement

@[expose] public section

/-! # Lemma 2.6, Case 3: a K₅ (with no auxiliary edge, or with one and a vertex that the element does not meet) -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

theorem k5_localT {k : Bool} {a b c d e : V} (h5 : D5 a b c d e) {T : List V} (hT : OkT k T)
    (ht : ∃ x ∈ T, x ∈ [a, b, c, d, e]) (hdis : ∀ f ∈ Ed k T, f ∉ k5 a b c d e) :
    ∃ Qs : List (List V), Qs.length = 3 ∧ (∀ q ∈ Qs, IsP q) ∧
      (Qs.flatMap pedges).Perm (Ed k T ++ (cyc [a, c, e, b, d] ++ cyc [a, b, c, d, e])) := by
  set c₂ : List V := [a, c, e, b, d] with hc₂
  set c₁ : List V := [a, b, c, d, e] with hc₁
  obtain ⟨hnd, -⟩ := k5_split h5
  have hn2 : c₂.Nodup := h5.nodup2
  have hn1 : c₁.Nodup := h5.nodup
  have hk : ∀ f, f ∈ k5 a b c d e ↔ f ∈ cyc c₂ ∨ f ∈ cyc c₁ := fun f => mem_k5_cyc h5
  have hd12 : ∀ f ∈ cyc c₂, f ∉ cyc c₁ := fun f h1 h2 => (List.nodup_append.mp hnd).2.2 f h1 f h2 rfl
  have hp2 : ∀ f ∈ Ed k T, f ∉ cyc c₂ := fun f hf h => hdis f hf ((hk f).mpr (Or.inl h))
  have hp1 : ∀ f ∈ Ed k T, f ∉ cyc c₁ := fun f hf h => hdis f hf ((hk f).mpr (Or.inr h))
  have hE : (Ed k T ++ cyc c₂).Nodup :=
    List.nodup_append.mpr ⟨Ed_nodup hT, (List.nodup_append.mp hnd).1, fun x hx y hy hxy => by
      subst hxy; exact hp2 x hx hy⟩
  have hpair1 : ∀ x ∈ c₁, ∀ y ∈ c₁, x ≠ y → s(x, y) ∈ cyc c₂ ∨ s(x, y) ∈ cyc c₁ :=
    fun x hx y hy hxy => (hk _).mp (k5_pairs hx hy hxy)
  have hpair2 : ∀ x ∈ c₂, ∀ y ∈ c₂, x ≠ y → s(x, y) ∈ cyc c₁ ∨ s(x, y) ∈ cyc c₂ :=
    fun x hx y hy hxy => ((hk _).mp (k5_pairs (mem_five_iff.mp hx) (mem_five_iff.mp hy) hxy)).symm
  obtain ⟨x, hxp, hxc⟩ := ht
  obtain ⟨P₁, P₂, h1, h2, hL⟩ := step1 hT hn2 (by simp [hc₂]) hE ⟨x, hxp, mem_five_iff.mpr hxc⟩ (by
    intro hk0; subst hk0
    refine ⟨by simpa [hc₂] using length_filter_le (c := c₂) hT.1, fun hx => ?_⟩
    have := exc_four hT.1 hx hpair2 hp2
    have h0 : (pedges T).filter (· ∈ cyc c₁) = [] := List.filter_eq_nil_iff.mpr fun f hf => by simpa using hp1 f hf
    rw [h0] at this; simp at this)
  obtain ⟨Q₁, Q₂, Q₃, hQ⟩ := step2 (M := cyc c₂) hE h1 h2 hL hn2
    (by simp [hc₂]) (fun f hf => List.mem_append_right _ hf)
    (fun f hf => by
      induction f using Sym2.ind with
      | h y z => exact ⟨y, Sym2.mem_mk_left _ _, mem_five_iff.mp (mem_of_mem_cyc hf (Sym2.mem_mk_left _ _))⟩)
    hn1 (by simp [hc₁])
    (fun f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · exact hp1 f hf
      · exact hd12 f hf)
    hpair1
    (le_trans (four_le_of_nodup (hE.filter _) (M := cyc c₂) fun f hf => by simpa using (List.mem_filter.mp hf).2)
      (by simp [hc₂, cyc_cons]))
  have hLc : (Ed k T ++ cyc c₂ ++ cyc c₁).Nodup :=
    List.nodup_append.mpr ⟨hE, cyc_nodup hn1 (by simp [hc₁]), fun f hf g hg hfg => by
      subst hfg
      rcases List.mem_append.mp hf with hf | hf
      · exact hp1 f hf hg
      · exact hd12 f hf hg⟩
  refine ⟨[Q₁, Q₂, Q₃], rfl, hQ.1, ?_⟩
  rw [← List.append_assoc]; exact perm_of_isDec hLc hQ

lemma k5a_split {a b c d e w : V} (h5 : D5 a b c d e) (hw : w ∉ [a, b, c, d, e]) :
    (cyc [a, w, b, c, d, e] ++ cyc [a, c, e, b, d]).Nodup ∧
    (cyc [a, w, b, c, d, e] ++ cyc [a, c, e, b, d]).toFinset = sub1 (k5 a b c d e) a b w := by
  have h1 := h5.uv; have h2 := h5.ux; have h3 := h5.uy; have h4 := h5.uz; have h6 := h5.vx
  have h7 := h5.vy; have h8 := h5.vz; have h9 := h5.xy; have h10 := h5.xz; have h11 := h5.yz
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨wa, wb, wc, wd, we⟩ := hw
  constructor
  · simp only [cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single, List.append_nil]
    simp [Sym2.eq_iff, *, Ne.symm]
  · ext f
    simp only [sub1, k5, cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
      List.append_nil, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_iff, *, Ne.symm]
    · rintro (⟨hne, (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)⟩ | rfl | rfl) <;>
        simp_all [Sym2.eq_iff]

/-- Case A: a K₅ with the edge `ab` subdivided by `w`; the element misses some vertex of the 6-cycle. -/
theorem k5_auxA {k : Bool} {a b c d e w : V} (h5 : D5 a b c d e) (hw : w ∉ [a, b, c, d, e]) {T : List V}
    (hT : OkT k T) (ht : ∃ x ∈ T, x ∈ [a, w, b, c, d, e]) (hdis : ∀ f ∈ Ed k T, f ∉ sub1 (k5 a b c d e) a b w)
    (hmiss : k = false → ∃ z ∈ [a, w, b, c, d, e], z ∉ T) :
    ∃ Qs : List (List V), Qs.length = 3 ∧ (∀ q ∈ Qs, IsP q) ∧
      (Qs.flatMap pedges).Perm (Ed k T ++ (cyc [a, w, b, c, d, e] ++ cyc [a, c, e, b, d])) := by
  set c₂ : List V := [a, w, b, c, d, e] with hc₂
  set c₁ : List V := [a, c, e, b, d] with hc₁
  obtain ⟨hnd, heq⟩ := k5a_split h5 hw
  have h1 := h5.uv; have h2 := h5.ux; have h3 := h5.uy; have h4 := h5.uz; have h6 := h5.vx
  have h7 := h5.vy; have h8 := h5.vz; have h9 := h5.xy; have h10 := h5.xz; have h11 := h5.yz
  have hw' := hw
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw'
  obtain ⟨wa, wb, wc, wd, we⟩ := hw'
  have hn2 : c₂.Nodup := by simp [hc₂, *, Ne.symm]
  have hn1 : c₁.Nodup := h5.nodup2
  have hH : ∀ f, f ∈ sub1 (k5 a b c d e) a b w ↔ f ∈ cyc c₂ ∨ f ∈ cyc c₁ := fun f => by
    rw [← heq, List.mem_toFinset, List.mem_append]
  have hd12 : ∀ f ∈ cyc c₂, f ∉ cyc c₁ := fun f h1 h2 => (List.nodup_append.mp hnd).2.2 f h1 f h2 rfl
  have hp2 : ∀ f ∈ Ed k T, f ∉ cyc c₂ := fun f hf h => hdis f hf ((hH f).mpr (Or.inl h))
  have hp1 : ∀ f ∈ Ed k T, f ∉ cyc c₁ := fun f hf h => hdis f hf ((hH f).mpr (Or.inr h))
  have hE : (Ed k T ++ cyc c₂).Nodup :=
    List.nodup_append.mpr ⟨Ed_nodup hT, (List.nodup_append.mp hnd).1, fun x hx y hy hxy => by
      subst hxy; exact hp2 x hx hy⟩
  have hpair1 : ∀ x ∈ c₁, ∀ y ∈ c₁, x ≠ y → s(x, y) ∈ cyc c₂ ++ [s(a, b)] ∨ s(x, y) ∈ cyc c₁ := by
    intro x hx y hy hxy
    have hk := (mem_k5_cyc h5).mp (k5_pairs (mem_five_iff.mp hx) (mem_five_iff.mp hy) hxy)
    rcases hk with hk | hk
    · exact Or.inr hk
    · left
      simp only [hc₂, cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
        List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
      tauto
  obtain ⟨x, hxp, hxc⟩ := ht
  obtain ⟨P₁, P₂, hP1, hP2, hL⟩ := step1 hT hn2 (by simp [hc₂]) hE ⟨x, hxp, hxc⟩ (by
    intro hk0
    obtain ⟨z, hz, hzT⟩ := hmiss hk0
    subst hk0
    refine ⟨?_, fun hx => by have := hx.1; simp [hc₂] at this⟩
    have key := length_le_of_subset (hT.1.filter (fun y => decide (y ∈ c₂))) (m := c₂.erase z) (fun y hy => by
      obtain ⟨hyT, hyc⟩ := List.mem_filter.mp hy
      have hyz : y ≠ z := fun h => hzT (h ▸ hyT)
      exact (List.mem_erase_of_ne hyz).mpr (by simpa using hyc))
    rw [List.length_erase_of_mem hz] at key
    simpa [hc₂] using key)
  obtain ⟨Q₁, Q₂, Q₃, hQ⟩ := step2 (M := cyc c₂ ++ [s(a, b)]) hE hP1 hP2 hL hn2
    (by simp [hc₂]) (fun f hf => List.mem_append_right _ hf)
    (fun f hf => by
      simp only [hc₂, cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨a, Sym2.mem_mk_left _ _, by simp [hc₁]⟩
      · exact ⟨b, Sym2.mem_mk_right _ _, by simp [hc₁]⟩
      · exact ⟨b, Sym2.mem_mk_left _ _, by simp [hc₁]⟩
      · exact ⟨c, Sym2.mem_mk_left _ _, by simp [hc₁]⟩
      · exact ⟨d, Sym2.mem_mk_left _ _, by simp [hc₁]⟩
      · exact ⟨e, Sym2.mem_mk_left _ _, by simp [hc₁]⟩)
    hn1 (by simp [hc₁])
    (fun f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · exact hp1 f hf
      · exact hd12 f hf)
    hpair1
    (le_trans (four_le_of_nodup (hE.filter _) (M := cyc c₂ ++ [s(a, b)]) fun f hf => by
      simpa using (List.mem_filter.mp hf).2) (by simp [hc₂, cyc_cons]))
  have hLc : (Ed k T ++ cyc c₂ ++ cyc c₁).Nodup :=
    List.nodup_append.mpr ⟨hE, cyc_nodup hn1 (by simp [hc₁]), fun f hf g hg hfg => by
      subst hfg
      rcases List.mem_append.mp hf with hf | hf
      · exact hp1 f hf hg
      · exact hd12 f hf hg⟩
  refine ⟨[Q₁, Q₂, Q₃], rfl, hQ.1, ?_⟩
  rw [← List.append_assoc]; exact perm_of_isDec hLc hQ

end LeanAportes.GallaiTwoDegenerate
