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

public import LeanAportes.GallaiMaxDegreeSix.KFiveRelabel

@[expose] public section

/-! # K₅ with two subdivided edges decomposes into two paths (Lemma 2.2) -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

theorem k5_sub2_adj {a b c d e w w' : V} (h5 : D5 a b c d e) (hw : w ∉ [a, b, c, d, e])
    (hw' : w' ∉ [a, b, c, d, e]) (hww : w ≠ w') :
    ∃ Q₁ Q₂, IsDec (sub1 (sub1 (k5 a b c d e) a b w) a c w') [Q₁, Q₂] := by
  have h1 := h5.uv; have h2 := h5.ux; have h3 := h5.uy; have h4 := h5.uz; have h6 := h5.vx
  have h7 := h5.vy; have h8 := h5.vz; have h9 := h5.xy; have h10 := h5.xz; have h11 := h5.yz
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw hw'
  obtain ⟨wa, wb, wc, wd, we⟩ := hw
  obtain ⟨wa', wb', wc', wd', we'⟩ := hw'
  have hR : (w :: [b, c, d, e, a]).Nodup := by simp [*, Ne.symm]
  have hc : [a, w', c, e, b, d].Nodup := by simp [*, Ne.symm]
  have hE : (cyc (w :: [b, c, d, e, a]) ++ cyc [a, w', c, e, b, d]).Nodup := by
    simp only [cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single, List.append_nil]
    simp [Sym2.eq_iff, *, Ne.symm]
  rcases lemma22 hR (by simp) hc (by simp) (by simp [*, Ne.symm]) hE ⟨b, by simp, by simp⟩ (by simp)
    with ⟨Q₁, Q₂, hQ⟩ | ⟨h5', -⟩
  · refine ⟨Q₁, Q₂, ?_⟩
    convert hQ using 1
    ext f
    simp only [sub1, k5, cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
      List.append_nil, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hne1, (⟨hne2, (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)⟩ | rfl | rfl)⟩ | rfl | rfl) <;>
        simp_all [Sym2.eq_iff]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_iff, *, Ne.symm]
  · simp at h5'

theorem k5_sub2_dis {a b c d e w w' : V} (h5 : D5 a b c d e) (hw : w ∉ [a, b, c, d, e])
    (hw' : w' ∉ [a, b, c, d, e]) (hww : w ≠ w') :
    ∃ Q₁ Q₂, IsDec (sub1 (sub1 (k5 a b c d e) a b w) c d w') [Q₁, Q₂] := by
  have h1 := h5.uv; have h2 := h5.ux; have h3 := h5.uy; have h4 := h5.uz; have h6 := h5.vx
  have h7 := h5.vy; have h8 := h5.vz; have h9 := h5.xy; have h10 := h5.xz; have h11 := h5.yz
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw hw'
  obtain ⟨wa, wb, wc, wd, we⟩ := hw
  obtain ⟨wa', wb', wc', wd', we'⟩ := hw'
  have hR : (w :: [b, c, e, d, a]).Nodup := by simp [*, Ne.symm]
  have hc : [a, c, w', d, b, e].Nodup := by simp [*, Ne.symm]
  have hE : (cyc (w :: [b, c, e, d, a]) ++ cyc [a, c, w', d, b, e]).Nodup := by
    simp only [cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single, List.append_nil]
    simp [Sym2.eq_iff, *, Ne.symm]
  rcases lemma22 hR (by simp) hc (by simp) (by simp [*, Ne.symm]) hE ⟨b, by simp, by simp⟩ (by simp)
    with ⟨Q₁, Q₂, hQ⟩ | ⟨h5', -⟩
  · refine ⟨Q₁, Q₂, ?_⟩
    convert hQ using 1
    ext f
    simp only [sub1, k5, cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
      List.append_nil, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hne1, (⟨hne2, (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)⟩ | rfl | rfl)⟩ | rfl | rfl) <;>
        simp_all [Sym2.eq_iff]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_iff, *, Ne.symm]
  · simp at h5'

/-- Two distinct edges of a K₅, subdivided with two distinct new vertices: two paths. -/
theorem k5_sub2 {a b c d e x y x' y' w w' : V} (h5 : D5 a b c d e) (hx : x ∈ [a, b, c, d, e])
    (hy : y ∈ [a, b, c, d, e]) (hxy : x ≠ y) (hx' : x' ∈ [a, b, c, d, e]) (hy' : y' ∈ [a, b, c, d, e])
    (hxy' : x' ≠ y') (hne : s(x, y) ≠ s(x', y')) (hw : w ∉ [a, b, c, d, e]) (hw' : w' ∉ [a, b, c, d, e])
    (hww : w ≠ w') : ∃ Q₁ Q₂, IsDec (sub1 (sub1 (k5 a b c d e) x y w) x' y' w') [Q₁, Q₂] := by
  obtain ⟨c', d', e', hp⟩ := canon h5 hx hy hxy
  obtain ⟨h5', hk⟩ := k5_perm h5 hp
  rw [hk]
  have hmem : ∀ z, z ∈ [a, b, c, d, e] ↔ z ∈ [x, y, c', d', e'] := fun z => hp.mem_iff
  rw [hmem] at hx' hy' hw hw'
  -- the adjacent case at `x`, with the other end in `[c', d', e']`
  have adj : ∀ {p q r s t : V}, D5 p q r s t → [p, q, r, s, t].Perm [x, y, c', d', e'] → ∀ z, z ∈ [r, s, t] →
      ∃ Q₁ Q₂, IsDec (sub1 (sub1 (k5 p q r s t) p q w) p z w') [Q₁, Q₂] := by
    intro p q r s t h5p hpp z hz
    obtain ⟨u1, u2, hz'⟩ := canon3 hz
    have hpp' : [p, q, r, s, t].Perm [p, q, z, u1, u2] := (hz'.cons q).cons p
    obtain ⟨h5z, hkz⟩ := k5_perm h5p hpp'
    rw [hkz]
    exact k5_sub2_adj h5z (fun h => hw (hpp.mem_iff.mp (hpp'.mem_iff.mpr h)))
      (fun h => hw' (hpp.mem_iff.mp (hpp'.mem_iff.mpr h))) hww
  have hyx : [y, x, c', d', e'].Perm [x, y, c', d', e'] := List.Perm.swap _ _ _
  obtain ⟨h5yx, hkyx⟩ := k5_perm h5' hyx.symm
  have hrest : ∀ z, z ∈ [x, y, c', d', e'] → z ≠ x → z ≠ y → z ∈ [c', d', e'] := by
    intro z hz h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto
  by_cases h1 : x' = x
  · subst h1
    have hy'n : y' ≠ y := fun h => hne (by rw [h])
    exact adj h5' (List.Perm.refl _) y' (hrest y' hy' (Ne.symm hxy') hy'n)
  by_cases h2 : x' = y
  · subst h2
    have hy'n : y' ≠ x := fun h => hne (by rw [h, Sym2.eq_swap])
    rw [hkyx, sub1_swap _ x x' w]
    exact adj h5yx hyx y' (by
      have := hrest y' hy' hy'n (Ne.symm hxy'); simpa using this)
  by_cases h3 : y' = x
  · subst h3
    rw [sub1_swap _ x' y' w']
    exact adj h5' (List.Perm.refl _) x' (hrest x' hx' h1 h2)
  by_cases h4 : y' = y
  · subst h4
    rw [hkyx, sub1_swap _ x y' w, sub1_swap _ x' y' w']
    exact adj h5yx hyx x' (by have := hrest x' hx' h1 h2; simpa using this)
  · obtain ⟨r, hr⟩ := canon3' (hrest x' hx' h1 h2) (hrest y' hy' h3 h4) hxy'
    have hpp' : [x, y, c', d', e'].Perm [x, y, x', y', r] := (hr.cons y).cons x
    obtain ⟨h5r, hkr⟩ := k5_perm h5' hpp'
    rw [hkr]
    exact k5_sub2_dis h5r (fun h => hw (hpp'.mem_iff.mpr h)) (fun h => hw' (hpp'.mem_iff.mpr h)) hww

end LeanAportes.GallaiTwoDegenerate
