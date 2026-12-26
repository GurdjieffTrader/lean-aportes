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

public import LeanAportes.GallaiMaxDegreeSix.LiftOne

@[expose] public section

/-! # A component with two auxiliary edges -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma cyc5_a {x y t w w' : V} (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) (hwx : w ≠ x) (hwy : w ≠ y) (hwt : w ≠ t)
    (hw'x : w' ≠ x) (hw'y : w' ≠ y) (hw't : w' ≠ t) (hww : w ≠ w') :
    (cyc [x, w, y, w', t]).toFinset = sub1 (sub1 (tri x y t) x y w) y t w' := by
  ext f
  simp only [cyc_cons, sub1, tri, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
    List.append_nil, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
    Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_iff, *, Ne.symm]
  · rintro (⟨hne, (⟨hne', (rfl | rfl | rfl)⟩ | rfl | rfl)⟩ | rfl | rfl) <;> simp_all [Sym2.eq_iff]

lemma cyc5_b {x y t w w' : V} (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) (hwx : w ≠ x) (hwy : w ≠ y) (hwt : w ≠ t)
    (hw'x : w' ≠ x) (hw'y : w' ≠ y) (hw't : w' ≠ t) (hww : w ≠ w') :
    (cyc [x, w, y, t, w']).toFinset = sub1 (sub1 (tri x y t) x y w) x t w' := by
  ext f
  simp only [cyc_cons, sub1, tri, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single,
    List.append_nil, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
    Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_iff, *, Ne.symm]
  · rintro (⟨hne, (⟨hne', (rfl | rfl | rfl)⟩ | rfl | rfl)⟩ | rfl | rfl) <;> simp_all [Sym2.eq_iff]

lemma not_mem_vs_sub1 {C : Finset (Sym2 V)} {x y w t : V} (htC : t ∉ vs C) (htx : t ≠ x) (htw : t ≠ w)
    (hty : t ≠ y) : t ∉ vs (sub1 C x y w) := by
  intro h
  rcases mem_vs_sub1 h with h' | h' | h' | h'
  · exact htC h'
  · exact htx h'
  · exact htw h'
  · exact hty h'

lemma mem_sub1_of {C : Finset (Sym2 V)} {x y w : V} {f : Sym2 V} (hf : f ∈ C) (hne : f ≠ s(x, y)) :
    f ∈ sub1 C x y w := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hf⟩)

/-- A good component, K5 − e or K5 with two subdivided edges decomposes on its own into at most `|V(C)|/2`
paths. -/
theorem alone2 {C : Finset (Sym2 V)} {x₁ y₁ w₁ x₂ y₂ w₂ : V} (hC : Good C ∨ IsK5m C ∨ IsK5 C)
    (h1C : s(x₁, y₁) ∈ C) (h2C : s(x₂, y₂) ∈ C) (hne : s(x₁, y₁) ≠ s(x₂, y₂)) (hxy1 : x₁ ≠ y₁) (hxy2 : x₂ ≠ y₂)
    (hw1C : w₁ ∉ vs C) (hw2C : w₂ ∉ vs C) (hww : w₁ ≠ w₂) :
    ∃ D, IsDec (sub1 (sub1 C x₁ y₁ w₁) x₂ y₂ w₂) D ∧ 2 * D.length ≤ (vs C).card := by
  have hx1 : x₁ ∈ vs C := mem_vs.mpr ⟨_, h1C, Sym2.mem_mk_left _ _⟩
  have hy1 : y₁ ∈ vs C := mem_vs.mpr ⟨_, h1C, Sym2.mem_mk_right _ _⟩
  have h2S : s(x₂, y₂) ∈ sub1 C x₁ y₁ w₁ := mem_sub1_of h2C (Ne.symm hne)
  have hw2S : w₂ ∉ vs (sub1 C x₁ y₁ w₁) :=
    not_mem_vs_sub1 hw2C (fun h => hw2C (h ▸ hx1)) (Ne.symm hww) (fun h => hw2C (h ▸ hy1))
  rcases hC with ⟨DC, hDC, hl⟩ | ⟨u, v, a, b, z, h5, rfl⟩ | hk
  · obtain ⟨D1, hD1, hl1⟩ := hDC.subdivide h1C hxy1 hw1C
    obtain ⟨D2, hD2, hl2⟩ := hD1.subdivide h2S hxy2 hw2S
    exact ⟨D2, hD2, by have := good_two hl; omega⟩
  · have hw : w₁ ∉ ({u, v, a, b, z} : Finset V) := fun h' => hw1C (k5m_sub_vs h')
    obtain ⟨D1, hD1, hl1⟩ := k5m_sub1 h5 hw h1C
    obtain ⟨D2, hD2, hl2⟩ := hD1.subdivide h2S hxy2 hw2S
    exact ⟨D2, hD2, by have := card_vs_k5m h5; omega⟩
  · obtain ⟨c, d, e, h5, rfl⟩ := k5_canon_edge hk h1C hxy1
    have hw1 := not_mem_list_of_vs h5 hw1C
    have hw2 := not_mem_list_of_vs h5 hw2C
    obtain ⟨p, hp, q, hq, hpq, he⟩ := (mem_k5_iff h5).mp h2C
    have hx2 : x₂ ∈ [x₁, y₁, c, d, e] := by
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · exact hq
    have hy2 : y₂ ∈ [x₁, y₁, c, d, e] := by
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hq
      · exact hp
    obtain ⟨Q₁, Q₂, hQ⟩ := k5_sub2 h5 (by simp) (by simp) hxy1 hx2 hy2 hxy2 hne hw1 hw2 hww
    exact ⟨[Q₁, Q₂], hQ, by have := card_vs_k5 h5; simp; omega⟩

/-- The element `T` and a component with two auxiliary edges. If the component is a triangle what remains is a
5-cycle, and with `T` a path it is necessary that they do not form the exceptional graph. -/
theorem core2 {k : Bool} {T : List V} (hT : OkT k T) {C : Finset (Sym2 V)} {x₁ y₁ w₁ x₂ y₂ w₂ : V}
    (hC : Good C ∨ Kg C) (h1C : s(x₁, y₁) ∈ C) (h2C : s(x₂, y₂) ∈ C) (hne : s(x₁, y₁) ≠ s(x₂, y₂))
    (hxy1 : x₁ ≠ y₁) (hxy2 : x₂ ≠ y₂) (hw1C : w₁ ∉ vs C) (hw2C : w₂ ∉ vs C) (hww : w₁ ≠ w₂) (hw1T : w₁ ∈ T)
    (hdisj : ∀ f ∈ Ed k T, f ∉ sub1 (sub1 C x₁ y₁ w₁) x₂ y₂ w₂)
    (hnexc : k = false → ∀ c : List V, c.length = 5 → (cyc c).toFinset = sub1 (sub1 C x₁ y₁ w₁) x₂ y₂ w₂ →
      w₁ ∈ c → w₂ ∈ c → ¬ Exc T c) :
    ∃ D, IsDec ((Ed k T).toFinset ∪ sub1 (sub1 C x₁ y₁ w₁) x₂ y₂ w₂) D ∧ 2 * D.length ≤ 2 + (vs C).card := by
  set S := sub1 (sub1 C x₁ y₁ w₁) x₂ y₂ w₂ with hSdef
  have hx2 : x₂ ∈ vs C := mem_vs.mpr ⟨_, h2C, Sym2.mem_mk_left _ _⟩
  have hy2 : y₂ ∈ vs C := mem_vs.mpr ⟨_, h2C, Sym2.mem_mk_right _ _⟩
  have hw1S : w₁ ∈ vs S := by
    have h1 : s(x₁, w₁) ∈ sub1 C x₁ y₁ w₁ := by simp [sub1]
    have h2 : s(x₁, w₁) ≠ s(x₂, y₂) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
      · exact hw1C (h ▸ hy2)
      · exact hw1C (h ▸ hx2)
    exact mem_vs.mpr ⟨_, mem_sub1_of h1 h2, Sym2.mem_mk_right _ _⟩
  -- if the component decomposes on its own, `T` is added to it
  have viaDec : ∀ D2 : List (List V), IsDec S D2 → 2 * D2.length ≤ (vs C).card →
      ∃ D, IsDec ((Ed k T).toFinset ∪ S) D ∧ 2 * D.length ≤ 2 + (vs C).card := by
    intro D2 hD2 hl
    cases k
    · have hT' : IsP T := hT
      have := (IsDec.single hT').append hD2
        (Finset.disjoint_left.mpr fun f hf hfS => hdisj f (List.mem_toFinset.mp hf) hfS)
      exact ⟨[T] ++ D2, by simpa [Ed_false] using this, by simp; omega⟩
    · obtain ⟨D', hD', hl'⟩ := add_short_cycle hD2 hT.1 hT.2.1 hT.2.2 (fun f hf hfS => hdisj f hf hfS)
        ⟨w₁, hw1T, hw1S⟩
      exact ⟨D', by rw [Finset.union_comm]; simpa [Ed_true] using hD', by omega⟩
  rcases hC with hg | hk3 | hk | hk
  · obtain ⟨D2, hD2, hl⟩ := alone2 (Or.inl hg) h1C h2C hne hxy1 hxy2 hw1C hw2C hww
    exact viaDec D2 hD2 hl
  · -- the triangle: a 5-cycle
    obtain ⟨t, htx, hty, rfl⟩ := tri_eq_of_mem hk3 h1C hxy1
    have hxC : x₁ ∈ vs (tri x₁ y₁ t) := mem_vs.mpr ⟨s(x₁, y₁), by simp [tri], Sym2.mem_mk_left _ _⟩
    have hyC : y₁ ∈ vs (tri x₁ y₁ t) := mem_vs.mpr ⟨s(x₁, y₁), by simp [tri], Sym2.mem_mk_right _ _⟩
    have htC : t ∈ vs (tri x₁ y₁ t) := mem_vs.mpr ⟨s(x₁, t), by simp [tri], Sym2.mem_mk_right _ _⟩
    have a1 : w₁ ≠ x₁ := fun h => hw1C (h ▸ hxC)
    have a2 : w₁ ≠ y₁ := fun h => hw1C (h ▸ hyC)
    have a3 : w₁ ≠ t := fun h => hw1C (h ▸ htC)
    have b1 : w₂ ≠ x₁ := fun h => hw2C (h ▸ hxC)
    have b2 : w₂ ≠ y₁ := fun h => hw2C (h ▸ hyC)
    have b3 : w₂ ≠ t := fun h => hw2C (h ▸ htC)
    -- the 5-cycle `c` with `(cyc c).toFinset = S`
    obtain ⟨c, hcS, hc5, hcn, hw1c, hw2c⟩ : ∃ c : List V, (cyc c).toFinset = S ∧ c.length = 5 ∧ c.Nodup ∧
        w₁ ∈ c ∧ w₂ ∈ c := by
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at h2C
      have ndA : [x₁, w₁, y₁, w₂, t].Nodup := by
        simp [hxy1, Ne.symm htx, Ne.symm hty, a1, a2, a3, b1, b2, b3, hww, Ne.symm a1, Ne.symm b1,
            Ne.symm a2, Ne.symm b2, Ne.symm hww, Ne.symm a3, Ne.symm b3]
      have ndB : [x₁, w₁, y₁, t, w₂].Nodup := by
        simp [hxy1, Ne.symm htx, Ne.symm hty, a1, a2, a3, b1, b2, b3, hww, Ne.symm a1, Ne.symm b1,
            Ne.symm a2, Ne.symm b2, Ne.symm hww, Ne.symm a3, Ne.symm b3]
      have cA := cyc5_a hxy1 (Ne.symm htx) (Ne.symm hty) a1 a2 a3 b1 b2 b3 hww
      have cB := cyc5_b hxy1 (Ne.symm htx) (Ne.symm hty) a1 a2 a3 b1 b2 b3 hww
      rcases h2C with h | h | h
      · exact absurd h.symm hne
      · rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨[x₁, w₁, y₁, w₂, t], by rw [cA, hSdef, hx, hy], by simp, ndA, by simp, by simp⟩
        · exact ⟨[x₁, w₁, y₁, w₂, t], by rw [cA, hSdef, hx, hy, sub1_swap _ t y₁ w₂], by simp, ndA, by simp,
            by simp⟩
      · rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨[x₁, w₁, y₁, t, w₂], by rw [cB, hSdef, hx, hy], by simp, ndB, by simp, by simp⟩
        · exact ⟨[x₁, w₁, y₁, t, w₂], by rw [cB, hSdef, hx, hy, sub1_swap _ t x₁ w₂], by simp, ndB, by simp,
            by simp⟩
    have hcyn := cyc_nodup hcn (by omega)
    have hE : (Ed k T ++ cyc c).Nodup := List.nodup_append.mpr ⟨Ed_nodup hT, hcyn, fun f hf g hg hfg => by
      subst hfg; exact hdisj f hf (by rw [← hcS]; exact List.mem_toFinset.mpr hg)⟩
    obtain ⟨P₁, P₂, h1, h2, hp⟩ := step1 hT hcn (by omega) hE ⟨w₁, hw1T, hw1c⟩ (fun hk0 => by
      refine ⟨le_trans (length_filter_le hT.nodup) (by omega), hnexc hk0 c hc5 hcS hw1c hw2c⟩)
    have hD := isDec_of_perm hE (D := [P₁, P₂]) (by simp [h1, h2]) (by simpa using hp)
    refine ⟨[P₁, P₂], by rw [List.toFinset_append, hcS] at hD; exact hD, ?_⟩
    have := card_vs_tri hxy1 (Ne.symm hty) (Ne.symm htx); simp; omega
  · obtain ⟨D2, hD2, hl⟩ := alone2 (Or.inr (Or.inl hk)) h1C h2C hne hxy1 hxy2 hw1C hw2C hww
    exact viaDec D2 hD2 hl
  · obtain ⟨D2, hD2, hl⟩ := alone2 (Or.inr (Or.inr hk)) h1C h2C hne hxy1 hxy2 hw1C hw2C hww
    exact viaDec D2 hD2 hl

end LeanAportes.GallaiTwoDegenerate
