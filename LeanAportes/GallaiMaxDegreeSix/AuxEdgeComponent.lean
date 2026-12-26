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

public import LeanAportes.GallaiMaxDegreeSix.ReducingShortCycle

@[expose] public section

/-! # Absorbing a component with an auxiliary edge

`absorb1_6`: a good component or K-graph with the auxiliary edge `xy` subdivided by `w`, which meets a
decomposition at `w`, goes in with at most `|V(C)|/2` more paths. `absorbT_6`: the same with a short cycle through
`w` instead of a decomposition (the cycle counts as one path). -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma mem_vs_k5 {a b c d e t : V} (h5 : D5 a b c d e) (ht : t ∈ [a, b, c, d, e]) : t ∈ vs (k5 a b c d e) := by
  obtain ⟨u, hu, hut⟩ : ∃ u ∈ [a, b, c, d, e], u ≠ t := by
    by_cases hta : t = a
    · exact ⟨b, by simp, by rw [hta]; exact Ne.symm h5.uv⟩
    · exact ⟨a, by simp, Ne.symm hta⟩
  exact mem_vs.mpr ⟨s(t, u), k5_pairs ht hu (Ne.symm hut), Sym2.mem_mk_left _ _⟩

lemma k5_canon_edge {C : Finset (Sym2 V)} (hC : IsK5 C) {x y : V} (hxy : s(x, y) ∈ C) (hne : x ≠ y) :
    ∃ c d e, D5 x y c d e ∧ C = k5 x y c d e := by
  obtain ⟨a, b, c, d, e, h5, rfl⟩ := hC
  obtain ⟨p, hp, q, hq, hpq, he⟩ := (mem_k5_iff h5).mp hxy
  have hx : x ∈ [a, b, c, d, e] := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact hq
  have hy : y ∈ [a, b, c, d, e] := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq
    · exact hp
  obtain ⟨c', d', e', hperm⟩ := canon h5 hx hy hne
  obtain ⟨h5', heq⟩ := k5_perm h5 hperm
  exact ⟨c', d', e', h5', heq⟩

lemma not_mem_list_of_vs {a b c d e w : V} (h5 : D5 a b c d e) (hw : w ∉ vs (k5 a b c d e)) :
    w ∉ [a, b, c, d, e] := fun h => hw (mem_vs_k5 h5 h)

theorem absorb1_6 {H0 C : Finset (Sym2 V)} {D0 : List (List V)} {x y w : V} (hD0 : IsDec H0 D0)
    (hC : Good C ∨ Kg C) (hxyC : s(x, y) ∈ C) (hxy : x ≠ y) (hwC : w ∉ vs C) (hwH : w ∈ vs H0)
    (hdisj : Disjoint H0 (sub1 C x y w)) :
    ∃ D, IsDec (H0 ∪ sub1 C x y w) D ∧ 2 * D.length ≤ 2 * D0.length + (vs C).card := by
  rcases hC with hg | hk | hk | hk
  · exact absorb1 hD0 (Or.inl hg) hxyC hxy hwC hwH hdisj
  · exact absorb1 hD0 (Or.inr (Or.inl hk)) hxyC hxy hwC hwH hdisj
  · exact absorb1 hD0 (Or.inr (Or.inr hk)) hxyC hxy hwC hwH hdisj
  · obtain ⟨c, d, e, h5, rfl⟩ := k5_canon_edge hk hxyC hxy
    have hw := not_mem_list_of_vs h5 hwC
    obtain ⟨hN, hNe⟩ := k5a_split h5 hw
    obtain ⟨D', hD', hlen⟩ := absorb_into hD0 hwH hN (fun f hf hfH => Finset.disjoint_left.mp hdisj hfH
      (by rw [← hNe]; exact List.mem_toFinset.mpr hf)) 2 (fun p hp hwp hpN => by
        obtain ⟨Qs, hl, hQ, hperm⟩ := k5_aux1 (k := false) h5 hw hp ⟨w, hwp, by simp⟩ (fun f hf hfS =>
          hpN f hf (by rw [← hNe] at hfS; exact List.mem_toFinset.mp hfS))
        exact ⟨Qs, hl, hQ, by simpa [Ed_false] using hperm⟩)
    refine ⟨D', by rw [hNe] at hD'; exact hD', ?_⟩
    have := card_vs_k5 h5; omega

theorem absorbT_6 {T : List V} (hT : T.Nodup) (hT3 : 3 ≤ T.length) (hT4 : T.length ≤ 4) {C : Finset (Sym2 V)}
    {x y w : V} (hC : Good C ∨ Kg C) (hxyC : s(x, y) ∈ C) (hxy : x ≠ y) (hwC : w ∉ vs C) (hwT : w ∈ T)
    (hdisj : ∀ f ∈ cyc T, f ∉ sub1 C x y w) :
    ∃ D, IsDec ((cyc T).toFinset ∪ sub1 C x y w) D ∧ 2 * D.length ≤ 2 + (vs C).card := by
  have hwS : w ∈ vs (sub1 C x y w) := mem_vs.mpr ⟨s(x, w), by simp [sub1], Sym2.mem_mk_right _ _⟩
  have hTn := cyc_nodup hT hT3
  -- a decomposition of the subdivided component, with the cycle on top
  have viaDec : ∀ D2 : List (List V), IsDec (sub1 C x y w) D2 → 2 * D2.length ≤ (vs C).card →
      ∃ D, IsDec ((cyc T).toFinset ∪ sub1 C x y w) D ∧ 2 * D.length ≤ 2 + (vs C).card := by
    intro D2 hD2 hl
    obtain ⟨D', hD', hl'⟩ := add_short_cycle hD2 hT hT3 hT4 hdisj ⟨w, hwT, hwS⟩
    exact ⟨D', by rw [Finset.union_comm]; exact hD', by omega⟩
  rcases hC with ⟨DC, hDC, hl⟩ | hk | ⟨u, v, a, b, z, h5, rfl⟩ | hk
  · obtain ⟨D2, hD2, hl2⟩ := hDC.subdivide hxyC hxy hwC
    exact viaDec D2 hD2 (by have := good_two hl; omega)
  · obtain ⟨t, htx, hty, rfl⟩ := tri_eq_of_mem hk hxyC hxy
    have hcyc := cyc4_sub1 (v := w) hxy htx hty
    have hxC : x ∈ vs (tri x y t) := mem_vs.mpr ⟨s(x, y), by simp [tri], Sym2.mem_mk_left _ _⟩
    have hyC : y ∈ vs (tri x y t) := mem_vs.mpr ⟨s(x, y), by simp [tri], Sym2.mem_mk_right _ _⟩
    have htC : t ∈ vs (tri x y t) := mem_vs.mpr ⟨s(x, t), by simp [tri], Sym2.mem_mk_right _ _⟩
    have hwx : w ≠ x := fun h => hwC (h ▸ hxC)
    have hwy : w ≠ y := fun h => hwC (h ▸ hyC)
    have hwt : w ≠ t := fun h => hwC (h ▸ htC)
    have hnd : [x, w, y, t].Nodup := by simp [hxy, Ne.symm hwx, hwy, hwt, Ne.symm htx, Ne.symm hty]
    have hE : (cyc T ++ cyc [x, w, y, t]).Nodup := List.nodup_append.mpr ⟨hTn, cyc_nodup hnd (by simp),
      fun f hf g hg hfg => by subst hfg; exact hdisj f hf (by rw [← hcyc]; exact List.mem_toFinset.mpr hg)⟩
    obtain ⟨P₁, P₂, h1, h2, hp⟩ := two_short hT hT3 hT4 hnd (by simp) (by simp) hE ⟨w, hwT, by simp⟩
    have hD := isDec_of_perm hE (D := [P₁, P₂]) (by simp [h1, h2]) (by simpa using hp)
    refine ⟨[P₁, P₂], by rw [List.toFinset_append, hcyc] at hD; exact hD, ?_⟩
    have := card_vs_tri hxy (Ne.symm hty) (Ne.symm htx); simp; omega
  · have hw : w ∉ ({u, v, a, b, z} : Finset V) := fun h' => hwC (k5m_sub_vs h')
    obtain ⟨D1, hD1, hl1⟩ := k5m_sub1 h5 hw hxyC
    exact viaDec D1 hD1 (by have := card_vs_k5m h5; omega)
  · obtain ⟨c, d, e, h5, rfl⟩ := k5_canon_edge hk hxyC hxy
    have hw := not_mem_list_of_vs h5 hwC
    obtain ⟨hN, hNe⟩ := k5a_split h5 hw
    obtain ⟨Qs, hl, hQ, hperm⟩ := k5_aux1 (k := true) h5 hw ⟨hT, hT3, hT4⟩ ⟨w, hwT, by simp⟩
      (fun f hf hfS => hdisj f hf hfS)
    have hL : (cyc T ++ (cyc [x, w, y, c, d, e] ++ cyc [x, c, e, y, d])).Nodup :=
      List.nodup_append.mpr ⟨hTn, hN, fun f hf g hg hfg => by
        subst hfg; exact hdisj f hf (by rw [← hNe]; exact List.mem_toFinset.mpr hg)⟩
    have hD := isDec_of_perm hL hQ (by simpa [Ed_true] using hperm)
    refine ⟨Qs, by rw [List.toFinset_append, hNe] at hD; exact hD, ?_⟩
    have := card_vs_k5 h5; omega

end LeanAportes.GallaiTwoDegenerate
