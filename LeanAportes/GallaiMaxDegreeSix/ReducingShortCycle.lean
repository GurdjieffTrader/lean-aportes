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

public import LeanAportes.GallaiMaxDegreeSix.TouchingShortCycles

@[expose] public section

/-! # A short cycle and a component that meets it; the minimal counterexample has no reducing short cycle -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma Ed_true (T : List V) : Ed true T = cyc T := rfl
lemma Ed_false (T : List V) : Ed false T = pedges T := rfl
lemma OkT_true {T : List V} : OkT true T ↔ T.Nodup ∧ 3 ≤ T.length ∧ T.length ≤ 4 := Iff.rfl
lemma OkT_false {T : List V} : OkT false T ↔ IsP T := Iff.rfl

lemma good_two {C : Finset (Sym2 V)} {D : List (List V)} (h : D.length ≤ (vs C).card / 2) :
    2 * D.length ≤ (vs C).card := by
  have := Nat.mul_div_le (vs C).card 2
  rw [Nat.le_div_iff_mul_le (by norm_num)] at h; omega

theorem cyc_comp {c : List V} (hc : c.Nodup) (h3 : 3 ≤ c.length) (h4 : c.length ≤ 4) {C : Finset (Sym2 V)}
    (hC : Good C ∨ Kg C) (hdis : ∀ f ∈ cyc c, f ∉ C) (ht : ∃ t ∈ c, t ∈ vs C) :
    ∃ D, IsDec ((cyc c).toFinset ∪ C) D ∧ 2 * D.length ≤ 2 + (vs C).card := by
  have hcn := cyc_nodup hc h3
  rcases hC with ⟨DC, hDC, hl⟩ | ⟨a, b, d, hab, hbd, had, rfl⟩ | ⟨u, v, x, y, z, h5, rfl⟩ | ⟨a, b, x, y, z, h5, rfl⟩
  · obtain ⟨D', hD', hl'⟩ := add_short_cycle hDC hc h3 h4 hdis ht
    refine ⟨D', by rw [Finset.union_comm]; exact hD', ?_⟩
    have := good_two hl; omega
  · have hcd : [a, b, d].Nodup := by simp [hab, hbd, had]
    have hE : (cyc c ++ cyc [a, b, d]).Nodup := List.nodup_append.mpr ⟨hcn, cyc_nodup hcd (by simp),
      fun f hf g hg hfg => by subst hfg; exact hdis f hf (by rw [← cyc_tri, List.mem_toFinset]; exact hg)⟩
    obtain ⟨t, htc, htC⟩ := ht
    obtain ⟨P₁, P₂, h1, h2, hp⟩ := two_short hc h3 h4 hcd (by simp) (by simp) hE
      ⟨t, htc, mem_vs_tri htC⟩
    have hD := isDec_of_perm hE (D := [P₁, P₂]) (by simp [h1, h2]) (by simpa using hp)
    refine ⟨[P₁, P₂], by rw [List.toFinset_append, cyc_tri] at hD; exact hD, ?_⟩
    have := card_vs_tri hab hbd had; simp; omega
  · obtain ⟨hnd, heq⟩ := k5m_split h5
    have hc5 : [u, x, y, v, z].Nodup := by
      have h1 := h5.uv; have h2 := h5.ux; have h3 := h5.uy; have h4 := h5.uz; have h6 := h5.vx
      have h7 := h5.vy; have h8 := h5.vz; have h9 := h5.xy; have h10 := h5.xz; have h11 := h5.yz
      simp [*, Ne.symm]
    have hmemK : ∀ f, f ∈ k5m u v x y z ↔ f ∈ cyc [u, x, y, v, z] ++ pedges [u, y, z, x, v] := fun f => by
      rw [← heq, List.mem_toFinset]
    have hE : (Ed true c ++ cyc [u, x, y, v, z]).Nodup := List.nodup_append.mpr ⟨hcn,
      (List.nodup_append.mp hnd).1, fun f hf g hg hfg => by
        subst hfg; exact hdis f hf ((hmemK f).mpr (List.mem_append_left _ hg))⟩
    obtain ⟨t, htc, htC⟩ := ht
    have htC' : t ∈ [u, x, y, v, z] := by
      have := mem_vs_k5m htC; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
    obtain ⟨P₁, P₂, h1, h2, hp⟩ := step1 (k := true) ⟨hc, h3, h4⟩ hc5 (by simp) hE ⟨t, htc, htC'⟩
      (fun h => by cases h)
    have hB : IsP [u, y, z, x, v] := ⟨(List.nodup_append.mp hnd).2.1 |> fun _ => by
      have h1 := h5.uv; have h2 := h5.ux; have h3 := h5.uy; have h4 := h5.uz; have h6 := h5.vx
      have h7 := h5.vy; have h8 := h5.vz; have h9 := h5.xy; have h10 := h5.xz; have h11 := h5.yz
      simp [*, Ne.symm], by simp⟩
    have hL : (cyc c ++ (cyc [u, x, y, v, z] ++ pedges [u, y, z, x, v])).Nodup :=
      List.nodup_append.mpr ⟨hcn, hnd, fun f hf g hg hfg => by subst hfg; exact hdis f hf ((hmemK f).mpr hg)⟩
    have hD := isDec_of_perm hL (D := [P₁, P₂, [u, y, z, x, v]]) (by simp [h1, h2, hB]) (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← List.append_assoc, ← List.append_assoc]
      exact (by simpa [Ed_true] using hp : (pedges P₁ ++ pedges P₂).Perm (cyc c ++ cyc [u, x, y, v, z])).append_right _)
    refine ⟨_, by rw [List.toFinset_append, heq] at hD; exact hD, ?_⟩
    have := card_vs_k5m h5; simp; omega
  · obtain ⟨hnd, heq⟩ := k5_split h5
    have hmemK : ∀ f, f ∈ k5 a b x y z ↔ f ∈ cyc [a, x, z, b, y] ++ cyc [a, b, x, y, z] := fun f => by
      rw [← heq, List.mem_toFinset]
    obtain ⟨t, htc, htC⟩ := ht
    have htC' : t ∈ [a, b, x, y, z] := by
      have := vs_k5_sub htC; simpa using this
    obtain ⟨Qs, hlen, hQ, hp⟩ := k5_localT (k := true) h5 ⟨hc, h3, h4⟩ ⟨t, htc, htC'⟩
      (fun f hf hk => hdis f hf hk)
    have hL : (cyc c ++ (cyc [a, x, z, b, y] ++ cyc [a, b, x, y, z])).Nodup :=
      List.nodup_append.mpr ⟨hcn, hnd, fun f hf g hg hfg => by subst hfg; exact hdis f hf ((hmemK f).mpr hg)⟩
    have hD := isDec_of_perm hL hQ (by simpa [Ed_true] using hp)
    refine ⟨Qs, by rw [List.toFinset_append, heq] at hD; exact hD, ?_⟩
    have := card_vs_k5 h5; omega

namespace MinCE6

variable {F : Finset (Sym2 V)}

/-- A short cycle of `F` with `2 + |V(F − E(c))| ≤ |V(F)|` is impossible in the minimal counterexample. -/
theorem no_red_cyc (h : MinCE6 F) {c : List V} (hc : c.Nodup) (h3 : 3 ≤ c.length) (h4 : c.length ≤ 4)
    (hcF : ∀ f ∈ cyc c, f ∈ F) (hiso : 2 + (vs (F \ (cyc c).toFinset)).card ≤ (vs F).card) : False := by
  set Hc := (cyc c).toFinset with hHc
  have hHcF : Hc ⊆ F := fun f hf => hcF f (List.mem_toFinset.mp hf)
  have hHne : Hc.Nonempty := by
    obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil (show c ≠ [] by rintro rfl; simp at h3)
    obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by rintro rfl; simp at h3)
    exact ⟨s(z, y), by simp [hHc, cyc_cons]⟩
  by_cases h0 : F \ Hc = ∅
  · have hFH : F = Hc := le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0) hHcF
    match c, hc, h3, h4, hFH, hHc with
    | [a, b, d], hc, _, _, hFH, hHc =>
      apply h.nk; left
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
      exact ⟨a, b, d, hc.1.1, hc.2.1, hc.1.2, by rw [hFH, hHc, cyc_tri]⟩
    | [a, b, x, y], hc, _, _, hFH, hHc =>
      have hn : (cyc [a, b, x, y]).Nodup := cyc_nodup hc (by simp)
      have hc' := hc
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc'
      have hD := isDec_of_perm hn (D := [[a, b, x], [x, y, a]]) (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨by simp [hc'.1.1, hc'.1.2.1, hc'.2.1.1], by simp⟩
        · exact ⟨by simp [Ne.symm hc'.1.2.1, Ne.symm hc'.1.2.2, hc'.2.2.1], by simp⟩) (by
        simp [cyc_cons, pedges_cons_cons])
      have hmem : ∀ f ∈ cyc [a, b, x, y], f ∈ F := fun f hf => by rw [hFH, hHc]; exact List.mem_toFinset.mpr hf
      rw [← hHc, ← hFH] at hD
      refine h.no_red subset_rfl hD (hFH ▸ hHne) ?_
      rw [Finset.sdiff_self]
      have hsub : ({a, b, x, y} : Finset V) ⊆ vs F := by
        intro t ht
        have hvs : ∀ p q, s(p, q) ∈ F → p ∈ vs F := fun p q h => mem_vs.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact hvs _ b (hmem _ (by simp [cyc_cons]))
        · exact hvs _ x (hmem _ (by simp [cyc_cons]))
        · exact hvs _ y (hmem _ (by simp [cyc_cons]))
        · exact hvs _ a (hmem _ (by simp [cyc_cons]))
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hc'.1.1, hc'.1.2.1, hc'.1.2.2]),
        Finset.card_insert_of_notMem (by simp [hc'.2.1.1, hc'.2.1.2]), Finset.card_pair hc'.2.2.1] at this
      have hv0 : vs (∅ : Finset (Sym2 V)) = ∅ := by ext; simp [vs]
      rw [hv0, Finset.card_empty]; simp; omega
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by
      induction e using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
    have hvR : v ∈ vs (F \ Hc) := mem_vs.mpr ⟨e, he, hv⟩
    set C := cc (F \ Hc) v with hCdef
    have hsub : C ⊆ F := (comp_subset _ _).trans Finset.sdiff_subset
    have hlt : C.card < F.card := by
      obtain ⟨f, hf⟩ := hHne
      exact Finset.card_lt_card ⟨hsub, fun h' => (Finset.mem_sdiff.mp ((comp_subset _ _) (h' (hHcF hf)))).2 hf⟩
    have hCg := h.ih _ hlt (h.ok.mono hsub) (conn_cc _ _)
    obtain ⟨t, htC, htH⟩ := touch h.conn hHcF hHne hvR
    have htc : t ∈ c := by
      obtain ⟨f, hf, htf⟩ := mem_vs.mp htH
      exact mem_of_mem_cyc (List.mem_toFinset.mp hf) htf
    have hdisC : ∀ f ∈ cyc c, f ∉ C := fun f hf hfC =>
      (Finset.mem_sdiff.mp ((comp_subset _ _) hfC)).2 (List.mem_toFinset.mpr hf)
    obtain ⟨D, hD, hlen⟩ := cyc_comp hc h3 h4 hCg hdisC ⟨t, htc, htC⟩
    have hH'F : Hc ∪ C ⊆ F := Finset.union_subset hHcF hsub
    refine h.no_red hH'F hD (hHne.mono Finset.subset_union_left) ?_
    have hsplit : (vs (F \ Hc)).card = (vs C).card + (vs ((F \ Hc) \ C)).card := vs_split (F \ Hc) v
    have e2 : F \ (Hc ∪ C) = (F \ Hc) \ C := by rw [Finset.sdiff_union_distrib]; ext f; simp; tauto
    rw [e2]; omega

end MinCE6

end LeanAportes.GallaiTwoDegenerate
