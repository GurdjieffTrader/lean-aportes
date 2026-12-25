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

public import LeanAportes.GallaiTreewidthThree.Components

@[expose] public section

/-! # Absorbing K3 and K5− components (Lemmas 2.5 and 2.7) and Lemma 2.1

With `H` decomposed into `D` and a set of edges `R` disjoint from `H` whose components are Gallai, or K3 or K5−
touching `H`, the union decomposes into `D'` with `2|D'| ≤ 2|D| + |V(R)|`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `C` is a triangle. -/
def IsK3 (C : Finset (Sym2 V)) : Prop := ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ C = tri a b c

/-- `C` is a K5 minus one edge. -/
def IsK5m (C : Finset (Sym2 V)) : Prop := ∃ u v x y z, D5 u v x y z ∧ C = k5m u v x y z

lemma cyc_tri (a b c : V) : (cyc [a, b, c]).toFinset = tri a b c := by
  ext e
  simp only [cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, tri, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := c) (b := a)]

lemma card_vs_tri {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : 3 ≤ (vs (tri a b c)).card := by
  have hsub : ({a, b, c} : Finset V) ⊆ vs (tri a b c) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_vs.mpr ⟨s(w, b), by simp [tri], Sym2.mem_mk_left _ _⟩
    · exact mem_vs.mpr ⟨s(a, w), by simp [tri], Sym2.mem_mk_right _ _⟩
    · exact mem_vs.mpr ⟨s(b, w), by simp [tri], Sym2.mem_mk_right _ _⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩] at this

lemma mem_vs_tri {a b c w : V} (hw : w ∈ vs (tri a b c)) : w ∈ [a, b, c] := by
  obtain ⟨e, he, hwe⟩ := mem_vs.mp hw
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> simp

lemma k5m_split {u v x y z : V} (h : D5 u v x y z) :
    (cyc [u, x, y, v, z] ++ pedges [u, y, z, x, v]).Nodup ∧
    (cyc [u, x, y, v, z] ++ pedges [u, y, z, x, v]).toFinset = k5m u v x y z := by
  have h1 := h.uv; have h2 := h.ux; have h3 := h.uy; have h4 := h.uz; have h5 := h.vx
  have h6 := h.vy; have h7 := h.vz; have h8 := h.xy; have h9 := h.xz; have h10 := h.yz
  constructor
  · simp only [cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single, List.append_nil]
    simp [Sym2.eq_iff, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
      Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10]
  · ext e
    simp only [cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single, List.append_nil,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, k5m, Finset.mem_insert, Finset.mem_singleton]
    rw [Sym2.eq_swap (a := y) (b := v), Sym2.eq_swap (a := z) (b := u), Sym2.eq_swap (a := z) (b := x),
      Sym2.eq_swap (a := x) (b := v)]
    tauto

lemma mem_vs_k5m {u v x y z w : V} (hw : w ∈ vs (k5m u v x y z)) : w ∈ [u, x, y, v, z] := by
  obtain ⟨e, he, hwe⟩ := mem_vs.mp hw
  simp only [k5m, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> simp

lemma card_vs_k5m {u v x y z : V} (h : D5 u v x y z) : 5 ≤ (vs (k5m u v x y z)).card := by
  have hsub : ({u, v, x, y, z} : Finset V) ⊆ vs (k5m u v x y z) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact mem_vs.mpr ⟨s(w, x), by simp [k5m], Sym2.mem_mk_left _ _⟩
    · exact mem_vs.mpr ⟨s(w, x), by simp [k5m], Sym2.mem_mk_left _ _⟩
    · exact mem_vs.mpr ⟨s(u, w), by simp [k5m], Sym2.mem_mk_right _ _⟩
    · exact mem_vs.mpr ⟨s(u, w), by simp [k5m], Sym2.mem_mk_right _ _⟩
    · exact mem_vs.mpr ⟨s(u, w), by simp [k5m], Sym2.mem_mk_right _ _⟩
  have := Finset.card_le_card hsub
  have h1 := h.uv; have h2 := h.ux; have h3 := h.uy; have h4 := h.uz; have h5 := h.vx
  have h6 := h.vy; have h7 := h.vz; have h8 := h.xy; have h9 := h.xz; have h10 := h.yz
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]), Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
    Finset.card_insert_of_notMem (by simp [h8, h9]), Finset.card_pair h10] at this
  exact this

/-- Lemma 2.5: a K5− that is edge-disjoint from `H` and touches `H` is absorbed with two more paths. -/
theorem add_k5m {H : Finset (Sym2 V)} {D : List (List V)} (h : IsDec H D) {u v x y z : V} (h5 : D5 u v x y z)
    (hdis : Disjoint H (k5m u v x y z)) (hmeet : ∃ w ∈ vs (k5m u v x y z), w ∈ vs H) :
    ∃ D', IsDec (H ∪ k5m u v x y z) D' ∧ D'.length = D.length + 2 := by
  obtain ⟨hnd, heq⟩ := k5m_split h5
  set c : List V := [u, x, y, v, z] with hc
  set B : List V := [u, y, z, x, v] with hB
  have hcC : ∀ f ∈ cyc c, f ∈ k5m u v x y z := fun f hf => by
    rw [← heq, List.mem_toFinset]; exact List.mem_append_left _ hf
  have hBC : ∀ f ∈ pedges B, f ∈ k5m u v x y z := fun f hf => by
    rw [← heq, List.mem_toFinset]; exact List.mem_append_right _ hf
  have hcF : ∀ f ∈ cyc c, f ∉ H := fun f hf hH => Finset.disjoint_left.mp hdis hH (hcC f hf)
  obtain ⟨w, hwC, hwH⟩ := hmeet
  obtain ⟨p, hpD, hwp⟩ := h.exists_mem hwH
  have h1 : IsDec H (p :: D.erase p) := h.perm (List.perm_cons_erase hpD)
  have hpF : ∀ f ∈ pedges p, f ∈ H := fun f hf => h1.mem List.mem_cons_self hf
  have hpP := h1.1 p List.mem_cons_self
  have hcnd : c.Nodup := by
    rw [hc]; simp [h5.uv, h5.ux, h5.uy, h5.uz, h5.vx, h5.vy, h5.vz, h5.xy, h5.xz, h5.yz, Ne.symm h5.uv, Ne.symm h5.ux, Ne.symm h5.uy, Ne.symm h5.uz, Ne.symm h5.vx, Ne.symm h5.vy, Ne.symm h5.vz, Ne.symm h5.xy, Ne.symm h5.xz, Ne.symm h5.yz]
  have hN : (cyc c).Nodup := (List.nodup_append.mp hnd).1
  have hE : (pedges p ++ cyc c).Nodup := by
    rw [List.nodup_append]
    refine ⟨pedges_nodup hpP.1, hN, fun a ha b hb hab => ?_⟩
    subst hab; exact hcF a hb (hpF a ha)
  -- the only possible chord of the cycle in `p` is `uv`
  have hkey : ∀ a b, s(a, b) ∈ pedges p → a ∈ c → b ∈ c → s(a, b) = s(u, v) := by
    intro a b hab ha hb
    have hne : a ≠ b := fun e => not_isDiag_of_mem_pedges hpP.1 hab (Sym2.mk_isDiag_iff.mpr e)
    have hnC : s(a, b) ∉ k5m u v x y z := fun hC => Finset.disjoint_left.mp hdis (hpF _ hab) hC
    simp only [hc, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | rfl
        | exact Sym2.eq_swap
        | exact absurd (by simp [k5m, Sym2.eq_iff]) hnC
  have hwc : w ∈ c := mem_vs_k5m hwC
  obtain ⟨e, -, hT⟩ := lemma23_i hpP.1 hcnd (by rw [hc]; simp) hE ⟨w, hwp, hwc⟩
    (fun a b a' b' h1 ha hb h2 ha' hb' => (hkey a b h1 ha hb).trans (hkey a' b' h2 ha' hb').symm)
  obtain ⟨P₁, P₂, hdec, -, -⟩ := Two.replace h1 hT hN hcF
  have hBP : IsP B := by
    refine ⟨?_, by rw [hB]; simp⟩
    rw [hB]; simp [h5.uv, h5.ux, h5.uy, h5.uz, h5.vx, h5.vy, h5.vz, h5.xy, h5.xz, h5.yz, Ne.symm h5.uv, Ne.symm h5.ux, Ne.symm h5.uy, Ne.symm h5.uz, Ne.symm h5.vx, Ne.symm h5.vy, Ne.symm h5.vz, Ne.symm h5.xy, Ne.symm h5.xz, Ne.symm h5.yz]
  have hdisB : Disjoint (H ∪ (cyc c).toFinset) (pedges B).toFinset := by
    rw [Finset.disjoint_left]
    intro f hf hfB
    rw [List.mem_toFinset] at hfB
    rcases Finset.mem_union.mp hf with hf | hf
    · exact Finset.disjoint_left.mp hdis hf (hBC f hfB)
    · rw [List.mem_toFinset] at hf
      exact (List.nodup_append.mp hnd).2.2 f hf f hfB rfl
  have hall := hdec.append (IsDec.single hBP) hdisB
  refine ⟨P₁ :: P₂ :: D.erase p ++ [B], ?_, ?_⟩
  · convert hall using 1
    rw [Finset.union_assoc, ← heq, List.toFinset_append]
  · have := List.length_erase_of_mem hpD
    have hpos : 0 < D.length := List.length_pos_of_mem hpD
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- Absorption (Lemmas 2.1 and 2.7): the Gallai components of `R` are decomposed separately; the K3 and K5−
components touching `H` are absorbed with one and two more paths. -/
theorem absorb : ∀ (n : ℕ) (R H : Finset (Sym2 V)) (D : List (List V)), R.card < n → IsDec H D →
    Disjoint H R →
    (∀ v ∈ vs R, Good (cc R v) ∨ ((IsK3 (cc R v) ∨ IsK5m (cc R v)) ∧ ∃ w ∈ vs (cc R v), w ∈ vs H)) →
    ∃ D', IsDec (H ∪ R) D' ∧ 2 * D'.length ≤ 2 * D.length + (vs R).card := by
  intro n
  induction n with
  | zero => intro R H D h; omega
  | succ n ih =>
  intro R H D hn hD hdis hR
  by_cases hR0 : R = ∅
  · subst hR0; exact ⟨D, by simpa using hD, by simp⟩
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
  obtain ⟨v, hv⟩ : ∃ v, v ∈ e₀ := by
    induction e₀ using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
  have hvR : v ∈ vs R := mem_vs.mpr ⟨e₀, he₀, hv⟩
  have hCR : cc R v ⊆ R := comp_subset R v
  have hcard' : (R \ cc R v).card < n := by
    have := Finset.card_lt_card (Finset.sdiff_ssubset hCR (comp_nonempty hvR)); omega
  have hsplit := vs_split R v
  have hRR : cc R v ∪ (R \ cc R v) = R := comp_union_sdiff R v
  have hdisCR' : Disjoint (cc R v) (R \ cc R v) := Finset.disjoint_sdiff
  have hdisHR' : Disjoint H (R \ cc R v) := Finset.disjoint_of_subset_right Finset.sdiff_subset hdis
  have hdisHC : Disjoint H (cc R v) := Finset.disjoint_of_subset_right hCR hdis
  -- the components of `R \ cc R v` are components of `R`
  have hR' : ∀ H' : Finset (Sym2 V), vs H ⊆ vs H' → ∀ w ∈ vs (R \ cc R v), Good (cc (R \ cc R v) w) ∨
      ((IsK3 (cc (R \ cc R v) w) ∨ IsK5m (cc (R \ cc R v) w)) ∧
        ∃ t ∈ vs (cc (R \ cc R v) w), t ∈ vs H') := by
    intro H' hHH' w hw
    rw [comp_sdiff hw]
    rcases hR w (vs_mono Finset.sdiff_subset hw) with hg | ⟨hk, t, ht, htH⟩
    · exact Or.inl hg
    · exact Or.inr ⟨hk, t, ht, hHH' htH⟩
  rcases hR v hvR with hg | ⟨hk, t, ht, htH⟩
  · -- Gallai component
    obtain ⟨DC, hDC, hlenC⟩ := hg
    obtain ⟨D₁, hD₁, hlen₁⟩ := ih (R \ cc R v) H D hcard' hD hdisHR' (hR' H subset_rfl)
    have hdis₁ : Disjoint (H ∪ (R \ cc R v)) (cc R v) := by
      rw [Finset.disjoint_union_left]; exact ⟨hdisHC, hdisCR'.symm⟩
    refine ⟨D₁ ++ DC, ?_, ?_⟩
    · have := hD₁.append hDC hdis₁
      convert this using 1
      conv_lhs => rw [← hRR]
      ext f; simp only [Finset.mem_union]; tauto
    · rw [List.length_append]
      have : 2 * DC.length ≤ (vs (cc R v)).card := by
        have := Nat.mul_div_le (vs (cc R v)).card 2
        rw [Nat.le_div_iff_mul_le (by norm_num)] at hlenC; omega
      omega
  · rcases hk with ⟨a, b, c, hab, hbc, hac, hC⟩ | ⟨u, w, x, y, z, h5, hC⟩
    · -- a triangle touching `H`
      have hcnd : [a, b, c].Nodup := by simp [hab, hbc, hac]
      have hcF : ∀ f ∈ cyc [a, b, c], f ∉ H := fun f hf hH => by
        have : f ∈ cc R v := by rw [hC, ← cyc_tri, List.mem_toFinset]; exact hf
        exact Finset.disjoint_left.mp hdisHC hH this
      obtain ⟨D₀, hD₀, hlen₀⟩ := add_short_cycle hD hcnd (by simp) (by simp) hcF
        ⟨t, mem_vs_tri (hC ▸ ht), htH⟩
      rw [cyc_tri, ← hC] at hD₀
      obtain ⟨D₁, hD₁, hlen₁⟩ := ih (R \ cc R v) (H ∪ cc R v) D₀ hcard' hD₀
        (by rw [Finset.disjoint_union_left]; exact ⟨hdisHR', hdisCR'⟩)
        (hR' (H ∪ cc R v) (vs_mono Finset.subset_union_left))
      refine ⟨D₁, by rwa [Finset.union_assoc, hRR] at hD₁, ?_⟩
      have := card_vs_tri hab hbc hac
      rw [← hC] at this
      omega
    · -- a K5− touching `H`
      obtain ⟨D₀, hD₀, hlen₀⟩ := add_k5m hD h5 (hC ▸ hdisHC) ⟨t, hC ▸ ht, htH⟩
      rw [← hC] at hD₀
      obtain ⟨D₁, hD₁, hlen₁⟩ := ih (R \ cc R v) (H ∪ cc R v) D₀ hcard' hD₀
        (by rw [Finset.disjoint_union_left]; exact ⟨hdisHR', hdisCR'⟩)
        (hR' (H ∪ cc R v) (vs_mono Finset.subset_union_left))
      refine ⟨D₁, by rwa [Finset.union_assoc, hRR] at hD₁, ?_⟩
      have := card_vs_k5m h5
      rw [← hC] at this
      omega

/-- Lemma 2.1 with 2.7: if `H` decomposes into at most `r` paths, `G − E(H)` has at least `2r` isolated vertices
and its components are Gallai, or K3 or K5− touching `H`, then `G` is Gallai. -/
theorem reducing {F H : Finset (Sym2 V)} {D : List (List V)} (hHF : H ⊆ F) (hD : IsDec H D)
    (hiso : 2 * D.length + (vs (F \ H)).card ≤ (vs F).card)
    (hR : ∀ v ∈ vs (F \ H), Good (cc (F \ H) v) ∨
      ((IsK3 (cc (F \ H) v) ∨ IsK5m (cc (F \ H) v)) ∧ ∃ w ∈ vs (cc (F \ H) v), w ∈ vs H)) :
    Good F := by
  obtain ⟨D', hD', hlen⟩ := absorb _ (F \ H) H D (Nat.lt_succ_self _) hD Finset.disjoint_sdiff hR
  rw [Finset.union_sdiff_of_subset hHF] at hD'
  refine ⟨D', hD', ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

end LeanAportes.GallaiTwoDegenerate
