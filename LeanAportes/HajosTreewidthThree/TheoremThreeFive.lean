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

public import LeanAportes.HajosTreewidthThree.CycleDecompositions

@[expose] public section

/-! # Theorem 3.5 of Botler, Sambinelli, Coelho and Lee: Hajós' conjecture for partial 3-trees

Every connected partial 3-tree with all degrees even and `n` vertices partitions into at most `⌊(n − 1)/2⌋` cycles.
Minimal counterexample in `n`: if it has a cut vertex, the two sides are Hajós graphs sharing one vertex; otherwise
two vertices of degree 2 (two terminals of the 3-tree, or any two vertices when `n ≤ 4`) lie on a common cycle
(Whitney), which isolates them, and every component of the rest is a Hajós graph. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma deg_le_card_vs {F : Finset (Sym2 V)} (hll : Loopless F) {t : V} (ht : t ∈ vs F) :
    deg F t + 1 ≤ (vs F).card := by
  rw [deg_eq_card_nb]
  have hsub : nb F t ⊆ (vs F).erase t := by
    intro w hw
    have hF := mem_nb.mp hw
    refine Finset.mem_erase.mpr ⟨fun h => ?_, mem_vs.mpr ⟨_, hF, Sym2.mem_mk_right _ _⟩⟩
    subst h; exact hll _ hF (Sym2.mk_isDiag_iff.mpr rfl)
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ht] at this
  have : 0 < (vs F).card := Finset.card_pos.mpr ⟨t, ht⟩
  omega

lemma deg_two_of_le {F : Finset (Sym2 V)} (hev : EvenDeg F) {t : V} (ht : t ∈ vs F) (h3 : deg F t ≤ 3) :
    deg F t = 2 := by
  have h1 := deg_pos_iff.mpr ht
  have h2 := hev t
  omega

lemma three_le_card {F : Finset (Sym2 V)} (hll : Loopless F) (hev : EvenDeg F) (hne : F ≠ ∅) :
    3 ≤ (vs F).card := by
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨a, ha⟩ : ∃ a, a ∈ e := by induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
  have haF : a ∈ vs F := mem_vs.mpr ⟨e, he, ha⟩
  have h1 := deg_pos_iff.mpr haF
  have h2 := hev a
  have := deg_le_card_vs hll haF
  omega

/-- Two distinct vertices of degree 2. -/
lemma two_deg_two {F : Finset (Sym2 V)} (hll : Loopless F) (hev : EvenDeg F) (hpkt : PKT 3 F) (hne : F ≠ ∅) :
    ∃ u v, u ≠ v ∧ u ∈ vs F ∧ v ∈ vs F ∧ deg F u = 2 ∧ deg F v = 2 := by
  obtain ⟨W, T, hT, hFT, hterm⟩ := pkt_min hpkt
  by_cases hW : 5 ≤ W.card
  · obtain ⟨u, hu, v, hv, huv, hdu, hdv⟩ := hT.two_terms (by omega)
    have huF := hterm u hu (by omega) hdu
    have hvF := hterm v hv (by omega) hdv
    exact ⟨u, v, huv, huF, hvF, deg_two_of_le hev huF (hdu ▸ deg_mono hFT u),
      deg_two_of_le hev hvF (hdv ▸ deg_mono hFT v)⟩
  · have hsub : vs F ⊆ W := by
      intro t ht
      obtain ⟨e, he, hte⟩ := mem_vs.mp ht
      exact (hT.edge e (hFT he)).1 t hte
    have hcard : (vs F).card ≤ 4 := (Finset.card_le_card hsub).trans (by omega)
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hll _ he (Sym2.mk_isDiag_iff.mpr h)
      have haF : a ∈ vs F := mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩
      have hbF : b ∈ vs F := mem_vs.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩
      have := deg_le_card_vs hll haF
      have := deg_le_card_vs hll hbF
      exact ⟨a, b, hab, haF, hbF, deg_two_of_le hev haF (by omega), deg_two_of_le hev hbF (by omega)⟩

lemma even_cc {R : Finset (Sym2 V)} (hev : EvenDeg R) (t : V) : EvenDeg (cc R t) := by
  intro s
  by_cases hs : (gr R).Reachable t s
  · rw [deg_cc_of_reach hs]; exact hev s
  · rw [deg_eq_zero_iff.mpr]
    intro h
    obtain ⟨e, he, hse⟩ := mem_vs.mp h
    exact hs ((mem_cc.mp he).2 s hse)

/-- **Theorem 3.5** (internal form). -/
theorem hajos_tw3 : ∀ n : ℕ, ∀ F : Finset (Sym2 V), (vs F).card = n → Loopless F → EvenDeg F → PKT 3 F →
    Conn F → HGood F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hll hev hpkt hc
  by_cases hF : F = ∅
  · exact Or.inl hF
  by_cases hcut : ∃ w ∈ vs F, ∃ x ∈ vs F, ∃ y ∈ vs F, x ≠ w ∧ y ≠ w ∧ ¬ (gr (delv F {w})).Reachable x y
  · obtain ⟨w, hw, x, hx, y, hy, hxw, hyw, hnr⟩ := hcut
    have hxs : side F w x x := ⟨hxw, SimpleGraph.Reachable.rfl⟩
    have hys : ¬ side F w x y := fun h => hnr h.2
    set A := sideA F w x with hAdef
    have hAF : A ⊆ F := sideA_subset
    have hvA : (vs A).card < n := by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (vs_mono hAF) |>.mpr ⟨y, hy, fun h => ?_⟩)
      rcases mem_vs_sideA hll h with h | h
      exacts [hyw h, hys h]
    have hvB : (vs (F \ A)).card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (vs_mono Finset.sdiff_subset) |>.mpr
        ⟨x, hx, not_mem_vs_sdiff_of_side hxs⟩)
    have hA := ih _ hvA A rfl (fun e he => hll e (hAF he)) (even_sideA hll hev) (pkt_mono hpkt hAF)
      (conn_sideA hll hxw)
    have hB := ih _ hvB (F \ A) rfl (fun e he => hll e (Finset.sdiff_subset he)) (even_sdiff_sideA hll hev)
      (pkt_mono hpkt Finset.sdiff_subset) (conn_sdiff_sideA hll hc hx hxw)
    have hi : (vs A ∩ vs (F \ A)).card ≤ 1 := by
      refine (Finset.card_le_card (t := {w}) fun t ht => ?_).trans (by simp)
      rw [Finset.mem_inter] at ht
      rcases mem_vs_sideA hll ht.1 with h | h
      · simp [h]
      · exact absurd ht.2 (not_mem_vs_sdiff_of_side h)
    have hU := hgood_union hA hB Finset.disjoint_sdiff hi
    rwa [Finset.union_sdiff_of_subset hAF] at hU
  · have hNC : NoCut F := fun w hw x hx y hy hxw hyw => by
      by_contra h
      exact hcut ⟨w, hw, x, hx, y, hy, hxw, hyw, h⟩
    obtain ⟨u, v, huv, huF, hvF, hdu, hdv⟩ := two_deg_two hll hev hpkt hF
    have h3 := three_le_card hll hev hF
    obtain ⟨c, ⟨hcnd, hc3, hcF⟩, huc, hvc⟩ := whitney hNC h3 hc _ u v rfl huF hvF huv
    set C := (cyc c).toFinset with hCdef
    have hCF : C ⊆ F := fun e he => hcF e (List.mem_toFinset.mp he)
    set R := F \ C with hRdef
    have hdR : ∀ t, deg R t + (if t ∈ c then 2 else 0) = deg F t := fun t => by
      rw [← deg_cyc hcnd hc3 t]; exact deg_sdiff_add hCF t
    have hevR : EvenDeg R := fun t => by
      have h1 := hdR t; have h2 := hev t
      split_ifs at h1 <;> omega
    have huR : u ∉ vs R := by
      rw [← deg_eq_zero_iff]; have := hdR u; simp only [huc, ite_true] at this; omega
    have hvR : v ∉ vs R := by
      rw [← deg_eq_zero_iff]; have := hdR v; simp only [hvc, ite_true] at this; omega
    have hRcard : (vs R).card + 2 ≤ n := by
      rw [← hn]
      exact card_vs_add_two Finset.sdiff_subset huv huF hvF huR hvR
    have hR : HGood R := hgood_of_comps _ R rfl fun t ht => by
      have hlt : (vs (cc R t)).card < n :=
        lt_of_le_of_lt (Finset.card_le_card (vs_mono (comp_subset R t))) (by omega)
      exact ih _ hlt _ rfl (fun e he => hll e (Finset.sdiff_subset (comp_subset R t he))) (even_cc hevR t)
        (pkt_mono hpkt ((comp_subset R t).trans Finset.sdiff_subset)) (conn_cc R t)
    right
    rcases hR with hR0 | ⟨D, hD, hDl⟩
    · have hFC : F = C := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hR0) hCF
      refine ⟨[c], hFC ▸ IsCDec.single hcnd hc3, ?_⟩
      simp only [List.length_singleton]; omega
    · have hDc := (IsCDec.single hcnd hc3).append hD Finset.disjoint_sdiff
      rw [Finset.union_sdiff_of_subset hCF] at hDc
      refine ⟨[c] ++ D, hDc, ?_⟩
      simp only [List.length_append, List.length_singleton]; omega

end LeanAportes.GallaiTwoDegenerate
