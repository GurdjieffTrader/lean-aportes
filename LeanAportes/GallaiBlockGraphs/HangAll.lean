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

public import LeanAportes.GallaiBlockGraphs.HangOne

@[expose] public section

/-! # A clique with rooted pieces hanging from its vertices

`K` is a clique with a root `y`; on every other vertex `w` hangs a piece `U w` with edges `E w`,
the pieces meeting `K` and each other only at their roots. Hanging them one at a time on a clique
decomposition gives a decomposition of the whole, and choosing which vertices of an odd clique
carry the path ends (those whose pieces need them) gives the three states at `y`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

lemma bnd_triv (k d e : ℕ) : bnd k 1 d e = 0 := by simp [bnd]

lemma bnd_two_B {n d e : ℕ} (hB : 2 * d = n ∧ 1 ≤ e) : bnd 2 n d e ≤ -1 := by
  unfold bnd; split_ifs <;> (try simp only [not_and_or, not_not, ne_eq, not_le] at *) <;> omega

lemma bnd_two_good {n d e : ℕ} (hg : n ≠ 1 ∧ ¬ (2 * d = n ∧ 1 ≤ e)) : bnd 2 n d e ≤ -2 := by
  unfold bnd; rw [if_neg hg.1, if_neg hg.2, if_pos rfl]

lemma bnd_two_le (n d e : ℕ) : bnd 2 n d e ≤ 0 := by
  unfold bnd; split_ifs <;> (try simp only [not_and_or, not_not, ne_eq, not_le] at *) <;> omega

lemma bnd_zero_le (n d e : ℕ) : bnd 0 n d e ≤ 1 := by
  unfold bnd; split_ifs <;> (try simp only [not_and_or, not_not, ne_eq, not_le] at *) <;> omega

lemma bnd_zero_nB {n d e : ℕ} (hnB : ¬ (2 * d = n ∧ 1 ≤ e)) : bnd 0 n d e ≤ 0 := by
  unfold bnd; split_ifs <;> (try simp only [not_and_or, not_not, ne_eq, not_le] at *) <;> omega

lemma bnd_one (n d e : ℕ) : bnd 1 n d e ≤ 0 := by
  unfold bnd; split_ifs <;> (try simp only [not_and_or, not_not, ne_eq, not_le] at *) <;> omega

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma vs_clq_subset (K : Finset V) : vs (clq K) ⊆ K := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_vs.mp hv
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_clq] at he
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    exacts [he.1, he.2.1]

lemma mem_vs_clq {K : Finset V} (hK : 2 ≤ K.card) {w : V} (hw : w ∈ K) : w ∈ vs (clq K) := by
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ K, u ≠ w := by
    by_contra hc
    push_neg at hc
    have : K ⊆ {w} := fun u hu => Finset.mem_singleton.mpr (hc u hu)
    have := Finset.card_le_card this
    simp at this; omega
  exact mem_vs.mpr ⟨s(w, u), mk_mem_clq.mpr ⟨hw, hu, hne.symm⟩, Sym2.mem_mk_left _ _⟩

lemma mem_vs_biUnion {ι : Type*} [DecidableEq ι] {W : Finset ι} {E : ι → Finset (Sym2 V)} {v : V}
    (hv : v ∈ vs (W.biUnion E)) : ∃ w ∈ W, v ∈ vs (E w) := by
  obtain ⟨e, he, hve⟩ := mem_vs.mp hv
  obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
  exact ⟨w, hw, mem_vs.mpr ⟨e, hew, hve⟩⟩

/-- Data of a clique `K` rooted at `y` with a piece on each other vertex. -/
structure Hang (K : Finset V) (y : V) where
  U : V → Finset V
  E : V → Finset (Sym2 V)
  D : V → List (List V)
  dec : ∀ w ∈ K.erase y, IsDec (E w) (D w)
  vsE : ∀ w ∈ K.erase y, vs (E w) ⊆ U w
  root : ∀ w ∈ K.erase y, w ∈ U w
  onK : ∀ w ∈ K.erase y, ∀ v ∈ U w, v ∈ K → v = w
  disj : ∀ w ∈ K.erase y, ∀ w' ∈ K.erase y, w ≠ w' → Disjoint (U w) (U w')
  st : ∀ w ∈ K.erase y, st (U w).card (D w).length (ends (D w) w)
  triv : ∀ w ∈ K.erase y, (U w).card = 1 → D w = []
  nt : ∀ w ∈ K.erase y, 2 ≤ (U w).card → w ∈ vs (E w)

variable {K : Finset V} {y : V}

/-- Hanging the pieces of `W` one at a time. -/
theorem hang_all (H : Hang K y) (hK : 2 ≤ K.card) {DK : List (List V)} (hDK : IsDec (clq K) DK)
    (heK : ∀ v, ends DK v ≤ 2) :
    ∀ W : Finset V, W ⊆ K.erase y → ∃ D, IsDec (clq K ∪ W.biUnion H.E) D ∧
      (2 * D.length : ℤ) - ∑ w ∈ W, (((H.U w).card : ℤ) - 1) ≤
        2 * DK.length + ∑ w ∈ W, bnd (ends DK w) (H.U w).card (H.D w).length (ends (H.D w) w) ∧
      ∀ v ∈ K, v ∉ W → ends D v = ends DK v := by
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨DK, by simpa using hDK, by simp, fun _ _ _ => rfl⟩
  | insert w W hw ih =>
    intro hsub
    have hwO : w ∈ K.erase y := hsub (Finset.mem_insert_self _ _)
    have hWO : W ⊆ K.erase y := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    obtain ⟨D, hD, hineq, hends⟩ := ih hWO
    have hwK : w ∈ K := Finset.mem_of_mem_erase hwO
    have hsep : ∀ v, v ∈ vs (clq K ∪ W.biUnion H.E) → v ∈ vs (H.E w) → v = w := by
      intro v hv1 hv2
      have hvU : v ∈ H.U w := H.vsE w hwO hv2
      rw [vs_union, Finset.mem_union] at hv1
      rcases hv1 with hv1 | hv1
      · exact H.onK w hwO v hvU (vs_clq_subset K hv1)
      · obtain ⟨w', hw', hvw'⟩ := mem_vs_biUnion hv1
        have hne : w ≠ w' := fun h => hw (h ▸ hw')
        exact absurd (H.vsE w' (hWO hw') hvw')
          (Finset.disjoint_left.mp (H.disj w hwO w' (hWO hw') hne) hvU)
    have hwG : w ∈ vs (clq K ∪ W.biUnion H.E) :=
      vs_mono Finset.subset_union_left (mem_vs_clq hK hwK)
    have hew : ends D w = ends DK w := hends w hwK hw
    have hn1 : 1 ≤ (H.U w).card := Finset.card_pos.mpr ⟨w, H.root w hwO⟩
    obtain ⟨D'', hD'', hle, hv⟩ := glue_one hD (H.dec w hwO) hsep hwG (by rw [hew]; exact heK w)
      (H.st w hwO) (H.triv w hwO) (H.nt w hwO) hn1
    refine ⟨D'', ?_, ?_, fun v hvK hvW => ?_⟩
    · have : clq K ∪ W.biUnion H.E ∪ H.E w = clq K ∪ (insert w W).biUnion H.E := by
        rw [Finset.biUnion_insert]; ext; simp only [Finset.mem_union]; tauto
      rwa [this] at hD''
    · rw [Finset.sum_insert hw, Finset.sum_insert hw]
      rw [hew] at hle
      push_cast at hle ⊢
      linarith
    · have hvw : v ≠ w := fun h => hvW (h ▸ Finset.mem_insert_self _ _)
      have hvW' : v ∉ W := fun h => hvW (Finset.mem_insert_of_mem h)
      rw [hv v hvw, hends v hvK hvW', ends_eq_zero_of_not_mem_vs (H.dec w hwO) (fun h =>
        hvw (H.onK w hwO v (H.vsE w hwO h) hvK))]
      simp

/-- **The piece case**: the three states at `y`, the third only when every piece is a single
vertex. -/
theorem hang_state (H : Hang K y) (hy : y ∈ K) (hK : 2 ≤ K.card) :
    ∃ D, IsDec (clq K ∪ (K.erase y).biUnion H.E) D ∧
      let n := K.card + ∑ w ∈ K.erase y, ((H.U w).card - 1)
      (2 * D.length + 1 ≤ n ∨ (2 * D.length ≤ n ∧ 1 ≤ ends D y) ∨
        (2 * D.length ≤ n + 1 ∧ 2 ≤ ends D y ∧ ∀ w ∈ K.erase y, (H.U w).card = 1)) := by
  set O := K.erase y with hO
  have hyO : y ∉ O := Finset.notMem_erase y K
  have hOc : O.card + 1 = K.card := Finset.card_erase_add_one hy
  have hn1 : ∀ w ∈ O, 1 ≤ (H.U w).card := fun w hw => Finset.card_pos.mpr ⟨w, H.root w hw⟩
  -- the sum of the sizes, as an integer
  have hsum : ((∑ w ∈ O, ((H.U w).card - 1) : ℕ) : ℤ) = ∑ w ∈ O, (((H.U w).card : ℤ) - 1) := by
    push_cast [Finset.sum_congr rfl (fun w hw => Nat.cast_sub (hn1 w hw))]
    rfl
  let B : V → Prop := fun w => 2 * (H.D w).length = (H.U w).card ∧ 1 ≤ ends (H.D w) w
  let good : V → Prop := fun w => (H.U w).card ≠ 1 ∧ ¬ B w
  rcases Nat.even_or_odd K.card with ⟨h, hh⟩ | ⟨h, hh⟩
  · -- even clique: every vertex an end once
    obtain ⟨DK, hDK, hlen, hends⟩ := clique_even (h := h) (K := K) (by omega) (by omega)
    obtain ⟨D, hD, hle, hv⟩ := hang_all H hK hDK (fun v => by rw [hends v]; split_ifs <;> omega) O
      subset_rfl
    refine ⟨D, hD, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · have : ∑ w ∈ O, bnd (ends DK w) (H.U w).card (H.D w).length (ends (H.D w) w) ≤ 0 := by
        apply Finset.sum_nonpos
        intro w hw
        rw [hends w, if_pos (Finset.mem_of_mem_erase hw)]
        exact bnd_one _ _ _
      have := hsum
      zify
      push_cast at this ⊢
      linarith
    · rw [hv y hy hyO, hends y, if_pos hy]
  · -- odd clique
    have hh1 : 1 ≤ h := by omega
    have hOcard : O.card = 2 * h := by omega
    set Bs := O.filter B with hBs
    have hbO : Bs.card ≤ 2 * h := hOcard ▸ Finset.card_filter_le _ _
    by_cases hb : Bs.card ≤ h
    · -- the ends go to `y` and to every piece of the second kind
      obtain ⟨s0, hs0O, hs0c, hs0⟩ : ∃ s0 ⊆ O, s0.card ≤ h ∧ Bs ⊆ s0 ∧
          (Bs.card = 0 → (∃ w ∈ O, good w) → ∃ w ∈ s0, good w) := by
        by_cases hb0 : Bs.card = 0
        · by_cases hg : ∃ w ∈ O, good w
          · obtain ⟨w0, hw0, hg0⟩ := hg
            refine ⟨{w0}, by simpa using hw0, by simp; omega, ?_, fun _ _ => ⟨w0, by simp, hg0⟩⟩
            rw [Finset.card_eq_zero] at hb0; rw [hb0]; exact Finset.empty_subset _
          · exact ⟨Bs, Finset.filter_subset _ _, hb, subset_rfl, fun _ h => absurd h hg⟩
        · exact ⟨Bs, Finset.filter_subset _ _, hb, subset_rfl, fun h => absurd h hb0⟩
      obtain ⟨S', hs0S', hS'O, hS'c⟩ :=
        Finset.exists_subsuperset_card_eq hs0O hs0c (by omega)
      have hyS' : y ∉ S' := fun h => hyO (hS'O h)
      set S := insert y S'
      have hSK : S ⊆ K := Finset.insert_subset hy (hS'O.trans (Finset.erase_subset _ _))
      have hSc : S.card = h + 1 := by rw [Finset.card_insert_of_notMem hyS', hS'c]
      obtain ⟨DK, hDK, hlen, hends⟩ := clique_odd (K := K) (S := S) hh1 (by omega) hSK hSc
      obtain ⟨D, hD, hle, hv⟩ := hang_all H hK hDK (fun v => by rw [hends v]; split_ifs <;> omega) O
        subset_rfl
      have hterm : ∀ w ∈ O, bnd (ends DK w) (H.U w).card (H.D w).length (ends (H.D w) w) ≤
          -(if B w then 1 else 0) - 2 * (if w ∈ S' ∧ good w then 1 else 0) := by
        intro w hw
        have hwy : w ≠ y := Finset.ne_of_mem_erase hw
        rw [hends w]
        by_cases hwS : w ∈ S'
        · have hin : w ∈ S := Finset.mem_insert_of_mem hwS
          rw [if_pos hin]
          by_cases hBw : B w
          · rw [if_pos hBw, if_neg (fun h => h.2.2 hBw)]
            have := bnd_two_B hBw; linarith
          · by_cases hg : good w
            · rw [if_neg hBw, if_pos ⟨hwS, hg⟩]
              have := bnd_two_good hg; linarith
            · rw [if_neg hBw, if_neg (fun h => hg h.2)]
              have := bnd_two_le (H.U w).card (H.D w).length (ends (H.D w) w); linarith
        · have hout : w ∉ S := by simp [S, hwy, hwS]
          have hnB : ¬ B w := fun hB => hwS (hs0S' (hs0.1 (by
            rw [hBs, Finset.mem_filter]; exact ⟨hw, hB⟩)))
          rw [if_neg hout, if_neg hnB, if_neg (fun h => hwS h.1)]
          have := bnd_zero_nB hnB; linarith
      have hsumle := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_boole] at hsumle
      have hBcard : (O.filter B).card = Bs.card := rfl
      have hyends : ends D y = 2 := by rw [hv y hy hyO, hends y, if_pos (Finset.mem_insert_self _ _)]
      refine ⟨D, hD, ?_⟩
      simp only
      by_cases hb0 : Bs.card = 0
      · by_cases hg : ∃ w ∈ O, good w
        · obtain ⟨w0, hw0S, hg0⟩ := hs0.2 hb0 hg
          have hpos : 1 ≤ (O.filter fun w => w ∈ S' ∧ good w).card :=
            Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hS'O (hs0S' hw0S), hs0S' hw0S, hg0⟩⟩
          left
          have := hsum
          zify
          push_cast at this hsumle hle hpos ⊢
          rw [hBcard] at hsumle
          linarith
        · right; right
          refine ⟨?_, by omega, fun w hw => ?_⟩
          · have := hsum
            zify
            push_cast at this hsumle hle ⊢
            linarith
          · by_contra hc
            have hnB : ¬ B w := fun hB => by
              have : w ∈ Bs := Finset.mem_filter.mpr ⟨hw, hB⟩
              rw [Finset.card_eq_zero] at hb0; rw [hb0] at this; simp at this
            exact hg ⟨w, hw, hc, hnB⟩
      · right; left
        refine ⟨?_, by omega⟩
        have := hsum
        zify
        push_cast at this hsumle hle ⊢
        rw [hBcard] at hsumle
        have : (1 : ℤ) ≤ Bs.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb0
        linarith
    · -- the ends go to `h + 1` pieces of the second kind
      obtain ⟨S, hSB, hSc⟩ := Finset.exists_subset_card_eq (s := Bs) (n := h + 1) (by omega)
      have hSO : S ⊆ O := hSB.trans (Finset.filter_subset _ _)
      have hSK : S ⊆ K := hSO.trans (Finset.erase_subset _ _)
      obtain ⟨DK, hDK, hlen, hends⟩ := clique_odd (K := K) (S := S) hh1 (by omega) hSK hSc
      obtain ⟨D, hD, hle, hv⟩ := hang_all H hK hDK (fun v => by rw [hends v]; split_ifs <;> omega) O
        subset_rfl
      have hterm : ∀ w ∈ O, bnd (ends DK w) (H.U w).card (H.D w).length (ends (H.D w) w) ≤
          (if B w ∧ w ∉ S then 1 else 0) - (if w ∈ S then 1 else 0) := by
        intro w hw
        rw [hends w]
        by_cases hwS : w ∈ S
        · have hB : B w := (Finset.mem_filter.mp (hSB hwS)).2
          rw [if_pos hwS, if_neg (fun h => h.2 hwS), if_pos hwS]
          have := bnd_two_B hB; linarith
        · rw [if_neg hwS, if_neg hwS]
          by_cases hBw : B w
          · rw [if_pos ⟨hBw, hwS⟩]
            have := bnd_zero_le (H.U w).card (H.D w).length (ends (H.D w) w); linarith
          · rw [if_neg (fun h => hBw h.1)]
            have := bnd_zero_nB hBw; linarith
      have hsumle := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hsumle
      have hS1 : (O.filter fun w => w ∈ S).card = h + 1 := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSO, hSc]
      have hS2 : (O.filter fun w => B w ∧ w ∉ S).card + (h + 1) = Bs.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := Bs) (fun w => w ∈ S),
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSB, hSc, hBs, Finset.filter_filter]
        omega
      refine ⟨D, hD, Or.inl ?_⟩
      have := hsum
      zify
      rw [hS1] at hsumle
      push_cast at this hsumle hle ⊢
      have hS2' : ((O.filter fun w => B w ∧ w ∉ S).card : ℤ) + (h + 1) = Bs.card := by
        exact_mod_cast hS2
      have hbO' : (Bs.card : ℤ) ≤ 2 * h := by exact_mod_cast hbO
      linarith

end LeanAportes.GallaiTwoDegenerate

end
