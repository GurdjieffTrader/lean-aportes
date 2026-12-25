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

public import LeanAportes.GallaiTreewidthThree.Lovasz

@[expose] public section

/-! # Pyber's theorem, in the form used by the final case of treewidth 3

If the vertices of positive even degree induce a forest, `⌊n/2⌋` paths suffice. The forest is expressed as
degeneracy: every nonempty set of even vertices has one with at most one neighbour in the set.

Our own proof (Pyber's text was not at hand), by induction on the number of edges:
* (A) if an even vertex `u` has exactly one even neighbour `v`, remove `uv` and give it back towards `u` with donor
  `v` (Fan's Lemma 3.4): `v` becomes odd and `u` has no passing neighbours;
* (B) otherwise, the even vertices are independent; if a vertex `x` has even neighbours `S`, remove the edges
  `xS`, give back towards `x` those of some `A ⊆ S` with `|S| ≤ 2|A|` (Fan's Lemma 3.5) and the rest outwards, with
  donor `x`;
* (C) if no vertex has even neighbours, all positive degrees are odd and Lovász applies. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

universe u

variable {V : Type u} [DecidableEq V]

lemma mem_vs_of_edge_right [Fintype V] {F : Finset (Sym2 V)} {u w : V} (h : s(u, w) ∈ F) : w ∈ vs F :=
  mem_vs.mpr ⟨_, h, Sym2.mem_mk_right _ _⟩

lemma mem_vs_of_edge_left [Fintype V] {F : Finset (Sym2 V)} {u w : V} (h : s(u, w) ∈ F) : u ∈ vs F :=
  mem_vs.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩

lemma deg_erase_pair {F : Finset (Sym2 V)} {x y : V} (he : s(x, y) ∈ F) (hxy : x ≠ y) :
    deg F x = deg (F.erase s(x, y)) x + 1 ∧ deg F y = deg (F.erase s(x, y)) y + 1 ∧
    ∀ v, v ≠ x → v ≠ y → deg F v = deg (F.erase s(x, y)) v := by
  have hd := fun v => deg_erase_add he v
  refine ⟨?_, ?_, fun v h1 h2 => ?_⟩
  · have := hd x; rw [if_pos (Sym2.mem_mk_left x y)] at this; omega
  · have := hd y; rw [if_pos (Sym2.mem_mk_right x y)] at this; omega
  · have := hd v
    rw [if_neg (by rw [sym2_mem_pair]; tauto)] at this; omega

/-- Degrees of a star. -/
lemma deg_star (x : V) (S : Finset V) (hx : x ∉ S) (v : V) :
    deg (S.image fun s => s(x, s)) v = if v = x then S.card else if v ∈ S then 1 else 0 := by
  unfold deg
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · split_ifs with h1 h2
    · rw [h1]; congr 1; exact Finset.filter_true_of_mem fun s _ => Sym2.mem_mk_left _ _
    · rw [Finset.card_eq_one]
      refine ⟨v, ?_⟩
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton, sym2_mem_pair, h1, false_or]
      constructor
      · rintro ⟨-, rfl⟩; rfl
      · rintro rfl; exact ⟨h2, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hv
      rw [sym2_mem_pair] at hv
      rcases hv with h | h
      · exact h1 h
      · exact h2 (h ▸ hs)
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    simp only at hab
    rcases Sym2.eq_iff.mp hab with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd (h ▸ ha') hx

/-- Outward star: the edges `rx` are added one by one with donor `x`. -/
theorem outward_star [Fintype V] (x : V) : ∀ (R : Finset V) (F : Finset (Sym2 V)) (D : List (List V)),
    IsDec F D → x ∉ R → (∀ r ∈ R, s(r, x) ∉ F) → R.card ≤ ends D x →
    (∀ r ∈ R, ∀ w, s(r, w) ∈ F → 0 < ends D w) →
    ∃ D', IsDec (F ∪ R.image fun r => s(r, x)) D' ∧ D'.length = D.length := by
  intro R
  refine Finset.induction_on R ?_ ?_
  · intro F D h _ _ _ _
    exact ⟨D, by simpa using h, rfl⟩
  · intro a R haR ih F D h hx hRF hcard hpos
    have hax : a ≠ x := fun e => hx (e ▸ Finset.mem_insert_self _ _)
    have hpass : ((vs F).filter fun w => s(a, w) ∈ F ∧ ends D w = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w - ⟨haw, hw0⟩
      have := hpos a (Finset.mem_insert_self _ _) w haw; omega
    rw [Finset.card_insert_of_notMem haR] at hcard
    obtain ⟨b, hb, D₁, h₁, hl₁, he₁⟩ := multi_donor h a {x} (by simpa using hax)
      (by intro b hb; rw [Finset.mem_singleton] at hb; rw [hb]; exact hRF a (Finset.mem_insert_self _ _))
      (by rw [hpass, Finset.sum_singleton]; omega)
    rw [Finset.mem_singleton] at hb
    rw [hb] at h₁ he₁
    have hx1 : ends D₁ x + 1 = ends D x := by
      have := he₁ x; rw [if_pos rfl, if_neg (Ne.symm hax)] at this; omega
    have hoth : ∀ w, w ≠ x → ends D w ≤ ends D₁ w := by
      intro w hw; have := he₁ w; rw [if_neg hw] at this; split_ifs at this <;> omega
    obtain ⟨D₂, h₂, hl₂⟩ := ih _ _ h₁ (fun hm => hx (Finset.mem_insert_of_mem hm))
      (fun r hr hm => by
        rcases Finset.mem_insert.mp hm with he | he
        · rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact haR (by rw [← h1]; exact hr)
          · exact hx (by rw [← h1]; exact Finset.mem_insert_of_mem hr)
        · exact hRF r (Finset.mem_insert_of_mem hr) he)
      (by omega)
      (fun r hr w hw => by
        rcases Finset.mem_insert.mp hw with he | he
        · rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd (by rw [← h1]; exact hr) haR
          · exact absurd (by rw [← h1]; exact Finset.mem_insert_of_mem hr) hx
        · by_cases hwx : w = x
          · rw [hwx]; have := Finset.card_pos.mpr ⟨r, hr⟩; omega
          · exact lt_of_lt_of_le (hpos r (Finset.mem_insert_of_mem hr) w he) (hoth w hwx))
    refine ⟨D₂, ?_, hl₂.trans hl₁⟩
    convert h₂ using 1
    ext e
    simp only [Finset.mem_union, Finset.mem_insert, Finset.image_insert]
    tauto

/-- Even neighbours of `u`. -/
def evenNbrs [Fintype V] (F : Finset (Sym2 V)) (u : V) : Finset V :=
  (vs F).filter fun w => s(u, w) ∈ F ∧ deg F w % 2 = 0

/-- The vertices of positive even degree induce a forest: every nonempty set of them has one with at most one
neighbour in the set. -/
def EvenForest [Fintype V] (F : Finset (Sym2 V)) : Prop :=
  ∀ X : Finset V, X.Nonempty → (∀ v ∈ X, v ∈ vs F ∧ deg F v % 2 = 0) →
    ∃ v ∈ X, (X.filter fun w => s(v, w) ∈ F).card ≤ 1

theorem pyber_aux [Fintype V] : ∀ (n : ℕ) (F : Finset (Sym2 V)), F.card < n → (∀ v, s(v, v) ∉ F) →
    EvenForest F → ∃ D, IsDec F D ∧ 2 * D.length ≤ (vs F).card := by
  intro n
  induction n with
  | zero => intro F h; omega
  | succ n ih =>
  intro F hn hloop hEF
  have parity_pos : ∀ {G : Finset (Sym2 V)} {D : List (List V)}, IsDec G D → ∀ w, deg G w % 2 = 1 →
      0 < ends D w := by
    intro G D h w hw; have := h.ends_parity w; omega
  by_cases hA : ∃ u ∈ vs F, deg F u % 2 = 0 ∧ (evenNbrs F u).card = 1
  · -- (A) an even vertex with a single even neighbour
    obtain ⟨u, huF, huE, hu1⟩ := hA
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hu1
    have hvmem : v ∈ evenNbrs F u := hv ▸ Finset.mem_singleton_self v
    simp only [evenNbrs, Finset.mem_filter] at hvmem
    obtain ⟨hvF, huv, hvE⟩ := hvmem
    have huv' : u ≠ v := fun h => hloop u (by rwa [← h] at huv)
    obtain ⟨hdu, hdv, hdo⟩ := deg_erase_pair huv huv'
    set F' := F.erase s(u, v) with hF'
    have hloop' : ∀ w, s(w, w) ∉ F' := fun w hw => hloop w (Finset.mem_of_mem_erase hw)
    have hEF' : EvenForest F' := by
      intro X hX hXE
      obtain ⟨w, hw, hwX⟩ := hEF X hX (fun w hw => by
        obtain ⟨hw1, hw2⟩ := hXE w hw
        have hwu : w ≠ u := by rintro rfl; omega
        have hwv : w ≠ v := by rintro rfl; omega
        exact ⟨vs_mono (Finset.erase_subset _ _) hw1, by rw [hdo w hwu hwv]; exact hw2⟩)
      refine ⟨w, hw, le_trans (Finset.card_le_card ?_) hwX⟩
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, Finset.mem_of_mem_erase hz.2⟩
    obtain ⟨D', hD', hlen'⟩ := ih F' (by have := Finset.card_erase_lt_of_mem huv; rw [← hF'] at this; omega) hloop' hEF'
    have hpass : ((vs F').filter fun w => s(u, w) ∈ F' ∧ ends D' w = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w hw ⟨huw, hw0⟩
      have hwv : w ≠ v := by rintro rfl; exact Finset.notMem_erase _ _ huw
      have hwu : w ≠ u := by rintro rfl; exact hloop' w huw
      have hpar := hD'.ends_parity w
      have hwmem : w ∈ evenNbrs F u := by
        simp only [evenNbrs, Finset.mem_filter]
        exact ⟨vs_mono (Finset.erase_subset _ _) hw, Finset.mem_of_mem_erase huw, by rw [hdo w hwu hwv]; omega⟩
      rw [hv, Finset.mem_singleton] at hwmem
      exact hwv hwmem
    obtain ⟨b, hb, D, hD, hl, -⟩ := multi_donor hD' u {v} (by simpa using huv')
      (by intro b hb; rw [Finset.mem_singleton] at hb; rw [hb]; exact Finset.notMem_erase _ _)
      (by rw [hpass, Finset.sum_singleton]; exact parity_pos hD' v (by omega))
    rw [Finset.mem_singleton] at hb
    rw [hb, Finset.insert_erase huv] at hD
    exact ⟨D, hD, by rw [hl]; exact hlen'.trans (Finset.card_le_card (vs_mono (Finset.erase_subset _ _)))⟩
  · -- without (A), the even vertices are independent
    have hindep : ∀ u w, s(u, w) ∈ F → deg F u % 2 = 0 → deg F w % 2 = 0 → False := by
      intro u w huw hu hw
      set X := (vs F).filter fun z => deg F z % 2 = 0 ∧ (evenNbrs F z).Nonempty with hX
      have hwX : w ∈ X := by
        simp only [hX, Finset.mem_filter]
        refine ⟨mem_vs_of_edge_right huw, hw, u, ?_⟩
        simp only [evenNbrs, Finset.mem_filter]
        exact ⟨mem_vs_of_edge_left huw, by rwa [Sym2.eq_swap], hu⟩
      obtain ⟨z, hzX, hz⟩ := hEF X ⟨w, hwX⟩ (fun z hz => by
        simp only [hX, Finset.mem_filter] at hz; exact ⟨hz.1, hz.2.1⟩)
      simp only [hX, Finset.mem_filter] at hzX
      obtain ⟨hzF, hzE, hzN⟩ := hzX
      apply hA
      refine ⟨z, hzF, hzE, le_antisymm ?_ (Finset.card_pos.mpr hzN)⟩
      refine le_trans (Finset.card_le_card ?_) hz
      intro t ht
      simp only [evenNbrs, Finset.mem_filter] at ht
      simp only [Finset.mem_filter, hX]
      refine ⟨⟨ht.1, ht.2.2, z, ?_⟩, ht.2.1⟩
      simp only [evenNbrs, Finset.mem_filter]
      exact ⟨hzF, by rw [Sym2.eq_swap]; exact ht.2.1, hzE⟩
    by_cases hB : ∃ x, (evenNbrs F x).Nonempty
    · -- (B) a vertex `x` with even neighbours `S`
      obtain ⟨x, hxS⟩ := hB
      set S := evenNbrs F x with hS
      have hSmem : ∀ s ∈ S, s ∈ vs F ∧ s(x, s) ∈ F ∧ deg F s % 2 = 0 := by
        intro s hs; simp only [hS, evenNbrs, Finset.mem_filter] at hs; exact ⟨hs.1, hs.2.1, hs.2.2⟩
      have hxS' : x ∉ S := fun h => hloop x (hSmem x h).2.1
      set T := S.image fun s => s(x, s) with hT
      have hTF : T ⊆ F := by
        intro e he; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he; exact (hSmem s hs).2.1
      set F' := F \ T with hF'
      have hdT := deg_star x S hxS'
      have hdeg : ∀ v, deg F v = deg F' v + deg T v := fun v => (deg_sdiff_add hTF v).symm
      have hds : ∀ s ∈ S, deg F s = deg F' s + 1 := fun s hs => by
        rw [hdeg s, hdT s, if_neg (show s ≠ x from fun h => hxS' (h ▸ hs)), if_pos hs]
      have hdo : ∀ v, v ≠ x → v ∉ S → deg F v = deg F' v := fun v h1 h2 => by
        rw [hdeg v, hdT v, if_neg h1, if_neg h2, add_zero]
      have hF'F : F' ⊆ F := Finset.sdiff_subset
      have hloop' : ∀ w, s(w, w) ∉ F' := fun w hw => hloop w (hF'F hw)
      have hSF' : ∀ b ∈ S, s(x, b) ∉ F' := fun b hb h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ hb)
      have hxN : ∀ w, s(x, w) ∈ F' → w ∉ S ∧ deg F w % 2 = 1 := by
        intro w hw
        have hwS : w ∉ S := fun hs => hSF' w hs hw
        refine ⟨hwS, ?_⟩
        by_contra hc
        apply hwS
        simp only [hS, evenNbrs, Finset.mem_filter]
        exact ⟨mem_vs_of_edge_right (hF'F hw), hF'F hw, by omega⟩
      have hEF' : EvenForest F' := by
        intro X hX hXE
        have hXsub : ∀ v ∈ X, v ≠ x → v ∈ vs F ∧ deg F v % 2 = 0 ∧ v ∉ S := by
          intro v hv hvx
          obtain ⟨h1, h2⟩ := hXE v hv
          have hvS : v ∉ S := fun hs => by
            have := (hSmem v hs).2.2; have := hds v hs; omega
          exact ⟨vs_mono hF'F h1, by rw [hdo v hvx hvS]; exact h2, hvS⟩
        by_cases hX' : (X.erase x).Nonempty
        · obtain ⟨v, hv, hvX⟩ := hEF (X.erase x) hX' (fun v hv => by
            obtain ⟨hvx, hvX⟩ := Finset.mem_erase.mp hv
            exact ⟨(hXsub v hvX hvx).1, (hXsub v hvX hvx).2.1⟩)
          obtain ⟨hvx, hvX'⟩ := Finset.mem_erase.mp hv
          refine ⟨v, hvX', le_trans (Finset.card_le_card ?_) hvX⟩
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
          refine ⟨⟨?_, hw.1⟩, hF'F hw.2⟩
          intro hwx
          rw [hwx] at hw
          have h1 := hxN v (by rw [Sym2.eq_swap]; exact hw.2)
          have h2 := (hXsub v hvX' hvx).2.1
          omega
        · have hXx : X = {x} := by
            obtain ⟨z, hz⟩ := hX
            ext t
            constructor
            · intro ht
              by_contra htx
              rw [Finset.mem_singleton] at htx
              exact hX' ⟨t, Finset.mem_erase.mpr ⟨htx, ht⟩⟩
            · intro ht
              rw [Finset.mem_singleton] at ht
              rw [ht]
              by_contra hxX
              exact hX' ⟨z, Finset.mem_erase.mpr ⟨fun h => hxX (h ▸ hz), hz⟩⟩
          refine ⟨x, by rw [hXx]; exact Finset.mem_singleton_self x, ?_⟩
          rw [hXx]
          exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
      have hTne : T.Nonempty := by obtain ⟨s, hs⟩ := hxS; exact ⟨_, Finset.mem_image_of_mem _ hs⟩
      obtain ⟨D', hD', hlen'⟩ := ih F' (by
        have := Finset.card_lt_card (Finset.sdiff_ssubset hTF hTne); rw [← hF'] at this; omega) hloop' hEF'
      have hposS : ∀ b ∈ S, 0 < ends D' b := fun b hb =>
        parity_pos hD' b (by have := hds b hb; have := (hSmem b hb).2.2; omega)
      obtain ⟨A, hAS, hcardA, D₁, hD₁, hl₁, he₁⟩ := inward_star x S hD' hxS' hSF' hposS
      have hpass0 : pass F' D' x = 0 := by
        unfold pass
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro w - ⟨hxw, hw0⟩
        obtain ⟨hwS, hwodd⟩ := hxN w hxw
        have hwx : w ≠ x := by rintro rfl; exact hloop' w hxw
        have := hD'.ends_parity w
        rw [← hdo w hwx hwS] at this
        omega
      rw [hpass0] at hcardA
      have hx1 : ends D₁ x = ends D' x + A.card := by
        have := he₁ x; rw [if_neg (fun h => hxS' (hAS h)), if_pos rfl] at this; omega
      have hAo : ∀ w, w ∉ A → w ≠ x → ends D₁ w = ends D' w := fun w h1 h2 => by
        have := he₁ w; rw [if_neg h1, if_neg h2] at this; omega
      have hsd := Finset.card_sdiff_add_card_eq_card hAS
      obtain ⟨D₂, hD₂, hl₂⟩ := outward_star x (S \ A) _ _ hD₁
        (fun h => hxS' (Finset.mem_sdiff.mp h).1)
        (fun r hr hm => by
          obtain ⟨hrS, hrA⟩ := Finset.mem_sdiff.mp hr
          rcases Finset.mem_union.mp hm with hm | hm
          · exact hSF' r hrS (by rwa [Sym2.eq_swap])
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
            rcases Sym2.eq_iff.mp hae with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact hxS' (by rw [h1]; exact hrS)
            · exact hrA (by rw [← h2]; exact ha))
        (by rw [hx1]; omega)
        (fun r hr w hw => by
          obtain ⟨hrS, hrA⟩ := Finset.mem_sdiff.mp hr
          have hrw : s(r, w) ∈ F' := by
            rcases Finset.mem_union.mp hw with hw | hw
            · exact hw
            · exfalso
              obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hw
              rcases Sym2.eq_iff.mp hae with ⟨h1, -⟩ | ⟨-, h2⟩
              · exact hxS' (by rw [h1]; exact hrS)
              · exact hrA (by rw [← h2]; exact ha)
          have hwx : w ≠ x := by
            intro hwx; rw [hwx] at hrw; exact hSF' r hrS (by rwa [Sym2.eq_swap])
          have hwodd : deg F w % 2 = 1 := by
            by_contra hc
            exact hindep r w (hF'F hrw) (hSmem r hrS).2.2 (by omega)
          have hwS : w ∉ S := fun hs => by have := (hSmem w hs).2.2; omega
          have hwA : w ∉ A := fun ha => hwS (hAS ha)
          rw [hAo w hwA hwx]
          exact parity_pos hD' w (by rw [← hdo w hwx hwS]; exact hwodd))
      refine ⟨D₂, ?_, ?_⟩
      · convert hD₂ using 1
        ext e
        simp only [Finset.mem_union, Finset.mem_image, hF', hT, Finset.mem_sdiff]
        constructor
        · intro he
          by_cases heT : ∃ s ∈ S, s(x, s) = e
          · obtain ⟨s, hs, rfl⟩ := heT
            by_cases hsA : s ∈ A
            · exact Or.inl (Or.inr ⟨s, hsA, rfl⟩)
            · exact Or.inr ⟨s, ⟨hs, hsA⟩, Sym2.eq_swap⟩
          · exact Or.inl (Or.inl ⟨he, heT⟩)
        · rintro ((⟨he, -⟩ | ⟨a, ha, rfl⟩) | ⟨r, ⟨hr, -⟩, rfl⟩)
          · exact he
          · exact (hSmem a (hAS ha)).2.1
          · rw [Sym2.eq_swap]; exact (hSmem r hr).2.1
      · rw [hl₂, hl₁]; exact hlen'.trans (Finset.card_le_card (vs_mono hF'F))
    · -- (C) no vertex has even neighbours: Lovász
      have hodd : ∀ v ∈ vs F, deg F v % 2 = 1 := by
        intro v hv
        by_contra hc
        obtain ⟨e, he, hve⟩ := mem_vs.mp hv
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
        apply hB
        refine ⟨w, v, ?_⟩
        simp only [evenNbrs, Finset.mem_filter]
        exact ⟨hv, by rwa [Sym2.eq_swap], by omega⟩
      obtain ⟨D, hD, hlen⟩ := lovasz F hloop hodd
      exact ⟨D, hD, hlen.le⟩

/-- Pyber's theorem: if the vertices of positive even degree induce a forest, `⌊n/2⌋` paths suffice. -/
theorem pyber [Fintype V] (F : Finset (Sym2 V)) (hloop : ∀ v, s(v, v) ∉ F) (hEF : EvenForest F) :
    ∃ D, IsDec F D ∧ 2 * D.length ≤ (vs F).card :=
  pyber_aux _ F (Nat.lt_succ_self _) hloop hEF

end LeanAportes.GallaiTwoDegenerate
