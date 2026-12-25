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

public import LeanAportes.GallaiTreewidthThree.FiveCycle

@[expose] public section

/-! # Lemma 2.11: double lifting

Absorbing lifted components: a good component, triangle or K5− with an edge `xy` lifted over `v` (which touches
what is already decomposed) adds at most half of its vertices; with two lifted edges in the same good or K5−
component, the same holds. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma mem_vs_sub1 {C : Finset (Sym2 V)} {x y v w : V} (hw : w ∈ vs (sub1 C x y v)) :
    w ∈ vs C ∨ w = x ∨ w = v ∨ w = y := by
  obtain ⟨e, he, hwe⟩ := mem_vs.mp hw
  simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨-, he⟩ | rfl | rfl
  · exact Or.inl (mem_vs.mpr ⟨e, he, hwe⟩)
  · rcases Sym2.mem_iff.mp hwe with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases Sym2.mem_iff.mp hwe with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- Absorb a component with one lifted edge. -/
theorem absorb1 {H0 C : Finset (Sym2 V)} {D0 : List (List V)} {x y v : V} (hD0 : IsDec H0 D0)
    (hC : Good C ∨ IsK3 C ∨ IsK5m C) (hxyC : s(x, y) ∈ C) (hxy : x ≠ y) (hvC : v ∉ vs C) (hvH : v ∈ vs H0)
    (hdisj : Disjoint H0 (sub1 C x y v)) :
    ∃ D, IsDec (H0 ∪ sub1 C x y v) D ∧ 2 * D.length ≤ 2 * D0.length + (vs C).card := by
  rcases hC with ⟨D1, hD1, hl1⟩ | hk | hk
  · obtain ⟨D2, hD2, hl2⟩ := hD1.subdivide hxyC hxy hvC
    refine ⟨D0 ++ D2, hD0.append hD2 hdisj, ?_⟩
    simp only [List.length_append]; omega
  · obtain ⟨t, htx, hty, hCt⟩ := tri_eq_of_mem hk hxyC hxy
    have hxC : x ∈ vs C := mem_vs.mpr ⟨_, hxyC, Sym2.mem_mk_left _ _⟩
    have hyC : y ∈ vs C := mem_vs.mpr ⟨_, hxyC, Sym2.mem_mk_right _ _⟩
    have htC : t ∈ vs C := by rw [hCt]; exact mem_vs.mpr ⟨s(x, t), by simp [tri], Sym2.mem_mk_right _ _⟩
    have hvx : v ≠ x := by rintro rfl; exact hvC hxC
    have hvy : v ≠ y := by rintro rfl; exact hvC hyC
    have hvt : v ≠ t := by rintro rfl; exact hvC htC
    have hnd : [x, v, y, t].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, not_false_eq_true]
      exact ⟨⟨Ne.symm hvx, hxy, Ne.symm htx⟩, ⟨hvy, hvt⟩, Ne.symm hty⟩
    have hcyc := cyc4_sub1 (v := v) hxy htx hty
    obtain ⟨D1, hD1, hl1⟩ := add_short_cycle hD0 hnd (by simp) (by simp)
      (fun f hf hfH => by
        have hf' : f ∈ sub1 C x y v := by rw [hCt, ← hcyc]; exact List.mem_toFinset.mpr hf
        exact Finset.disjoint_left.mp hdisj hfH hf')
      ⟨v, by simp, hvH⟩
    refine ⟨D1, by rw [hcyc, ← hCt] at hD1; exact hD1, ?_⟩
    have h3 : 3 ≤ (vs C).card := by rw [hCt]; exact card_vs_tri hxy (Ne.symm hty) (Ne.symm htx)
    omega
  · obtain ⟨u', v', x', y', z', h5, hC5⟩ := hk
    have hw : v ∉ ({u', v', x', y', z'} : Finset V) := fun h' => hvC (hC5 ▸ k5m_sub_vs h')
    obtain ⟨D1, hD1, hl1⟩ := k5m_sub1 h5 hw (hC5 ▸ hxyC)
    rw [← hC5] at hD1
    refine ⟨D0 ++ D1, hD0.append hD1 hdisj, ?_⟩
    have := card_vs_k5m h5
    rw [← hC5] at this
    simp only [List.length_append]; omega

/-- Absorb a good or K5− component with two lifted edges. -/
theorem absorb2 {H0 C : Finset (Sym2 V)} {D0 : List (List V)} {x y v a b u : V} (hD0 : IsDec H0 D0)
    (hC : Good C ∨ IsK5m C) (hxyC : s(x, y) ∈ C) (habC : s(a, b) ∈ C) (hxy : x ≠ y) (hab : a ≠ b)
    (hne : s(a, b) ≠ s(x, y)) (hvC : v ∉ vs C) (huC : u ∉ vs C) (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hdisj : Disjoint H0 (sub1 (sub1 C x y v) a b u)) :
    ∃ D, IsDec (H0 ∪ sub1 (sub1 C x y v) a b u) D ∧ 2 * D.length ≤ 2 * D0.length + (vs C).card := by
  have hab1 : s(a, b) ∈ sub1 C x y v := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, habC⟩)
  have hu1 : u ∉ vs (sub1 C x y v) := by
    intro h'
    rcases mem_vs_sub1 h' with h'' | h'' | h'' | h''
    · exact huC h''
    · exact hux h''
    · exact huv h''
    · exact huy h''
  rcases hC with ⟨D1, hD1, hl1⟩ | ⟨u', v', x', y', z', h5, hC5⟩
  · obtain ⟨D2, hD2, hl2⟩ := hD1.subdivide hxyC hxy hvC
    obtain ⟨D3, hD3, hl3⟩ := hD2.subdivide hab1 hab hu1
    refine ⟨D0 ++ D3, hD0.append hD3 hdisj, ?_⟩
    simp only [List.length_append]; omega
  · have hw : v ∉ ({u', v', x', y', z'} : Finset V) := fun h' => hvC (hC5 ▸ k5m_sub_vs h')
    obtain ⟨D1, hD1, hl1⟩ := k5m_sub1 h5 hw (hC5 ▸ hxyC)
    rw [← hC5] at hD1
    obtain ⟨D3, hD3, hl3⟩ := hD1.subdivide hab1 hab hu1
    refine ⟨D0 ++ D3, hD0.append hD3 hdisj, ?_⟩
    have := card_vs_k5m h5
    rw [← hC5] at this
    simp only [List.length_append]; omega

/-- The graph with two liftings: `x v y` and `a u b`, removing the edges of `P`. -/
def lift2 (F : Finset (Sym2 V)) (P : List V) (x v y a u b : V) : Finset (Sym2 V) :=
  insert s(x, y) (insert s(a, b) ((F \ (pedges P).toFinset).filter
    (fun f => f ≠ s(x, v) ∧ f ≠ s(v, y) ∧ f ≠ s(a, u) ∧ f ≠ s(u, b))))

lemma mem_lift2 {F : Finset (Sym2 V)} {P : List V} {x v y a u b : V} {f : Sym2 V} :
    f ∈ lift2 F P x v y a u b ↔ f = s(x, y) ∨ f = s(a, b) ∨
      (f ≠ s(x, v) ∧ f ≠ s(v, y) ∧ f ≠ s(a, u) ∧ f ≠ s(u, b) ∧ f ∈ F ∧ f ∉ pedges P) := by
  simp only [lift2, Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset]
  tauto

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Lemma 2.11: the path `P` goes from `u` to `v`; lifting `x v y` and `a u b` isolates `u` and `v`. -/
theorem lift_two (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te)
    {P : List V} (hP : IsP P) (hPF : ∀ e ∈ pedges P, e ∈ F) {x v y a u b : V}
    (hPu : P.head? = some u) (hPv : P.getLast? = some v)
    (hxv : s(x, v) ∈ F) (hvy : s(v, y) ∈ F) (hau : s(a, u) ∈ F) (hub : s(u, b) ∈ F)
    (hxvP : s(x, v) ∉ pedges P) (hvyP : s(v, y) ∉ pedges P) (hauP : s(a, u) ∉ pedges P)
    (hubP : s(u, b) ∉ pedges P) (hxy : x ≠ y) (hab : a ≠ b)
    (hxyF : s(x, y) ∈ F → s(x, y) ∈ pedges P) (habF : s(a, b) ∈ F → s(a, b) ∈ pedges P)
    (hNv : ¬ (s(v, a) ∈ F ∧ s(v, b) ∈ F) ∨ ¬ IsK3 (cc (lift2 F P x v y a u b) x)) (hne : s(a, b) ≠ s(x, y))
    (hGT : lift2 F P x v y a u b ⊆ Te)
    (hv : v ∉ vs (lift2 F P x v y a u b)) (hu : u ∉ vs (lift2 F P x v y a u b)) (huv : u ≠ v) : False := by
  have hll := h.loopless
  have hxyG : s(x, y) ∈ lift2 F P x v y a u b := mem_lift2.mpr (Or.inl rfl)
  have habG : s(a, b) ∈ lift2 F P x v y a u b := mem_lift2.mpr (Or.inr (Or.inl rfl))
  have hxG : x ∈ vs (lift2 F P x v y a u b) := mem_vs.mpr ⟨_, hxyG, Sym2.mem_mk_left _ _⟩
  have hyG : y ∈ vs (lift2 F P x v y a u b) := mem_vs.mpr ⟨_, hxyG, Sym2.mem_mk_right _ _⟩
  have haG : a ∈ vs (lift2 F P x v y a u b) := mem_vs.mpr ⟨_, habG, Sym2.mem_mk_left _ _⟩
  have hbG : b ∈ vs (lift2 F P x v y a u b) := mem_vs.mpr ⟨_, habG, Sym2.mem_mk_right _ _⟩
  have hvx : v ≠ x := fun h' => hv (h' ▸ hxG)
  have hvy' : v ≠ y := fun h' => hv (h' ▸ hyG)
  have hva : v ≠ a := fun h' => hv (h' ▸ haG)
  have hvb : v ≠ b := fun h' => hv (h' ▸ hbG)
  have hux : u ≠ x := fun h' => hu (h' ▸ hxG)
  have huy : u ≠ y := fun h' => hu (h' ▸ hyG)
  have hua : u ≠ a := fun h' => hu (h' ▸ haG)
  have hub' : u ≠ b := fun h' => hu (h' ▸ hbG)
  have hvF : v ∈ vs F := mem_vs.mpr ⟨_, hxv, Sym2.mem_mk_right _ _⟩
  have huF : u ∈ vs F := mem_vs.mpr ⟨_, hau, Sym2.mem_mk_right _ _⟩
  have hGF : vs (lift2 F P x v y a u b) ⊆ vs F := by
    intro w hw
    obtain ⟨f, hf, hwf⟩ := mem_vs.mp hw
    rcases mem_lift2.mp hf with rfl | rfl | ⟨-, -, -, -, hfF, -⟩
    · rcases Sym2.mem_iff.mp hwf with rfl | rfl
      · exact mem_vs.mpr ⟨_, hxv, Sym2.mem_mk_left _ _⟩
      · exact mem_vs.mpr ⟨_, hvy, Sym2.mem_mk_right _ _⟩
    · rcases Sym2.mem_iff.mp hwf with rfl | rfl
      · exact mem_vs.mpr ⟨_, hau, Sym2.mem_mk_left _ _⟩
      · exact mem_vs.mpr ⟨_, hub, Sym2.mem_mk_right _ _⟩
    · exact mem_vs.mpr ⟨f, hfF, hwf⟩
  have hinG : ∀ f ∈ F, f ∉ pedges P → f ≠ s(x, v) → f ≠ s(v, y) → f ≠ s(a, u) → f ≠ s(u, b) →
      f ∈ lift2 F P x v y a u b :=
    fun f hf hfP h1 h2 h3 h4 => mem_lift2.mpr (Or.inr (Or.inr ⟨h1, h2, h3, h4, hf, hfP⟩))
  have hGe : ∀ f ∈ lift2 F P x v y a u b, f ≠ s(x, y) → f ≠ s(a, b) → f ∈ F ∧ f ∉ pedges P := by
    intro f hf h1 h2
    rcases mem_lift2.mp hf with h' | h' | ⟨-, -, -, -, hfF, hfP⟩
    · exact absurd h' h1
    · exact absurd h' h2
    · exact ⟨hfF, hfP⟩
  have hvP : v ∈ P := List.mem_of_getLast? hPv
  have huP : u ∈ P := List.mem_of_mem_head? hPu
  have hvH0 : v ∈ vs (pedges P).toFinset := (IsDec.single hP).vmem (List.mem_singleton_self _) hvP
  have huH0 : u ∈ vs (pedges P).toFinset := (IsDec.single hP).vmem (List.mem_singleton_self _) huP
  -- common closing step
  have finish : ∀ (Y : Finset V) (H : Finset (Sym2 V)) (D : List (List V)), IsDec H D →
      2 * D.length ≤ Y.card + 2 → H ⊆ F → s(x, v) ∈ H → Y ⊆ vs F → v ∉ Y → u ∉ Y →
      (∀ f ∈ F \ H, ∀ w ∈ f, w ∉ insert v (insert u Y)) → False := by
    intro Y H D hD hlen hHF hxvH hYF hvY huY hout
    have hXF : insert v (insert u Y) ⊆ vs F := Finset.insert_subset hvF (Finset.insert_subset huF hYF)
    have hXc : (insert v (insert u Y)).card = Y.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem huY]
      simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm huv, hvY⟩
    have hb := iso_bound hXF hout
    have hDne : D ≠ [] := by
      rintro rfl
      have := (hD.2.2 _).mpr hxvH
      simp at this
    exact h.no_red hHF hD hDne (by omega)
  have mkout : ∀ (Y : Finset V) (K H : Finset (Sym2 V)), (∀ e ∈ pedges P, e ∈ H) → s(x, v) ∈ H →
      s(v, y) ∈ H → s(a, u) ∈ H → s(u, b) ∈ H → (∀ f ∈ K, f ≠ s(x, y) → f ≠ s(a, b) → f ∈ H) →
      (∀ f ∈ lift2 F P x v y a u b, ∀ w ∈ f, w ∈ Y → f ∈ K) →
      ∀ f ∈ F \ H, ∀ w ∈ f, w ∉ insert v (insert u Y) := by
    intro Y K H hPH h1 h2 h3 h4 hKH hYK f hf w hwf hwX
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    have hfP : f ∉ pedges P := fun h' => hfH (hPH f h')
    have hfG := hinG f hfF hfP (fun h' => hfH (h' ▸ h1)) (fun h' => hfH (h' ▸ h2)) (fun h' => hfH (h' ▸ h3))
      (fun h' => hfH (h' ▸ h4))
    have hwG : w ∈ vs (lift2 F P x v y a u b) := mem_vs.mpr ⟨f, hfG, hwf⟩
    simp only [Finset.mem_insert] at hwX
    rcases hwX with rfl | rfl | hwY
    · exact hv hwG
    · exact hu hwG
    · refine hfH (hKH f (hYK f hfG w hwf hwY) (fun h' => hfP ?_) (fun h' => hfP ?_))
      · subst h'; exact hxyF hfF
      · subst h'; exact habF hfF
  -- the component of `xy`
  have hC1G := comp_subset (lift2 F P x v y a u b) x
  have hxyC1 : s(x, y) ∈ cc (lift2 F P x v y a u b) x :=
    edge_mem_comp hxyG (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl
  have hvC1 : v ∉ vs (cc (lift2 F P x v y a u b) x) := fun h' => hv (vs_mono hC1G h')
  have huC1 : u ∉ vs (cc (lift2 F P x v y a u b) x) := fun h' => hu (vs_mono hC1G h')
  have hC1F : vs (cc (lift2 F P x v y a u b) x) ⊆ vs F := (vs_mono hC1G).trans hGF
  have hlt1 : (vs (cc (lift2 F P x v y a u b) x)).card < (vs F).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hC1F).mpr ⟨v, hvF, hvC1⟩)
  have hYK1 : ∀ f ∈ lift2 F P x v y a u b, ∀ w ∈ f, w ∈ vs (cc (lift2 F P x v y a u b) x) →
      f ∈ cc (lift2 F P x v y a u b) x := by
    intro f hf w hwf hwC
    obtain ⟨e, he, hwe⟩ := mem_vs.mp hwC
    exact edge_mem_comp hf hwf ((mem_cc.mp he).2 w hwe)
  have IH1 := h.ih _ hlt1 ⟨Wv, Te, hT, hC1G.trans hGT⟩ (conn_cc _ _)
  -- edges of the component minus the lifted ones: in `F` and outside `P`
  have hC1e : ∀ f ∈ cc (lift2 F P x v y a u b) x, f ≠ s(x, y) → f ≠ s(a, b) → f ∈ F ∧ f ∉ pedges P :=
    fun f hf h1 h2 => hGe f (hC1G hf) h1 h2
  have hxvab : s(x, v) ≠ s(a, b) := fun h' => by
    rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hvb h2
    · exact hva h2
  have hvyab : s(v, y) ≠ s(a, b) := fun h' => by
    rcases Sym2.eq_iff.mp h' with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact hva h2
    · exact hvb h2
  by_cases hsame : s(a, b) ∈ cc (lift2 F P x v y a u b) x
  · -- both lifted edges in the same component
    have hS : ∀ f ∈ sub1 (sub1 (cc (lift2 F P x v y a u b) x) x y v) a b u, f ∈ F ∧ f ∉ pedges P := by
      intro f hf
      simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with ⟨h1, (⟨h2, hfC⟩ | rfl | rfl)⟩ | rfl | rfl
      · exact hC1e f hfC h2 h1
      · exact ⟨hxv, hxvP⟩
      · exact ⟨hvy, hvyP⟩
      · exact ⟨hau, hauP⟩
      · exact ⟨hub, hubP⟩
    have hdisjS : Disjoint (pedges P).toFinset (sub1 (sub1 (cc (lift2 F P x v y a u b) x) x y v) a b u) := by
      rw [Finset.disjoint_right]; intro f hf hfP; exact (hS f hf).2 (List.mem_toFinset.mp hfP)
    have gk : (Good (cc (lift2 F P x v y a u b) x) ∨ IsK5m (cc (lift2 F P x v y a u b) x)) → False := by
      intro hC
      obtain ⟨D, hD, hl⟩ := absorb2 (IsDec.single hP) hC hxyC1 hsame hxy hab hne hvC1 huC1 huv hux huy hdisjS
      have hxvS : s(x, v) ∈ sub1 (sub1 (cc (lift2 F P x v y a u b) x) x y v) a b u :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxvab, by simp [sub1]⟩)
      have hvyS : s(v, y) ∈ sub1 (sub1 (cc (lift2 F P x v y a u b) x) x y v) a b u :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvyab, by simp [sub1]⟩)
      have hauS : s(a, u) ∈ sub1 (sub1 (cc (lift2 F P x v y a u b) x) x y v) a b u := by simp [sub1]
      have hubS : s(u, b) ∈ sub1 (sub1 (cc (lift2 F P x v y a u b) x) x y v) a b u := by simp [sub1]
      refine finish _ _ D hD (by simp only [List.length_singleton] at hl; omega)
        (Finset.union_subset (fun f hf => hPF f (List.mem_toFinset.mp hf)) (fun f hf => (hS f hf).1))
        (Finset.mem_union_right _ hxvS) hC1F hvC1 huC1
        (mkout _ (cc (lift2 F P x v y a u b) x) _ (fun e he => Finset.mem_union_left _ (List.mem_toFinset.mpr he))
          (Finset.mem_union_right _ hxvS) (Finset.mem_union_right _ hvyS) (Finset.mem_union_right _ hauS)
          (Finset.mem_union_right _ hubS)
          (fun f hf h1 h2 => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨h2, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1, hf⟩)⟩))) hYK1)
    rcases IH1 with hg | hk3 | hk5
    · exact gk (Or.inl hg)
    swap
    · exact gk (Or.inr hk5)
    -- the component is a triangle: the cycle of length 5
    rcases hNv with hNv | hNv
    swap
    · exact absurd hk3 hNv
    obtain ⟨t, htx, hty, hCt⟩ := tri_eq_of_mem hk3 hxyC1 hxy
    have htC1 : t ∈ vs (cc (lift2 F P x v y a u b) x) := by
      rw [hCt]; exact mem_vs.mpr ⟨s(x, t), by simp [tri], Sym2.mem_mk_right _ _⟩
    have hvt : v ≠ t := by rintro rfl; exact hvC1 htC1
    have hut : u ≠ t := by rintro rfl; exact huC1 htC1
    have habT : s(a, b) ∈ tri x y t := hCt ▸ hsame
    have hcases : s(a, b) = s(y, t) ∨ s(a, b) = s(x, t) := by
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at habT
      rcases habT with h' | h' | h'
      · exact absurd h' hne
      · exact Or.inl h'
      · exact Or.inr h'
    have k3gen : ∀ q p : V, ((q = y ∧ p = x) ∨ (q = x ∧ p = y)) → s(a, b) = s(q, t) → False := by
      intro q p hqp habq
      have hqpne : q ≠ p := by
        rcases hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · exact Ne.symm hxy
        · exact hxy
      have hd5 : [u, q, v, p, t].Nodup := by
        rcases hqp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [List.nodup_cons, huv, hux, huy, hut, hvx, hvy', hvt, hxy, Ne.symm hxy, htx, hty, Ne.symm htx,
            Ne.symm hty, Ne.symm hut, Ne.symm hvt, Ne.symm hvx, Ne.symm hvy']
      have hab2 := Sym2.eq_iff.mp habq
      have e1 : s(u, q) ∈ F ∧ s(u, q) ∉ pedges P := by
        rcases hab2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · rw [Sym2.eq_swap]; exact ⟨hau, hauP⟩
        · exact ⟨hub, hubP⟩
      have e5 : s(t, u) ∈ F ∧ s(t, u) ∉ pedges P := by
        rcases hab2 with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · rw [Sym2.eq_swap]; exact ⟨hub, hubP⟩
        · exact ⟨hau, hauP⟩
      have e2 : s(q, v) ∈ F ∧ s(q, v) ∉ pedges P := by
        rcases hqp with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rw [Sym2.eq_swap]; exact ⟨hvy, hvyP⟩
        · exact ⟨hxv, hxvP⟩
      have e3 : s(v, p) ∈ F ∧ s(v, p) ∉ pedges P := by
        rcases hqp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rw [Sym2.eq_swap]; exact ⟨hxv, hxvP⟩
        · exact ⟨hvy, hvyP⟩
      have hptT : s(p, t) ∈ tri x y t := by
        rcases hqp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [tri]
      have hptxy : s(p, t) ≠ s(x, y) := by
        intro h'
        rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hty h2
        · exact htx h2
      have hptab : s(p, t) ≠ s(a, b) := by
        rw [habq]; intro h'
        rcases Sym2.eq_iff.mp h' with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact hqpne h2.symm
        · rcases hqp with ⟨-, h3⟩ | ⟨-, h3⟩
          · exact htx (h2 ▸ h3)
          · exact hty (h2 ▸ h3)
      have e4 : s(p, t) ∈ F ∧ s(p, t) ∉ pedges P := hC1e _ (hCt ▸ hptT) hptxy hptab
      have hcyc : cyc [u, q, v, p, t] = [s(u, q), s(q, v), s(v, p), s(p, t), s(t, u)] := rfl
      have hcE : ∀ e ∈ cyc [u, q, v, p, t], e ∈ F ∧ e ∉ pedges P := by
        intro e he
        rw [hcyc] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5
      have hE5 : (pedges P ++ cyc [u, q, v, p, t]).Nodup := by
        refine List.nodup_append.mpr ⟨pedges_nodup hP.1, cyc_nodup hd5 (by simp), ?_⟩
        intro e he e' he' hee
        subst hee
        exact (hcE e he').2 he
      have hrv5 : s(t, v) ∉ pedges P := by
        intro h'
        have htvF := hPF _ h'
        apply hNv
        rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by rw [Sym2.eq_swap]; exact e2.1, by rw [Sym2.eq_swap]; exact htvF⟩
        · exact ⟨by rw [Sym2.eq_swap]; exact htvF, by rw [Sym2.eq_swap]; exact e2.1⟩
      obtain ⟨D, hD, hl⟩ := c5_ends hP.1 hPu hPv hd5 hE5 hrv5
      have hmemc : ∀ e, e ∈ cyc [u, q, v, p, t] → e ∈ (pedges P ++ cyc [u, q, v, p, t]).toFinset :=
        fun e he => List.mem_toFinset.mpr (List.mem_append_right _ he)
      have hxvc : s(x, v) ∈ cyc [u, q, v, p, t] := by
        rw [hcyc]; rcases hqp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_iff]
      have hvyc : s(v, y) ∈ cyc [u, q, v, p, t] := by
        rw [hcyc]; rcases hqp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_iff]
      have hauc : s(a, u) ∈ cyc [u, q, v, p, t] := by
        rw [hcyc]; rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_iff]
      have hubc : s(u, b) ∈ cyc [u, q, v, p, t] := by
        rw [hcyc]; rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_iff]
      have h3 : 3 ≤ (vs (cc (lift2 F P x v y a u b) x)).card := by
        rw [hCt]; exact card_vs_tri hxy (Ne.symm hty) (Ne.symm htx)
      refine finish _ _ D hD (by omega) ?_ (hmemc _ hxvc) hC1F hvC1 huC1
        (mkout _ (cc (lift2 F P x v y a u b) x) _
          (fun e he => List.mem_toFinset.mpr (List.mem_append_left _ he))
          (hmemc _ hxvc) (hmemc _ hvyc) (hmemc _ hauc) (hmemc _ hubc) ?_ hYK1)
      · intro e he
        rcases List.mem_append.mp (List.mem_toFinset.mp he) with he | he
        · exact hPF e he
        · exact (hcE e he).1
      · intro f hf h1 h2
        rw [hCt] at hf
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hf
        apply hmemc
        rw [hcyc]
        rcases hf with rfl | rfl | rfl
        · exact absurd rfl h1
        · rcases hqp with ⟨hq, hp⟩ | ⟨hq, hp⟩
          · exact absurd (habq.trans (by rw [hq])).symm h2
          · rw [hp]; simp
        · rcases hqp with ⟨hq, hp⟩ | ⟨hq, hp⟩
          · rw [hp]; simp
          · exact absurd (habq.trans (by rw [hq])).symm h2
    rcases hcases with h' | h'
    · exact k3gen y x (Or.inl ⟨rfl, rfl⟩) h'
    · exact k3gen x y (Or.inr ⟨rfl, rfl⟩) h'
  · -- two distinct components
    have hC2G := comp_subset (lift2 F P x v y a u b) a
    have habC2 : s(a, b) ∈ cc (lift2 F P x v y a u b) a :=
      edge_mem_comp habG (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl
    have hvC2 : v ∉ vs (cc (lift2 F P x v y a u b) a) := fun h' => hv (vs_mono hC2G h')
    have huC2 : u ∉ vs (cc (lift2 F P x v y a u b) a) := fun h' => hu (vs_mono hC2G h')
    have hC2F : vs (cc (lift2 F P x v y a u b) a) ⊆ vs F := (vs_mono hC2G).trans hGF
    have hlt2 : (vs (cc (lift2 F P x v y a u b) a)).card < (vs F).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hC2F).mpr ⟨v, hvF, hvC2⟩)
    have hYK2 : ∀ f ∈ lift2 F P x v y a u b, ∀ w ∈ f, w ∈ vs (cc (lift2 F P x v y a u b) a) →
        f ∈ cc (lift2 F P x v y a u b) a := by
      intro f hf w hwf hwC
      obtain ⟨e, he, hwe⟩ := mem_vs.mp hwC
      exact edge_mem_comp hf hwf ((mem_cc.mp he).2 w hwe)
    have IH2 := h.ih _ hlt2 ⟨Wv, Te, hT, hC2G.trans hGT⟩ (conn_cc _ _)
    have hdis12 : ∀ w, w ∈ vs (cc (lift2 F P x v y a u b) x) → w ∈ vs (cc (lift2 F P x v y a u b) a) →
        False := by
      intro w h1 h2
      obtain ⟨e, he, hwe⟩ := mem_vs.mp h1
      obtain ⟨e', he', hwe'⟩ := mem_vs.mp h2
      exact hsame (edge_mem_comp habG (Sym2.mem_mk_left _ _)
        (((mem_cc.mp he).2 w hwe).trans ((mem_cc.mp he').2 w hwe').symm))
    have hedge12 : ∀ f, f ∈ cc (lift2 F P x v y a u b) x → f ∈ cc (lift2 F P x v y a u b) a → False := by
      intro f h1 h2
      induction f using Sym2.ind with
      | h p q => exact hdis12 p (mem_vs.mpr ⟨_, h1, Sym2.mem_mk_left _ _⟩) (mem_vs.mpr ⟨_, h2, Sym2.mem_mk_left _ _⟩)
    have hS1 : ∀ f ∈ sub1 (cc (lift2 F P x v y a u b) x) x y v, f ∈ F ∧ f ∉ pedges P := by
      intro f hf
      simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with ⟨h1, hfC⟩ | rfl | rfl
      · exact hC1e f hfC h1 (fun h' => hsame (h' ▸ hfC))
      · exact ⟨hxv, hxvP⟩
      · exact ⟨hvy, hvyP⟩
    have hS2 : ∀ f ∈ sub1 (cc (lift2 F P x v y a u b) a) a b u, f ∈ F ∧ f ∉ pedges P := by
      intro f hf
      simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with ⟨h1, hfC⟩ | rfl | rfl
      · exact hGe f (hC2G hfC) (fun h' => hedge12 f (h' ▸ hxyC1) hfC) h1
      · exact ⟨hau, hauP⟩
      · exact ⟨hub, hubP⟩
    have hdisj1 : Disjoint (pedges P).toFinset (sub1 (cc (lift2 F P x v y a u b) x) x y v) := by
      rw [Finset.disjoint_right]; intro f hf hfP; exact (hS1 f hf).2 (List.mem_toFinset.mp hfP)
    obtain ⟨D1, hD1, hl1⟩ := absorb1 (IsDec.single hP) IH1 hxyC1 hxy hvC1 hvH0 hdisj1
    have huH1 : u ∈ vs ((pedges P).toFinset ∪ sub1 (cc (lift2 F P x v y a u b) x) x y v) :=
      vs_mono Finset.subset_union_left huH0
    have hdisj2 : Disjoint ((pedges P).toFinset ∪ sub1 (cc (lift2 F P x v y a u b) x) x y v)
        (sub1 (cc (lift2 F P x v y a u b) a) a b u) := by
      rw [Finset.disjoint_right]
      intro f hf hf1
      rcases Finset.mem_union.mp hf1 with hfP | hf1
      · exact (hS2 f hf).2 (List.mem_toFinset.mp hfP)
      simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf hf1
      rcases hf with ⟨-, hfC2⟩ | rfl | rfl
      · rcases hf1 with ⟨-, hfC1⟩ | rfl | rfl
        · exact hedge12 f hfC1 hfC2
        · exact hvC2 (mem_vs.mpr ⟨_, hfC2, Sym2.mem_mk_right _ _⟩)
        · exact hvC2 (mem_vs.mpr ⟨_, hfC2, Sym2.mem_mk_left _ _⟩)
      · rcases hf1 with ⟨-, hfC1⟩ | h' | h'
        · exact huC1 (mem_vs.mpr ⟨_, hfC1, Sym2.mem_mk_right _ _⟩)
        · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact huv h2
          · exact hux h2
        · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact huy h2
          · exact huv h2
      · rcases hf1 with ⟨-, hfC1⟩ | h' | h'
        · exact huC1 (mem_vs.mpr ⟨_, hfC1, Sym2.mem_mk_left _ _⟩)
        · rcases Sym2.eq_iff.mp h' with ⟨h2, -⟩ | ⟨h2, -⟩
          · exact hux h2
          · exact huv h2
        · rcases Sym2.eq_iff.mp h' with ⟨h2, -⟩ | ⟨h2, -⟩
          · exact huv h2
          · exact huy h2
    obtain ⟨D2, hD2, hl2⟩ := absorb1 hD1 IH2 habC2 hab huC2 huH1 hdisj2
    have hYc : (vs (cc (lift2 F P x v y a u b) x) ∪ vs (cc (lift2 F P x v y a u b) a)).card =
        (vs (cc (lift2 F P x v y a u b) x)).card + (vs (cc (lift2 F P x v y a u b) a)).card :=
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 => hdis12 w h1 h2)
    have hxvH : s(x, v) ∈ (pedges P).toFinset ∪ sub1 (cc (lift2 F P x v y a u b) x) x y v ∪
        sub1 (cc (lift2 F P x v y a u b) a) a b u := by simp [sub1]
    refine finish _ _ D2 hD2 (by simp only [List.length_singleton] at hl1; omega) ?_ hxvH
      (Finset.union_subset hC1F hC2F) ?_ ?_
      (mkout _ (cc (lift2 F P x v y a u b) x ∪ cc (lift2 F P x v y a u b) a) _
        (fun e he => by simp [List.mem_toFinset.mpr he]) hxvH (by simp [sub1]) (by simp [sub1]) (by simp [sub1])
        ?_ ?_)
    · refine Finset.union_subset (Finset.union_subset (fun f hf => hPF f (List.mem_toFinset.mp hf))
        (fun f hf => (hS1 f hf).1)) (fun f hf => (hS2 f hf).1)
    · simp only [Finset.mem_union, not_or]; exact ⟨hvC1, hvC2⟩
    · simp only [Finset.mem_union, not_or]; exact ⟨huC1, huC2⟩
    · intro f hf h1 h2
      rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨h1, hf⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2, hf⟩))
    · intro f hf w hwf hwY
      rcases Finset.mem_union.mp hwY with hw | hw
      · exact Finset.mem_union_left _ (hYK1 f hf w hwf hw)
      · exact Finset.mem_union_right _ (hYK2 f hf w hwf hw)

end MinCE

end LeanAportes.GallaiTwoDegenerate
