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

public import LeanAportes.GallaiTreewidthThree.ClaimTwo

@[expose] public section

/-! # Lemma 2.10: a lifting after removing a path

Remove a path `P` and lift `xvy` (replace `xv`, `vy` by `xy`), with `v` and another vertex isolated afterwards.
By minimality the component `C'` of `xy` is Gallai, K3 or K5−; undoing the lifting and adding `P` gives a reducing
subgraph, which contradicts Claim 1. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `F` without the edges of `P`, with `xvy` lifted. -/
def lift1 (F : Finset (Sym2 V)) (P : List V) (x v y : V) : Finset (Sym2 V) :=
  insert s(x, y) (((F \ (pedges P).toFinset).erase s(x, v)).erase s(v, y))

lemma mem_lift1 {F : Finset (Sym2 V)} {P : List V} {x v y : V} {f : Sym2 V} :
    f ∈ lift1 F P x v y ↔ f = s(x, y) ∨ (f ≠ s(v, y) ∧ f ≠ s(x, v) ∧ f ∈ F ∧ f ∉ pedges P) := by
  simp [lift1, and_assoc]

lemma tri_eq_of_mem {C : Finset (Sym2 V)} (h : IsK3 C) {x y : V} (hxy : s(x, y) ∈ C) (hne : x ≠ y) :
    ∃ t, t ≠ x ∧ t ≠ y ∧ C = tri x y t := by
  obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := h
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hxy
  have key : ∀ p q r : V, p ≠ q → q ≠ r → p ≠ r → (tri p q r = tri a b c) →
      ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) → ∃ t, t ≠ x ∧ t ≠ y ∧ tri a b c = tri x y t := by
    intro p q r hpq hqr hpr hT hxy'
    rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r, Ne.symm hpr, Ne.symm hqr, hT.symm⟩
    · refine ⟨r, Ne.symm hqr, Ne.symm hpr, ?_⟩
      rw [← hT]; ext e; simp only [tri, Finset.mem_insert, Finset.mem_singleton]
      rw [Sym2.eq_swap (a := x) (b := y)]; tauto
  rcases hxy with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key x y c hab hbc hac rfl (Or.inl ⟨rfl, rfl⟩)
  · exact key y x c hab hbc hac rfl (Or.inr ⟨rfl, rfl⟩)
  · refine key x y a hbc (Ne.symm hac) (Ne.symm hab) ?_ (Or.inl ⟨rfl, rfl⟩)
    ext e; simp only [tri, Finset.mem_insert, Finset.mem_singleton]
    rw [Sym2.eq_swap (a := y) (b := a), Sym2.eq_swap (a := x) (b := a)]; tauto
  · refine key y x a hbc (Ne.symm hac) (Ne.symm hab) ?_ (Or.inr ⟨rfl, rfl⟩)
    ext e; simp only [tri, Finset.mem_insert, Finset.mem_singleton]
    rw [Sym2.eq_swap (a := x) (b := a), Sym2.eq_swap (a := y) (b := a)]; tauto
  · refine key x y b hac (Ne.symm hbc) hab ?_ (Or.inl ⟨rfl, rfl⟩)
    ext e; simp only [tri, Finset.mem_insert, Finset.mem_singleton]
    rw [Sym2.eq_swap (a := y) (b := b)]; tauto
  · refine key y x b hac (Ne.symm hbc) hab ?_ (Or.inr ⟨rfl, rfl⟩)
    ext e; simp only [tri, Finset.mem_insert, Finset.mem_singleton]
    rw [Sym2.eq_swap (a := x) (b := b)]; tauto

lemma cyc4_sub1 {x y t v : V} (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y) :
    (cyc [x, v, y, t]).toFinset = sub1 (tri x y t) x y v := by
  ext e
  simp only [cyc_cons, sub1, tri, List.cons_append, List.nil_append, pedges, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton]
  have h1 : s(y, t) ≠ s(x, y) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨-, h⟩
    · exact hxy h.symm
    · exact htx h
  have h2 : s(x, t) ≠ s(x, y) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hty h
    · exact hxy h
  rw [Sym2.eq_swap (a := t) (b := x)]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨h1, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨h2, Or.inr (Or.inr rfl)⟩
  · rintro (⟨hne, rfl | rfl | rfl⟩ | rfl | rfl)
    · exact absurd rfl hne
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- Vertex bound: if no edge of `F \ H` touches `X ⊆ V(F)`, the vertices of `F \ H` and `X` fit in `V(F)`. -/
lemma iso_bound {F H : Finset (Sym2 V)} {X : Finset V} (hX : X ⊆ vs F)
    (hdis : ∀ f ∈ F \ H, ∀ w ∈ f, w ∉ X) : (vs (F \ H)).card + X.card ≤ (vs F).card := by
  have hd : Disjoint (vs (F \ H)) X := by
    rw [Finset.disjoint_left]; intro w hw hwX
    obtain ⟨f, hf, hwf⟩ := mem_vs.mp hw
    exact hdis f hf w hwf hwX
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset (vs_mono Finset.sdiff_subset) hX)

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Lemma 2.10, in the form used by the proof: the lifting falls in a 3-tree `T` that contains `F`. -/
theorem lift_one (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)}
    (hT : KTree 3 Wv Te) {P : List V} (hP : IsP P) (hPF : ∀ e ∈ pedges P, e ∈ F)
    {x v y q : V} (hxv : s(x, v) ∈ F) (hvy : s(v, y) ∈ F) (hxvP : s(x, v) ∉ pedges P)
    (hvyP : s(v, y) ∉ pedges P) (hxy : x ≠ y) (hxyF : s(x, y) ∈ F → s(x, y) ∈ pedges P)
    (hGT : lift1 F P x v y ⊆ Te) (hmeet : x ∈ P ∨ v ∈ P ∨ y ∈ P)
    (hv : v ∉ vs (lift1 F P x v y)) (hq : q ∈ vs F) (hqv : q ≠ v) (hqG : q ∉ vs (lift1 F P x v y)) :
    False := by
  have hll := h.loopless
  have hvF : v ∈ vs F := mem_vs.mpr ⟨_, hxv, Sym2.mem_mk_right _ _⟩
  have hxF : x ∈ vs F := mem_vs.mpr ⟨_, hxv, Sym2.mem_mk_left _ _⟩
  have hyF : y ∈ vs F := mem_vs.mpr ⟨_, hvy, Sym2.mem_mk_right _ _⟩
  have hGF : vs (lift1 F P x v y) ⊆ vs F := by
    intro w hw
    obtain ⟨f, hf, hwf⟩ := mem_vs.mp hw
    rcases mem_lift1.mp hf with rfl | ⟨-, -, hfF, -⟩
    · rcases Sym2.mem_iff.mp hwf with rfl | rfl
      · exact hxF
      · exact hyF
    · exact mem_vs.mpr ⟨f, hfF, hwf⟩
  have hxyG : s(x, y) ∈ lift1 F P x v y := mem_lift1.mpr (Or.inl rfl)
  -- the component of `xy`
  have hCsub : cc (lift1 F P x v y) x ⊆ lift1 F P x v y := comp_subset _ _
  have hxyC : s(x, y) ∈ cc (lift1 F P x v y) x :=
    edge_mem_comp hxyG (Sym2.mem_mk_left _ _) SimpleGraph.Reachable.rfl
  have hvC : v ∉ vs (cc (lift1 F P x v y) x) := fun h' => hv (vs_mono hCsub h')
  have hqC : q ∉ vs (cc (lift1 F P x v y) x) := fun h' => hqG (vs_mono hCsub h')
  have hCF : vs (cc (lift1 F P x v y) x) ⊆ vs F := (vs_mono hCsub).trans hGF
  have hlt : (vs (cc (lift1 F P x v y) x)).card < (vs F).card :=
    Finset.card_lt_card ⟨hCF, fun h' => hvC (h' hvF)⟩
  -- the edges of `F` outside `P` and `xv`, `vy` are in the lifted graph
  have hinG : ∀ f ∈ F, f ∉ pedges P → f ≠ s(x, v) → f ≠ s(v, y) → f ∈ lift1 F P x v y :=
    fun f hf hfP h1 h2 => mem_lift1.mpr (Or.inr ⟨h2, h1, hf, hfP⟩)
  -- `C = C' − xy + xv + vy` is in `F` and is disjoint from `P`
  have hCe : ∀ f ∈ sub1 (cc (lift1 F P x v y) x) x y v, f ∈ F ∧ f ∉ pedges P := by
    intro f hf
    simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with ⟨hne, hfC⟩ | rfl | rfl
    · rcases mem_lift1.mp (hCsub hfC) with rfl | ⟨-, -, hfF, hfP⟩
      · exact absurd rfl hne
      · exact ⟨hfF, hfP⟩
    · exact ⟨hxv, hxvP⟩
    · exact ⟨hvy, hvyP⟩
  set H := (pedges P).toFinset ∪ sub1 (cc (lift1 F P x v y) x) x y v with hH
  have hHF : H ⊆ F := Finset.union_subset (fun f hf => hPF f (List.mem_toFinset.mp hf)) fun f hf => (hCe f hf).1
  have hdisj : Disjoint (pedges P).toFinset (sub1 (cc (lift1 F P x v y) x) x y v) := by
    rw [Finset.disjoint_right]; intro f hf hfP; exact (hCe f hf).2 (List.mem_toFinset.mp hfP)
  -- no edge of `F \ H` touches `v`, `q` or `C'`
  have hout : ∀ f ∈ F \ H, ∀ w ∈ f, w ∉ insert v (insert q (vs (cc (lift1 F P x v y) x))) := by
    intro f hf w hwf hwX
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    have hfP : f ∉ pedges P := fun h' => hfH (Finset.mem_union_left _ (List.mem_toFinset.mpr h'))
    have hfS : f ∉ sub1 (cc (lift1 F P x v y) x) x y v := fun h' => hfH (Finset.mem_union_right _ h')
    have h1 : f ≠ s(x, v) := fun h' => hfS (by rw [h']; simp [sub1])
    have h2 : f ≠ s(v, y) := fun h' => hfS (by rw [h']; simp [sub1])
    have hfG := hinG f hfF hfP h1 h2
    have hwG : w ∈ vs (lift1 F P x v y) := mem_vs.mpr ⟨f, hfG, hwf⟩
    simp only [Finset.mem_insert] at hwX
    rcases hwX with rfl | rfl | hwC
    · exact hv hwG
    · exact hqG hwG
    · obtain ⟨g, hg, hwg⟩ := mem_vs.mp hwC
      have hfC : f ∈ cc (lift1 F P x v y) x := edge_mem_comp hfG hwf ((mem_cc.mp hg).2 w hwg)
      have hfxy : f ≠ s(x, y) := fun h' => by subst h'; exact hfP (hxyF hfF)
      exact hfS (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfxy, hfC⟩))
  have hXF : insert v (insert q (vs (cc (lift1 F P x v y) x))) ⊆ vs F :=
    Finset.insert_subset hvF (Finset.insert_subset hq hCF)
  have hXcard : (insert v (insert q (vs (cc (lift1 F P x v y) x)))).card =
      (vs (cc (lift1 F P x v y) x)).card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hqC]
    simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hqv, hvC⟩
  have hb := iso_bound hXF hout
  -- the decomposition of `H`
  obtain ⟨D, hD, hlen⟩ : ∃ D, IsDec H D ∧ 2 * D.length ≤ (vs (cc (lift1 F P x v y) x)).card + 2 := by
    have hPm : ∃ w ∈ [x, v, y], w ∈ vs (pedges P).toFinset := by
      rcases hmeet with hm | hm | hm
      · exact ⟨x, by simp, (IsDec.single hP).vmem (List.mem_singleton_self _) hm⟩
      · exact ⟨v, by simp, (IsDec.single hP).vmem (List.mem_singleton_self _) hm⟩
      · exact ⟨y, by simp, (IsDec.single hP).vmem (List.mem_singleton_self _) hm⟩
    rcases h.ih _ hlt ⟨Wv, Te, hT, hCsub.trans hGT⟩ (conn_cc _ _) with ⟨D₀, hD₀, hl₀⟩ | hk | hk
    · obtain ⟨D₁, hD₁, hl₁⟩ := hD₀.subdivide hxyC hxy hvC
      refine ⟨[P] ++ D₁, (IsDec.single hP).append hD₁ hdisj, ?_⟩
      simp only [List.length_append, List.length_singleton]; omega
    · obtain ⟨t, htx, hty, hCt⟩ := tri_eq_of_mem hk hxyC hxy
      have htC : t ∈ vs (cc (lift1 F P x v y) x) := by
        rw [hCt]; exact mem_vs.mpr ⟨s(x, t), by simp [tri], Sym2.mem_mk_right _ _⟩
      have hxC : x ∈ vs (cc (lift1 F P x v y) x) := mem_vs.mpr ⟨_, hxyC, Sym2.mem_mk_left _ _⟩
      have hyC : y ∈ vs (cc (lift1 F P x v y) x) := mem_vs.mpr ⟨_, hxyC, Sym2.mem_mk_right _ _⟩
      have hvx : v ≠ x := by rintro rfl; exact hvC hxC
      have hvy' : v ≠ y := by rintro rfl; exact hvC hyC
      have hvt : v ≠ t := by rintro rfl; exact hvC htC
      have hnd : [x, v, y, t].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          and_true, not_false_eq_true]
        exact ⟨⟨Ne.symm hvx, hxy, Ne.symm htx⟩, ⟨hvy', hvt⟩, Ne.symm hty⟩
      have hPm4 : ∃ w ∈ [x, v, y, t], w ∈ vs (pedges P).toFinset := by
        obtain ⟨w, hw, hwP⟩ := hPm
        refine ⟨w, ?_, hwP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      have hcyc := cyc4_sub1 (v := v) hxy htx hty
      obtain ⟨D₁, hD₁, hl₁⟩ := add_short_cycle (IsDec.single hP) hnd (by simp) (by simp)
        (fun f hf hfP => by
          have hf' : f ∈ sub1 (cc (lift1 F P x v y) x) x y v := by
            rw [hCt, ← hcyc]; exact List.mem_toFinset.mpr hf
          exact (hCe f hf').2 (List.mem_toFinset.mp hfP)) hPm4
      refine ⟨D₁, ?_, ?_⟩
      · rw [hcyc, ← hCt] at hD₁; exact hD₁
      · rw [hl₁]; simp only [List.length_singleton]
        have h3 : 3 ≤ (vs (cc (lift1 F P x v y) x)).card := by
          rw [hCt]; exact card_vs_tri hxy (Ne.symm hty) (Ne.symm htx)
        omega
    · obtain ⟨u', v', x', y', z', h5, hC5⟩ := hk
      have hw : v ∉ ({u', v', x', y', z'} : Finset V) := fun h' => hvC (hC5 ▸ k5m_sub_vs h')
      obtain ⟨D₁, hD₁, hl₁⟩ := k5m_sub1 h5 hw (hC5 ▸ hxyC)
      rw [← hC5] at hD₁
      refine ⟨[P] ++ D₁, (IsDec.single hP).append hD₁ hdisj, ?_⟩
      have := card_vs_k5m h5
      rw [← hC5] at this
      simp only [List.length_append, List.length_singleton]; omega
  have hDne : D ≠ [] := by
    rintro rfl
    have : s(x, v) ∈ H := Finset.mem_union_right _ (by simp [sub1])
    exact (List.not_mem_nil (hD.2.2 _ |>.mpr this |> List.mem_flatMap.mp |>.choose_spec.1))
  exact h.no_red hHF hD hDne (by omega)

end MinCE

end LeanAportes.GallaiTwoDegenerate
