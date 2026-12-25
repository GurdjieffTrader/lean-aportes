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

public import LeanAportes.GallaiTreewidthThree.KTrees
public import LeanAportes.GallaiTwoDegenerate.Induction

@[expose] public section

/-! # The small cases: connected graphs with at most five vertices

A connected partial 3-tree with at most five vertices is Gallai, or K3, or K5−. The 2-degenerate ones follow from
Theorem 1 of Anto and Basavaraju (`good_of_twoDeg`), those whose even vertices lie in a forest follow from Pyber,
and a single graph remains, K4 plus a vertex of degree 2, which is decomposed by hand. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Connected graph: two non-isolated vertices are reachable from each other. -/
def Conn (F : Finset (Sym2 V)) : Prop := ∀ a ∈ vs F, ∀ b ∈ vs F, (gr F).Reachable a b

/-- The neighbours of `v` among the vertices of `F`. -/
def nb (F : Finset (Sym2 V)) (v : V) : Finset V := (vs F).filter fun w => s(v, w) ∈ F

lemma mem_nb {F : Finset (Sym2 V)} {v w : V} : w ∈ nb F v ↔ s(v, w) ∈ F := by
  unfold nb; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_vs.mpr ⟨_, h, Sym2.mem_mk_right _ _⟩, h⟩⟩

lemma deg_eq_card_nb {F : Finset (Sym2 V)} (v : V) : deg F v = (nb F v).card := by
  unfold deg
  have : F.filter (v ∈ ·) = (nb F v).image fun w => s(v, w) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, mem_nb]
    constructor
    · rintro ⟨he, hve⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact ⟨w, he, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨hw, Sym2.mem_mk_left _ _⟩
  rw [this, Finset.card_image_of_injective]
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

lemma nb_sub {F : Finset (Sym2 V)} (hll : Loopless F) (v : V) : nb F v ⊆ (vs F).erase v := by
  intro w hw
  rw [mem_nb] at hw
  refine Finset.mem_erase.mpr ⟨?_, mem_vs.mpr ⟨_, hw, Sym2.mem_mk_right _ _⟩⟩
  rintro rfl; exact hll _ hw (Sym2.mk_isDiag_iff.mpr rfl)

lemma deg_le_erase {F : Finset (Sym2 V)} (hll : Loopless F) (v : V) : deg F v ≤ ((vs F).erase v).card := by
  rw [deg_eq_card_nb]; exact Finset.card_le_card (nb_sub hll v)

lemma univ_of_deg {F : Finset (Sym2 V)} (hll : Loopless F) {v : V} (hv : v ∈ vs F)
    (hd : deg F v + 1 = (vs F).card) : ∀ w ∈ vs F, w ≠ v → s(v, w) ∈ F := by
  have hc : ((vs F).erase v).card ≤ (nb F v).card := by
    rw [← deg_eq_card_nb, Finset.card_erase_of_mem hv]; omega
  have heq := Finset.eq_of_subset_of_card_le (nb_sub hll v) hc
  intro w hw hwv
  have : w ∈ nb F v := by rw [heq]; exact Finset.mem_erase.mpr ⟨hwv, hw⟩
  exact mem_nb.mp this

lemma pkt_loopless {k : ℕ} {F : Finset (Sym2 V)} (h : PKT k F) : Loopless F := by
  obtain ⟨W, T, h1, h2⟩ := h
  exact fun e he => (h1.edge e (h2 he)).2

/-- A clique of a k-tree has at most k + 1 vertices. -/
theorem KTree.clq_card {k : ℕ} {W : Finset V} {T : Finset (Sym2 V)} (h : KTree k W T) {C : Finset V}
    (hC : IsClq T C) : C.card ≤ k + 1 := by
  induction h generalizing C with
  | @base W hc =>
    by_cases h1 : C.card ≤ 1
    · omega
    · have hCW : C ⊆ W := by
        intro a ha
        obtain ⟨b, hb, hab⟩ := Finset.exists_mem_ne (show 1 < C.card by omega) a
        exact (mk_mem_kclq.mp (hC a ha b hb (Ne.symm hab))).1
      have := Finset.card_le_card hCW; omega
  | @add W' T' v S hT hv hS hcard hclq ih =>
    by_cases hvC : v ∈ C
    · have hsub : C.erase v ⊆ S := by
        intro c hc
        obtain ⟨hcv, hcC⟩ := Finset.mem_erase.mp hc
        have he := hC v hvC c hcC (Ne.symm hcv)
        rcases Finset.mem_union.mp he with he | he
        · exact absurd ((hT.edge _ he).1 v (Sym2.mem_mk_left _ _)) hv
        · obtain ⟨s, hs, hse⟩ := mem_kstar.mp he
          rw [Sym2.eq_iff] at hse
          rcases hse with ⟨-, h⟩ | ⟨h1, -⟩
          · rw [← h]; exact hs
          · exact absurd h1.symm hcv
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvC] at this; omega
    · apply ih
      intro a ha b hb hab
      rcases Finset.mem_union.mp (hC a ha b hb hab) with h | h
      · exact h
      obtain ⟨s, -, hse⟩ := mem_kstar.mp h
      rw [Sym2.eq_iff] at hse
      rcases hse with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd (h ▸ ha) hvC
      · exact absurd (h ▸ hb) hvC

lemma pkt_clq {F : Finset (Sym2 V)} (h : PKT 3 F) {C : Finset V} (hC : IsClq F C) : C.card ≤ 4 := by
  obtain ⟨W, T, h1, h2⟩ := h
  exact h1.clq_card fun a ha b hb hab => h2 (hC a ha b hb hab)

/-- In degree 2, the edges at `a` are the two that are known. -/
lemma edge_deg2 {F : Finset (Sym2 V)} {a b c : V} (hd : deg F a = 2) (hb : s(a, b) ∈ F) (hc : s(a, c) ∈ F)
    (hbc : b ≠ c) {e : Sym2 V} (he : e ∈ F) (hae : a ∈ e) : e = s(a, b) ∨ e = s(a, c) := by
  have hsub : ({s(a, b), s(a, c)} : Finset (Sym2 V)) ⊆ F.filter (a ∈ ·) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hb, Sym2.mem_mk_left _ _⟩
    · exact Finset.mem_filter.mpr ⟨hc, Sym2.mem_mk_left _ _⟩
  have hne : s(a, b) ≠ s(a, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact hbc h
    · exact hbc (h2.trans h1)
  have hcard : (F.filter (a ∈ ·)).card ≤ ({s(a, b), s(a, c)} : Finset (Sym2 V)).card := by
    rw [Finset.card_pair hne]; exact hd.le
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : e ∈ F.filter (a ∈ ·) := Finset.mem_filter.mpr ⟨he, hae⟩
  rw [← heq] at this; simpa using this

/-- A triangle that is a component of a connected graph is the whole graph. -/
lemma conn_tri {F : Finset (Sym2 V)} {a b c : V} (h : IsTri F a b c) (hc : Conn F) : IsK3 F := by
  obtain ⟨hab, hbc, hac, hsub, hda, hdb, hdc⟩ := h
  have e1 : s(a, b) ∈ F := hsub (by simp [tri])
  have e2 : s(b, c) ∈ F := hsub (by simp [tri])
  have e3 : s(a, c) ∈ F := hsub (by simp [tri])
  have key : ∀ e ∈ F, ∀ p ∈ e, (p = a ∨ p = b ∨ p = c) → e ∈ tri a b c := by
    intro e he p hpe hp
    rcases hp with rfl | rfl | rfl
    · rcases edge_deg2 hda e1 e3 hbc he hpe with rfl | rfl <;> simp [tri]
    · rcases edge_deg2 hdb (by rw [Sym2.eq_swap]; exact e1) e2 hac he hpe with rfl | rfl <;> simp [tri, Sym2.eq_swap]
    · rcases edge_deg2 hdc (by rw [Sym2.eq_swap]; exact e3) (by rw [Sym2.eq_swap]; exact e2) hab he hpe with
        rfl | rfl <;> simp [tri, Sym2.eq_swap]
  have reach : ∀ w, (gr F).Reachable a w → w = a ∨ w = b ∨ w = c := by
    intro w hw
    rw [SimpleGraph.reachable_iff_reflTransGen] at hw
    induction hw with
    | refl => left; rfl
    | tail _ hst ih =>
      obtain ⟨hF, -⟩ := gr_adj.mp hst
      have := key _ hF _ (Sym2.mem_mk_left _ _) ih
      simp only [tri, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at this
      tauto
  refine ⟨a, b, c, hab, hbc, hac, Finset.Subset.antisymm ?_ hsub⟩
  intro e he
  induction e using Sym2.ind with
  | h p q =>
    have hp : p ∈ vs F := mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩
    have ha : a ∈ vs F := mem_vs.mpr ⟨_, e1, Sym2.mem_mk_left _ _⟩
    exact key _ he p (Sym2.mem_mk_left _ _) (reach p (hc a ha p hp))

lemma noTri_of_conn {F : Finset (Sym2 V)} (hc : Conn F) (h3 : ¬ IsK3 F) : NoTri F :=
  fun a b c h => h3 (conn_tri h hc)

lemma good_of_pyber {F : Finset (Sym2 V)} (hll : Loopless F) (h : EvenForest F) : Good F := by
  obtain ⟨D, hD, hlen⟩ := pyber F (fun v hv => hll _ hv (Sym2.mk_isDiag_iff.mpr rfl)) h
  exact ⟨D, hD, by rw [Nat.le_div_iff_mul_le (by norm_num)]; omega⟩

lemma mem_k5m_of {u v x y z p q : V} (h : D5 u v x y z)
    (hp : p = u ∨ p = v ∨ p = x ∨ p = y ∨ p = z) (hq : q = u ∨ q = v ∨ q = x ∨ q = y ∨ q = z)
    (hpq : p ≠ q) (huv : s(p, q) ≠ s(u, v)) : s(p, q) ∈ k5m u v x y z := by
  simp only [k5m, Finset.mem_insert, Finset.mem_singleton]
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | exact absurd rfl huv | exact absurd Sym2.eq_swap huv | simp [Sym2.eq_iff]

lemma mem_k4e {a b c d e p q : V}
    (hp : p = a ∨ p = b ∨ p = c ∨ p = d ∨ p = e) (hq : q = a ∨ q = b ∨ q = c ∨ q = d ∨ q = e) (hpq : p ≠ q)
    (h1 : s(p, q) ≠ s(e, c)) (h2 : s(p, q) ≠ s(e, d)) :
    s(p, q) ∈ ({s(e, a), s(a, b), s(b, c), s(c, d), s(c, a), s(a, d), s(d, b), s(b, e)} : Finset (Sym2 V)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact absurd rfl h1
    | exact absurd Sym2.eq_swap h1
    | exact absurd rfl h2
    | exact absurd Sym2.eq_swap h2
    | simp [Sym2.eq_iff]

/-- The five-vertex case: not 2-degenerate and with a cycle of even vertices. -/
theorem five {F F' : Finset (Sym2 V)} (hll : Loopless F) (hU : (vs F).card = 5)
    (hK : ∀ C : Finset V, IsClq F C → C.card ≤ 4) (h5 : ¬ IsK5m F)
    (hF' : F' ⊆ F) (hne : F'.Nonempty) (hmin : ∀ v, 0 < deg F' v → 2 < deg F' v)
    {X : Finset V} (hXne : X.Nonempty) (hXev : ∀ v ∈ X, v ∈ vs F ∧ deg F v % 2 = 0)
    (hX : ∀ v ∈ X, 1 < (X.filter fun w => s(v, w) ∈ F).card) : Good F := by
  have hll' : Loopless F' := fun e he => hll e (hF' he)
  have hdle : ∀ v ∈ vs F, deg F v ≤ 4 := fun v hv => by
    have := deg_le_erase hll v; rw [Finset.card_erase_of_mem hv] at this; omega
  have hun : ∀ v ∈ vs F, deg F v = 4 → ∀ w ∈ vs F, w ≠ v → s(v, w) ∈ F := fun v hv hd =>
    univ_of_deg hll hv (by omega)
  have hU' : vs F' ⊆ vs F := vs_mono hF'
  have h3 : ∀ v ∈ vs F', 3 ≤ deg F v := fun v hv =>
    (hmin v (deg_pos_iff.mpr hv)).trans_le (deg_mono hF' v)
  have hc4 : 4 ≤ (vs F').card := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by
      induction e using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
    have hvF' : v ∈ vs F' := mem_vs.mpr ⟨e, he, hv⟩
    have h1 := hmin v (deg_pos_iff.mpr hvF')
    have h2 := deg_le_erase hll' v
    rw [Finset.card_erase_of_mem hvF'] at h2; omega
  have hedge : ∀ p q, s(p, q) ∈ F → p ∈ vs F ∧ q ∈ vs F := fun p q h =>
    ⟨mem_vs.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩, mem_vs.mpr ⟨_, h, Sym2.mem_mk_right _ _⟩⟩
  -- at most two universal vertices
  have hA2 : ((vs F).filter fun v => deg F v = 4).card ≤ 2 := by
    by_contra hA3
    obtain ⟨B, hBA, hB3⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ ((vs F).filter fun v => deg F v = 4).card by omega)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hB3
    have hmA : ∀ x ∈ ({a, b, c} : Finset V), x ∈ vs F ∧ deg F x = 4 := fun x hx => Finset.mem_filter.mp (hBA hx)
    have hb := (hmA b (by simp)).1
    have hc := (hmA c (by simp)).1
    have hsub : ({a, b, c} : Finset V) ⊆ vs F := fun x hx => (hmA x hx).1
    have hsd : ((vs F) \ {a, b, c}).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩] at this; omega
    obtain ⟨d, e, hde, hDE⟩ := Finset.card_eq_two.mp hsd
    have hd : d ∈ vs F \ {a, b, c} := by rw [hDE]; simp
    have he : e ∈ vs F \ {a, b, c} := by rw [hDE]; simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd he
    obtain ⟨hdU, hda, hdb, hdc⟩ := hd
    obtain ⟨heU, hea, heb, hec⟩ := he
    have hUe : ∀ p ∈ vs F, p = a ∨ p = b ∨ p = c ∨ p = d ∨ p = e := by
      intro p hp
      by_cases hp3 : p ∈ ({a, b, c} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp3; tauto
      · have : p ∈ vs F \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hp, hp3⟩
        rw [hDE] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    have hU3 : ∀ x ∈ ({a, b, c} : Finset V), ∀ y ∈ vs F, x ≠ y → s(x, y) ∈ F ∧ s(y, x) ∈ F :=
      fun x hx y hy hxy => ⟨hun x (hmA x hx).1 (hmA x hx).2 y hy (Ne.symm hxy),
        by rw [Sym2.eq_swap]; exact hun x (hmA x hx).1 (hmA x hx).2 y hy (Ne.symm hxy)⟩
    by_cases hdeF : s(d, e) ∈ F
    · have hq : IsClq F (vs F) := by
        intro p hp q hq hpq
        by_cases hp3 : p ∈ ({a, b, c} : Finset V)
        · exact (hU3 p hp3 q hq hpq).1
        by_cases hq3 : q ∈ ({a, b, c} : Finset V)
        · exact (hU3 q hq3 p hp (Ne.symm hpq)).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp3 hq3
        have hp' : p = d ∨ p = e := by
          rcases hUe p hp with h | h | h | h | h
          exacts [absurd h hp3.1, absurd h hp3.2.1, absurd h hp3.2.2, Or.inl h, Or.inr h]
        have hq' : q = d ∨ q = e := by
          rcases hUe q hq with h | h | h | h | h
          exacts [absurd h hq3.1, absurd h hq3.2.1, absurd h hq3.2.2, Or.inl h, Or.inr h]
        rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
        · exact absurd rfl hpq
        · exact hdeF
        · rw [Sym2.eq_swap]; exact hdeF
        · exact absurd rfl hpq
      have := hK _ hq; omega
    · apply h5
      refine ⟨d, e, a, b, c, ⟨hde, hda, hdb, hdc, hea, heb, hec, hab, hac, hbc⟩, ?_⟩
      apply Finset.Subset.antisymm
      · intro x hx
        induction x using Sym2.ind with
        | h p q =>
          obtain ⟨hp, hq⟩ := hedge p q hx
          have hpq : p ≠ q := fun h => hll _ hx (Sym2.mk_isDiag_iff.mpr h)
          refine mem_k5m_of ⟨hde, hda, hdb, hdc, hea, heb, hec, hab, hac, hbc⟩ ?_ ?_ hpq ?_
          · rcases hUe p hp with h | h | h | h | h <;> simp only [h, true_or, or_true]
          · rcases hUe q hq with h | h | h | h | h <;> simp only [h, true_or, or_true]
          · intro h; rw [h] at hx; exact hdeF hx
      · intro x hx
        simp only [k5m, Finset.mem_insert, Finset.mem_singleton] at hx
        have ha' : a ∈ ({a, b, c} : Finset V) := by simp
        have hb' : b ∈ ({a, b, c} : Finset V) := by simp
        have hc' : c ∈ ({a, b, c} : Finset V) := by simp
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hU3 a ha' d hdU (Ne.symm hda)).2
        · exact (hU3 b hb' d hdU (Ne.symm hdb)).2
        · exact (hU3 c hc' d hdU (Ne.symm hdc)).2
        · exact (hU3 a ha' e heU (Ne.symm hea)).2
        · exact (hU3 b hb' e heU (Ne.symm heb)).2
        · exact (hU3 c hc' e heU (Ne.symm hec)).2
        · exact (hU3 a ha' b hb hab).1
        · exact (hU3 a ha' c hc hac).1
        · exact (hU3 b hb' c hc hbc).1
  -- the count of `X`
  set A := (vs F).filter fun v => deg F v = 4 with hAdef
  have hXA : ∀ x ∈ X, x ∈ vs F' → x ∈ A := by
    intro x hx hx'
    have h1 := h3 x hx'
    have h2 := hdle x (hXev x hx).1
    have h3' := (hXev x hx).2
    exact Finset.mem_filter.mpr ⟨(hXev x hx).1, by omega⟩
  have hX3 : 3 ≤ X.card := by
    obtain ⟨x, hx⟩ := hXne
    have h1 := hX x hx
    have hsub : insert x (X.filter fun w => s(x, w) ∈ F) ⊆ X :=
      Finset.insert_subset hx (Finset.filter_subset _ _)
    have hxn : x ∉ X.filter fun w => s(x, w) ∈ F := fun h =>
      hll _ (Finset.mem_filter.mp h).2 (Sym2.mk_isDiag_iff.mpr rfl)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxn] at this; omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := X) (p := fun x => x ∈ vs F')
  have hin : (X.filter fun x => x ∈ vs F') ⊆ A := fun x hx =>
    hXA x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hout : (X.filter fun x => x ∉ vs F') ⊆ vs F \ vs F' := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(hXev x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hsd := Finset.card_sdiff_add_card_eq_card hU'
  have hc1 := Finset.card_le_card hin
  have hc2 := Finset.card_le_card hout
  have hinA : (X.filter fun x => x ∈ vs F') = A := Finset.eq_of_subset_of_card_le hin (by omega)
  have hF'4 : (vs F').card = 4 := by omega
  have hout1 : (X.filter fun x => x ∉ vs F').card = 1 := by omega
  have hA2' : A.card = 2 := by omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hout1
  have heX : e ∈ X ∧ e ∉ vs F' := by
    have : e ∈ X.filter fun x => x ∉ vs F' := by rw [he]; simp
    exact Finset.mem_filter.mp this
  obtain ⟨a, b, hab, hAab⟩ := Finset.card_eq_two.mp hA2'
  have haA : a ∈ A := by rw [hAab]; simp
  have hbA : b ∈ A := by rw [hAab]; simp
  have hAF' : A ⊆ vs F' := by rw [← hinA]; exact fun x hx => (Finset.mem_filter.mp hx).2
  have haF' := hAF' haA
  have hbF' := hAF' hbA
  have hea : e ≠ a := fun h => heX.2 (h ▸ haF')
  have heb : e ≠ b := fun h => heX.2 (h ▸ hbF')
  have hXe : ∀ x ∈ X, x = a ∨ x = b ∨ x = e := by
    intro x hx
    by_cases hx' : x ∈ vs F'
    · have : x ∈ A := hXA x hx hx'
      rw [hAab] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    · have : x ∈ X.filter fun x => x ∉ vs F' := Finset.mem_filter.mpr ⟨hx, hx'⟩
      rw [he] at this; simp only [Finset.mem_singleton] at this; tauto
  have heU : e ∈ vs F := (hXev e heX.1).1
  have heA : e ∉ A := fun h => heX.2 (hAF' h)
  have hden : deg F e ≠ 4 := fun h => heA (Finset.mem_filter.mpr ⟨heU, h⟩)
  have hnbX := hX e heX.1
  have hfsub : (X.filter fun w => s(e, w) ∈ F) ⊆ {a, b} := by
    intro w hw
    obtain ⟨hwX, hwe⟩ := Finset.mem_filter.mp hw
    rcases hXe w hwX with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hwe (fun h => hll _ h (Sym2.mk_isDiag_iff.mpr rfl))
  have hfeq : (X.filter fun w => s(e, w) ∈ F) = {a, b} :=
    Finset.eq_of_subset_of_card_le hfsub (by rw [Finset.card_pair hab]; omega)
  have hea' : s(e, a) ∈ F := by
    have : a ∈ X.filter fun w => s(e, w) ∈ F := by rw [hfeq]; simp
    exact (Finset.mem_filter.mp this).2
  have heb' : s(e, b) ∈ F := by
    have : b ∈ X.filter fun w => s(e, w) ∈ F := by rw [hfeq]; simp
    exact (Finset.mem_filter.mp this).2
  have hab_nb : ({a, b} : Finset V) ⊆ nb F e := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_nb.mpr hea'
    · exact mem_nb.mpr heb'
  have hde2 : deg F e = 2 := by
    have h1 := hdle e heU
    have h2 := (hXev e heX.1).2
    have h3 : 2 ≤ deg F e := by
      rw [deg_eq_card_nb]
      have := Finset.card_le_card hab_nb; rw [Finset.card_pair hab] at this; exact this
    omega
  have hnbe : nb F e = {a, b} := by
    symm; apply Finset.eq_of_subset_of_card_le hab_nb
    rw [← deg_eq_card_nb, hde2, Finset.card_pair hab]
  -- the vertices of `F'`
  have hsd2 : ((vs F') \ {a, b}).card = 2 := by
    have hs : ({a, b} : Finset V) ⊆ vs F' := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact haF'
      · exact hbF'
    have := Finset.card_sdiff_add_card_eq_card hs
    rw [Finset.card_pair hab] at this; omega
  obtain ⟨c, d, hcd, hCD⟩ := Finset.card_eq_two.mp hsd2
  have hc : c ∈ vs F' \ {a, b} := by rw [hCD]; simp
  have hd : d ∈ vs F' \ {a, b} := by rw [hCD]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  obtain ⟨hcF', hca, hcb⟩ := hc
  obtain ⟨hdF', hda, hdb⟩ := hd
  have hF'un : ∀ v ∈ vs F', ∀ w ∈ vs F', w ≠ v → s(v, w) ∈ F := by
    intro v hv w hw hwv
    have h1 := hmin v (deg_pos_iff.mpr hv)
    have h2 := deg_le_erase hll' v
    rw [Finset.card_erase_of_mem hv, hF'4] at h2
    exact hF' (univ_of_deg hll' hv (by omega) w hw hwv)
  have hF'e : ∀ v ∈ vs F', v = a ∨ v = b ∨ v = c ∨ v = d := by
    intro v hv
    by_cases h : v ∈ ({a, b} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
    · have : v ∈ vs F' \ {a, b} := Finset.mem_sdiff.mpr ⟨hv, h⟩
      rw [hCD] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have hUe : ∀ p ∈ vs F, p = a ∨ p = b ∨ p = c ∨ p = d ∨ p = e := by
    intro p hp
    by_cases hp' : p ∈ vs F'
    · rcases hF'e p hp' with h | h | h | h <;> tauto
    · have h1 : (vs F \ vs F').card = 1 := by omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
      have hpz : p ∈ vs F \ vs F' := Finset.mem_sdiff.mpr ⟨hp, hp'⟩
      have hez : e ∈ vs F \ vs F' := Finset.mem_sdiff.mpr ⟨heU, heX.2⟩
      rw [hz] at hpz hez; simp only [Finset.mem_singleton] at hpz hez
      right; right; right; right; rw [hpz, hez]
  have hec : e ≠ c := fun h => heX.2 (h ▸ hcF')
  have hed : e ≠ d := fun h => heX.2 (h ▸ hdF')
  have hnec : s(e, c) ∉ F := fun h => by
    have := mem_nb.mpr h; rw [hnbe] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have hned : s(e, d) ∉ F := fun h => by
    have := mem_nb.mpr h; rw [hnbe] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have hFeq : F = {s(e, a), s(a, b), s(b, c), s(c, d), s(c, a), s(a, d), s(d, b), s(b, e)} := by
    apply Finset.Subset.antisymm
    · intro x hx
      induction x using Sym2.ind with
      | h p q =>
        obtain ⟨hp, hq⟩ := hedge p q hx
        have hpq : p ≠ q := fun h => hll _ hx (Sym2.mk_isDiag_iff.mpr h)
        refine mem_k4e ?_ ?_ hpq (fun h => hnec (h ▸ hx)) (fun h => hned (h ▸ hx))
        · rcases hUe p hp with h | h | h | h | h <;> simp only [h, true_or, or_true]
        · rcases hUe q hq with h | h | h | h | h <;> simp only [h, true_or, or_true]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hea'
      · exact hF'un a haF' b hbF' (Ne.symm hab)
      · exact hF'un b hbF' c hcF' hcb
      · exact hF'un c hcF' d hdF' (Ne.symm hcd)
      · exact hF'un c hcF' a haF' (Ne.symm hca)
      · exact hF'un a haF' d hdF' hda
      · exact hF'un d hdF' b hbF' (Ne.symm hdb)
      · rw [Sym2.eq_swap]; exact heb'
  have := Ne.symm hab; have := Ne.symm hca; have := Ne.symm hcb; have := Ne.symm hda; have := Ne.symm hdb
  have := Ne.symm hcd; have := Ne.symm hea; have := Ne.symm heb; have := Ne.symm hec; have := Ne.symm hed
  refine ⟨[[e, a, b, c, d], [c, a, d, b, e]], ?_, by simp [hU]⟩
  rw [hFeq]
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by simp [*], by simp⟩
  · simp [pedges, Sym2.eq_iff, *]
  · simp only [List.flatMap_cons, List.flatMap_nil, pedges_cons_cons, pedges_single, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]

/-- The small cases: a connected partial 3-tree with at most five vertices is Gallai, K3 or K5−. -/
theorem small {F : Finset (Sym2 V)} (hp : PKT 3 F) (hc : Conn F) (hn : (vs F).card ≤ 5) (h3 : ¬ IsK3 F)
    (h5 : ¬ IsK5m F) : Good F := by
  have hll := pkt_loopless hp
  by_cases htd : TwoDeg F
  · exact good_of_twoDeg hll htd (noTri_of_conn hc h3)
  simp only [TwoDeg, not_forall, not_exists, not_and, not_le] at htd
  obtain ⟨F', hF', hne, hmin⟩ := htd
  by_cases hef : EvenForest F
  · exact good_of_pyber hll hef
  simp only [EvenForest, not_forall, not_exists, not_and, not_le] at hef
  obtain ⟨X, hXne, hXev, hX⟩ := hef
  have hll' : Loopless F' := fun e he => hll e (hF' he)
  have hc4 : 4 ≤ (vs F').card := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by
      induction e using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
    have hvF' : v ∈ vs F' := mem_vs.mpr ⟨e, he, hv⟩
    have h1 := hmin v (deg_pos_iff.mpr hvF')
    have h2 := deg_le_erase hll' v
    rw [Finset.card_erase_of_mem hvF'] at h2; omega
  have hU' := Finset.card_le_card (vs_mono hF')
  by_cases h5' : (vs F).card = 5
  · exact five hll h5' (fun C hC => pkt_clq hp hC) h5 hF' hne hmin hXne hXev hX
  · exfalso
    have heq : vs F' = vs F := Finset.eq_of_subset_of_card_le (vs_mono hF') (by omega)
    obtain ⟨x, hx⟩ := hXne
    have hxF : x ∈ vs F := (hXev x hx).1
    have h1 := hmin x (deg_pos_iff.mpr (heq ▸ hxF))
    have h2 := deg_mono hF' x
    have h4 := deg_le_erase hll x
    rw [Finset.card_erase_of_mem hxF] at h4
    have h6 := (hXev x hx).2
    omega

end LeanAportes.GallaiTwoDegenerate
