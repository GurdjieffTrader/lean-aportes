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

public import LeanAportes.VerstraeteWilson.Defs
public import LeanAportes.VerstraeteWilson.Weights
public import LeanAportes.VerstraeteWilson.Tower
public import LeanAportes.VerstraeteWilson.Powerset

@[expose] public section

/-! # The local lower bound (Claims 3 to 5 of Verstraete and Wilson)

The weight of a set `I` is `wt δ I = ∏_e phi r δ |e ∩ I|`; it vanishes exactly off the independent sets.
For a vertex `v`, the statistic `stat δ D v I` is `D` if `v ∈ I` and `∑_{e ∋ v} psi r δ |e ∩ I|` otherwise.
In a linear hypergraph without triangles the weighted mean of the statistic is at least `log D / (16 r)`. -/

namespace LeanAportes.VerstraeteWilson

open Finset Real

namespace USystem

variable {V : Type*} [DecidableEq V] {r : ℕ} (H : USystem V (r + 1))

noncomputable def wt (δ : ℝ) (I : Finset V) : ℝ := ∏ e ∈ H.edges, phi r δ (e ∩ I).card

noncomputable def stat (δ D : ℝ) (v : V) (I : Finset V) : ℝ :=
  if v ∈ I then D else ∑ e ∈ H.edges.filter (v ∈ ·), psi r δ (e ∩ I).card

/-- Edges through `v`. -/
def star (v : V) : Finset (Finset V) := H.edges.filter (v ∈ ·)

/-- Edges avoiding `v`. -/
def away (v : V) : Finset (Finset V) := H.edges.filter (v ∉ ·)

/-- The neighbours of `v`. -/
def nbhd (v : V) : Finset V := (H.star v).biUnion (fun e => e.erase v)

/-- Edges avoiding `v` that meet `e \ {v}`. -/
def fam (v : V) (e : Finset V) : Finset (Finset V) :=
  (H.away v).filter (fun f => ¬ Disjoint f (e.erase v))

/-- Edges avoiding `v` and its neighbours. -/
def far (v : V) : Finset (Finset V) := (H.away v).filter (fun f => Disjoint f (H.nbhd v))

variable {H}

theorem pair_sub_card_le (hlin : H.IsLinear) {e1 e2 : Finset V} (he1 : e1 ∈ H.edges)
    (he2 : e2 ∈ H.edges) (hne : e1 ≠ e2) {x y : V} (hxy : x ≠ y) (hx1 : x ∈ e1) (hx2 : x ∈ e2)
    (hy1 : y ∈ e1) (hy2 : y ∈ e2) : False := by
  have h := hlin e1 he1 e2 he2 hne
  have hsub : ({x, y} : Finset V) ⊆ e1 ∩ e2 := by
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hx1, hx2⟩
    · exact mem_inter.mpr ⟨hy1, hy2⟩
  have := card_le_card hsub
  rw [card_pair hxy] at this
  omega

theorem star_erase_disjoint (hlin : H.IsLinear) (v : V) :
    ((H.star v : Set (Finset V))).PairwiseDisjoint (fun e => e.erase v) := by
  intro e1 he1 e2 he2 hne
  have he1' := mem_filter.mp (mem_coe.mp he1)
  have he2' := mem_filter.mp (mem_coe.mp he2)
  show Disjoint (e1.erase v) (e2.erase v)
  rw [disjoint_left]
  intro x hx1 hx2
  rw [mem_erase] at hx1 hx2
  exact pair_sub_card_le hlin he1'.1 he2'.1 hne hx1.1 hx1.2 hx2.2 he1'.2 he2'.2

/-- An edge avoiding `v` meets at most one of the sets `e \ {v}`, `v ∈ e`. -/
theorem away_meets_one (hlin : H.IsLinear) (htri : ¬ H.HasTriangle) {v : V} {e1 e2 f : Finset V}
    (he1 : e1 ∈ H.star v) (he2 : e2 ∈ H.star v) (hne : e1 ≠ e2) (hf : f ∈ H.away v)
    (h1 : ¬ Disjoint f (e1.erase v)) (h2 : ¬ Disjoint f (e2.erase v)) : False := by
  rw [not_disjoint_iff] at h1 h2
  obtain ⟨x, hxf, hx1⟩ := h1
  obtain ⟨y, hyf, hy2⟩ := h2
  rw [mem_erase] at hx1 hy2
  have he1' := mem_filter.mp he1
  have he2' := mem_filter.mp he2
  have hf' := mem_filter.mp hf
  by_cases hxy : x = y
  · subst hxy
    exact pair_sub_card_le hlin he1'.1 he2'.1 hne hx1.1 hx1.2 hy2.2 he1'.2 he2'.2
  · apply htri
    exact ⟨e1, he1'.1, e2, he2'.1, f, hf'.1, hne, fun h => hf'.2 (h ▸ he2'.2),
      fun h => hf'.2 (h ▸ he1'.2), v, y, x, fun h => hy2.1 h.symm, fun h => hxy h.symm,
      fun h => hx1.1 h.symm, he1'.2, he2'.2, hy2.2, hyf, hxf, hx1.2⟩

theorem fam_disjoint (hlin : H.IsLinear) (htri : ¬ H.HasTriangle) (v : V) :
    ((H.star v : Set (Finset V))).PairwiseDisjoint (H.fam v) := by
  intro e1 he1 e2 he2 hne
  show Disjoint (H.fam v e1) (H.fam v e2)
  rw [disjoint_left]
  intro f hf1 hf2
  have hf1' := mem_filter.mp hf1
  have hf2' := mem_filter.mp hf2
  exact away_meets_one hlin htri (mem_coe.mp he1) (mem_coe.mp he2) hne hf1'.1 hf1'.2 hf2'.2

theorem not_mem_nbhd (v : V) : v ∉ H.nbhd v := by
  simp [nbhd]

theorem nbhd_subset (v : V) : H.nbhd v ⊆ H.verts := by
  intro x hx
  simp only [nbhd, mem_biUnion] at hx
  obtain ⟨e, he, hxe⟩ := hx
  exact H.edge_sub e (mem_filter.mp he).1 (mem_of_mem_erase hxe)

theorem edge_subset_insert_nbhd {v : V} {e : Finset V} (he : e ∈ H.star v) :
    e ⊆ insert v (H.nbhd v) := by
  intro x hx
  by_cases hxv : x = v
  · rw [hxv]; exact mem_insert_self v _
  · apply mem_insert_of_mem
    simp only [nbhd, mem_biUnion]
    exact ⟨e, he, mem_erase.mpr ⟨hxv, hx⟩⟩

/-- Inside an edge through `v`, a set `J ∪ T` with `J` away from `v` and its neighbours and
`T ⊆ N(v)` leaves exactly `T ∩ (e \ {v})`. -/
theorem inter_star {v : V} {e J T : Finset V} (he : e ∈ H.star v)
    (hJ : Disjoint J (insert v (H.nbhd v))) (hT : T ⊆ H.nbhd v) :
    e ∩ (J ∪ T) = T ∩ e.erase v := by
  ext x
  simp only [mem_inter, mem_union, mem_erase]
  constructor
  · rintro ⟨hxe, hxJ | hxT⟩
    · exact absurd (edge_subset_insert_nbhd he hxe) (disjoint_left.mp hJ hxJ)
    · refine ⟨hxT, ?_, hxe⟩
      rintro rfl
      exact not_mem_nbhd (H := H) x (hT hxT)
  · rintro ⟨hxT, -, hxe⟩
    exact ⟨hxe, Or.inr hxT⟩

theorem inter_star_insert {v : V} {e J T : Finset V} (he : e ∈ H.star v)
    (hJ : Disjoint J (insert v (H.nbhd v))) (hT : T ⊆ H.nbhd v) :
    (e ∩ insert v (J ∪ T)).card = (T ∩ e.erase v).card + 1 := by
  have hve : v ∈ e := (mem_filter.mp he).2
  have : e ∩ insert v (J ∪ T) = insert v (e ∩ (J ∪ T)) := by
    rw [inter_insert_of_mem hve]
  rw [this, inter_star he hJ hT, card_insert_of_notMem]
  simp

theorem inter_fam (hlin : H.IsLinear) (htri : ¬ H.HasTriangle) {v : V} {e f J T : Finset V}
    (he : e ∈ H.star v) (hf : f ∈ H.fam v e) (hT : T ⊆ H.nbhd v) :
    f ∩ (J ∪ T) = f ∩ (J ∪ T ∩ e.erase v) := by
  have hf' := mem_filter.mp hf
  ext x
  simp only [mem_inter, mem_union, mem_erase]
  constructor
  · rintro ⟨hxf, hxJ | hxT⟩
    · exact ⟨hxf, Or.inl hxJ⟩
    · refine ⟨hxf, Or.inr ⟨hxT, ?_⟩⟩
      have hxN := hT hxT
      simp only [nbhd, mem_biUnion, mem_erase] at hxN
      obtain ⟨e', he', hxv, hxe'⟩ := hxN
      by_cases hee : e' = e
      · exact ⟨hxv, hee ▸ hxe'⟩
      · exfalso
        refine away_meets_one hlin htri he' he hee hf'.1 ?_ hf'.2
        rw [not_disjoint_iff]
        exact ⟨x, hxf, mem_erase.mpr ⟨hxv, hxe'⟩⟩
  · rintro ⟨hxf, hxJ | ⟨hxT, -⟩⟩
    · exact ⟨hxf, Or.inl hxJ⟩
    · exact ⟨hxf, Or.inr hxT⟩

theorem away_split (v : V) :
    (H.away v).filter (fun f => ¬ Disjoint f (H.nbhd v)) = (H.star v).biUnion (H.fam v) := by
  ext f
  simp only [mem_filter, mem_biUnion, fam, nbhd, disjoint_biUnion_right]
  push Not
  constructor
  · rintro ⟨hf, e, he, hfe⟩
    exact ⟨e, he, hf, hfe⟩
  · rintro ⟨e, he, hf, hfe⟩
    exact ⟨hf, e, he, hfe⟩

/-- Weight of the edges avoiding `v` and its neighbours. -/
noncomputable def cfac (δ : ℝ) (v : V) (J : Finset V) : ℝ := ∏ f ∈ H.far v, phi r δ (f ∩ J).card

/-- Weight of the edges avoiding `v` that meet `e \ {v}`, once `S ⊆ e \ {v}` is added to `J`. -/
noncomputable def gfac (δ : ℝ) (v : V) (J e S : Finset V) : ℝ :=
  ∏ f ∈ H.fam v e, phi r δ (f ∩ (J ∪ S)).card

/-- The factorization of the weight around `v`. -/
theorem wt_factor (hlin : H.IsLinear) (htri : ¬ H.HasTriangle) (δ : ℝ) {v : V} {J T : Finset V}
    (hJ : Disjoint J (insert v (H.nbhd v))) (hT : T ⊆ H.nbhd v) (ε : ℕ) (hε : ε ≤ 1) :
    H.wt δ (if ε = 1 then insert v (J ∪ T) else J ∪ T) =
      H.cfac δ v J * ∏ e ∈ H.star v, (H.gfac δ v J e (T ∩ e.erase v) *
          phi r δ ((T ∩ e.erase v).card + ε)) := by
  unfold cfac gfac
  set I := (if ε = 1 then insert v (J ∪ T) else J ∪ T) with hI
  have hstar : ∀ e ∈ H.star v, (e ∩ I).card = (T ∩ e.erase v).card + ε := by
    intro e he
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with h0 | h1
    · subst h0; simp only [hI, if_neg zero_ne_one, add_zero]; rw [inter_star he hJ hT]
    · subst h1; simp only [hI, if_pos rfl]; exact inter_star_insert he hJ hT
  have haway : ∀ f ∈ H.away v, f ∩ I = f ∩ (J ∪ T) := by
    intro f hf
    have hvf := (mem_filter.mp hf).2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with h0 | h1
    · subst h0; simp [hI]
    · subst h1; rw [hI, if_pos rfl, inter_insert_of_notMem hvf]
  have hfar : ∀ f ∈ H.far v, f ∩ (J ∪ T) = f ∩ J := by
    intro f hf
    have hdis := (mem_filter.mp hf).2
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hxf, hxJ | hxT⟩
      · exact ⟨hxf, hxJ⟩
      · exact absurd (hT hxT) (disjoint_left.mp hdis hxf)
    · rintro ⟨hxf, hxJ⟩; exact ⟨hxf, Or.inl hxJ⟩
  unfold wt
  rw [← prod_filter_mul_prod_filter_not H.edges (v ∈ ·)]
  have h1 : ∏ e ∈ H.edges.filter (v ∈ ·), phi r δ (e ∩ I).card =
      ∏ e ∈ H.star v, phi r δ ((T ∩ e.erase v).card + ε) :=
    prod_congr rfl fun e he => by rw [hstar e he]
  have h2 : ∏ f ∈ H.edges.filter (fun f => ¬ v ∈ f), phi r δ (f ∩ I).card =
      (∏ f ∈ H.far v, phi r δ (f ∩ J).card) *
        ∏ e ∈ H.star v, ∏ f ∈ H.fam v e, phi r δ (f ∩ (J ∪ T ∩ e.erase v)).card := by
    have h3 : ∏ f ∈ H.edges.filter (fun f => ¬ v ∈ f), phi r δ (f ∩ I).card =
        ∏ f ∈ H.away v, phi r δ (f ∩ (J ∪ T)).card :=
      prod_congr rfl fun f hf => by rw [haway f hf]
    rw [h3, ← prod_filter_mul_prod_filter_not (H.away v) (fun f => Disjoint f (H.nbhd v))]
    congr 1
    · exact prod_congr rfl fun f hf => by rw [hfar f hf]
    · rw [away_split, prod_biUnion (fam_disjoint hlin htri v)]
      exact prod_congr rfl fun e he => prod_congr rfl fun f hf => by
        rw [inter_fam hlin htri he hf hT]
  rw [h1, h2, prod_mul_distrib]
  ring

theorem wt_factor0 (hlin : H.IsLinear) (htri : ¬ H.HasTriangle) (δ : ℝ) {v : V} {J T : Finset V}
    (hJ : Disjoint J (insert v (H.nbhd v))) (hT : T ⊆ H.nbhd v) :
    H.wt δ (J ∪ T) = H.cfac δ v J * ∏ e ∈ H.star v, (H.gfac δ v J e (T ∩ e.erase v) *
          phi r δ (T ∩ e.erase v).card) := by
  have h := wt_factor hlin htri δ hJ hT 0 zero_le_one
  rw [if_neg zero_ne_one] at h
  simpa only [add_zero] using h

theorem wt_factor1 (hlin : H.IsLinear) (htri : ¬ H.HasTriangle) (δ : ℝ) {v : V} {J T : Finset V}
    (hJ : Disjoint J (insert v (H.nbhd v))) (hT : T ⊆ H.nbhd v) :
    H.wt δ (insert v (J ∪ T)) = H.cfac δ v J * ∏ e ∈ H.star v, (H.gfac δ v J e (T ∩ e.erase v) *
          phi r δ ((T ∩ e.erase v).card + 1)) := by
  have h := wt_factor hlin htri δ hJ hT 1 le_rfl
  rwa [if_pos rfl] at h

theorem stat_in (δ D : ℝ) (v : V) (X : Finset V) : H.stat δ D v (insert v X) = D := by
  unfold stat
  rw [if_pos (mem_insert_self v X)]

theorem stat_out (δ D : ℝ) {v : V} {J T : Finset V} (hJ : Disjoint J (insert v (H.nbhd v)))
    (hT : T ⊆ H.nbhd v) :
    H.stat δ D v (J ∪ T) = ∑ e ∈ H.star v, psi r δ (T ∩ e.erase v).card := by
  unfold stat
  have hvJT : v ∉ J ∪ T := by
    rw [mem_union, not_or]
    exact ⟨fun h => disjoint_left.mp hJ h (mem_insert_self v _),
      fun h => not_mem_nbhd (H := H) v (hT h)⟩
  rw [if_neg hvJT]
  exact sum_congr rfl fun e he => by rw [inter_star he hJ hT]

theorem gfac_nonneg (δ : ℝ) (v : V) (J e S : Finset V) : 0 ≤ H.gfac δ v J e S :=
  prod_nonneg fun _ _ => phi_nonneg _

theorem gfac_le {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (J e S : Finset V) :
    H.gfac δ v J e S ≤ H.gfac δ v J e ∅ := by
  unfold gfac
  refine Finset.prod_le_prod₀ (fun _ _ => phi_nonneg _) fun f _ => phi_anti hδ (card_le_card ?_)
  rw [union_empty]
  exact inter_subset_inter (subset_refl f) subset_union_left

theorem gfac_empty_pos {v : V} {J e : Finset V} (he : e ∈ H.star v)
    (hJ : Disjoint J (insert v (H.nbhd v))) (δ : ℝ) : 0 < H.gfac δ v J e ∅ := by
  unfold gfac
  refine prod_pos fun f hf => phi_pos ?_
  have hf1 := mem_filter.mp hf
  have hfE : f ∈ H.edges := (mem_filter.mp hf1.1).1
  have hcard := H.card_edge f hfE
  rw [union_empty]
  obtain ⟨x, hxf, hxe⟩ := not_disjoint_iff.mp hf1.2
  have hxN : x ∈ H.nbhd v := by
    simp only [nbhd, mem_biUnion]
    exact ⟨e, he, hxe⟩
  have hxJ : x ∉ J := fun h => disjoint_left.mp hJ h (mem_insert_of_mem hxN)
  have hss : f ∩ J ⊂ f := (ssubset_iff_of_subset inter_subset_left).mpr
    ⟨x, hxf, fun h => hxJ (mem_inter.mp h).2⟩
  have := card_lt_card hss
  omega

/-- The inequality for a fixed configuration `J` away from `v` and its neighbours. -/
theorem lower_J (hr : 1 ≤ r) (hlin : H.IsLinear) (htri : ¬ H.HasTriangle) {δ D : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : (r : ℝ) ^ 2 * 2 ^ r * δ ≤ 1 / 2) (hD : 1 < D) {v : V} {J : Finset V}
    (hJ : Disjoint J (insert v (H.nbhd v))) :
    log D / (16 * r) * (∑ T ∈ (H.nbhd v).powerset, H.wt δ (J ∪ T) +
        ∑ T ∈ (H.nbhd v).powerset, H.wt δ (insert v (J ∪ T))) ≤
      ∑ T ∈ (H.nbhd v).powerset, H.wt δ (J ∪ T) * H.stat δ D v (J ∪ T) +
        ∑ T ∈ (H.nbhd v).powerset, H.wt δ (insert v (J ∪ T)) * H.stat δ D v (insert v (J ∪ T)) := by
  have hdisj := star_erase_disjoint hlin v
  have hN : H.nbhd v = (H.star v).biUnion (fun e => e.erase v) := rfl
  set C := H.cfac δ v J with hC
  set g := H.gfac δ v J with hg
  set W0 : Finset V → ℝ := fun e => ∑ S ∈ (e.erase v).powerset, g e S * phi r δ S.card with hW0
  set W1 : Finset V → ℝ := fun e => ∑ S ∈ (e.erase v).powerset, g e S * phi r δ (S.card + 1)
    with hW1
  set Q : Finset V → ℝ := fun e =>
    ∑ S ∈ (e.erase v).powerset, g e S * phi r δ S.card * psi r δ S.card with hQ
  have hw0 : ∀ T ∈ (H.nbhd v).powerset, H.wt δ (J ∪ T) =
      C * ∏ e ∈ H.star v, (g e (T ∩ e.erase v) * phi r δ (T ∩ e.erase v).card) :=
    fun T hT => wt_factor0 hlin htri δ hJ (mem_powerset.mp hT)
  have hw1 : ∀ T ∈ (H.nbhd v).powerset, H.wt δ (insert v (J ∪ T)) =
      C * ∏ e ∈ H.star v, (g e (T ∩ e.erase v) * phi r δ ((T ∩ e.erase v).card + 1)) :=
    fun T hT => wt_factor1 hlin htri δ hJ (mem_powerset.mp hT)
  have hA0 : ∑ T ∈ (H.nbhd v).powerset, H.wt δ (J ∪ T) = C * ∏ e ∈ H.star v, W0 e := by
    rw [sum_congr rfl hw0, ← mul_sum, hN,
      sum_powerset_biUnion_prod _ _ hdisj (fun e S => g e S * phi r δ S.card)]
  have hA1 : ∑ T ∈ (H.nbhd v).powerset, H.wt δ (insert v (J ∪ T)) =
      C * ∏ e ∈ H.star v, W1 e := by
    rw [sum_congr rfl hw1, ← mul_sum, hN,
      sum_powerset_biUnion_prod _ _ hdisj (fun e S => g e S * phi r δ (S.card + 1))]
  have hb0 : ∀ T ∈ (H.nbhd v).powerset, H.wt δ (J ∪ T) * H.stat δ D v (J ∪ T) =
      C * ((∏ e ∈ H.star v, (g e (T ∩ e.erase v) * phi r δ (T ∩ e.erase v).card)) *
        ∑ e ∈ H.star v, psi r δ (T ∩ e.erase v).card) := by
    intro T hT
    rw [hw0 T hT, stat_out δ D hJ (mem_powerset.mp hT)]
    ring
  have hB0 : ∑ T ∈ (H.nbhd v).powerset, H.wt δ (J ∪ T) * H.stat δ D v (J ∪ T) =
      C * ∑ e ∈ H.star v, Q e * ∏ e' ∈ (H.star v).erase e, W0 e' := by
    rw [sum_congr rfl hb0, ← mul_sum, hN,
      sum_powerset_biUnion_prod_mul_sum _ _ hdisj (fun e S => g e S * phi r δ S.card)
        (fun _ S => psi r δ S.card)]
  have hb1 : ∀ T ∈ (H.nbhd v).powerset,
      H.wt δ (insert v (J ∪ T)) * H.stat δ D v (insert v (J ∪ T)) =
        D * H.wt δ (insert v (J ∪ T)) := by
    intro T _
    rw [stat_in]; ring
  have hB1 : ∑ T ∈ (H.nbhd v).powerset,
      H.wt δ (insert v (J ∪ T)) * H.stat δ D v (insert v (J ∪ T)) =
        D * (C * ∏ e ∈ H.star v, W1 e) := by
    rw [sum_congr rfl hb1, ← mul_sum, hA1]
  rw [hA0, hA1, hB0, hB1]
  -- the hypotheses of `tower`, edge by edge
  have hphir : 1 / 2 ≤ phi r δ r := half_le_phi_self hr hδ0 hδ
  have hg0 : ∀ e S, 0 ≤ g e S := fun e S => gfac_nonneg δ v J e S
  have hgle : ∀ e S, g e S ≤ g e ∅ := fun e S => gfac_le hδ0 v J e S
  have hgpos : ∀ e ∈ H.star v, 0 < g e ∅ := fun e he => gfac_empty_pos he hJ δ
  have hpos0 : ∀ e ∈ H.star v, 0 < W0 e := by
    intro e he
    have h := single_le_sum (f := fun S => g e S * phi r δ S.card)
      (fun S _ => mul_nonneg (hg0 e S) (phi_nonneg _)) (empty_mem_powerset (e.erase v))
    simp only [card_empty, phi_zero, mul_one] at h
    exact (hgpos e he).trans_le h
  have hpos1 : ∀ e ∈ H.star v, 0 < W1 e := by
    intro e he
    have h := single_le_sum (f := fun S => g e S * phi r δ (S.card + 1))
      (fun S _ => mul_nonneg (hg0 e S) (phi_nonneg _)) (empty_mem_powerset (e.erase v))
    simp only [card_empty, zero_add, phi_one hr, mul_one] at h
    exact (hgpos e he).trans_le h
  have hQ0 : ∀ e ∈ H.star v, 0 ≤ Q e := fun e _ =>
    sum_nonneg fun S _ => mul_nonneg (mul_nonneg (hg0 e S) (phi_nonneg _)) (psi_nonneg hδ0 _)
  have hsub : ∀ e ∈ H.star v, W0 e - W1 e ≤ (r : ℝ) * Q e := by
    intro e _
    simp only [hW0, hW1, hQ]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun S _ => ?_
    have h := phi_sub_succ_le hr hδ0 S.card
    have := hg0 e S
    calc g e S * phi r δ S.card - g e S * phi r δ (S.card + 1)
        = g e S * (phi r δ S.card - phi r δ (S.card + 1)) := by ring
      _ ≤ g e S * (r * phi r δ S.card * psi r δ S.card) := mul_le_mul_of_nonneg_left h this
      _ = r * (g e S * phi r δ S.card * psi r δ S.card) := by ring
  have h41 : ∀ e ∈ H.star v, W0 e ≤ 4 * W1 e := by
    intro e he
    have hve : v ∈ e := (mem_filter.mp he).2
    have hcard : (e.erase v).card = r := by
      rw [card_erase_of_mem hve, H.card_edge e (mem_filter.mp he).1]; rfl
    set P := (e.erase v).powerset with hP
    have hfull : e.erase v ∈ P := mem_powerset_self _
    have hempty : (∅ : Finset V) ∈ P.erase (e.erase v) := by
      refine mem_erase.mpr ⟨?_, empty_mem_powerset _⟩
      intro h
      have := congrArg Finset.card h
      rw [card_empty, hcard] at this
      omega
    set Sg := ∑ S ∈ P.erase (e.erase v), g e S with hSg
    have hsmall : ∀ S ∈ P.erase (e.erase v), S.card + 1 ≤ r := by
      intro S hS
      have hS' := mem_erase.mp hS
      have hss : S ⊂ e.erase v := ssubset_of_subset_of_ne (mem_powerset.mp hS'.2) hS'.1
      have := card_lt_card hss
      omega
    have hW0le : W0 e ≤ 2 * Sg := by
      simp only [hW0]
      rw [← add_sum_erase P _ hfull, hcard]
      have h1 : g e (e.erase v) * phi r δ r ≤ g e ∅ := by
        have := phi_le_one (r := r) hδ0 r
        calc g e (e.erase v) * phi r δ r ≤ g e (e.erase v) * 1 :=
              mul_le_mul_of_nonneg_left this (hg0 _ _)
          _ ≤ g e ∅ := by rw [mul_one]; exact hgle e _
      have h2 : g e ∅ ≤ Sg := single_le_sum (f := fun S => g e S) (fun S _ => hg0 e S) hempty
      have h3 : ∑ S ∈ P.erase (e.erase v), g e S * phi r δ S.card ≤ Sg := by
        refine sum_le_sum fun S _ => ?_
        calc g e S * phi r δ S.card ≤ g e S * 1 :=
              mul_le_mul_of_nonneg_left (phi_le_one hδ0 _) (hg0 _ _)
          _ = g e S := mul_one _
      linarith
    have hW1ge : Sg / 2 ≤ W1 e := by
      simp only [hW1]
      rw [← add_sum_erase P _ hfull]
      have h1 : 0 ≤ g e (e.erase v) * phi r δ ((e.erase v).card + 1) :=
        mul_nonneg (hg0 _ _) (phi_nonneg _)
      have h2 : Sg / 2 ≤ ∑ S ∈ P.erase (e.erase v), g e S * phi r δ (S.card + 1) := by
        rw [hSg, sum_div]
        refine sum_le_sum fun S hS => ?_
        have h3 : 1 / 2 ≤ phi r δ (S.card + 1) := hphir.trans (phi_anti hδ0 (hsmall S hS))
        have := hg0 e S
        nlinarith
      linarith
    linarith
  have ht := tower (H.star v) W0 W1 Q (r := (r : ℝ)) (by exact_mod_cast hr) hD hpos0 hpos1 h41
    hQ0 hsub
  have hC0 : 0 ≤ C := prod_nonneg fun _ _ => phi_nonneg _
  calc log D / (16 * r) * (C * ∏ e ∈ H.star v, W0 e + C * ∏ e ∈ H.star v, W1 e)
      = C * (log D / (16 * r) * (∏ e ∈ H.star v, W0 e + ∏ e ∈ H.star v, W1 e)) := by ring
    _ ≤ C * (D * ∏ e ∈ H.star v, W1 e + ∑ e ∈ H.star v, Q e * ∏ e' ∈ (H.star v).erase e, W0 e') :=
        mul_le_mul_of_nonneg_left ht hC0
    _ = C * ∑ e ∈ H.star v, Q e * ∏ e' ∈ (H.star v).erase e, W0 e' +
          D * (C * ∏ e ∈ H.star v, W1 e) := by ring

/-- The weighted mean of the statistic of any vertex is at least `log D / (16 r)`. -/
theorem lower_v (hr : 1 ≤ r) (hlin : H.IsLinear) (htri : ¬ H.HasTriangle) {δ D : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : (r : ℝ) ^ 2 * 2 ^ r * δ ≤ 1 / 2) (hD : 1 < D) {v : V} (hv : v ∈ H.verts) :
    log D / (16 * r) * ∑ I ∈ H.verts.powerset, H.wt δ I ≤
      ∑ I ∈ H.verts.powerset, H.wt δ I * H.stat δ D v I := by
  have hvN : v ∉ H.nbhd v := not_mem_nbhd v
  have hins : insert v (H.nbhd v) ⊆ H.verts := insert_subset hv (nbhd_subset v)
  have hV : H.verts = (H.verts \ insert v (H.nbhd v)) ∪ insert v (H.nbhd v) :=
    (sdiff_union_of_subset hins).symm
  have hdis : Disjoint (H.verts \ insert v (H.nbhd v)) (insert v (H.nbhd v)) := sdiff_disjoint
  rw [hV, sum_powerset_union hdis, sum_powerset_union hdis, mul_sum]
  refine sum_le_sum fun J hJ => ?_
  have hJd : Disjoint J (insert v (H.nbhd v)) := disjoint_of_subset_left (mem_powerset.mp hJ) hdis
  rw [sum_powerset_insert hvN, sum_powerset_insert hvN]
  simp only [union_insert]
  exact lower_J hr hlin htri hδ0 hδ hD hJd

end USystem

end LeanAportes.VerstraeteWilson
