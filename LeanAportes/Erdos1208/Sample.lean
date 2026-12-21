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

public import LeanAportes.Erdos1208.Defs
public import LeanAportes.VerstraeteWilson.Main

@[expose] public section

/-! # Rank-4 systems: random sample, deletion and the theorem of Verstraete and Wilson

Keep each vertex with probability `p`, delete one vertex from every bad configuration that survives
(an edge of size 2 or 3, two 4-edges sharing two vertices, a triangle of 4-edges), discard the vertices
of degree more than `2d` and apply the theorem of Verstraete and Wilson with `r = 3`. This replaces the
theorem of Li and Postle (Corollary 1 of Clemen, Führer and Roche-Newton, arXiv:2606.05841) in the
planned proof of `Erdos1208.erdos_1208.lower_bound_plane`. -/

namespace LeanAportes.Erdos1208

open Finset Real LeanAportes.VerstraeteWilson

variable {V : Type*} [DecidableEq V]

/-- Weight of `S ⊆ A` when each vertex of `A` is kept with probability `p`. -/
noncomputable def sw (p : ℝ) (A S : Finset V) : ℝ := p ^ S.card * (1 - p) ^ (A.card - S.card)

omit [DecidableEq V] in
theorem sw_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A S : Finset V) : 0 ≤ sw p A S := by
  unfold sw
  have : 0 ≤ 1 - p := by linarith
  positivity

omit [DecidableEq V] in
theorem sum_sw (p : ℝ) (A : Finset V) : ∑ S ∈ A.powerset, sw p A S = 1 := by
  unfold sw
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

theorem sum_sw_sub (p : ℝ) {A X : Finset V} (hX : X ⊆ A) :
    ∑ S ∈ A.powerset, (if X ⊆ S then sw p A S else 0) = p ^ X.card := by
  have hdis : Disjoint X (A \ X) := disjoint_sdiff
  have hP : A.powerset = (X ∪ (A \ X)).powerset := by rw [union_sdiff_of_subset hX]
  have hcard : (A \ X).card + X.card = A.card := card_sdiff_add_card_eq_card hX
  rw [hP, sum_powerset_union hdis]
  have key : ∀ J ∈ X.powerset, ∀ R ∈ (A \ X).powerset,
      (if X ⊆ J ∪ R then sw p A (J ∪ R) else 0) =
        if J = X then p ^ X.card * (p ^ R.card * (1 - p) ^ ((A \ X).card - R.card)) else 0 := by
    intro J hJ R hR
    rw [mem_powerset] at hJ hR
    by_cases hJX : J = X
    · subst hJX
      rw [ite_eq_left subset_union_left, ite_eq_left rfl, sw, card_union_of_disjoint (disjoint_of_subset_right hR hdis)]
      have hRc : R.card ≤ (A \ J).card := card_le_card hR
      have : A.card - (J.card + R.card) = (A \ J).card - R.card := by omega
      rw [this, pow_add]
      ring
    · rw [ite_eq_right hJX]
      have : ¬ X ⊆ J ∪ R := by
        intro h
        apply hJX
        refine Subset.antisymm hJ fun x hx => ?_
        rcases mem_union.mp (h hx) with h1 | h1
        · exact h1
        · exact absurd hx (mem_sdiff.mp (hR h1)).2
      rw [ite_eq_right this]
  rw [sum_congr rfl fun J hJ => sum_congr rfl fun R hR => key J hJ R hR]
  rw [sum_comm]
  simp_rw [sum_ite_eq' X.powerset X, ite_eq_left (mem_powerset_self X)]
  rw [← mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

/-- Linearity of expectation for counts of configurations contained in the sample. -/
theorem sum_sw_mul_card_filter {ι : Type*} (p : ℝ) (A : Finset V) (Y : Finset ι)
    (X : ι → Finset V) (hX : ∀ y ∈ Y, X y ⊆ A) :
    ∑ S ∈ A.powerset, sw p A S * ((Y.filter (fun y => X y ⊆ S)).card : ℝ) =
      ∑ y ∈ Y, p ^ (X y).card := by
  simp_rw [card_filter]
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_sw_sub p (hX y hy)]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

omit [DecidableEq V] in
theorem exists_ge_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (A : Finset V) (F : Finset V → ℝ) :
    ∃ S ∈ A.powerset, ∑ T ∈ A.powerset, sw p A T * F T ≤ F S := by
  by_contra h
  push Not at h
  have hlt : ∑ T ∈ A.powerset, sw p A T * F T <
      ∑ T ∈ A.powerset, sw p A T * ∑ T ∈ A.powerset, sw p A T * F T := by
    apply sum_lt_sum
    · intro T hT
      exact mul_le_mul_of_nonneg_left (h T hT).le (sw_nonneg hp0.le hp1 A T)
    · refine ⟨A, mem_powerset_self A, ?_⟩
      have : 0 < sw p A A := by
        rw [sw, Nat.sub_self, pow_zero, mul_one]; positivity
      exact mul_lt_mul_of_pos_left (h A (mem_powerset_self A)) this
  rw [← sum_mul, sum_sw, one_mul] at hlt
  exact lt_irrefl _ hlt

namespace R4System

variable {H : R4System V}

theorem badSets_subset {X : Finset V} (hX : X ∈ H.badSets) : X ⊆ H.verts := by
  simp only [badSets, mem_union, mem_image, edgesOf, overlapping, triangles, mem_filter,
    mem_product] at hX
  rcases hX with ((⟨he, -⟩ | ⟨he, -⟩) | ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩) | ⟨t, ⟨⟨⟨h1, h2, h3⟩, -⟩, -⟩, rfl⟩
  · exact H.edge_sub X he
  · exact H.edge_sub X he
  · exact union_subset (H.edge_sub _ h1.1) (H.edge_sub _ h2.1)
  · exact union_subset (union_subset (H.edge_sub _ h1.1)
      (H.edge_sub _ h2.1)) (H.edge_sub _ h3.1)

theorem badSets_nonempty {X : Finset V} (hX : X ∈ H.badSets) : X.Nonempty := by
  have hne : ∀ e ∈ H.edges, e.Nonempty := fun e he => by
    rw [← card_pos]; have := (H.card_edge e he).1; omega
  simp only [badSets, mem_union, mem_image, edgesOf, overlapping, triangles, mem_filter,
    mem_product] at hX
  rcases hX with ((⟨he, -⟩ | ⟨he, -⟩) | ⟨q, ⟨⟨h1, -⟩, -⟩, rfl⟩) | ⟨t, ⟨⟨⟨h1, -, -⟩, -⟩, -⟩, rfl⟩
  · exact hne X he
  · exact hne X he
  · exact (hne _ h1.1).mono subset_union_left
  · exact (hne _ h1.1).mono (subset_union_left.trans subset_union_left)

theorem edge_mem_badSets {e : Finset V} (he : e ∈ H.edges) (hc : e.card ≠ 4) : e ∈ H.badSets := by
  have h := H.card_edge e he
  simp only [badSets, mem_union, edgesOf, mem_filter]
  left; left
  rcases (show e.card = 2 ∨ e.card = 3 by omega) with h2 | h3
  · exact Or.inl ⟨he, h2⟩
  · exact Or.inr ⟨he, h3⟩

theorem overlap_mem_badSets {e f : Finset V} (he : e ∈ H.edgesOf 4) (hf : f ∈ H.edgesOf 4)
    (hne : e ≠ f) (h2 : 2 ≤ (e ∩ f).card) : e ∪ f ∈ H.badSets := by
  simp only [badSets, mem_union, mem_image]
  left; right
  exact ⟨(e, f), mem_filter.mpr ⟨mem_product.mpr ⟨he, hf⟩, hne, h2⟩, rfl⟩

theorem tri_mem_badSets {e f g : Finset V} {x y z : V} (he : e ∈ H.edgesOf 4)
    (hf : f ∈ H.edgesOf 4) (hg : g ∈ H.edgesOf 4) (hef : e ≠ f) (hfg : f ≠ g) (heg : e ≠ g)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hxe : x ∈ e) (hxf : x ∈ f) (hyf : y ∈ f)
    (hyg : y ∈ g) (hzg : z ∈ g) (hze : z ∈ e) (h1 : (e ∩ f).card ≤ 1) (h2 : (f ∩ g).card ≤ 1)
    (h3 : (e ∩ g).card ≤ 1) : e ∪ f ∪ g ∈ H.badSets := by
  have hev : e ⊆ H.verts := H.edge_sub e (mem_filter.mp he).1
  have hfv : f ⊆ H.verts := H.edge_sub f (mem_filter.mp hf).1
  have hgv : g ⊆ H.verts := H.edge_sub g (mem_filter.mp hg).1
  simp only [badSets, mem_union, mem_image]
  right
  refine ⟨((e, f, g), (x, y, z)), ?_, rfl⟩
  simp only [triangles, mem_filter, mem_product]
  exact ⟨⟨⟨he, hf, hg⟩, hev hxe, hfv hyf, hgv hzg⟩, hef, hfg, heg, hxy, hyz, hxz, hxe, hxf, hyf,
    hyg, hzg, hze, h1, h2, h3⟩

end R4System

open R4System USystem in
/-- If the expected number of bad configurations in a `p`-sample is at most `p n / 4` and the expected
number of 4-edges is at most `p n d / 16`, there is an independent set of size `≫ p n (log d / d)^(1/3)`. -/
theorem rank4_sample_indep :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ (H : R4System V) (p d : ℝ), 0 < p → p ≤ 1 → D₀ ≤ d →
      ∑ X ∈ H.badSets, p ^ X.card ≤ p * H.verts.card / 4 →
      ∑ _e ∈ H.edgesOf 4, p ^ 4 ≤ p * H.verts.card * d / 16 →
      ∃ I, H.IsIndep I ∧ c * p * H.verts.card * (log d / d) ^ (1 / (3 : ℝ)) ≤ I.card := by
  classical
  obtain ⟨c0, hc0, D1, hVW⟩ := uniform_locallySparse_indep (V := V) 3 (by norm_num)
  refine ⟨c0 / 8, by positivity, max D1 2, ?_⟩
  intro H p d hp0 hp1 hd hbad h4
  have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd
  have hdpos : 0 < d := by linarith
  have hdD : D1 ≤ 2 * d := by have := le_trans (le_max_left D1 2) hd; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = H.verts.card := ⟨_, rfl⟩
  rw [← hn] at hbad h4 ⊢
  -- the objective function and its mean
  obtain ⟨F, hF⟩ : ∃ F : Finset V → ℝ, F = fun S => (S.card : ℝ) -
      ((H.badSets.filter (· ⊆ S)).card : ℝ) - 4 / d * (((H.edgesOf 4).filter (· ⊆ S)).card : ℝ) :=
    ⟨_, rfl⟩
  have e1 : ∑ T ∈ H.verts.powerset, sw p H.verts T * (T.card : ℝ) = p * n := by
    have h := sum_sw_mul_card_filter p H.verts H.verts (fun v => {v})
      (fun v hv => singleton_subset_iff.mpr hv)
    have h' : ∑ T ∈ H.verts.powerset, sw p H.verts T *
        ((H.verts.filter (fun v => ({v} : Finset V) ⊆ T)).card : ℝ) =
        ∑ T ∈ H.verts.powerset, sw p H.verts T * (T.card : ℝ) := by
      refine sum_congr rfl fun T hT => ?_
      congr 3
      ext v
      simp only [mem_filter, singleton_subset_iff]
      exact ⟨fun h => h.2, fun h => ⟨mem_powerset.mp hT h, h⟩⟩
    rw [← h', h]
    simp [hn, mul_comm]
  have e2 : ∑ T ∈ H.verts.powerset, sw p H.verts T * ((H.badSets.filter (· ⊆ T)).card : ℝ) =
      ∑ X ∈ H.badSets, p ^ X.card :=
    sum_sw_mul_card_filter p H.verts H.badSets id fun X hX => badSets_subset hX
  have e3 : ∑ T ∈ H.verts.powerset, sw p H.verts T *
      (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ) = ∑ _e ∈ H.edgesOf 4, p ^ 4 := by
    have h := sum_sw_mul_card_filter p H.verts (H.edgesOf 4) id
      fun e he => H.edge_sub e (mem_filter.mp he).1
    simp only [id] at h
    rw [h]
    exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
  have hmean : p * n / 2 ≤ ∑ T ∈ H.verts.powerset, sw p H.verts T * F T := by
    have hexp : ∑ T ∈ H.verts.powerset, sw p H.verts T * F T =
        ∑ T ∈ H.verts.powerset, sw p H.verts T * (T.card : ℝ) -
        ∑ T ∈ H.verts.powerset, sw p H.verts T * ((H.badSets.filter (· ⊆ T)).card : ℝ) -
        4 / d * ∑ T ∈ H.verts.powerset, sw p H.verts T *
          (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ) := by
      rw [hF, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by ring
    rw [hexp, e1, e2, e3]
    have : 4 / d * (p * n * d / 16) = p * n / 4 := by field_simp; ring
    have h4' : 4 / d * ∑ _e ∈ H.edgesOf 4, p ^ 4 ≤ 4 / d * (p * n * d / 16) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  obtain ⟨S0, hS0, hS0F⟩ := exists_ge_mean hp0 hp1 H.verts F
  have hFS0 : p * n / 2 ≤ F S0 := hmean.trans hS0F
  rw [hF] at hFS0
  simp only at hFS0
  rw [mem_powerset] at hS0
  -- deletion
  obtain ⟨Bad0, hBad0⟩ : ∃ B : Finset (Finset V), B = H.badSets.filter (· ⊆ S0) := ⟨_, rfl⟩
  rw [← hBad0] at hFS0
  have hne : ∀ X ∈ Bad0, ∃ x, x ∈ X := fun X hX =>
    badSets_nonempty (mem_filter.mp (hBad0 ▸ hX)).1
  choose f hf using hne
  obtain ⟨R, hR⟩ : ∃ R : Finset V, R = Bad0.attach.image (fun X => f X.1 X.2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = S0 \ R := ⟨_, rfl⟩
  have hTS : T ⊆ S0 := hT ▸ sdiff_subset
  have hTv : T ⊆ H.verts := hTS.trans hS0
  have hnobad : ∀ X ∈ H.badSets, ¬ X ⊆ T := by
    intro X hX hXT
    have hX0 : X ∈ Bad0 := hBad0 ▸ mem_filter.mpr ⟨hX, hXT.trans hTS⟩
    have h1 : f X hX0 ∈ R := hR ▸ mem_image.mpr ⟨⟨X, hX0⟩, mem_attach _ _, rfl⟩
    have h2 := hXT (hf X hX0)
    rw [hT] at h2
    exact (mem_sdiff.mp h2).2 h1
  have hcardT : (S0.card : ℝ) - Bad0.card ≤ T.card := by
    have h1 : S0.card ≤ (S0 \ R).card + R.card := card_le_card_sdiff_add_card
    have h2 : R.card ≤ Bad0.card := by
      rw [hR]; exact card_image_le.trans (card_attach).le
    rw [← hT] at h1
    have : (S0.card : ℝ) ≤ T.card + R.card := by exact_mod_cast h1
    have : (R.card : ℝ) ≤ Bad0.card := by exact_mod_cast h2
    linarith
  have he4 : (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ) ≤ (((H.edgesOf 4).filter (· ⊆ S0)).card : ℝ) := by
    exact_mod_cast card_le_card fun e (he : e ∈ (H.edgesOf 4).filter (· ⊆ T)) =>
      mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans hTS⟩
  have hT1 : p * n / 2 ≤ T.card := by
    have : 0 ≤ 4 / d * (((H.edgesOf 4).filter (· ⊆ S0)).card : ℝ) := by positivity
    linarith
  have hT2 : 4 * (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ) ≤ d * T.card := by
    have h1 : 4 / d * (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ) ≤ T.card := by
      have : 4 / d * (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ) ≤
          4 / d * (((H.edgesOf 4).filter (· ⊆ S0)).card : ℝ) :=
        mul_le_mul_of_nonneg_left he4 (by positivity)
      have : 0 ≤ p * n / 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h1 hdpos.le
    have e : d * (4 / d * (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ)) =
        4 * (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ) := by field_simp
    linarith
  -- the 4-uniform system on `T`
  let G : USystem V (3 + 1) :=
    { verts := T
      edges := (H.edgesOf 4).filter (· ⊆ T)
      card_edge := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
      edge_sub := fun e he => (mem_filter.mp he).2 }
  have hdegsum : ∑ v ∈ T, (G.degree v : ℝ) = 4 * (((H.edgesOf 4).filter (· ⊆ T)).card : ℝ) := by
    have h := G.sum_card_inter T
    have h' : ∑ e ∈ G.edges, (e ∩ T).card = ∑ _e ∈ G.edges, 4 :=
      sum_congr rfl fun e he => by
        rw [inter_eq_left.mpr (mem_filter.mp he).2]; exact (mem_filter.mp (mem_filter.mp he).1).2
    rw [h', sum_const, smul_eq_mul] at h
    have : ∑ v ∈ T, (G.degree v : ℝ) = ((∑ v ∈ T, G.degree v : ℕ) : ℝ) := by push_cast; rfl
    rw [this, ← h]
    push_cast
    ring
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = T.filter (fun v => (G.degree v : ℝ) ≤ 2 * d) := ⟨_, rfl⟩
  have hUT : U ⊆ T := hU ▸ filter_subset _ _
  have hUcard : (T.card : ℝ) / 2 ≤ U.card := by
    have hsplit := card_filter_add_card_filter_not (s := T) (fun v => (G.degree v : ℝ) ≤ 2 * d)
    rw [← hU] at hsplit
    set K := T.filter (fun v => ¬ (G.degree v : ℝ) ≤ 2 * d) with hK
    have h1 : ∑ _v ∈ K, 2 * d ≤ ∑ v ∈ K, (G.degree v : ℝ) :=
      sum_le_sum fun v hv => (not_le.mp (mem_filter.mp hv).2).le
    have h2 : ∑ v ∈ K, (G.degree v : ℝ) ≤ ∑ v ∈ T, (G.degree v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    rw [sum_const, nsmul_eq_mul] at h1
    have h3 : (K.card : ℝ) * (2 * d) ≤ d * T.card := by linarith
    have h4 : (K.card : ℝ) * 2 ≤ T.card := by
      have : d * ((K.card : ℝ) * 2) ≤ d * T.card := by linarith
      exact le_of_mul_le_mul_left this hdpos
    have h5 : (U.card : ℝ) + K.card = T.card := by exact_mod_cast hsplit
    linarith
  -- the system on `U`
  let G' : USystem V (3 + 1) :=
    { verts := U
      edges := G.edges.filter (· ⊆ U)
      card_edge := fun e he => G.card_edge e (mem_filter.mp he).1
      edge_sub := fun e he => (mem_filter.mp he).2 }
  have hmem4 : ∀ e ∈ G'.edges, e ∈ H.edgesOf 4 := fun e he =>
    (mem_filter.mp (mem_filter.mp he).1).1
  have hsubT : ∀ e ∈ G'.edges, e ⊆ T := fun e he => (mem_filter.mp he).2.trans hUT
  have hlin : G'.IsLinear := by
    intro e he f hf hne
    by_contra h
    push Not at h
    exact hnobad _ (overlap_mem_badSets (hmem4 e he) (hmem4 f hf) hne h)
      (union_subset (hsubT e he) (hsubT f hf))
  have htri : ¬ G'.HasTriangle := by
    rintro ⟨e, he, f, hf, g, hg, hef, hfg, heg, x, y, z, hxy, hyz, hxz, hxe, hxf, hyf, hyg, hzg,
      hze⟩
    exact hnobad _ (tri_mem_badSets (hmem4 e he) (hmem4 f hf) (hmem4 g hg) hef hfg heg hxy hyz
      hxz hxe hxf hyf hyg hzg hze (hlin e he f hf hef) (hlin f hf g hg hfg) (hlin e he g hg heg))
      (union_subset (union_subset (hsubT e he) (hsubT f hf)) (hsubT g hg))
  have hdeg' : ∀ v ∈ G'.verts, (G'.degree v : ℝ) ≤ 2 * d := by
    intro v hv
    have h1 : G'.degree v ≤ G.degree v :=
      card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,
        (mem_filter.mp he).2⟩
    have hvU : v ∈ U := hv
    rw [hU] at hvU
    have h2 := (mem_filter.mp hvU).2
    exact (Nat.cast_le.mpr h1).trans h2
  obtain ⟨I, hI, hIc⟩ := hVW G' (2 * d) hdD hlin htri hdeg'
  refine ⟨I, ⟨hI.1.trans (hUT.trans hTv), fun e he heI => ?_⟩, ?_⟩
  · have heT : e ⊆ T := heI.trans (hI.1.trans hUT)
    by_cases hc4 : e.card = 4
    · have heG : e ∈ G'.edges :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨he, hc4⟩, heT⟩, heI.trans hI.1⟩
      exact hI.2 e heG heI
    · exact hnobad e (edge_mem_badSets he hc4) heT
  · have hld : 0 ≤ log d := log_nonneg (by linarith)
    have hq0 : 0 ≤ (log d / d) ^ (1 / (3 : ℝ)) := by positivity
    have hq : (log d / d) ^ (1 / (3 : ℝ)) / 2 ≤ (log (2 * d) / (2 * d)) ^ (1 / (3 : ℝ)) := by
      have h1 : log d / (2 * d) ≤ log (2 * d) / (2 * d) :=
        div_le_div_of_nonneg_right (log_le_log hdpos (by linarith)) (by positivity)
      have h2 : (log d / (2 * d)) ^ (1 / (3 : ℝ)) ≤ (log (2 * d) / (2 * d)) ^ (1 / (3 : ℝ)) :=
        rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : log d / (2 * d) = (1 / 2) * (log d / d) := by field_simp
      rw [h3, mul_rpow (by norm_num) (by positivity)] at h2
      have h4 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / (3 : ℝ)) := by
        have := rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (show 1 / (3 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at this
      have h5 : (1 / 2 : ℝ) * (log d / d) ^ (1 / (3 : ℝ)) ≤
          (1 / 2 : ℝ) ^ (1 / (3 : ℝ)) * (log d / d) ^ (1 / (3 : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 hq0
      linarith
    have hUpn : p * n / 4 ≤ (U.card : ℝ) := by linarith
    have hq' : 0 ≤ (log (2 * d) / (2 * d)) ^ (1 / (3 : ℝ)) := by
      have : 0 ≤ log (2 * d) := log_nonneg (by linarith)
      positivity
    calc c0 / 8 * p * n * (log d / d) ^ (1 / (3 : ℝ))
        = c0 * ((log d / d) ^ (1 / (3 : ℝ)) / 2) * (p * n / 4) := by ring
      _ ≤ c0 * (log (2 * d) / (2 * d)) ^ (1 / (3 : ℝ)) * U.card := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hq hc0.le) hUpn (by positivity)
            (by positivity)
      _ ≤ I.card := hIc

end LeanAportes.Erdos1208
