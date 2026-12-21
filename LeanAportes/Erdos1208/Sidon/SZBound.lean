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

public import LeanAportes.Erdos1208.Incidence.SZCut
public import LeanAportes.Erdos1208.Sidon.Rich

@[expose] public section

/-! # The cuts of Sharir and Zahl number `O(n^{5/3})`

With `D = ⌈n^{1/3}⌉`, Guth's partition of the lifted circles in `ℝ³` gives a polynomial `f` of
degree at most `D` whose complement has at most `54 D³` cells, each reached by the lifts of at most
`C₁ n / D²` circles. Each circle gets `O(D²)` cuts at the zeros of `R` and of the factors of `f`;
the circles inside `Z(R)` or `Z(F₀)` are `O(D²)`, and each isolates its `O(n)` common points; and
the pairs of circles whose lifts reach a common cell are at most `54 D³ (C₁ n / D²)² = O(n² / D)`.
All of it is `O(n^{5/3})`, which is `CuttingBound`. -/

namespace LeanAportes.Erdos1208.Incidence

open Real Polynomial

theorem eval_eS_symm (g : A2[X]) (s : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval (Fin.cons s v : Fin 3 → ℝ) (eS.symm g) =
      (g.map (MvPolynomial.eval v)).eval s := by
  rw [MvPolynomial.eval_eq_eval_mv_eval',
    show MvPolynomial.finSuccEquiv ℝ 2 (eS.symm g) = g from AlgEquiv.apply_symm_apply eS g]

theorem liftPt_toF2 (x : Point × ℝ) (p : Point) :
    liftPt (x.1 0) (x.1 1) (toF2 p) = liftOf x p := by
  unfold liftOf liftPt slope
  simp [toC, toF2]

theorem toF2_ne_of_im_ne {x : Point × ℝ} {p : Point} (h : (toC p - toC x.1).im ≠ 0) :
    toF2 p 1 ≠ x.1 1 := fun e => h (by
  simp only [toC, Complex.sub_im]
  simp only [toF2] at e
  rw [e, sub_self])

/-- Cut points of a circle: `O(D²)`. -/
theorem card_badPts_le {G : Finset A2[X]} {R : A2} {D : ℕ} (hRd : R.totalDegree ≤ 3 * D ^ 2)
    (hG : ∑ g ∈ G, tdeg g ≤ D) {x : Point × ℝ} (hx : 0 < x.2) (T : Finset Point)
    (hT : ↑T ⊆ badPts G R x) : T.card ≤ 6 * D ^ 2 + 1 + 4 * D := by
  classical
  set A : Point → Prop := fun p => ¬ BadR R x ∧ MvPolynomial.eval (toF2 p) R = 0 with hA
  set B : A2[X] → Point → Prop := fun g p => (toC p - toC x.1).im ≠ 0 ∧ ¬ GZero g x ∧
    (g.map (MvPolynomial.eval (toF2 p))).eval (slope x p) = 0 with hB
  have hsub : T ⊆ T.filter A ∪ G.biUnion fun g => T.filter (B g) := by
    intro p hp
    obtain ⟨-, h | ⟨him, g, hg, hgz, h0⟩⟩ := hT hp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨hp, him, hgz, h0⟩⟩)
  have h1 : (T.filter A).card ≤ 6 * D ^ 2 + 1 := by
    by_cases hb : BadR R x
    · rw [Finset.filter_false_of_mem fun p _ h => h.1 hb]
      simp
    · unfold BadR at hb
      push Not at hb
      obtain ⟨p₀, hp₀, hR₀⟩ := hb
      have := card_zeros_on_circle hRd hx.ne' ((onCircle_iff hx).mpr hp₀) hR₀
        ((T.filter A).image toF2) (by
          intro v hv
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hpT, -, hp0⟩ := Finset.mem_filter.mp hp
          exact ⟨(onCircle_iff hx).mpr (hT hpT).1, hp0⟩)
      rw [Finset.card_image_of_injective _ toF2_injective] at this
      linarith
  have h2 : ∀ g ∈ G, (T.filter (B g)).card ≤ 4 * tdeg g := by
    intro g _
    by_cases hz : GZero g x
    · rw [Finset.filter_false_of_mem fun p _ h => h.2.1 hz]
      simp
    · unfold GZero at hz
      push Not at hz
      obtain ⟨p₀, hp₀, him₀, hv₀⟩ := hz
      have := card_zeros_on_lift (f := eS.symm g) (D := tdeg g) le_rfl hx.ne'
        ((onCircle_iff hx).mpr hp₀) (toF2_ne_of_im_ne him₀)
        (by rw [liftPt_toF2, liftOf, eval_eS_symm]; exact hv₀)
        ((T.filter (B g)).image toF2) (by
          intro v hv
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hpT, him, -, hp0⟩ := Finset.mem_filter.mp hp
          exact ⟨(onCircle_iff hx).mpr (hT hpT).1, toF2_ne_of_im_ne him,
            by rw [liftPt_toF2, liftOf, eval_eS_symm]; exact hp0⟩)
      rwa [Finset.card_image_of_injective _ toF2_injective] at this
  calc T.card ≤ (T.filter A ∪ G.biUnion fun g => T.filter (B g)).card := Finset.card_le_card hsub
    _ ≤ (T.filter A).card + (G.biUnion fun g => T.filter (B g)).card := Finset.card_union_le _ _
    _ ≤ (6 * D ^ 2 + 1) + ∑ g ∈ G, 4 * tdeg g :=
        add_le_add h1 (Finset.card_biUnion_le.trans (Finset.sum_le_sum h2))
    _ ≤ 6 * D ^ 2 + 1 + 4 * D := by rw [← Finset.mul_sum]; linarith

/-- Common points of a circle: at most two with each other circle. -/
theorem card_commonPts_le (C : Finset (Point × ℝ)) (x : Point × ℝ) (T : Finset Point)
    (hT : ↑T ⊆ commonPts C x) : T.card ≤ 2 * C.card := by
  classical
  have hsub : T ⊆ (C.erase x).biUnion fun x' =>
      T.filter fun p => dist p x.1 = x.2 ∧ dist p x'.1 = x'.2 := by
    intro p hp
    obtain ⟨h1, x', hx', hne, h2⟩ := hT hp
    exact Finset.mem_biUnion.mpr
      ⟨x', Finset.mem_erase.mpr ⟨hne, hx'⟩, Finset.mem_filter.mpr ⟨hp, h1, h2⟩⟩
  have h := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun x' hx' => card_common_le_two T (Finset.ne_of_mem_erase hx').symm))
  rw [Finset.sum_const, smul_eq_mul] at h
  have := Finset.card_erase_le (s := C) (a := x)
  omega

/-- Points of a circle on its horizontal diameter: at most three. -/
theorem card_diam_le {x : Point × ℝ} (hx : 0 < x.2) (T : Finset Point)
    (hT : ∀ p ∈ T, dist p x.1 = x.2 ∧ (toC p - toC x.1).im = 0) : T.card ≤ 3 := by
  have := card_zeros_on_circle (F := MvPolynomial.X 1 - MvPolynomial.C (x.1 1))
    (totalDegree_X_sub_C_le 1 _) (a := x.1 0) (b := x.1 1) hx.ne' (z₀ := ![x.1 0, x.1 1 + x.2])
    (by simp only [OnCircle, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    (by simp; exact hx.ne') (T.image toF2) (by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨(onCircle_iff hx).mpr (hT p hp).1, ?_⟩
      have := (hT p hp).2
      simp only [toC, Complex.sub_im] at this
      simp [toF2]
      linarith)
  rwa [Finset.card_image_of_injective _ toF2_injective] at this

open Classical in
/-- Isolated points of a circle. -/
theorem card_isoPts_le {C : Finset (Point × ℝ)} {f : MvPolynomial (Fin 3) ℝ} {G : Finset A2[X]}
    {F₀ R : A2} {D : ℕ} (hRd : R.totalDegree ≤ 3 * D ^ 2) (hG : ∑ g ∈ G, tdeg g ≤ D)
    (hFd : F₀.totalDegree ≤ D) {x : Point × ℝ} (hx : 0 < x.2) (T : Finset Point)
    (hT : ↑T ⊆ isoPts C f G F₀ R x) :
    T.card ≤ (if BadR R x ∨ BadR F₀ x then 2 * C.card else 0) + 3 + (6 * D ^ 2 + 1 + 4 * D) +
      (2 * D + 1) + 2 * (C.filter fun x' => x' ≠ x ∧ Joined f x x').card := by
  classical
  by_cases hb : BadR R x ∨ BadR F₀ x
  · rw [ite_eq_left hb]
    have := card_commonPts_le C x T fun p hp => (hT hp).1
    omega
  · rw [ite_eq_right hb]
    push Not at hb
    obtain ⟨hbR, hbF⟩ := hb
    set T1 := T.filter fun p => (toC p - toC x.1).im = 0
    set T2 := T.filter fun p => p ∈ badPts G R x
    set T3 := T.filter fun p => MvPolynomial.eval (toF2 p) F₀ = 0
    set J := C.filter fun x' => x' ≠ x ∧ Joined f x x'
    set T4 := J.biUnion fun x' => T.filter fun p => dist p x.1 = x.2 ∧ dist p x'.1 = x'.2
    have hsub : T ⊆ T1 ∪ T2 ∪ T3 ∪ T4 := by
      intro p hp
      obtain ⟨⟨hpx, -⟩, h⟩ := hT hp
      rcases h with h | h | h | h | h | ⟨x', hx', hne, hpx', hj⟩
      · exact absurd h hbR
      · exact absurd h hbF
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x', Finset.mem_filter.mpr ⟨hx', hne, hj⟩, Finset.mem_filter.mpr ⟨hp, hpx, hpx'⟩⟩)
    have c1 : T1.card ≤ 3 := card_diam_le hx T1 fun p hp =>
      ⟨(hT (Finset.mem_filter.mp hp).1).1.1, (Finset.mem_filter.mp hp).2⟩
    have c2 : T2.card ≤ 6 * D ^ 2 + 1 + 4 * D :=
      card_badPts_le hRd hG hx T2 fun p hp => (Finset.mem_filter.mp hp).2
    have c3 : T3.card ≤ 2 * D + 1 := by
      unfold BadR at hbF
      push Not at hbF
      obtain ⟨p₀, hp₀, hF₀⟩ := hbF
      have := card_zeros_on_circle hFd hx.ne' ((onCircle_iff hx).mpr hp₀) hF₀ (T3.image toF2) (by
        intro v hv
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hpT, hp0⟩ := Finset.mem_filter.mp hp
        exact ⟨(onCircle_iff hx).mpr (hT hpT).1.1, hp0⟩)
      rwa [Finset.card_image_of_injective _ toF2_injective] at this
    have c4 : T4.card ≤ 2 * J.card := by
      have := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x' hx' =>
        card_common_le_two T (c := x) (c' := x') (Finset.mem_filter.mp
          (show x' ∈ C.filter (fun x' => x' ≠ x ∧ Joined f x x') from hx')).2.1.symm)
      rw [Finset.sum_const, smul_eq_mul] at this
      exact le_of_le_of_eq this (mul_comm _ _)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (T1 ∪ T2 ∪ T3) T4
    have h3 := Finset.card_union_le (T1 ∪ T2) T3
    have h4 := Finset.card_union_le T1 T2
    omega

theorem card_szCuts_le (C : Finset (Point × ℝ)) (f : MvPolynomial (Fin 3) ℝ) (G : Finset A2[X])
    (F₀ R : A2) (x : Point × ℝ) :
    (szCuts C f G F₀ R x).card ≤
      2 + (finOf (badPts G R x)).card + 2 * (finOf (isoPts C f G F₀ R x)).card := by
  unfold szCuts
  have h1 := Finset.card_union_le ({0, π} ∪ (finOf (badPts G R x)).image (ang x))
    (isoCuts ((finOf (commonPts C x)).image (ang x)) ((finOf (isoPts C f G F₀ R x)).image (ang x)))
  have h2 := Finset.card_union_le ({0, π} : Finset ℝ) ((finOf (badPts G R x)).image (ang x))
  have h3 : ({0, π} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  have h4 := Finset.card_image_le (s := finOf (badPts G R x)) (f := ang x)
  have h5 := card_isoCuts_le ((finOf (commonPts C x)).image (ang x))
    ((finOf (isoPts C f G F₀ R x)).image (ang x))
  have h6 := Finset.card_image_le (s := finOf (isoPts C f G F₀ R x)) (f := ang x)
  omega

open Classical in
/-- Circles inside the zero set of a nonzero polynomial of degree `D'`: at most `D' / 2`. -/
theorem card_badCircles_le {C : Finset (Point × ℝ)} (hC : ∀ x ∈ C, 0 < x.2) {F : A2} (hF0 : F ≠ 0)
    {D' : ℕ} (hF : F.totalDegree ≤ D') : 2 * (C.filter (BadR F)).card ≤ D' := by
  classical
  have hinj : Set.InjOn (fun x : Point × ℝ => (x.1 0, x.1 1, x.2)) ↑(C.filter (BadR F)) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (point_ext h.1 h.2.1) h.2.2
  have := two_mul_card_circles_le hF0 hF
    ((C.filter (BadR F)).image fun x => (x.1 0, x.1 1, x.2)) (by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      exact hC x (Finset.mem_filter.mp hx).1) (by
      intro c hc z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      have hpos := hC x (Finset.mem_filter.mp hx).1
      have ez : toF2 (WithLp.toLp 2 z) = z := rfl
      rw [← ez]
      exact (Finset.mem_filter.mp hx).2 _ ((onCircle_iff hpos).mp (by rw [ez]; exact hz)))
  rwa [Finset.card_image_of_injOn hinj] at this

/-- The arithmetic of the count: `n D² + n² / D = O(n^{5/3})` for `D ≈ n^{1/3}`. -/
theorem sz_arith {N d u C₁ cnt S M2 : ℝ} (hd1 : 1 ≤ d) (hdu : u ≤ d) (hdu2 : d ≤ 2 * u)
    (hN : N = u ^ 3) (hB : 2 * cnt ≤ 3 * d ^ 2 + d)
    (hS : S ≤ N * (13 + 18 * d ^ 2 + 16 * d) + 4 * N * cnt + 4 * M2)
    (hM : M2 ≤ 54 * d ^ 3 * (C₁ * N / d ^ 2) ^ 2) : S ≤ (220 + 216 * C₁ ^ 2) * u ^ 5 := by
  have hu0 : 0 ≤ u := by linarith
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have h2 : 13 + 18 * d ^ 2 + 16 * d + 2 * (3 * d ^ 2 + d) ≤ 55 * d ^ 2 := by nlinarith
  have h3 : d ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * N by linarith)
  have h5 : N * (13 + 18 * d ^ 2 + 16 * d + 2 * (3 * d ^ 2 + d)) ≤ N * (220 * u ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hN0
  have e5 : N * (220 * u ^ 2) = 220 * u ^ 5 := by rw [hN]; ring
  have hd0 : 0 < d := by linarith
  have e : 54 * d ^ 3 * (C₁ * N / d ^ 2) ^ 2 = 54 * C₁ ^ 2 * (N ^ 2 / d) := by
    field_simp
  have h6 : N ^ 2 / d ≤ u ^ 5 := by
    rw [div_le_iff₀ hd0, hN]
    have := mul_le_mul_of_nonneg_left hdu (show 0 ≤ u ^ 5 by positivity)
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 54 * C₁ ^ 2 by positivity)
  rw [e] at hM
  nlinarith

set_option maxHeartbeats 400000 in
/-- **Sharir and Zahl:** cuts into pseudo-segments, `O(n^{5/3})` of them. -/
theorem exists_cuttingBound : ∃ K : ℝ, 0 ≤ K ∧ Sidon.CuttingBound K := by
  classical
  obtain ⟨C₁, hC₁, hGuth⟩ :=
    PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound 3 2 2
  refine ⟨220 + 216 * C₁ ^ 2, by positivity, fun C hC => ?_⟩
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · refine ⟨fun _ => {π}, ⟨fun c hc => by simp [hCe] at hc, fun c hc => by simp [hCe] at hc⟩, ?_⟩
    rw [hCe, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, Real.zero_rpow (by norm_num),
      mul_zero]
  set n := C.card with hn_def
  have hn : 1 ≤ n := Finset.card_pos.mpr hCne
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hu_def
  have hu1 : 1 ≤ u := Real.one_le_rpow hN (by norm_num)
  have hu3 : u ^ 3 = n := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hu5 : (n : ℝ) ^ (5 / 3 : ℝ) = u ^ 5 := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  set D : ℕ := ⌈u⌉₊ with hD_def
  have hDu : u ≤ D := Nat.le_ceil u
  have hDu2 : (D : ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ u by linarith)
    linarith
  have hD1 : 1 ≤ D := by exact_mod_cast hu1.trans hDu
  have hDpos : (0 : ℝ) < D := by linarith
  -- Guth's partition of the lifted circles
  have hVinj : Set.InjOn Vset ↑C := fun x hx y hy h => by
    obtain ⟨h1, h2, h3⟩ := eq_of_liftSet_eq (hC x hx) (hC y hy) h
    exact Prod.ext (point_ext h1 h2) h3
  set Γ : Finset (Set (Fin 3 → ℝ)) := C.image Vset with hΓ
  have hΓcard : Γ.card = n := Finset.card_image_of_injOn hVinj
  obtain ⟨f, hf0, hfD, hfin, hcard, hbound⟩ := hGuth 1 (by norm_num) Γ (by
    intro V hV
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨semialgebraicDim_liftSet_le (hC x hx).ne', 2, liftPolys (x.1 0) (x.1 1) x.2, le_rfl,
      totalDegree_liftPolys_le _ _ _, rfl⟩) D hD1
  obtain ⟨G, F₀, R, ⟨hF₀0, hF₀d, hGs⟩, hR0, hRd, -, hsplit, hdisc⟩ := exists_discriminant hf0
  have hRD : R.totalDegree ≤ 3 * D ^ 2 :=
    hRd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfD 2))
  have hGD : ∑ g ∈ G, tdeg g ≤ D := hGs.trans hfD
  have hFD : F₀.totalDegree ≤ D := hF₀d.trans hfD
  have hbad : ∀ x ∈ C, (badPts G R x).Finite := fun x hx =>
    finite_of_card_le (card_badPts_le hRD hGD (hC x hx))
  refine ⟨szCuts C f G F₀ R, isCutting_szCuts hC hsplit hdisc hbad, ?_⟩
  -- cells
  set U : Set (Fin 3 → ℝ) := {y | MvPolynomial.eval y f ≠ 0}
  have : Finite (ConnectedComponents U) := hfin
  have : Fintype (ConnectedComponents U) := Fintype.ofFinite _
  let meets : Point × ℝ → ConnectedComponents U → Prop := fun x κ =>
    ∃ (y : Fin 3 → ℝ) (hy : MvPolynomial.eval y f ≠ 0), y ∈ Vset x ∧
      ConnectedComponents.mk (⟨y, hy⟩ : U) = κ
  set M : ConnectedComponents U → Finset (Point × ℝ) := fun κ => C.filter fun x => meets x κ
  have hM : ∀ κ, ((M κ).card : ℝ) ≤ C₁ * n / (D : ℝ) ^ 2 := by
    intro κ
    have hb := hbound κ
    rw [hΓcard, show (3 - 1 : ℕ) = 2 from rfl] at hb
    set S := {V ∈ (Γ : Set (Set (Fin 3 → ℝ))) | ∃ (y : Fin 3 → ℝ) (hy : MvPolynomial.eval y f ≠ 0),
      y ∈ V ∧ ConnectedComponents.mk (⟨y, hy⟩ : U) = κ}
    have hsub : (((M κ).image Vset : Finset _) : Set (Set (Fin 3 → ℝ))) ⊆ S := by
      intro V hV
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
      obtain ⟨hxC, y, hy, hyV, hyκ⟩ := Finset.mem_filter.mp hx
      exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxC), y, hy, hyV, hyκ⟩
    have hSfin : S.Finite := Γ.finite_toSet.subset fun V hV => hV.1
    have hle := Set.ncard_le_ncard hsub hSfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn
      (hVinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))] at hle
    calc ((M κ).card : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hle
      _ ≤ C₁ * n / (D : ℝ) ^ 2 := hb
  have hjm : ∀ x x', Joined f x x' → ∃ κ, meets x κ ∧ meets x' κ := by
    rintro x x' ⟨y, hy, y', hy', h₁, h₂, e⟩
    exact ⟨_, ⟨y, h₁, hy, rfl⟩, ⟨y', h₂, hy', e.symm⟩⟩
  set j : Point × ℝ → ℕ := fun x => (C.filter fun x' => x' ≠ x ∧ Joined f x x').card
  have hj : ∀ x, j x ≤ ∑ κ, if meets x κ then (M κ).card else 0 := by
    intro x
    have hsub : (C.filter fun x' => x' ≠ x ∧ Joined f x x') ⊆
        (Finset.univ.filter fun κ => meets x κ).biUnion M := by
      intro x' hx'
      obtain ⟨hx'C, -, hJ⟩ := Finset.mem_filter.mp hx'
      obtain ⟨κ, h1, h2⟩ := hjm x x' hJ
      exact Finset.mem_biUnion.mpr ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨hx'C, h2⟩⟩
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rwa [Finset.sum_filter] at this
  have hjsum : ∑ x ∈ C, j x ≤ ∑ κ, (M κ).card ^ 2 := by
    calc ∑ x ∈ C, j x ≤ ∑ x ∈ C, ∑ κ, if meets x κ then (M κ).card else 0 :=
          Finset.sum_le_sum fun x _ => hj x
      _ = ∑ κ, ∑ x ∈ C, if meets x κ then (M κ).card else 0 := Finset.sum_comm
      _ = ∑ κ, (M κ).card ^ 2 := by
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  have hcomp : (Fintype.card (ConnectedComponents U) : ℝ) ≤ 54 * (D : ℝ) ^ 3 := by
    have : Fintype.card (ConnectedComponents U) ≤ 54 * D ^ 3 := by
      have := hcard
      norm_num at this
      exact this
    exact_mod_cast this
  have hMsq : (∑ κ, ((M κ).card : ℝ) ^ 2) ≤ 54 * (D : ℝ) ^ 3 * (C₁ * n / (D : ℝ) ^ 2) ^ 2 := by
    calc (∑ κ, ((M κ).card : ℝ) ^ 2) ≤ ∑ _κ : ConnectedComponents U, (C₁ * n / (D : ℝ) ^ 2) ^ 2 :=
          Finset.sum_le_sum fun κ _ => pow_le_pow_left₀ (by positivity) (hM κ) 2
      _ = (Fintype.card (ConnectedComponents U) : ℝ) * (C₁ * n / (D : ℝ) ^ 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 54 * (D : ℝ) ^ 3 * (C₁ * n / (D : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcomp (by positivity)
  -- circles inside `Z(R)` or `Z(F₀)`
  have hbR := card_badCircles_le hC hR0 hRD
  have hbF := card_badCircles_le hC hF₀0 hFD
  have hbad2 : 2 * (C.filter fun x => BadR R x ∨ BadR F₀ x).card ≤ 3 * D ^ 2 + D := by
    rw [Finset.filter_or]
    have := Finset.card_union_le (C.filter (BadR R)) (C.filter (BadR F₀))
    omega
  -- the cuts of one circle
  set Bn : ℕ := 6 * D ^ 2 + 1 + 4 * D with hBn
  have hcut : ∀ x ∈ C, ((szCuts C f G F₀ R x).card : ℝ) ≤
      (2 + Bn + 2 * (3 + Bn + (2 * D + 1)) : ℕ) +
        4 * n * (if BadR R x ∨ BadR F₀ x then (1 : ℝ) else 0) + 4 * (j x : ℝ) := by
    intro x hx
    have h1 := card_szCuts_le C f G F₀ R x
    have h2 := card_finOf_le (card_badPts_le hRD hGD (hC x hx))
    have h3 := card_finOf_le (card_isoPts_le (C := C) (f := f) hRD hGD hFD (hC x hx))
    have hjx : j x = (C.filter fun x' => x' ≠ x ∧ Joined f x x').card := rfl
    by_cases hb : BadR R x ∨ BadR F₀ x
    · rw [ite_eq_left hb] at h3 ⊢
      have : (szCuts C f G F₀ R x).card ≤ 2 + Bn + 2 * (3 + Bn + (2 * D + 1)) + 4 * n + 4 * j x := by
        omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this ⊢
      linarith
    · rw [ite_eq_right hb] at h3 ⊢
      have : (szCuts C f G F₀ R x).card ≤ 2 + Bn + 2 * (3 + Bn + (2 * D + 1)) + 4 * j x := by
        omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this ⊢
      linarith
  have hsum : (∑ x ∈ C, ((szCuts C f G F₀ R x).card : ℝ)) ≤
      n * ((2 + Bn + 2 * (3 + Bn + (2 * D + 1)) : ℕ) : ℝ) +
        4 * n * ((C.filter fun x => BadR R x ∨ BadR F₀ x).card : ℝ) +
          4 * (∑ κ, ((M κ).card : ℝ) ^ 2) := by
    have hjs : (∑ x ∈ C, (j x : ℝ)) ≤ ∑ κ, ((M κ).card : ℝ) ^ 2 := by
      exact_mod_cast hjsum
    calc (∑ x ∈ C, ((szCuts C f G F₀ R x).card : ℝ))
        ≤ ∑ x ∈ C, ((((2 + Bn + 2 * (3 + Bn + (2 * D + 1)) : ℕ) : ℝ) +
            4 * n * (if BadR R x ∨ BadR F₀ x then (1 : ℝ) else 0)) + 4 * (j x : ℝ)) :=
          Finset.sum_le_sum hcut
      _ = n * ((2 + Bn + 2 * (3 + Bn + (2 * D + 1)) : ℕ) : ℝ) +
            4 * n * ((C.filter fun x => BadR R x ∨ BadR F₀ x).card : ℝ) +
              4 * (∑ x ∈ C, (j x : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
      _ ≤ _ := by linarith
  -- the arithmetic
  have hbadR : (2 : ℝ) * ((C.filter fun x => BadR R x ∨ BadR F₀ x).card : ℝ) ≤
      3 * (D : ℝ) ^ 2 + D := by
    exact_mod_cast hbad2
  have hBn' : ((2 + Bn + 2 * (3 + Bn + (2 * D + 1)) : ℕ) : ℝ) = 13 + 18 * (D : ℝ) ^ 2 + 16 * D := by
    rw [hBn]
    push_cast
    ring
  rw [hBn'] at hsum
  rw [hu5]
  exact sz_arith (by exact_mod_cast hD1) hDu hDu2 hu3.symm hbadR hsum hMsq

end LeanAportes.Erdos1208.Incidence
