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

public import LeanAportes.Erdos1208.Incidence.Lift
public import LeanAportes.Erdos1208.Incidence.Depth
public import LeanAportes.Erdos1208.Incidence.RootCount
public import LeanAportes.Erdos1208.Incidence.Resultant
public import LeanAportes.Erdos1208.Incidence.Cells

@[expose] public section

/-! # Lenses join the lifts of two circles

Let `f` be a polynomial in `(s, x, y)`, split as in `exists_discriminant` into `F₀` and the factors
`g ∈ G`. Along an arc of a circle that stays in an open half, avoids the zeros of the discriminant
`R`, and on whose lift each `g` vanishes nowhere or everywhere, the number of roots of the `g`
below the lift is constant (`RootCount`). If two circles meet at `z ≠ w` along such arcs, the
slopes form a depth cycle (`Depth`), the counts force the vertical segment over `z` between the two
lifts to miss the zero set of `f`, and the lifts of `z` on both circles lie in one connected
component of `{f ≠ 0}`. This is the step of Sharir and Zahl that charges a lens to a cell. -/

namespace LeanAportes.Erdos1208.Incidence

open Real Polynomial Filter Topology

/-! ### Points of a circle by angle -/

/-- The point of `c` at angle `θ`, in coordinates. -/
noncomputable def arcV (c : Point × ℝ) (θ : ℝ) : Fin 2 → ℝ :=
  ![c.1 0 + c.2 * Real.cos θ, c.1 1 + c.2 * Real.sin θ]

theorem continuous_arcV (c : Point × ℝ) : Continuous (arcV c) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [arcV] <;> fun_prop

theorem toC_sub_ang {c : Point × ℝ} {z : Point} (hz : dist z c.1 = c.2) :
    (toC z - toC c.1).re = c.2 * Real.cos (ang c z) ∧
      (toC z - toC c.1).im = c.2 * Real.sin (ang c z) := by
  have h := arcPt_ang hz
  unfold arcPt at h
  have e : toC z - toC c.1 = c.2 * Complex.exp (ang c z * Complex.I) := by rw [← h]; ring
  rw [e]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem arcV_ang {c : Point × ℝ} {z : Point} (hz : dist z c.1 = c.2) :
    arcV c (ang c z) = toF2 z := by
  obtain ⟨h1, h2⟩ := toC_sub_ang hz
  simp only [toC, Complex.sub_re, Complex.sub_im] at h1 h2
  funext i
  fin_cases i
  · simp [arcV, toF2]; linarith
  · simp [arcV, toF2]; linarith

theorem slope_eq {c : Point × ℝ} (hc : 0 < c.2) {z : Point} (hz : dist z c.1 = c.2) :
    slope c z = -Real.cos (ang c z) / Real.sin (ang c z) := by
  obtain ⟨h1, h2⟩ := toC_sub_ang hz
  unfold slope
  rw [h1, h2, neg_div, neg_div, mul_div_mul_left _ _ hc.ne']

/-- The lift of the point `z` of `c`: its slope, then its coordinates. -/
noncomputable def liftOf (c : Point × ℝ) (z : Point) : Fin 3 → ℝ := Fin.cons (slope c z) (toF2 z)

theorem liftOf_mem {c : Point × ℝ} (hc : 0 < c.2) {z : Point} (hz : dist z c.1 = c.2)
    (him : (toC z - toC c.1).im ≠ 0) : liftOf c z ∈ liftSet (c.1 0) (c.1 1) c.2 := by
  have hb : toF2 z 1 ≠ c.1 1 := by
    intro h
    apply him
    simp only [toC, Complex.sub_im]
    simp only [toF2] at h
    rw [h, sub_self]
  have := liftPt_mem ((onCircle_iff hc).mpr hz) hb
  convert this using 1
  unfold liftOf liftPt slope
  simp [toC, toF2]

/-! ### Counting roots below the lift -/

theorem cntLt_mono (p : ℝ[X]) {a b : ℝ} (h : a ≤ b) : cntLt p a ≤ cntLt p b := by
  unfold cntLt
  refine Finset.card_le_card fun x hx => ?_
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.trans_le h⟩

theorem cntLt_lt_of_root {p : ℝ[X]} (hp : p ≠ 0) {a b x : ℝ} (hax : a ≤ x) (hxb : x < b)
    (hx : p.eval x = 0) : cntLt p a < cntLt p b := by
  unfold cntLt
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun y hy => ?_).mpr ⟨x, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.trans_le (hax.trans hxb.le)⟩
  · rw [Finset.mem_filter, Multiset.mem_toFinset]
    exact ⟨(mem_roots hp).mpr hx, hxb⟩
  · rw [Finset.mem_filter, not_and, not_lt]
    exact fun _ => hax

/-- Equal sums of counts, with the order of the slopes reversed, leave no root between them. -/
theorem no_roots_of_sums {ι : Type*} {G : Finset ι} {P Q : ι → ℝ[X]} (hP : ∀ g ∈ G, P g ≠ 0)
    (hQ : ∀ g ∈ G, Q g ≠ 0) {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ < s₂) (ht : t₂ < t₁)
    (h1 : ∑ g ∈ G, cntLt (P g) s₁ = ∑ g ∈ G, cntLt (Q g) t₁)
    (h2 : ∑ g ∈ G, cntLt (P g) s₂ = ∑ g ∈ G, cntLt (Q g) t₂) :
    (∀ g ∈ G, ∀ x, s₁ ≤ x → x < s₂ → (P g).eval x ≠ 0) ∧
      (∀ g ∈ G, ∀ x, t₂ ≤ x → x < t₁ → (Q g).eval x ≠ 0) := by
  have hPm : ∀ g ∈ G, cntLt (P g) s₁ ≤ cntLt (P g) s₂ := fun g _ => cntLt_mono _ hs.le
  have hQm : ∀ g ∈ G, cntLt (Q g) t₂ ≤ cntLt (Q g) t₁ := fun g _ => cntLt_mono _ ht.le
  have hsP := Finset.sum_le_sum hPm
  have hsQ := Finset.sum_le_sum hQm
  have eP : ∑ g ∈ G, cntLt (P g) s₁ = ∑ g ∈ G, cntLt (P g) s₂ := by omega
  have eQ : ∑ g ∈ G, cntLt (Q g) t₂ = ∑ g ∈ G, cntLt (Q g) t₁ := by omega
  have eP' := (Finset.sum_eq_sum_iff_of_le hPm).mp eP
  have eQ' := (Finset.sum_eq_sum_iff_of_le hQm).mp eQ
  refine ⟨fun g hg x h1x h2x hx => ?_, fun g hg x h1x h2x hx => ?_⟩
  · have := cntLt_lt_of_root (hP g hg) h1x h2x hx
    rw [eP' g hg] at this
    exact lt_irrefl _ this
  · have := cntLt_lt_of_root (hQ g hg) h1x h2x hx
    rw [eQ' g hg] at this
    exact lt_irrefl _ this

/-- The hypotheses on the discriminant given by `exists_discriminant`. -/
def DiscOK (G : Finset A2[X]) (R : A2) : Prop :=
  ∀ v, MvPolynomial.eval v R ≠ 0 → ∀ g ∈ G,
    (g.map (MvPolynomial.eval v)).coeff g.natDegree ≠ 0 ∧
    ∀ s, (g.map (MvPolynomial.eval v)).eval s = 0 →
      (derivative (g.map (MvPolynomial.eval v))).eval s ≠ 0

/-- **The count below a moving point is constant** on a connected set of parameters where the
discriminant does not vanish and each factor vanishes at the moving point nowhere or everywhere. -/
theorem sum_cntLt_const {G : Finset A2[X]} {R : A2} (hR : DiscOK G R) {S : Set ℝ}
    (hS : IsPreconnected S) {v : ℝ → Fin 2 → ℝ} (hv : Continuous v) {σ : ℝ → ℝ}
    (hσ : ContinuousOn σ S) (hRS : ∀ t ∈ S, MvPolynomial.eval (v t) R ≠ 0)
    (hvar : ∀ g ∈ G, (∀ t ∈ S, (g.map (MvPolynomial.eval (v t))).eval (σ t) ≠ 0) ∨
      ∀ t ∈ S, (g.map (MvPolynomial.eval (v t))).eval (σ t) = 0)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ S) (h₂ : t₂ ∈ S) :
    ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval (v t₁))) (σ t₁) =
      ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval (v t₂))) (σ t₂) := by
  set H : ℝ → ℕ := fun t => ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval (v t))) (σ t) with hH
  have hloc : ∀ t₀ ∈ S, ∀ᶠ t in 𝓝[S] t₀, H t = H t₀ := by
    intro t₀ ht₀
    have hall : ∀ g ∈ G, ∀ᶠ t in 𝓝[S] t₀, cntLt (g.map (MvPolynomial.eval (v t))) (σ t) =
        cntLt (g.map (MvPolynomial.eval (v t₀))) (σ t₀) := by
      intro g hg
      obtain ⟨hlc, hsimple⟩ := hR (v t₀) (hRS t₀ ht₀) g hg
      refine eventually_cntLt_eq (P := fun t => g.map (MvPolynomial.eval (v t))) (d := g.natDegree)
        (fun t => natDegree_map_le) (fun k => ?_) hlc
        hsimple (hσ t₀ ht₀) ?_
      · simp only [Polynomial.coeff_map]
        exact ((MvPolynomial.continuous_eval _).comp hv).continuousAt.continuousWithinAt
      · rcases hvar g hg with h | h
        · exact Or.inl (h t₀ ht₀)
        · exact Or.inr (Filter.eventually_of_mem self_mem_nhdsWithin h)
    filter_upwards [(Filter.eventually_all_finset G).mpr hall] with t ht
    exact Finset.sum_congr rfl ht
  have hcont : ContinuousOn H S := fun t ht => by
    rw [ContinuousWithinAt, nhds_discrete, Filter.tendsto_pure]
    exact hloc t ht
  exact hS.constant hcont h₁ h₂

/-! ### Cells of the complement of `Z(f)` -/

/-- `y₁` and `y₂` lie off `Z(f)`, in the same connected component of its complement. -/
def SameCell (f : MvPolynomial (Fin 3) ℝ) (y₁ y₂ : Fin 3 → ℝ) : Prop :=
  ∃ (h₁ : MvPolynomial.eval y₁ f ≠ 0) (h₂ : MvPolynomial.eval y₂ f ≠ 0),
    ConnectedComponents.mk (⟨y₁, h₁⟩ : {y : Fin 3 → ℝ | MvPolynomial.eval y f ≠ 0}) =
      ConnectedComponents.mk ⟨y₂, h₂⟩

theorem SameCell.symm {f : MvPolynomial (Fin 3) ℝ} {y₁ y₂ : Fin 3 → ℝ} (h : SameCell f y₁ y₂) :
    SameCell f y₂ y₁ := by
  obtain ⟨h₁, h₂, e⟩ := h
  exact ⟨h₂, h₁, e.symm⟩

theorem sameCell_of_preconnected {f : MvPolynomial (Fin 3) ℝ} {L : Set (Fin 3 → ℝ)}
    (hL : IsPreconnected L) (hsub : ∀ y ∈ L, MvPolynomial.eval y f ≠ 0) {y₁ y₂ : Fin 3 → ℝ}
    (h₁ : y₁ ∈ L) (h₂ : y₂ ∈ L) : SameCell f y₁ y₂ := by
  set U : Set (Fin 3 → ℝ) := {y | MvPolynomial.eval y f ≠ 0}
  have hL' : IsPreconnected ((Subtype.val : U → Fin 3 → ℝ) ⁻¹' L) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr (show L ⊆ U from hsub)]
    exact hL
  refine ⟨hsub _ h₁, hsub _ h₂, ?_⟩
  rw [ConnectedComponents.coe_eq_coe']
  exact hL'.subset_connectedComponent (x := (⟨y₂, hsub _ h₂⟩ : U))
    (Set.mem_preimage.mpr h₂) ((Set.mem_preimage (a := (⟨y₁, hsub _ h₁⟩ : U))).mpr h₁)

theorem sameCell_vertical {f : MvPolynomial (Fin 3) ℝ} {v : Fin 2 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Set.Icc a b, MvPolynomial.eval (Fin.cons s v : Fin 3 → ℝ) f ≠ 0) :
    SameCell f (Fin.cons a v) (Fin.cons b v) := by
  refine sameCell_of_preconnected
    (L := (fun s => (Fin.cons s v : Fin 3 → ℝ)) '' Set.Icc a b)
    (isPreconnected_Icc.image _ (Continuous.finCons (A := fun _ : Fin 3 => ℝ) (f := fun s : ℝ => s)
      (g := fun _ : ℝ => v) continuous_id continuous_const).continuousOn) ?_
    ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

/-- The splitting of `f` given by `exists_discriminant`. -/
def SplitOK (f : MvPolynomial (Fin 3) ℝ) (G : Finset A2[X]) (F₀ : A2) : Prop :=
  ∀ (s : ℝ) (v : Fin 2 → ℝ), MvPolynomial.eval (Fin.cons s v) f = 0 ↔
    MvPolynomial.eval v F₀ = 0 ∨ ∃ g ∈ G, (g.map (MvPolynomial.eval v)).eval s = 0

/-- One order of the slopes: the vertical segment between the two lifts misses `Z(f)`. -/
theorem sameCell_aux {f : MvPolynomial (Fin 3) ℝ} {G : Finset A2[X]} {F₀ : A2}
    (hf : SplitOK f G F₀) {vz vw : Fin 2 → ℝ}
    (hP : ∀ g ∈ G, g.map (MvPolynomial.eval vz) ≠ 0) (hQ : ∀ g ∈ G, g.map (MvPolynomial.eval vw) ≠ 0)
    {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ < s₂) (ht : t₂ < t₁)
    (h1 : ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval vz)) s₁ =
      ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval vw)) t₁)
    (h2 : ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval vz)) s₂ =
      ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval vw)) t₂)
    (hend : ∀ g ∈ G, (g.map (MvPolynomial.eval vz)).eval s₂ ≠ 0 ∨
      (g.map (MvPolynomial.eval vw)).eval t₂ = 0)
    (hF₀ : MvPolynomial.eval vz F₀ ≠ 0) : SameCell f (Fin.cons s₁ vz) (Fin.cons s₂ vz) := by
  obtain ⟨nP, nQ⟩ := no_roots_of_sums hP hQ hs ht h1 h2
  have hend' : ∀ g ∈ G, (g.map (MvPolynomial.eval vz)).eval s₂ ≠ 0 := fun g hg => by
    rcases hend g hg with h | h
    · exact h
    · exact absurd h (nQ g hg t₂ le_rfl ht)
  refine sameCell_vertical hs.le fun s hs' => ?_
  rw [Ne, hf, not_or, not_exists]
  refine ⟨hF₀, fun g ⟨hg, h0⟩ => ?_⟩
  rcases hs'.2.lt_or_eq with hlt | heq
  · exact nP g hg s hs'.1 hlt h0
  · exact hend' g hg (heq ▸ h0)

/-- The conditions on an arc `[α, β]` of `c`: it lies in an open half, the discriminant does not
vanish on it, and each factor vanishes on its lift nowhere or everywhere. -/
def ArcOK (G : Finset A2[X]) (R : A2) (c : Point × ℝ) (α β : ℝ) : Prop :=
  (Set.uIcc α β ⊆ Set.Ioo 0 π ∨ Set.uIcc α β ⊆ Set.Ioo (-π) 0) ∧
    (∀ θ ∈ Set.uIcc α β, MvPolynomial.eval (arcV c θ) R ≠ 0) ∧
    ∀ g ∈ G, (∀ θ ∈ Set.uIcc α β,
        (g.map (MvPolynomial.eval (arcV c θ))).eval (-Real.cos θ / Real.sin θ) ≠ 0) ∨
      ∀ θ ∈ Set.uIcc α β,
        (g.map (MvPolynomial.eval (arcV c θ))).eval (-Real.cos θ / Real.sin θ) = 0

theorem ArcOK.sin_ne {G : Finset A2[X]} {R : A2} {c : Point × ℝ} {α β : ℝ} (h : ArcOK G R c α β)
    {θ : ℝ} (hθ : θ ∈ Set.uIcc α β) : Real.sin θ ≠ 0 := by
  rcases h.1 with h1 | h1
  · exact (Real.sin_pos_of_pos_of_lt_pi (h1 hθ).1 (h1 hθ).2).ne'
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt (h1 hθ).2 (h1 hθ).1).ne

theorem ArcOK.sin_mul_pos {G : Finset A2[X]} {R : A2} {c : Point × ℝ} {α β : ℝ}
    (h : ArcOK G R c α β) : 0 < Real.sin α * Real.sin β := by
  rcases h.1 with h1 | h1
  · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (h1 Set.left_mem_uIcc).1 (h1 Set.left_mem_uIcc).2)
      (Real.sin_pos_of_pos_of_lt_pi (h1 Set.right_mem_uIcc).1 (h1 Set.right_mem_uIcc).2)
  · exact mul_pos_of_neg_of_neg
      (Real.sin_neg_of_neg_of_neg_pi_lt (h1 Set.left_mem_uIcc).2 (h1 Set.left_mem_uIcc).1)
      (Real.sin_neg_of_neg_of_neg_pi_lt (h1 Set.right_mem_uIcc).2 (h1 Set.right_mem_uIcc).1)

/-- The count is the same at both ends of a good arc. -/
theorem ArcOK.sum_eq {G : Finset A2[X]} {R : A2} (hR : DiscOK G R) {c : Point × ℝ} (hc : 0 < c.2)
    {z w : Point} (hz : dist z c.1 = c.2) (hw : dist w c.1 = c.2)
    (h : ArcOK G R c (ang c z) (ang c w)) :
    ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval (toF2 z))) (slope c z) =
      ∑ g ∈ G, cntLt (g.map (MvPolynomial.eval (toF2 w))) (slope c w) := by
  have := sum_cntLt_const hR isPreconnected_uIcc (continuous_arcV c)
    (σ := fun θ => -Real.cos θ / Real.sin θ)
    ((Real.continuous_cos.neg).continuousOn.div Real.continuous_sin.continuousOn
      fun θ hθ => h.sin_ne hθ) h.2.1 h.2.2 Set.left_mem_uIcc Set.right_mem_uIcc
  rwa [arcV_ang hz, arcV_ang hw, ← slope_eq hc hz, ← slope_eq hc hw] at this

/-- **A lens joins the lifts.** Two circles meeting at `z ≠ w` along good arcs, with `F₀(z) ≠ 0`:
the lifts of `z` on both circles lie in one cell of `{f ≠ 0}`. -/
theorem sameCell_of_lens {f : MvPolynomial (Fin 3) ℝ} {G : Finset A2[X]} {F₀ R : A2}
    (hf : SplitOK f G F₀) (hR : DiscOK G R) {c c' : Point × ℝ} (hc : 0 < c.2) (hc' : 0 < c'.2)
    (hcc : c ≠ c') {z w : Point} (hzw : z ≠ w) (hz : dist z c.1 = c.2) (hw : dist w c.1 = c.2)
    (hz' : dist z c'.1 = c'.2) (hw' : dist w c'.1 = c'.2)
    (hA : ArcOK G R c (ang c z) (ang c w)) (hA' : ArcOK G R c' (ang c' z) (ang c' w))
    (hF₀ : MvPolynomial.eval (toF2 z) F₀ ≠ 0) : SameCell f (liftOf c z) (liftOf c' z) := by
  have hRz : MvPolynomial.eval (toF2 z) R ≠ 0 := by
    have := hA.2.1 _ Set.left_mem_uIcc; rwa [arcV_ang hz] at this
  have hRw : MvPolynomial.eval (toF2 w) R ≠ 0 := by
    have := hA.2.1 _ Set.right_mem_uIcc; rwa [arcV_ang hw] at this
  have hP : ∀ g ∈ G, g.map (MvPolynomial.eval (toF2 z)) ≠ 0 := fun g hg h0 =>
    (hR _ hRz g hg).1 (by rw [h0, coeff_zero])
  have hQ : ∀ g ∈ G, g.map (MvPolynomial.eval (toF2 w)) ≠ 0 := fun g hg h0 =>
    (hR _ hRw g hg).1 (by rw [h0, coeff_zero])
  have e1 := hA.sum_eq hR hc hz hw
  have e2 := hA'.sum_eq hR hc' hz' hw'
  -- the slopes form a depth cycle
  have him : ∀ {x : Point × ℝ} {p : Point}, dist p x.1 = x.2 →
      (toC p - toC x.1).im = x.2 * Real.sin (ang x p) := fun hp => (toC_sub_ang hp).2
  have hdepth := slope_sub_mul_slope_sub_neg hcc hzw hz hw hz' hw'
    (by rw [him hz, him hw]; nlinarith [hA.sin_mul_pos, mul_pos hc hc])
    (by rw [him hz', him hw']; nlinarith [hA'.sin_mul_pos, mul_pos hc' hc'])
  -- the value of a factor at the ends of an arc
  have hends : ∀ {x : Point × ℝ} {p : Point}, 0 < x.2 → dist p x.1 = x.2 → ∀ g : A2[X],
      (g.map (MvPolynomial.eval (arcV x (ang x p)))).eval
          (-Real.cos (ang x p) / Real.sin (ang x p)) =
        (g.map (MvPolynomial.eval (toF2 p))).eval (slope x p) := fun hx hp g => by
    rw [arcV_ang hp, slope_eq hx hp]
  rcases lt_trichotomy (slope c z) (slope c' z) with hs | hs | hs
  · have ht : slope c' w < slope c w := by
      by_contra hn
      push Not at hn
      nlinarith
    refine sameCell_aux hf hP hQ hs ht e1 e2 (fun g hg => ?_) hF₀
    rcases hA'.2.2 g hg with h | h
    · exact Or.inl (by rw [← hends hc' hz']; exact h _ Set.left_mem_uIcc)
    · exact Or.inr (by rw [← hends hc' hw']; exact h _ Set.right_mem_uIcc)
  · rw [hs, sub_self, zero_mul] at hdepth
    exact absurd hdepth (lt_irrefl 0)
  · have ht : slope c w < slope c' w := by
      by_contra hn
      push Not at hn
      nlinarith
    refine (sameCell_aux hf hP hQ hs ht e2 e1 (fun g hg => ?_) hF₀).symm
    rcases hA.2.2 g hg with h | h
    · exact Or.inl (by rw [← hends hc hz]; exact h _ Set.left_mem_uIcc)
    · exact Or.inr (by rw [← hends hc hw]; exact h _ Set.right_mem_uIcc)

end LeanAportes.Erdos1208.Incidence
