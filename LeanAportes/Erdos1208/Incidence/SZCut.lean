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

public import LeanAportes.Erdos1208.Incidence.LiftArc
public import LeanAportes.Erdos1208.Incidence.Cutting

@[expose] public section

/-! # The cuts of Sharir and Zahl

Given a polynomial `f` in `(s, x, y)` split as `F₀` times the factors `G`, with discriminant `R`,
each circle `x` of `C` is cut at the angles `0` and `π`, at the zeros of `R` on it (unless it lies in
`Z(R)`), and at the points where its lift meets a factor `g` that does not contain the whole lift.
Besides, the common points of `x` with other circles that need it are isolated: cut at their angle
and at the previous common point. A common point needs it when `x` lies in `Z(R)` or `Z(F₀)`, when
it sits on the horizontal diameter, on a cut, or on `Z(F₀)`, or when the lifts of `x` and of the
other circle reach the same cell of `{f ≠ 0}`. These cuts make pseudo-segments (`isCutting_szCuts`):
a lens left uncut joins the two lifts in one cell (`sameCell_of_lens`), and then its points were
isolated. -/

namespace LeanAportes.Erdos1208.Incidence

open Real Polynomial

/-! ### Isolating cuts -/

open Classical in
/-- A finset with the points of `S`, when `S` is finite. -/
noncomputable def finOf {α : Type*} (S : Set α) : Finset α :=
  if h : S.Finite then h.toFinset else ∅

theorem coe_finOf_subset {α : Type*} (S : Set α) : (↑(finOf S) : Set α) ⊆ S := by
  unfold finOf
  split_ifs with h
  · rw [Set.Finite.coe_toFinset]
  · simp

theorem mem_finOf {α : Type*} {S : Set α} (hS : S.Finite) {x : α} : x ∈ finOf S ↔ x ∈ S := by
  unfold finOf
  rw [dite_eq_left hS, Set.Finite.mem_toFinset]

theorem finite_of_card_le {α : Type*} {S : Set α} {N : ℕ}
    (h : ∀ T : Finset α, ↑T ⊆ S → T.card ≤ N) : S.Finite := by
  by_contra hS
  obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hS (N + 1)
  have := h T hT
  omega

theorem card_finOf_le {α : Type*} {S : Set α} {N : ℕ}
    (h : ∀ T : Finset α, ↑T ⊆ S → T.card ≤ N) : (finOf S).card ≤ N :=
  h _ (coe_finOf_subset S)

open Classical in
/-- The largest event of `E` below `θ`, or `θ` itself if there is none. -/
noncomputable def predCut (E : Finset ℝ) (θ : ℝ) : ℝ :=
  if h : (E.filter (· < θ)).Nonempty then (E.filter (· < θ)).max' h else θ

open Classical in
/-- Cuts isolating the events of `I` among those of `E`. -/
noncomputable def isoCuts (E I : Finset ℝ) : Finset ℝ := I ∪ I.image (predCut E)

theorem card_isoCuts_le (E I : Finset ℝ) : (isoCuts E I).card ≤ 2 * I.card := by
  classical
  unfold isoCuts
  have := Finset.card_union_le I (I.image (predCut E))
  have := Finset.card_image_le (s := I) (f := predCut E)
  omega

/-- An isolated event is alone in its piece. -/
theorem eq_of_isoCuts {E I cuts : Finset ℝ} (hsub : isoCuts E I ⊆ cuts) {θ θ' : ℝ} (hθ : θ ∈ I)
    (hθ' : θ' ∈ E) (h : ∀ a ∈ cuts, (θ ≤ a ↔ θ' ≤ a)) : θ' = θ := by
  classical
  have h1 : θ' ≤ θ := (h θ (hsub (Finset.mem_union_left _ hθ))).mp le_rfl
  rcases h1.lt_or_eq with hlt | heq
  · exfalso
    have hmemf : θ' ∈ E.filter (· < θ) := Finset.mem_filter.mpr ⟨hθ', hlt⟩
    have hne : (E.filter (· < θ)).Nonempty := ⟨θ', hmemf⟩
    have hp : predCut E θ = (E.filter (· < θ)).max' hne := by
      unfold predCut
      rw [dite_eq_left hne]
    have hmem : predCut E θ ∈ cuts :=
      hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hθ))
    have hle : θ' ≤ predCut E θ := by
      rw [hp]
      exact Finset.le_max' _ _ hmemf
    have hlt2 : predCut E θ < θ := by
      rw [hp]
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    exact absurd ((h _ hmem).mpr hle) (not_le.mpr hlt2)
  · exact heq

/-- A cut between two angles of one piece is one of them. -/
theorem eq_of_cut_mem_uIcc {cuts : Point × ℝ → Finset ℝ} {c : Point × ℝ} {α β a : ℝ}
    (h : SamePiece cuts c α β) (ha : a ∈ cuts c) (hab : a ∈ Set.uIcc α β) : a = α ∨ a = β := by
  rw [Set.mem_uIcc] at hab
  by_contra hne
  push Not at hne
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne.2 (le_antisymm h2 ((h a ha).mp h1))
  · exact hne.1 (le_antisymm h2 ((h a ha).mpr h1))

/-! ### The construction -/

/-- Points of `x` that lie on another circle of `C`. -/
def commonPts (C : Finset (Point × ℝ)) (x : Point × ℝ) : Set Point :=
  {p | dist p x.1 = x.2 ∧ ∃ x' ∈ C, x' ≠ x ∧ dist p x'.1 = x'.2}

theorem commonPts_finite (C : Finset (Point × ℝ)) (x : Point × ℝ) : (commonPts C x).Finite := by
  refine (Set.Finite.biUnion (C.erase x).finite_toSet fun x' hx' =>
    common_finite (c := x) (c' := x') (Finset.ne_of_mem_erase hx').symm).subset ?_
  rintro p ⟨hp, x', hx', hne, hp'⟩
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hx'⟩)) ⟨hp, hp'⟩

/-- The circle lies in `Z(R)`. -/
def BadR (R : A2) (x : Point × ℝ) : Prop :=
  ∀ p : Point, dist p x.1 = x.2 → MvPolynomial.eval (toF2 p) R = 0

/-- The lift of the circle (off its horizontal diameter) lies in `Z(g)`. -/
def GZero (g : A2[X]) (x : Point × ℝ) : Prop :=
  ∀ p : Point, dist p x.1 = x.2 → (toC p - toC x.1).im ≠ 0 →
    (g.map (MvPolynomial.eval (toF2 p))).eval (slope x p) = 0

/-- The points of `x` where it is cut: zeros of `R` (unless `x ⊆ Z(R)`) and points where the lift
meets a factor that does not contain it. -/
def badPts (G : Finset A2[X]) (R : A2) (x : Point × ℝ) : Set Point :=
  {p | dist p x.1 = x.2 ∧ ((¬ BadR R x ∧ MvPolynomial.eval (toF2 p) R = 0) ∨
    ((toC p - toC x.1).im ≠ 0 ∧ ∃ g ∈ G, ¬ GZero g x ∧
      (g.map (MvPolynomial.eval (toF2 p))).eval (slope x p) = 0))}

/-- The lifted circle. -/
noncomputable def Vset (x : Point × ℝ) : Set (Fin 3 → ℝ) := liftSet (x.1 0) (x.1 1) x.2

/-- The lifts of `x` and `x'` reach a common cell of `{f ≠ 0}`. -/
def Joined (f : MvPolynomial (Fin 3) ℝ) (x x' : Point × ℝ) : Prop :=
  ∃ y ∈ Vset x, ∃ y' ∈ Vset x', SameCell f y y'

/-- The common points of `x` that are isolated. -/
def isoPts (C : Finset (Point × ℝ)) (f : MvPolynomial (Fin 3) ℝ) (G : Finset A2[X]) (F₀ R : A2)
    (x : Point × ℝ) : Set Point :=
  {p | p ∈ commonPts C x ∧ (BadR R x ∨ BadR F₀ x ∨ (toC p - toC x.1).im = 0 ∨ p ∈ badPts G R x ∨
    MvPolynomial.eval (toF2 p) F₀ = 0 ∨ ∃ x' ∈ C, x' ≠ x ∧ dist p x'.1 = x'.2 ∧ Joined f x x')}

/-- **The cuts of Sharir and Zahl.** -/
noncomputable def szCuts (C : Finset (Point × ℝ)) (f : MvPolynomial (Fin 3) ℝ) (G : Finset A2[X])
    (F₀ R : A2) (x : Point × ℝ) : Finset ℝ :=
  {0, π} ∪ (finOf (badPts G R x)).image (ang x) ∪
    isoCuts ((finOf (commonPts C x)).image (ang x)) ((finOf (isoPts C f G F₀ R x)).image (ang x))

/-- The point of `c` at angle `θ`. -/
noncomputable def ptAt (c : Point × ℝ) (θ : ℝ) : Point := ofC (arcPt c θ)

theorem ptAt_spec {c : Point × ℝ} (hc : 0 < c.2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (-π) π) :
    dist (ptAt c θ) c.1 = c.2 ∧ ang c (ptAt c θ) = θ :=
  of_toC_eq_arcPt hc hθ (toC_ofC _)

/-- Off the isolated points, an uncut arc is good. -/
theorem arcOK_of_not_iso {C : Finset (Point × ℝ)} {f : MvPolynomial (Fin 3) ℝ} {G : Finset A2[X]}
    {F₀ R : A2} {cuts : Point × ℝ → Finset ℝ} {x : Point × ℝ} (hx : 0 < x.2) (h0 : (0 : ℝ) ∈ cuts x)
    (hbadcut : ∀ p ∈ badPts G R x, ang x p ∈ cuts x) {z w : Point} (hz : dist z x.1 = x.2)
    (hw : dist w x.1 = x.2) (hcz : z ∈ commonPts C x) (hcw : w ∈ commonPts C x)
    (nz : z ∉ isoPts C f G F₀ R x) (nw : w ∉ isoPts C f G F₀ R x)
    (hp : SamePiece cuts x (ang x z) (ang x w)) : ArcOK G R x (ang x z) (ang x w) := by
  have unpack : ∀ {p : Point}, p ∈ commonPts C x → p ∉ isoPts C f G F₀ R x →
      ¬ BadR R x ∧ (toC p - toC x.1).im ≠ 0 ∧ p ∉ badPts G R x := fun hc hn =>
    ⟨fun h => hn ⟨hc, Or.inl h⟩, fun h => hn ⟨hc, Or.inr (Or.inr (Or.inl h))⟩,
      fun h => hn ⟨hc, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩
  obtain ⟨hRx, himz, hbz⟩ := unpack hcz nz
  obtain ⟨-, himw, hbw⟩ := unpack hcw nw
  have hsα : Real.sin (ang x z) ≠ 0 := fun h => himz (by rw [(toC_sub_ang hz).2, h, mul_zero])
  have hsβ : Real.sin (ang x w) ≠ 0 := fun h => himw (by rw [(toC_sub_ang hw).2, h, mul_zero])
  have hαm := ang_mem x z
  have hβm := ang_mem x w
  have hαπ : ang x z ≠ π := fun h => hsα (by rw [h, Real.sin_pi])
  have hα0 : ang x z ≠ 0 := fun h => hsα (by rw [h, Real.sin_zero])
  have hβπ : ang x w ≠ π := fun h => hsβ (by rw [h, Real.sin_pi])
  have hβ0 : ang x w ≠ 0 := fun h => hsβ (by rw [h, Real.sin_zero])
  have hsame := hp 0 h0
  -- the arc stays in an open half
  have half : Set.uIcc (ang x z) (ang x w) ⊆ Set.Ioo 0 π ∨
      Set.uIcc (ang x z) (ang x w) ⊆ Set.Ioo (-π) 0 := by
    by_cases hα : ang x z ≤ 0
    · have hβ := hsame.mp hα
      have h1 : ang x z < 0 := lt_of_le_of_ne hα hα0
      have h2 : ang x w < 0 := lt_of_le_of_ne hβ hβ0
      right
      intro θ hθ
      rw [Set.mem_uIcc] at hθ
      constructor <;> rcases hθ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith [hαm.1, hβm.1]
    · have hβ : ¬ ang x w ≤ 0 := fun h => hα (hsame.mpr h)
      push Not at hα hβ
      have h1 : ang x z < π := lt_of_le_of_ne hαm.2 hαπ
      have h2 : ang x w < π := lt_of_le_of_ne hβm.2 hβπ
      left
      intro θ hθ
      rw [Set.mem_uIcc] at hθ
      constructor <;> rcases hθ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  have hθIoc : ∀ θ ∈ Set.uIcc (ang x z) (ang x w), θ ∈ Set.Ioc (-π) π ∧ Real.sin θ ≠ 0 := by
    intro θ hθ
    rcases half with h | h
    · have := h hθ
      exact ⟨⟨by linarith [this.1, Real.pi_pos], this.2.le⟩,
        (Real.sin_pos_of_pos_of_lt_pi this.1 this.2).ne'⟩
    · have := h hθ
      exact ⟨⟨this.1, by linarith [this.2, Real.pi_pos]⟩,
        (Real.sin_neg_of_neg_of_neg_pi_lt this.2 this.1).ne⟩
  have hpt : ∀ θ ∈ Set.uIcc (ang x z) (ang x w), dist (ptAt x θ) x.1 = x.2 ∧
      ang x (ptAt x θ) = θ ∧ toF2 (ptAt x θ) = arcV x θ ∧
      slope x (ptAt x θ) = -Real.cos θ / Real.sin θ ∧ (toC (ptAt x θ) - toC x.1).im ≠ 0 := by
    intro θ hθ
    obtain ⟨hon, hang⟩ := ptAt_spec hx (hθIoc θ hθ).1
    refine ⟨hon, hang, ?_, ?_, ?_⟩
    · rw [← arcV_ang hon, hang]
    · rw [slope_eq hx hon, hang]
    · rw [(toC_sub_ang hon).2, hang]
      exact mul_ne_zero hx.ne' (hθIoc θ hθ).2
  -- a cut point inside the arc is an end, and the ends are not cut points
  have hinside : ∀ θ ∈ Set.uIcc (ang x z) (ang x w), ∀ p ∈ badPts G R x, ang x p = θ → False := by
    intro θ hθ p hpb hpθ
    rcases eq_of_cut_mem_uIcc hp (hbadcut p hpb) (hpθ ▸ hθ) with h | h
    · exact hbz (ang_inj hpb.1 hz h ▸ hpb)
    · exact hbw (ang_inj hpb.1 hw h ▸ hpb)
  refine ⟨half, fun θ hθ hR0 => ?_, fun g hg => ?_⟩
  · obtain ⟨hon, hang, hv, -, -⟩ := hpt θ hθ
    exact hinside θ hθ _ ⟨hon, Or.inl ⟨hRx, by rw [hv]; exact hR0⟩⟩ hang
  · by_cases hgz : GZero g x
    · right
      intro θ hθ
      obtain ⟨hon, -, hv, hsl, him⟩ := hpt θ hθ
      have := hgz _ hon him
      rwa [hv, hsl] at this
    · left
      intro θ hθ h0'
      obtain ⟨hon, hang, hv, hsl, him⟩ := hpt θ hθ
      exact hinside θ hθ _ ⟨hon, Or.inr ⟨him, g, hg, hgz, by rw [hv, hsl]; exact h0'⟩⟩ hang

/-- **The cuts of Sharir and Zahl make pseudo-segments.** -/
theorem isCutting_szCuts {C : Finset (Point × ℝ)} (hC : ∀ x ∈ C, 0 < x.2)
    {f : MvPolynomial (Fin 3) ℝ} {G : Finset A2[X]} {F₀ R : A2} (hf : SplitOK f G F₀)
    (hR : DiscOK G R) (hbad : ∀ x ∈ C, (badPts G R x).Finite) :
    IsCutting C (szCuts C f G F₀ R) := by
  classical
  have hπ : ∀ x, π ∈ szCuts C f G F₀ R x := fun x => by simp [szCuts]
  have h0 : ∀ x, (0 : ℝ) ∈ szCuts C f G F₀ R x := fun x => by simp [szCuts]
  have hbadcut : ∀ x ∈ C, ∀ p ∈ badPts G R x, ang x p ∈ szCuts C f G F₀ R x := by
    intro x hx p hp
    simp only [szCuts, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image_of_mem _ ((mem_finOf (hbad x hx)).mpr hp)))
  have hiso : ∀ x, isoCuts ((finOf (commonPts C x)).image (ang x))
      ((finOf (isoPts C f G F₀ R x)).image (ang x)) ⊆ szCuts C f G F₀ R x := by
    intro x a ha
    simp only [szCuts, Finset.mem_union]
    exact Or.inr ha
  -- an isolated common point is alone in its piece
  have hsep : ∀ x : Point × ℝ, ∀ z w : Point, z ≠ w → z ∈ commonPts C x → w ∈ commonPts C x →
      SamePiece (szCuts C f G F₀ R) x (ang x z) (ang x w) → z ∉ isoPts C f G F₀ R x := by
    intro x z w hzw hz hw hp hzI
    have hI : ang x z ∈ (finOf (isoPts C f G F₀ R x)).image (ang x) :=
      Finset.mem_image_of_mem _
        ((mem_finOf ((commonPts_finite C x).subset fun p (hp : p ∈ isoPts C f G F₀ R x) => hp.1)).mpr hzI)
    have hE : ang x w ∈ (finOf (commonPts C x)).image (ang x) :=
      Finset.mem_image_of_mem _ ((mem_finOf (commonPts_finite C x)).mpr hw)
    exact hzw (ang_inj hw.1 hz.1 (eq_of_isoCuts (hiso x) hI hE hp)).symm
  refine ⟨fun x hx => ⟨hC x hx, hπ x⟩, ?_⟩
  intro x hx x' hx' hne z w hzw hz hw hz' hw' hp hp'
  have hcz : z ∈ commonPts C x := ⟨hz, x', hx', hne.symm, hz'⟩
  have hcw : w ∈ commonPts C x := ⟨hw, x', hx', hne.symm, hw'⟩
  have hcz' : z ∈ commonPts C x' := ⟨hz', x, hx, hne, hz⟩
  have hcw' : w ∈ commonPts C x' := ⟨hw', x, hx, hne, hw⟩
  have nz := hsep x z w hzw hcz hcw hp
  have nw := hsep x w z hzw.symm hcw hcz hp.symm
  have nz' := hsep x' z w hzw hcz' hcw' hp'
  have nw' := hsep x' w z hzw.symm hcw' hcz' hp'.symm
  have hA := arcOK_of_not_iso (hC x hx) (h0 x) (hbadcut x hx) hz hw hcz hcw nz nw hp
  have hA' := arcOK_of_not_iso (hC x' hx') (h0 x') (hbadcut x' hx') hz' hw' hcz' hcw' nz' nw' hp'
  have hF : MvPolynomial.eval (toF2 z) F₀ ≠ 0 := fun h =>
    nz ⟨hcz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  have himz : (toC z - toC x.1).im ≠ 0 := fun h => nz ⟨hcz, Or.inr (Or.inr (Or.inl h))⟩
  have himz' : (toC z - toC x'.1).im ≠ 0 := fun h => nz' ⟨hcz', Or.inr (Or.inr (Or.inl h))⟩
  have hcell := sameCell_of_lens hf hR (hC x hx) (hC x' hx') hne hzw hz hw hz' hw' hA hA' hF
  exact nz ⟨hcz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x', hx', hne.symm, hz',
    liftOf x z, liftOf_mem (hC x hx) hz himz, liftOf x' z, liftOf_mem (hC x' hx') hz' himz',
    hcell⟩))))⟩

end LeanAportes.Erdos1208.Incidence
