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

public import LeanAportes.Erdos1208.Incidence.Arcs
public import LeanAportes.Erdos1208.Vendor.PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber

@[expose] public section

/-! # Circles cut into pseudo-segments, and their graph

Each circle `c` carries a finite set of cut angles containing `π`; two angles of `(-π, π]` lie in the
same piece when no cut separates them, so the pieces are the arcs `(a, a']` between consecutive cuts.
The cuts make pseudo-segments when two points common to two distinct circles never lie in the same
piece of both. The graph on a finite set of points `X` joins consecutive points of `X` along a piece;
drawing each edge as its arc gives a good drawing in the sense of `SimpleGraph.IsGoodDrawing`. -/

namespace LeanAportes.Erdos1208.Incidence

open Finset Real

/-- No cut of `c` separates the angles `θ` and `θ'`. -/
def SamePiece (cuts : Point × ℝ → Finset ℝ) (c : Point × ℝ) (θ θ' : ℝ) : Prop :=
  ∀ a ∈ cuts c, (θ ≤ a ↔ θ' ≤ a)

theorem SamePiece.symm {cuts : Point × ℝ → Finset ℝ} {c : Point × ℝ} {θ θ' : ℝ}
    (h : SamePiece cuts c θ θ') : SamePiece cuts c θ' θ := fun a ha => (h a ha).symm

/-- Pieces are intervals. -/
theorem SamePiece.of_between {cuts : Point × ℝ → Finset ℝ} {c : Point × ℝ} {a b θ : ℝ}
    (h : SamePiece cuts c a b) (h1 : min a b ≤ θ) (h2 : θ ≤ max a b) : SamePiece cuts c a θ := by
  intro e he
  have := h e he
  constructor
  · intro hae
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab] at h2; exact h2.trans (this.mp hae)
    · rw [max_eq_left hab] at h2; exact h2.trans hae
  · intro hθe
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab] at h1; exact h1.trans hθe
    · rw [min_eq_right hab] at h1; exact this.mpr (h1.trans hθe)

/-- The cuts of the circles of `C` make pseudo-segments. -/
def IsCutting (C : Finset (Point × ℝ)) (cuts : Point × ℝ → Finset ℝ) : Prop :=
  (∀ c ∈ C, 0 < c.2 ∧ π ∈ cuts c) ∧
    ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ z w : Point, z ≠ w → dist z c.1 = c.2 → dist w c.1 = c.2 →
      dist z c'.1 = c'.2 → dist w c'.1 = c'.2 → SamePiece cuts c (ang c z) (ang c w) →
        ¬ SamePiece cuts c' (ang c' z) (ang c' w)

/-- `x` and `y` are consecutive points of `X` along a piece of `c`. -/
def Link (X : Finset Point) (cuts : Point × ℝ → Finset ℝ) (c : Point × ℝ) (x y : Point) : Prop :=
  dist x c.1 = c.2 ∧ dist y c.1 = c.2 ∧ SamePiece cuts c (ang c x) (ang c y) ∧
    ∀ w ∈ X, dist w c.1 = c.2 → ¬ (min (ang c x) (ang c y) < ang c w ∧ ang c w < max (ang c x) (ang c y))

theorem Link.symm {X : Finset Point} {cuts : Point × ℝ → Finset ℝ} {c : Point × ℝ} {x y : Point}
    (h : Link X cuts c x y) : Link X cuts c y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun w hw hwc => by rw [min_comm, max_comm]; exact h.2.2.2 w hw hwc⟩

/-- The graph of consecutive points along the pieces. -/
def cutGraph (X : Finset Point) (C : Finset (Point × ℝ)) (cuts : Point × ℝ → Finset ℝ) :
    SimpleGraph {x // x ∈ X} where
  Adj u v := u ≠ v ∧ ∃ c ∈ C, Link X cuts c u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hc => ⟨hc.1, hc.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Drawing

variable {X : Finset Point} {C : Finset (Point × ℝ)} {cuts : Point × ℝ → Finset ℝ}

/-- Two points are linked along at most one circle. -/
theorem link_unique (hcut : IsCutting C cuts) {c c' : Point × ℝ} (hc : c ∈ C) (hc' : c' ∈ C)
    {x y : Point} (hxy : x ≠ y) (h : Link X cuts c x y) (h' : Link X cuts c' x y) : c = c' := by
  by_contra hne
  exact hcut.2 c hc c' hc' hne x y hxy h.1 h.2.1 h'.1 h'.2.1 h.2.2.1 h'.2.2.1

/-- The circle of an edge. -/
noncomputable def circ {u v : {x // x ∈ X}} (h : (cutGraph X C cuts).Adj u v) : Point × ℝ :=
  Classical.choose h.2

theorem circ_spec {u v : {x // x ∈ X}} (h : (cutGraph X C cuts).Adj u v) :
    circ h ∈ C ∧ Link X cuts (circ h) u v :=
  Classical.choose_spec h.2

theorem circ_symm (hcut : IsCutting C cuts) {u v : {x // x ∈ X}} (h : (cutGraph X C cuts).Adj u v) :
    circ h.symm = circ h :=
  link_unique hcut (circ_spec h.symm).1 (circ_spec h).1 (fun e => h.1 (Subtype.ext e.symm))
    (circ_spec h.symm).2 (circ_spec h).2.symm

/-- The drawing of an edge. -/
noncomputable def edgePath {u v : {x // x ∈ X}} (h : (cutGraph X C cuts).Adj u v) :
    Path (toC u.1) (toC v.1) :=
  arcPath (circ h) (circ_spec h).2.1 (circ_spec h).2.2.1

theorem range_arcPath_congr {c c' : Point × ℝ} (e : c = c') {x y : Point} (hx : dist x c.1 = c.2)
    (hy : dist y c.1 = c.2) (hx' : dist x c'.1 = c'.2) (hy' : dist y c'.1 = c'.2) :
    Set.range (arcPath c hx hy) = Set.range (arcPath c' hx' hy') := by
  subst e; rfl

theorem image_arcPath_congr {c c' : Point × ℝ} (e : c = c') {x y : Point} (hx : dist x c.1 = c.2)
    (hy : dist y c.1 = c.2) (hx' : dist x c'.1 = c'.2) (hy' : dist y c'.1 = c'.2) (s : Set unitInterval) :
    arcPath c hx hy '' s = arcPath c' hx' hy' '' s := by
  subst e; rfl

theorem image_arcPath_symm (c : Point × ℝ) {x y : Point} (hx : dist x c.1 = c.2)
    (hy : dist y c.1 = c.2) :
    arcPath c hy hx '' Set.Ioo 0 1 = arcPath c hx hy '' Set.Ioo 0 1 := by
  ext z
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
    · show (0 : ℝ) < 1 - t; have : (t : ℝ) < 1 := h1; linarith
    · show 1 - (t : ℝ) < 1; have : (0 : ℝ) < t := h0; linarith
    · rw [arcPath_apply, arcPath_apply, unitInterval.coe_symm_eq, ← lerp_symm]
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
    · show (0 : ℝ) < 1 - t; have : (t : ℝ) < 1 := h1; linarith
    · show 1 - (t : ℝ) < 1; have : (0 : ℝ) < t := h0; linarith
    · rw [arcPath_apply, arcPath_apply, unitInterval.coe_symm_eq, ← lerp_symm]

theorem interior_symm (hcut : IsCutting C cuts) {u v : {x // x ∈ X}} (h : (cutGraph X C cuts).Adj u v) :
    edgePath h.symm '' Set.Ioo 0 1 = edgePath h '' Set.Ioo 0 1 := by
  unfold edgePath
  rw [image_arcPath_congr (circ_symm hcut h) _ _ (circ_spec h).2.2.1 (circ_spec h).2.1,
    image_arcPath_symm]

/-- The point of the plane of a complex number. -/
def ofC (z : ℂ) : Point := WithLp.toLp 2 ![z.re, z.im]

theorem toC_ofC (z : ℂ) : toC (ofC z) = z := Complex.ext (by simp [toC, ofC]) (by simp [toC, ofC])

theorem ofC_toC (p : Point) : ofC (toC p) = p := toC_injective (toC_ofC _)

/-- An interior point of an edge lies on its circle, in the piece of its ends, at an angle strictly
between theirs. -/
theorem of_mem_interior (hcut : IsCutting C cuts) {u v : {x // x ∈ X}}
    (h : (cutGraph X C cuts).Adj u v) {z : ℂ} (hz : z ∈ edgePath h '' Set.Ioo 0 1) :
    dist (ofC z) (circ h).1 = (circ h).2 ∧
      min (ang (circ h) u) (ang (circ h) v) < ang (circ h) (ofC z) ∧
      ang (circ h) (ofC z) < max (ang (circ h) u) (ang (circ h) v) ∧
      SamePiece cuts (circ h) (ang (circ h) u) (ang (circ h) (ofC z)) := by
  have huv : u.1 ≠ v.1 := fun e => h.1 (Subtype.ext e)
  obtain ⟨hC, hx, hy, hsame, -⟩ := circ_spec h
  obtain ⟨θ, h1, h2, rfl⟩ := mem_image_Ioo_arcPath hx hy huv hz
  have hpos := (hcut.1 _ hC).1
  have hθ := mem_Ioc_of_between (ang_mem _ u.1) (ang_mem _ v.1) h1.le h2.le
  obtain ⟨hd, ha⟩ := of_toC_eq_arcPt hpos hθ (toC_ofC _)
  rw [ha]
  exact ⟨hd, h1, h2, hsame.of_between h1.le h2.le⟩

/-- Real numbers: two intervals from `a` with a common interior point. -/
theorem between_aux {a b b' θ : ℝ} (h1 : min a b < θ) (h2 : θ < max a b) (h3 : min a b' < θ)
    (h4 : θ < max a b') (hb : b ≠ b') :
    (min a b < b' ∧ b' < max a b) ∨ (min a b' < b ∧ b < max a b') := by
  rcases lt_or_gt_of_ne hb with h | h <;> simp only [min_def, max_def] at * <;>
    split_ifs at * <;> first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)

/-- Two edges from the same vertex have disjoint interiors. -/
theorem disjoint_interior_of_common (hcut : IsCutting C cuts) {x y y' : {x // x ∈ X}}
    (h : (cutGraph X C cuts).Adj x y) (h' : (cutGraph X C cuts).Adj x y') (hyy : y ≠ y') :
    Disjoint (edgePath h '' Set.Ioo 0 1) (edgePath h' '' Set.Ioo 0 1) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨hd, h1, h2, hs⟩ := of_mem_interior hcut h hz
  obtain ⟨hd', h1', h2', hs'⟩ := of_mem_interior hcut h' hz'
  obtain ⟨hC, hx, hy, -, hlink⟩ := circ_spec h
  obtain ⟨hC', hx', hy', -, hlink'⟩ := circ_spec h'
  have hzx : ofC z ≠ x.1 := by
    intro e
    rw [e] at h1 h2
    rcases le_total (ang (circ h) x) (ang (circ h) y) with hle | hle
    · rw [min_eq_left hle] at h1; exact lt_irrefl _ h1
    · rw [max_eq_left hle] at h2; exact lt_irrefl _ h2
  by_cases hcc : circ h = circ h'
  · -- the same circle: one far end lies strictly inside the other edge
    have hyy' : ang (circ h) y ≠ ang (circ h) y' := by
      intro e
      have hy'c : dist y'.1 (circ h).1 = (circ h).2 := by rw [hcc]; exact hy'
      exact hyy (Subtype.ext (ang_inj hy hy'c e))
    rw [← hcc] at h1' h2'
    rcases between_aux h1 h2 h1' h2' hyy' with hb | hb
    · exact hlink y'.1 y'.2 (by rw [hcc]; exact hy') hb
    · rw [hcc] at hb
      exact hlink' y.1 y.2 (by rw [← hcc]; exact hy) hb
  · exact hcut.2 _ hC _ hC' hcc x.1 (ofC z) hzx.symm hx hd hx' hd' hs hs'

theorem isGoodDrawing (hcut : IsCutting C cuts) :
    (cutGraph X C cuts).IsGoodDrawing (fun v => toC v.1) fun _ _ h => edgePath h := by
  refine ⟨fun u v e => Subtype.ext (toC_injective e), fun u v h => ?_, fun u v h => ?_,
    fun u v h w => ?_, fun u v u' v' h h' hne hw => ?_⟩
  · exact arcPath_injective (hcut.1 _ (circ_spec h).1).1 _ _ (fun e => h.1 (Subtype.ext e))
  · unfold edgePath
    rw [range_arcPath_congr (circ_symm hcut h) _ _ (circ_spec h).2.2.1 (circ_spec h).2.1,
      range_arcPath_symm]
  · intro hw
    obtain ⟨hd, h1, h2, -⟩ := of_mem_interior hcut h hw
    rw [ofC_toC] at hd h1 h2
    exact (circ_spec h).2.2.2.2 w.1 w.2 hd ⟨h1, h2⟩
  · obtain ⟨w, hw1, hw2⟩ := hw
    rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with e | e <;> subst e
    · exact disjoint_interior_of_common hcut h h' fun e => hne (by rw [e])
    · rw [← interior_symm hcut h']
      exact disjoint_interior_of_common hcut h h'.symm fun e => hne (by rw [e, Sym2.eq_swap])
    · rw [← interior_symm hcut h]
      exact disjoint_interior_of_common hcut h.symm h' fun e => hne (by rw [e, Sym2.eq_swap])
    · rw [← interior_symm hcut h, ← interior_symm hcut h']
      exact disjoint_interior_of_common hcut h.symm h'.symm fun e => hne (by rw [e])

/-! ## Crossings -/

theorem interval_eq_ordered {a b a' b' θ : ℝ} (h1 : a < θ) (h2 : θ < b)
    (h3 : a' < θ) (h4 : θ < b') (n1 : ¬ (a < a' ∧ a' < b)) (n2 : ¬ (a < b' ∧ b' < b))
    (n3 : ¬ (a' < a ∧ a < b')) (n4 : ¬ (a' < b ∧ b < b')) : a = a' ∧ b = b' := by
  have e1 : a' ≤ a := by
    by_contra hc; push Not at hc; exact n1 ⟨hc, by linarith⟩
  have e2 : a ≤ a' := by
    by_contra hc; push Not at hc; exact n3 ⟨hc, by linarith⟩
  have e3 : b' ≤ b := by
    by_contra hc; push Not at hc; exact n4 ⟨by linarith, hc⟩
  have e4 : b ≤ b' := by
    by_contra hc; push Not at hc; exact n2 ⟨by linarith, hc⟩
  exact ⟨le_antisymm e2 e1, le_antisymm e4 e3⟩

/-- Two open intervals with a common point, neither containing an end of the other, coincide. -/
theorem interval_eq_aux {a b a' b' θ : ℝ} (h1 : min a b < θ) (h2 : θ < max a b) (h3 : min a' b' < θ)
    (h4 : θ < max a' b') (n1 : ¬ (min a b < a' ∧ a' < max a b)) (n2 : ¬ (min a b < b' ∧ b' < max a b))
    (n3 : ¬ (min a' b' < a ∧ a < max a' b')) (n4 : ¬ (min a' b' < b ∧ b < max a' b')) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  rcases le_total a b with hab | hab <;> rcases le_total a' b' with hab' | hab'
  · rw [min_eq_left hab, max_eq_right hab] at *
    rw [min_eq_left hab', max_eq_right hab'] at *
    exact Or.inl (interval_eq_ordered h1 h2 h3 h4 n1 n2 n3 n4)
  · rw [min_eq_left hab, max_eq_right hab] at *
    rw [min_eq_right hab', max_eq_left hab'] at *
    exact Or.inr (interval_eq_ordered h1 h2 h3 h4 n2 n1 n3 n4)
  · rw [min_eq_right hab, max_eq_left hab] at *
    rw [min_eq_left hab', max_eq_right hab'] at *
    have := interval_eq_ordered h1 h2 h3 h4 n1 n2 n4 n3
    exact Or.inr ⟨this.2, this.1⟩
  · rw [min_eq_right hab, max_eq_left hab] at *
    rw [min_eq_right hab', max_eq_left hab'] at *
    have := interval_eq_ordered h1 h2 h3 h4 n2 n1 n4 n3
    exact Or.inl ⟨this.2, this.1⟩

/-- Two edges on the same circle with a common interior point are equal. -/
theorem edge_eq_of_same_circ (hcut : IsCutting C cuts) {u v u' v' : {x // x ∈ X}}
    (h : (cutGraph X C cuts).Adj u v) (h' : (cutGraph X C cuts).Adj u' v') (hcc : circ h = circ h')
    {z : ℂ} (hz : z ∈ edgePath h '' Set.Ioo 0 1) (hz' : z ∈ edgePath h' '' Set.Ioo 0 1) :
    s(u, v) = s(u', v') := by
  obtain ⟨-, h1, h2, -⟩ := of_mem_interior hcut h hz
  obtain ⟨-, h1', h2', -⟩ := of_mem_interior hcut h' hz'
  obtain ⟨-, hu, hv, -, hl⟩ := circ_spec h
  obtain ⟨-, hu', hv', -, hl'⟩ := circ_spec h'
  rw [← hcc] at h1' h2' hu' hv' hl'
  have n1 := hl u'.1 u'.2 hu'
  have n2 := hl v'.1 v'.2 hv'
  have n3 := hl' u.1 u.2 hu
  have n4 := hl' v.1 v.2 hv
  rcases interval_eq_aux h1 h2 h1' h2' n1 n2 n3 n4 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [Subtype.ext (ang_inj hu hu' e1), Subtype.ext (ang_inj hv hv' e2)]
  · rw [Subtype.ext (ang_inj hu hv' e1), Subtype.ext (ang_inj hv hu' e2), Sym2.eq_swap]

/-- Two distinct circles share at most two points. -/
theorem common_finite {c c' : Point × ℝ} (hne : c ≠ c') :
    {w : Point | dist w c.1 = c.2 ∧ dist w c'.1 = c'.2}.Finite := by
  by_contra hinf
  obtain ⟨T, hT, hT3⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  have := card_common_le_two T hne
  rw [filter_true_of_mem (p := fun w => dist w c.1 = c.2 ∧ dist w c'.1 = c'.2)
    fun w hw => hT hw] at this
  omega

theorem common_ncard_le {c c' : Point × ℝ} (hne : c ≠ c') :
    {w : Point | dist w c.1 = c.2 ∧ dist w c'.1 = c'.2}.ncard ≤ 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (common_finite hne)]
  have := card_common_le_two (common_finite hne).toFinset hne
  rwa [filter_true_of_mem (p := fun w => dist w c.1 = c.2 ∧ dist w c'.1 = c'.2)
    fun w hw => (Set.Finite.mem_toFinset _).mp hw] at this

/-- Triples (circle, circle, common point). -/
def triples (C : Finset (Point × ℝ)) : Set ((Point × ℝ) × (Point × ℝ) × Point) :=
  {x | x.1 ∈ C ∧ x.2.1 ∈ C ∧ x.1 ≠ x.2.1 ∧ dist x.2.2 x.1.1 = x.1.2 ∧ dist x.2.2 x.2.1.1 = x.2.1.2}

theorem triples_finite_ncard (C : Finset (Point × ℝ)) :
    (triples C).Finite ∧ (triples C).ncard ≤ 2 * C.card ^ 2 := by
  classical
  set Q := (C ×ˢ C).filter fun q => q.1 ≠ q.2
  set R : Finset ((Point × ℝ) × (Point × ℝ) × Point) := Q.biUnion fun q =>
    if hq : q.1 ≠ q.2 then (common_finite hq).toFinset.image fun w => (q.1, q.2, w) else ∅
  have hsub : triples C ⊆ R := by
    rintro ⟨a, b, w⟩ ⟨ha, hb, hab, hwa, hwb⟩
    refine mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, ?_⟩
    rw [dite_eq_left hab]
    exact mem_image.mpr ⟨w, (Set.Finite.mem_toFinset _).mpr ⟨hwa, hwb⟩, rfl⟩
  refine ⟨R.finite_toSet.subset hsub, ?_⟩
  calc (triples C).ncard ≤ (R : Set _).ncard := Set.ncard_le_ncard hsub R.finite_toSet
    _ = R.card := Set.ncard_coe_finset R
    _ ≤ ∑ q ∈ Q, (if hq : q.1 ≠ q.2 then (common_finite hq).toFinset.image fun w => (q.1, q.2, w)
          else ∅).card := card_biUnion_le
    _ ≤ ∑ _q ∈ Q, 2 := by
        refine sum_le_sum fun q hq => ?_
        rw [dite_eq_left (mem_filter.mp hq).2]
        refine card_image_le.trans ?_
        rw [← Set.ncard_eq_toFinset_card _ (common_finite (mem_filter.mp hq).2)]
        exact common_ncard_le (mem_filter.mp hq).2
    _ = 2 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * C.card ^ 2 := by
        have : Q.card ≤ (C ×ˢ C).card := card_le_card (filter_subset _ _)
        rw [card_product] at this
        rw [sq]; omega

instance nonempty_sym2 {α : Type*} [Nonempty α] : Nonempty (Sym2 α) :=
  ⟨s(Classical.arbitrary α, Classical.arbitrary α)⟩

/-- The edge of `c` whose interior contains `w`. -/
noncomputable def edgeOn [Nonempty {x // x ∈ X}] (C : Finset (Point × ℝ)) (cuts : Point × ℝ → Finset ℝ)
    (c : Point × ℝ) (w : Point) : Sym2 {x // x ∈ X} :=
  Classical.epsilon fun e => ∃ u v, ∃ h : (cutGraph X C cuts).Adj u v,
    e = s(u, v) ∧ circ h = c ∧ toC w ∈ edgePath h '' Set.Ioo 0 1

theorem edgeOn_eq [Nonempty {x // x ∈ X}] (hcut : IsCutting C cuts) {u v : {x // x ∈ X}}
    (h : (cutGraph X C cuts).Adj u v) {w : Point} (hw : toC w ∈ edgePath h '' Set.Ioo 0 1) :
    edgeOn C cuts (circ h) w = s(u, v) := by
  have hex : ∃ e, ∃ u v, ∃ h' : (cutGraph X C cuts).Adj u v,
      e = s(u, v) ∧ circ h' = circ h ∧ toC w ∈ edgePath h' '' Set.Ioo 0 1 :=
    ⟨_, u, v, h, rfl, rfl, hw⟩
  obtain ⟨u', v', h', he, hc, hw'⟩ := Classical.epsilon_spec hex
  unfold edgeOn
  rw [he]
  exact edge_eq_of_same_circ hcut h' h hc hw' hw

/-- At most `2 |C|²` pairs of edges cross. -/
theorem pairCrossingCount_le (hcut : IsCutting C cuts) :
    (cutGraph X C cuts).pairCrossingCount (fun v => toC v.1) (fun _ _ h => edgePath h) ≤
      2 * C.card ^ 2 := by
  classical
  rcases isEmpty_or_nonempty {x // x ∈ X} with hV | hV
  · have : (cutGraph X C cuts) = ⊥ := by ext u; exact (hV.false u).elim
    unfold SimpleGraph.pairCrossingCount
    have hempty : {p : Sym2 (Sym2 {x // x ∈ X}) | (cutGraph X C cuts).EdgePairCrosses
        (fun v => toC v.1) (fun _ _ h => edgePath h) p} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, -⟩; exact (hV.false u).elim
    rw [hempty, Set.ncard_empty]; omega
  set F : (Point × ℝ) × (Point × ℝ) × Point → Sym2 (Sym2 {x // x ∈ X}) :=
    fun x => s(edgeOn C cuts x.1 x.2.2, edgeOn C cuts x.2.1 x.2.2)
  have hsub : {p | (cutGraph X C cuts).EdgePairCrosses (fun v => toC v.1)
      (fun _ _ h => edgePath h) p} ⊆ F '' triples C := by
    rintro p ⟨u, v, u', v', h, h', rfl, hne, z, hz, hz'⟩
    have hcc : circ h ≠ circ h' := fun e => hne (edge_eq_of_same_circ hcut h h' e hz hz')
    obtain ⟨hd, -⟩ := of_mem_interior hcut h hz
    obtain ⟨hd', -⟩ := of_mem_interior hcut h' hz'
    refine ⟨(circ h, circ h', ofC z), ⟨(circ_spec h).1, (circ_spec h').1, hcc, hd, hd'⟩, ?_⟩
    simp only [F]
    rw [edgeOn_eq hcut h (by rw [toC_ofC]; exact hz), edgeOn_eq hcut h' (by rw [toC_ofC]; exact hz')]
  obtain ⟨hfin, hcard⟩ := triples_finite_ncard C
  calc _ ≤ (F '' triples C).ncard := Set.ncard_le_ncard hsub (hfin.image F)
    _ ≤ (triples C).ncard := Set.ncard_image_le hfin
    _ ≤ 2 * C.card ^ 2 := hcard

/-! ## Edges -/

/-- `x` is the last point of `X` in its piece of `c`. -/
def IsTop (X : Finset Point) (cuts : Point × ℝ → Finset ℝ) (c : Point × ℝ) (x : Point) : Prop :=
  ¬ ∃ y ∈ X, dist y c.1 = c.2 ∧ SamePiece cuts c (ang c x) (ang c y) ∧ ang c x < ang c y

open Classical in
/-- One last point per piece: at most `|cuts c|` of them. -/
theorem card_top_le {c : Point × ℝ} (hπ : π ∈ cuts c) :
    ((X.filter fun x => dist x c.1 = c.2).filter fun x => IsTop X cuts c x).card ≤ (cuts c).card := by
  classical
  have hne : ∀ x : Point, ((cuts c).filter fun a => ang c x ≤ a).Nonempty :=
    fun x => ⟨π, mem_filter.mpr ⟨hπ, (ang_mem c x).2⟩⟩
  refine card_le_card_of_injOn (fun x => ((cuts c).filter fun a => ang c x ≤ a).min' (hne x))
    (fun x _ => (mem_filter.mp (min'_mem _ (hne x))).1) ?_
  intro x hx x' hx' e
  simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
  obtain ⟨⟨hxX, hxc⟩, hxt⟩ := hx
  obtain ⟨⟨hx'X, hx'c⟩, hx't⟩ := hx'
  set a := ((cuts c).filter fun a => ang c x ≤ a).min' (hne x)
  have ha : ang c x ≤ a := (mem_filter.mp (min'_mem _ (hne x))).2
  have ha' : ang c x' ≤ a := by
    have := (mem_filter.mp (min'_mem _ (hne x'))).2
    simp only at e
    rw [← e] at this
    exact this
  have hsame : SamePiece cuts c (ang c x) (ang c x') := by
    intro b hb
    constructor
    · intro hxb
      have : a ≤ b := min'_le _ _ (mem_filter.mpr ⟨hb, hxb⟩)
      exact ha'.trans this
    · intro hx'b
      have : ((cuts c).filter fun a => ang c x' ≤ a).min' (hne x') ≤ b :=
        min'_le _ _ (mem_filter.mpr ⟨hb, hx'b⟩)
      simp only at e
      rw [← e] at this
      exact ha.trans this
  rcases lt_trichotomy (ang c x) (ang c x') with h | h | h
  · exact (hxt ⟨x', hx'X, hx'c, hsame, h⟩).elim
  · exact ang_inj hxc hx'c h
  · exact (hx't ⟨x, hxX, hxc, hsame.symm, h⟩).elim

/-- A point that is not last in its piece is linked to the next one. -/
theorem exists_next {c : Point × ℝ} {x : Point} (hxc : dist x c.1 = c.2) (hx : ¬ IsTop X cuts c x) :
    ∃ y ∈ X, Link X cuts c x y ∧ ang c x < ang c y := by
  classical
  set T := X.filter fun y => dist y c.1 = c.2 ∧ SamePiece cuts c (ang c x) (ang c y) ∧ ang c x < ang c y
  have hT : T.Nonempty := by
    unfold IsTop at hx; push Not at hx
    obtain ⟨y, hy, h1, h2, h3⟩ := hx
    exact ⟨y, mem_filter.mpr ⟨hy, h1, h2, h3⟩⟩
  obtain ⟨y, hyT, hmin⟩ := exists_min_image T (ang c) hT
  obtain ⟨hyX, hyc, hsame, hlt⟩ := mem_filter.mp hyT
  refine ⟨y, hyX, ⟨hxc, hyc, hsame, fun w hw hwc hbtw => ?_⟩, hlt⟩
  rw [min_eq_left hlt.le, max_eq_right hlt.le] at hbtw
  have hsw : SamePiece cuts c (ang c x) (ang c w) :=
    hsame.of_between (by rw [min_eq_left hlt.le]; exact hbtw.1.le)
      (by rw [max_eq_right hlt.le]; exact hbtw.2.le)
  have := hmin w (mem_filter.mpr ⟨hw, hwc, hsw, hbtw.1⟩)
  linarith [hbtw.2]

/-- Incidences are at most the edges plus the cuts. -/
theorem incidences_le_edges_add (hcut : IsCutting C cuts) :
    incidences X C ≤ (cutGraph X C cuts).edgeSet.ncard + ∑ c ∈ C, (cuts c).card := by
  classical
  rcases isEmpty_or_nonempty {x // x ∈ X} with hV | hV
  · have hX : X = ∅ := eq_empty_of_forall_notMem fun x hx => hV.false ⟨x, hx⟩
    subst hX
    simp [incidences]
  set P2 := (C ×ˢ X).filter fun q => dist q.2 q.1.1 = q.1.2 ∧ ¬ IsTop X cuts q.1 q.2
  have hsplit : incidences X C ≤ P2.card + ∑ c ∈ C, (cuts c).card := by
    rw [incidences_eq_sum]
    have h1 : ∀ c ∈ C, (onCircle X c).card ≤
        ((X.filter fun x => dist x c.1 = c.2).filter fun x => ¬ IsTop X cuts c x).card +
          (cuts c).card := by
      intro c hc
      have := card_filter_add_card_filter_not (s := X.filter fun x => dist x c.1 = c.2)
        (fun x => IsTop X cuts c x)
      have h2 := card_top_le (X := X) (hcut.1 c hc).2
      unfold onCircle
      omega
    have h3 : P2.card = ∑ c ∈ C,
        ((X.filter fun x => dist x c.1 = c.2).filter fun x => ¬ IsTop X cuts c x).card := by
      simp only [P2, card_filter, sum_product, sum_filter]
      refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
      by_cases h1 : dist x c.1 = c.2 <;> by_cases h2 : IsTop X cuts c x <;> simp [h1, h2]
    rw [h3, ← sum_add_distrib]
    exact sum_le_sum h1
  have hnext : ∀ q ∈ P2, ∃ y ∈ X, Link X cuts q.1 q.2 y ∧ ang q.1 q.2 < ang q.1 y := by
    intro q hq
    obtain ⟨-, hd, ht⟩ := mem_filter.mp hq
    exact exists_next hd ht
  choose! nx hnxX hnxL hnxA using hnext
  set f : (Point × ℝ) × Point → Sym2 {x // x ∈ X} := fun q =>
    if h : q.2 ∈ X ∧ nx q ∈ X then s(⟨q.2, h.1⟩, ⟨nx q, h.2⟩) else Classical.arbitrary _
  have hP2 : ∀ q ∈ P2, q.1 ∈ C ∧ q.2 ∈ X ∧ q.2 ≠ nx q := by
    intro q hq
    obtain ⟨hq1, -⟩ := mem_filter.mp hq
    obtain ⟨hc, hx⟩ := mem_product.mp hq1
    refine ⟨hc, hx, fun e => ?_⟩
    have := hnxA q hq
    rw [← e] at this
    exact lt_irrefl _ this
  have hf : ∀ q (hq : q ∈ P2), f q = s(⟨q.2, (hP2 q hq).2.1⟩, ⟨nx q, hnxX q hq⟩) := by
    intro q hq
    simp only [f]
    rw [dite_eq_left ⟨(hP2 q hq).2.1, hnxX q hq⟩]
  have hcard : P2.card ≤ (cutGraph X C cuts).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn f (fun q hq => ?_) (fun q hq q' hq' e => ?_)
      (Set.toFinite _)
    · rw [hf q hq, SimpleGraph.mem_edgeSet]
      exact ⟨fun e => (hP2 q hq).2.2 (congrArg Subtype.val e), q.1, (hP2 q hq).1, hnxL q hq⟩
    · rw [hf q hq, hf q' hq'] at e
      have hL := hnxL q hq
      have hL' := hnxL q' hq'
      rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have e1' : q.2 = q'.2 := congrArg Subtype.val e1
        have e2' : nx q = nx q' := congrArg Subtype.val e2
        rw [← e1', ← e2'] at hL'
        have := link_unique hcut (hP2 q hq).1 (hP2 q' hq').1 (hP2 q hq).2.2 hL hL'
        exact Prod.ext this e1'
      · have e1' : q.2 = nx q' := congrArg Subtype.val e1
        have e2' : nx q = q'.2 := congrArg Subtype.val e2
        rw [← e1', ← e2'] at hL'
        have hcc := link_unique hcut (hP2 q hq).1 (hP2 q' hq').1 (hP2 q hq).2.2 hL hL'.symm
        have h1 := hnxA q hq
        have h2 := hnxA q' hq'
        rw [← e1', ← e2', ← hcc] at h2
        exact absurd (h1.trans h2) (lt_irrefl _)
  omega

/-! ## The bound -/

theorem rpow_two_thirds_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hx]; norm_num

/-- **Incidences with circles cut into pseudo-segments** (Székely's argument over the drawing by
arcs): `I(X, C) ≤ 4 |X| + 6 |X|^{2/3} |C|^{2/3} + Σ_c |cuts c|`. -/
theorem incidences_le_of_cutting (hcut : IsCutting C cuts) :
    (incidences X C : ℝ) ≤ 4 * X.card + 6 * ((X.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ)) +
      ∑ c ∈ C, ((cuts c).card : ℝ) := by
  classical
  set G := cutGraph X C cuts
  set e := G.edgeSet.ncard
  have hI := incidences_le_edges_add (X := X) hcut
  have hV : Nat.card {x // x ∈ X} = X.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hpcr : G.pairCrossingNumber ≤ 2 * C.card ^ 2 :=
    (isGoodDrawing hcut).pairCrossingNumber_le.trans (pairCrossingCount_le hcut)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = X.card := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = C.card := ⟨_, rfl⟩
  set A : ℝ := m ^ (2 / 3 : ℝ) * N ^ (2 / 3 : ℝ)
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have hN0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  have hA0 : 0 ≤ A := mul_nonneg (rpow_nonneg hm0 _) (rpow_nonneg hN0 _)
  have hA3 : A ^ 3 = m ^ 2 * N ^ 2 := by
    simp only [A]; rw [mul_pow, rpow_two_thirds_cube hm0, rpow_two_thirds_cube hN0]
  have he : (e : ℝ) ≤ 4 * m + 6 * A := by
    by_cases h4 : 4 * Nat.card {x // x ∈ X} ≤ e
    · have h := SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber G h4
      rw [hV] at h
      have h' : (e : ℝ) ^ 3 ≤ 64 * (2 * N ^ 2) * m ^ 2 := by
        have : (e ^ 3 : ℕ) ≤ 64 * (2 * C.card ^ 2) * X.card ^ 2 :=
          h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpcr))
        rw [hm, hN]; exact_mod_cast this
      by_contra hlt
      push Not at hlt
      have h6 : 6 * A < e := by linarith
      have := pow_lt_pow_left₀ h6 (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
      have hcube : (6 * A) ^ 3 = 216 * (m ^ 2 * N ^ 2) := by rw [mul_pow, hA3]; norm_num
      have hp : 0 ≤ m ^ 2 * N ^ 2 := by positivity
      nlinarith
    · push Not at h4
      rw [hV] at h4
      have : (e : ℝ) < 4 * m := by rw [hm]; exact_mod_cast h4
      linarith
  have hI' : (incidences X C : ℝ) ≤ e + ∑ c ∈ C, ((cuts c).card : ℝ) := by exact_mod_cast hI
  rw [← hm, ← hN]
  linarith

end Drawing

end LeanAportes.Erdos1208.Incidence
