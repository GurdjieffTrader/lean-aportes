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

public import LeanAportes.Erdos1208.Incidence.Guth
public import LeanAportes.Erdos1208.Incidence.Circle
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic

@[expose] public section

/-! # Circles lifted to `ℝ³` by the slope

The circle of center `(a, b)` and radius `r` is lifted to the curve
`{(s, x, y) : (x - a)² + (y - b)² = r², s (y - b) + (x - a) = 0}`, where `s` is the slope of the
tangent. It is the circle without its two points with horizontal radius, raised to the height of
its slope. It has dimension at most `1`, and a polynomial of degree `D` that does not vanish on it
has at most `4D` zeros on it. -/

namespace LeanAportes.Erdos1208.Incidence

open MvPolynomial

/-- The two equations of the lifted circle. -/
noncomputable def liftPolys (a b r : ℝ) : Fin 2 → MvPolynomial (Fin 3) ℝ :=
  ![(X 1 - C a) ^ 2 + (X 2 - C b) ^ 2 - C (r ^ 2), X 0 * (X 2 - C b) + (X 1 - C a)]

/-- The lifted circle. -/
noncomputable def liftSet (a b r : ℝ) : Set (Fin 3 → ℝ) := TauCeti.affineZeroLocus (liftPolys a b r)

theorem cons3_zero (t : ℝ) (v : Fin 2 → ℝ) : (Fin.cons t v : Fin 3 → ℝ) 0 = t := rfl
theorem cons3_one (t : ℝ) (v : Fin 2 → ℝ) : (Fin.cons t v : Fin 3 → ℝ) 1 = v 0 := rfl
theorem cons3_two (t : ℝ) (v : Fin 2 → ℝ) : (Fin.cons t v : Fin 3 → ℝ) 2 = v 1 := rfl

theorem mem_liftSet {a b r : ℝ} {p : Fin 3 → ℝ} :
    p ∈ liftSet a b r ↔ (p 1 - a) ^ 2 + (p 2 - b) ^ 2 = r ^ 2 ∧ p 0 * (p 2 - b) + (p 1 - a) = 0 := by
  simp only [liftSet, TauCeti.mem_affineZeroLocus, Fin.forall_fin_two, liftPolys,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_pow, eval_X, eval_C]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

/-- The lift of a point of the plane: its slope on the circle of center `(a, b)`, then the point. -/
noncomputable def liftPt (a b : ℝ) (v : Fin 2 → ℝ) : Fin 3 → ℝ :=
  Fin.cons (-(v 0 - a) / (v 1 - b)) v

theorem liftPt_mem {a b r : ℝ} {v : Fin 2 → ℝ} (hv : OnCircle a b r v) (hb : v 1 ≠ b) :
    liftPt a b v ∈ liftSet a b r := by
  rw [mem_liftSet]
  simp only [liftPt, cons3_zero, cons3_one, cons3_two]
  refine ⟨hv, ?_⟩
  have : v 1 - b ≠ 0 := sub_ne_zero.mpr hb
  field_simp
  ring

theorem onCircle_of_mem_liftSet {a b r : ℝ} {t : ℝ} {v : Fin 2 → ℝ}
    (h : (Fin.cons t v : Fin 3 → ℝ) ∈ liftSet a b r) : OnCircle a b r v :=
  (mem_liftSet.mp h).1

theorem totalDegree_X_sub_C_le3 (i : Fin 3) (a : ℝ) :
    (X i - C a : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_X i).le (by simp))

theorem totalDegree_liftPolys_le (a b r : ℝ) (i : Fin 2) : (liftPolys a b r i).totalDegree ≤ 2 := by
  fin_cases i
  · show ((X 1 - C a) ^ 2 + (X 2 - C b) ^ 2 - C (r ^ 2) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) (by rw [totalDegree_C]; norm_num))
    · exact (totalDegree_pow _ 2).trans (by have := totalDegree_X_sub_C_le3 1 a; omega)
    · exact (totalDegree_pow _ 2).trans (by have := totalDegree_X_sub_C_le3 2 b; omega)
  · show (X 0 * (X 2 - C b) + (X 1 - C a) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · have := totalDegree_X_sub_C_le3 2 b
      rw [totalDegree_X]; omega
    · have := totalDegree_X_sub_C_le3 1 a; omega

/-- The circle in the plane. -/
def circ2 (a b r : ℝ) : Set (Fin 2 → ℝ) := {v | OnCircle a b r v}

theorem isSemialgebraic_circ2 (a b r : ℝ) : TauCeti.IsSemialgebraic (circ2 a b r) := by
  have : circ2 a b r = {v : Fin 2 → ℝ |
      eval v ((X 0 - C a) ^ 2 + (X 1 - C b) ^ 2 - C (r ^ 2) : MvPolynomial (Fin 2) ℝ) = 0} := by
    ext v
    simp only [circ2, OnCircle, Set.mem_ofPred_eq, map_add, map_sub, map_pow, eval_X, eval_C]
    constructor <;> intro h <;> linarith
  rw [this]
  exact TauCeti.isSemialgebraic_eval_eq_zero _

theorem isSemialgebraic_liftSet (a b r : ℝ) : TauCeti.IsSemialgebraic (liftSet a b r) := by
  have : liftSet a b r = {p | eval p (liftPolys a b r 0) = 0} ∩ {p | eval p (liftPolys a b r 1) = 0} := by
    ext p
    simp only [liftSet, TauCeti.mem_affineZeroLocus, Fin.forall_fin_two, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
  rw [this]
  exact (TauCeti.isSemialgebraic_eval_eq_zero _).inter (TauCeti.isSemialgebraic_eval_eq_zero _)

theorem semialgebraicDim_circ2_le (a b r : ℝ) :
    TauCeti.semialgebraicDim (circ2 a b r) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  have hfin : ∀ x : Fin 1 → ℝ, {t : ℝ | (Fin.cons t x : Fin 2 → ℝ) ∈ circ2 a b r}.Finite := by
    intro x
    set K := r ^ 2 - (x 0 - b) ^ 2
    refine (Set.toFinite ({a + Real.sqrt K, a - Real.sqrt K} : Set ℝ)).subset fun t ht => ?_
    simp only [circ2, OnCircle, Set.mem_ofPred_eq] at ht
    have h0 : (Fin.cons t x : Fin 2 → ℝ) 0 = t := rfl
    have h1 : (Fin.cons t x : Fin 2 → ℝ) 1 = x 0 := rfl
    rw [h0, h1] at ht
    have hK : (t - a) ^ 2 = Real.sqrt K ^ 2 := by
      rw [Real.sq_sqrt (by simp only [K]; nlinarith [sq_nonneg (t - a)])]
      simp only [K]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hK with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by simp only [Set.mem_singleton_iff]; linarith)
  rw [← (isSemialgebraic_circ2 a b r).semialgebraicDim_image_tail_of_finite hfin]
  exact TauCeti.semialgebraicDim_le _

/-- **The lifted circle is a curve.** -/
theorem semialgebraicDim_liftSet_le {a b r : ℝ} (hr : r ≠ 0) :
    TauCeti.semialgebraicDim (liftSet a b r) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  have hfin : ∀ v : Fin 2 → ℝ, {t : ℝ | (Fin.cons t v : Fin 3 → ℝ) ∈ liftSet a b r}.Finite := by
    intro v
    refine (Set.toFinite ({-(v 0 - a) / (v 1 - b)} : Set ℝ)).subset fun t ht => ?_
    rw [Set.mem_ofPred_eq, mem_liftSet, cons3_zero, cons3_one, cons3_two] at ht
    obtain ⟨h1, h2⟩ := ht
    by_cases hb : v 1 - b = 0
    · exfalso
      rw [hb, mul_zero, zero_add] at h2
      rw [h2, hb] at h1
      exact hr (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith))
    · rw [Set.mem_singleton_iff, eq_div_iff hb]
      linarith
  rw [← (isSemialgebraic_liftSet a b r).semialgebraicDim_image_tail_of_finite hfin]
  refine le_trans ?_ (semialgebraicDim_circ2_le a b r)
  refine TauCeti.semialgebraicDim_le_of_isEmbedding
    (g := fun x : (Fin.tail '' liftSet a b r) => (x : Fin 2 → ℝ)) Topology.IsEmbedding.subtypeVal ?_
  rintro _ ⟨⟨_, p, hp, rfl⟩, rfl⟩
  have := (mem_liftSet.mp hp).1
  exact this

open Polynomial in
/-- `(2t)^D (1 + t²)^D f(s(t), φ(t))` as a polynomial in `t`, with `s(t) = (t² - 1) / (2t)` the
slope at the point `φ(t)` of the stereographic parametrization. -/
noncomputable def restrS (f : MvPolynomial (Fin 3) ℝ) (D : ℕ) (a b r : ℝ) : ℝ[X] :=
  ∑ m ∈ f.support, Polynomial.C (f.coeff m) * (Polynomial.X ^ 2 - 1) ^ (m 0) * (Polynomial.C 2 * Polynomial.X) ^ (D - m 0) *
    (Polynomial.C a * (1 + Polynomial.X ^ 2) + Polynomial.C r * (1 - Polynomial.X ^ 2)) ^ (m 1) *
    (Polynomial.C b * (1 + Polynomial.X ^ 2) + Polynomial.C (2 * r) * Polynomial.X) ^ (m 2) * (1 + Polynomial.X ^ 2) ^ (D - m 1 - m 2)

theorem support_deg_le3 {f : MvPolynomial (Fin 3) ℝ} {D : ℕ} (hf : f.totalDegree ≤ D)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ f.support) : m 0 + m 1 + m 2 ≤ D := by
  have h := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h
  omega

theorem slope_stereo {a b r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) :
    -(stereo a b r t 0 - a) / (stereo a b r t 1 - b) = (t ^ 2 - 1) / (2 * t) := by
  rw [stereo_zero, stereo_one]
  have hw := one_add_sq_pos t
  field_simp
  ring

theorem eval_restrS {f : MvPolynomial (Fin 3) ℝ} {D : ℕ} (hf : f.totalDegree ≤ D) (a b r : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    (restrS f D a b r).eval t = (2 * t) ^ D * (1 + t ^ 2) ^ D *
      MvPolynomial.eval (Fin.cons ((t ^ 2 - 1) / (2 * t)) (stereo a b r t)) f := by
  rw [MvPolynomial.eval_eq', Finset.mul_sum, restrS, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmD := support_deg_le3 hf hm
  have hw := one_add_sq_pos t
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_sub]
  rw [Fin.prod_univ_succ, Fin.prod_univ_two]
  simp only [Fin.cons_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [cons3_one, cons3_two, stereo_zero, stereo_one]
  have hD1 : D = m 0 + (D - m 0) := by omega
  have hD2 : D = m 1 + m 2 + (D - m 1 - m 2) := by omega
  have e0 : a + r * (1 - t ^ 2) / (1 + t ^ 2) = (a * (1 + t ^ 2) + r * (1 - t ^ 2)) / (1 + t ^ 2) := by
    field_simp
  have e1 : b + 2 * r * t / (1 + t ^ 2) = (b * (1 + t ^ 2) + 2 * r * t) / (1 + t ^ 2) := by
    field_simp
  rw [e0, e1, div_pow, div_pow, div_pow]
  conv_rhs => rw [show (2 * t) ^ D * (1 + t ^ 2) ^ D = (2 * t) ^ (m 0 + (D - m 0)) *
    (1 + t ^ 2) ^ (m 1 + m 2 + (D - m 1 - m 2)) by rw [← hD1, ← hD2]]
  rw [pow_add, pow_add, pow_add]
  field_simp

open Polynomial in
theorem natDegree_restrS (f : MvPolynomial (Fin 3) ℝ) {D : ℕ} (hf : f.totalDegree ≤ D) (a b r : ℝ) :
    (restrS f D a b r).natDegree ≤ 4 * D := by
  unfold restrS
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hmD := support_deg_le3 hf hm
  have hP : (Polynomial.X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have hT : (Polynomial.C 2 * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have hA : (Polynomial.C a * (1 + Polynomial.X ^ 2) + Polynomial.C r * (1 - Polynomial.X ^ 2) : ℝ[X]).natDegree ≤ 2 := by
    compute_degree
  have hB : (Polynomial.C b * (1 + Polynomial.X ^ 2) + Polynomial.C (2 * r) * Polynomial.X : ℝ[X]).natDegree ≤ 2 := by
    compute_degree
  have hW : (1 + Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  calc _ ≤ ((((0 + m 0 * 2) + (D - m 0) * 1) + m 1 * 2) + m 2 * 2) + (D - m 1 - m 2) * 2 := by
        refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_pow_le_of_le _ hW))
        refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_pow_le_of_le _ hB))
        refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_pow_le_of_le _ hA))
        refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_pow_le_of_le _ hT))
        refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_pow_le_of_le _ hP))
        rw [natDegree_C]
    _ ≤ 4 * D := by omega

theorem param_ne_zero_of {a b r : ℝ} {v : Fin 2 → ℝ} (hv : OnCircle a b r v) (hb : v 1 ≠ b) :
    v 0 - a + r ≠ 0 ∧ param a b r v ≠ 0 := by
  have hq : v 0 - a + r ≠ 0 := param_ne_of_ne hv fun h => hb (by rw [h]; rfl)
  exact ⟨hq, div_ne_zero (sub_ne_zero.mpr hb) hq⟩

theorem liftPt_eq {a b r : ℝ} (hr : r ≠ 0) {v : Fin 2 → ℝ} (hv : OnCircle a b r v) (hb : v 1 ≠ b) :
    liftPt a b v = Fin.cons ((param a b r v ^ 2 - 1) / (2 * param a b r v))
      (stereo a b r (param a b r v)) := by
  obtain ⟨hq, ht⟩ := param_ne_zero_of hv hb
  have h1 := slope_stereo (a := a) (b := b) hr ht
  rw [stereo_param hv hq] at h1 ⊢
  unfold liftPt
  rw [h1]

/-- **Zeros on a lifted circle.** A polynomial of degree at most `D` that does not vanish at some
point of a lifted circle vanishes at most at `4D` of its points. -/
theorem card_zeros_on_lift {f : MvPolynomial (Fin 3) ℝ} {D : ℕ} (hf : f.totalDegree ≤ D)
    {a b r : ℝ} (hr : r ≠ 0) {v₀ : Fin 2 → ℝ} (hv₀ : OnCircle a b r v₀) (hb₀ : v₀ 1 ≠ b)
    (hf₀ : MvPolynomial.eval (liftPt a b v₀) f ≠ 0) (S : Finset (Fin 2 → ℝ))
    (hS : ∀ v ∈ S, OnCircle a b r v ∧ v 1 ≠ b ∧ MvPolynomial.eval (liftPt a b v) f = 0) :
    S.card ≤ 4 * D := by
  classical
  have hev : ∀ v, OnCircle a b r v → v 1 ≠ b →
      (restrS f D a b r).eval (param a b r v) = (2 * param a b r v) ^ D *
        (1 + param a b r v ^ 2) ^ D * MvPolynomial.eval (liftPt a b v) f := by
    intro v hv hb
    rw [eval_restrS hf a b r (param_ne_zero_of hv hb).2, liftPt_eq hr hv hb]
  have hG : restrS f D a b r ≠ 0 := by
    intro h
    have := hev v₀ hv₀ hb₀
    rw [h, Polynomial.eval_zero] at this
    have ht := (param_ne_zero_of hv₀ hb₀).2
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero ht))
      (pow_ne_zero _ (one_add_sq_pos _).ne')) hf₀) this.symm
  have hroots : S.card ≤ (restrS f D a b r).roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (param a b r) ?_ ?_
    · intro v hv
      obtain ⟨hvc, hvb, hvf⟩ := hS v hv
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hG, Polynomial.IsRoot.def, hev v hvc hvb, hvf, mul_zero]
    · intro v hv w hw h
      obtain ⟨hvc, hvb, -⟩ := hS v hv
      obtain ⟨hwc, hwb, -⟩ := hS w hw
      rw [← stereo_param hvc (param_ne_zero_of hvc hvb).1,
        ← stereo_param hwc (param_ne_zero_of hwc hwb).1]
      exact congrArg _ h
  have hdeg : (restrS f D a b r).roots.toFinset.card ≤ 4 * D :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (natDegree_restrS f hf a b r))
  omega

theorem onCircle_of_liftSet_eq {a b r a' b' r' : ℝ} (h : liftSet a b r = liftSet a' b' r')
    {v : Fin 2 → ℝ} (hv : OnCircle a b r v) (hb : v 1 ≠ b) : OnCircle a' b' r' v := by
  have := liftPt_mem hv hb
  rw [h] at this
  exact onCircle_of_mem_liftSet this

/-- **Different circles have different lifts.** -/
theorem eq_of_liftSet_eq {a b r a' b' r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : liftSet a b r = liftSet a' b' r') : a = a' ∧ b = b' ∧ r = r' := by
  have h1 := onCircle_of_liftSet_eq h (v := ![a, b + r]) (by simp [OnCircle])
    (by simp; exact hr.ne')
  have h2 := onCircle_of_liftSet_eq h (v := ![a, b - r]) (by simp [OnCircle])
    (by simp; exact hr.ne')
  have h3 := onCircle_of_liftSet_eq h (v := ![a + 3 * r / 5, b + 4 * r / 5])
    (by simp [OnCircle]; ring) (by simp; exact hr.ne')
  simp only [OnCircle, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3
  obtain ⟨ha, hb⟩ := center_eq_of_three a (b + r) a (b - r) (a + 3 * r / 5) (b + 4 * r / 5) a b r a' b' r'
    (by ring) (by ring) (by ring) h1 h2 h3 (Or.inr (by intro h; linarith))
    (Or.inl (by intro h; linarith)) (Or.inl (by intro h; linarith))
  subst ha hb
  refine ⟨rfl, rfl, ?_⟩
  have : r ^ 2 = r' ^ 2 := by linarith
  exact (sq_eq_sq₀ hr.le hr'.le).mp this

end LeanAportes.Erdos1208.Incidence
