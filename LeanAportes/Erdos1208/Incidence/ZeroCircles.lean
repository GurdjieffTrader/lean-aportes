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

public import LeanAportes.Erdos1208.Incidence.Basic
public import LeanAportes.Erdos1208.Incidence.Circle

@[expose] public section

/-! # Circles inside the zero set of a polynomial

A nonzero `F : MvPolynomial (Fin 2) ℝ` of total degree at most `D` contains at most `D / 2`
distinct circles in its zero set. Seen as a polynomial in the first variable over `ℝ[y]`, `F` is
divisible by the monic quadratic `(x - a)² + (y - b)² - r²` of each circle on which it vanishes
(up to finitely many points), and the degree in `x` drops by two at each division. -/

namespace LeanAportes.Erdos1208.Incidence

open Polynomial

/-- Coefficients in `ℝ[y]`, written as `MvPolynomial (Fin 1) ℝ` to match `finSuccEquiv`. -/
abbrev Cf := MvPolynomial (Fin 1) ℝ

/-- Evaluation of `G ∈ ℝ[y][x]` at `(x, y)`. -/
noncomputable def evalPt (x y : ℝ) (G : Cf[X]) : ℝ :=
  (G.map (MvPolynomial.eval fun _ => y)).eval x

theorem evalPt_add (x y : ℝ) (G H : Cf[X]) : evalPt x y (G + H) = evalPt x y G + evalPt x y H := by
  simp [evalPt]

theorem evalPt_mul (x y : ℝ) (G H : Cf[X]) : evalPt x y (G * H) = evalPt x y G * evalPt x y H := by
  simp [evalPt]

/-- The monic quadratic of the circle of center `(a, b)` and radius `r`. -/
noncomputable def qc (a b r : ℝ) : Cf[X] :=
  X ^ 2 - C (MvPolynomial.C (2 * a)) * X +
    C ((MvPolynomial.X 0 - MvPolynomial.C b) ^ 2 + MvPolynomial.C (a ^ 2 - r ^ 2))

theorem evalPt_qc (a b r x y : ℝ) : evalPt x y (qc a b r) = (x - a) ^ 2 + (y - b) ^ 2 - r ^ 2 := by
  simp [evalPt, qc]
  ring

theorem natDegree_qc_lower (a b r : ℝ) :
    (- C (MvPolynomial.C (2 * a)) * X +
      C ((MvPolynomial.X 0 - MvPolynomial.C b) ^ 2 + MvPolynomial.C (a ^ 2 - r ^ 2)) : Cf[X]).degree
      < (X ^ 2 : Cf[X]).degree := by
  rw [degree_X_pow]
  have : (- C (MvPolynomial.C (2 * a)) * X +
      C ((MvPolynomial.X 0 - MvPolynomial.C b) ^ 2 + MvPolynomial.C (a ^ 2 - r ^ 2)) : Cf[X]).degree
      ≤ 1 := by compute_degree
  exact lt_of_le_of_lt this (by exact_mod_cast (show (1 : ℕ) < 2 by norm_num))

theorem qc_eq (a b r : ℝ) : qc a b r = X ^ 2 + (- C (MvPolynomial.C (2 * a)) * X +
    C ((MvPolynomial.X 0 - MvPolynomial.C b) ^ 2 + MvPolynomial.C (a ^ 2 - r ^ 2))) := by
  unfold qc; ring

theorem monic_qc (a b r : ℝ) : (qc a b r).Monic := by
  rw [qc_eq]
  exact (monic_X_pow 2).add_of_left (natDegree_qc_lower a b r)

theorem natDegree_qc (a b r : ℝ) : (qc a b r).natDegree = 2 := by
  rw [qc_eq, natDegree_add_eq_left_of_degree_lt (natDegree_qc_lower a b r), natDegree_X_pow]

/-- Univariate form of a coefficient. -/
noncomputable def toU (α : Cf) : ℝ[X] := MvPolynomial.aeval (fun _ => (X : ℝ[X])) α

theorem eval_toU (α : Cf) (y : ℝ) : (toU α).eval y = MvPolynomial.eval (fun _ => y) α := by
  have h : (Polynomial.evalRingHom y).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (X : ℝ[X]))).toRingHom =
      MvPolynomial.eval (fun _ => y) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun i => by simp)
  exact RingHom.congr_fun h α

theorem coeff_eq_zero_of_infinite {α : Cf}
    (h : Set.Infinite {y : ℝ | MvPolynomial.eval (fun _ => y) α = 0}) : α = 0 := by
  have hU : toU α = 0 := by
    apply eq_zero_of_infinite_isRoot
    convert h using 2 with y
    simp [IsRoot, eval_toU]
  apply MvPolynomial.funext
  intro x
  have hx : x = fun _ => x 0 := by funext i; fin_cases i; rfl
  rw [hx, ← eval_toU, hU, map_zero, Polynomial.eval_zero]

/-- A polynomial vanishing on a circle, up to finitely many points, is divisible by its quadratic. -/
theorem qc_dvd_of_vanish {a b r : ℝ} (hr : 0 < r) (G : Cf[X])
    (hfin : {z : ℝ × ℝ | (z.1 - a) ^ 2 + (z.2 - b) ^ 2 = r ^ 2 ∧ evalPt z.1 z.2 G ≠ 0}.Finite) :
    qc a b r ∣ G := by
  set R := G %ₘ qc a b r with hR
  have hdiv := modByMonic_add_div G (qc a b r)
  have hq1 : qc a b r ≠ 1 := by
    intro h
    have := natDegree_qc a b r
    rw [h, natDegree_one] at this
    omega
  have hRdeg : R.degree ≤ 1 := by
    have := natDegree_modByMonic_lt G (monic_qc a b r) hq1
    rw [natDegree_qc, ← hR] at this
    exact degree_le_of_natDegree_le (n := 1) (by omega)
  have hRform := eq_X_add_C_of_degree_le_one hRdeg
  -- `R` vanishes on the circle up to finitely many points
  have hRon : ∀ x y : ℝ, (x - a) ^ 2 + (y - b) ^ 2 = r ^ 2 → evalPt x y R = evalPt x y G := by
    intro x y hxy
    have := congrArg (evalPt x y) hdiv
    rw [evalPt_add, evalPt_mul, evalPt_qc] at this
    rw [← this, hxy, sub_self, zero_mul, add_zero]
  have hRval : ∀ x y : ℝ, evalPt x y R =
      MvPolynomial.eval (fun _ => y) (R.coeff 1) * x + MvPolynomial.eval (fun _ => y) (R.coeff 0) := by
    intro x y
    conv_lhs => rw [hRform]
    simp [evalPt]
  set Bad := Prod.snd '' {z : ℝ × ℝ | (z.1 - a) ^ 2 + (z.2 - b) ^ 2 = r ^ 2 ∧ evalPt z.1 z.2 G ≠ 0}
  have hBad : Bad.Finite := hfin.image _
  set Good := Set.Ioo (b - r) (b + r) \ Bad
  have hGood : Good.Infinite := (Set.Ioo_infinite (by linarith)).sdiff hBad
  have hkey : ∀ y ∈ Good, MvPolynomial.eval (fun _ => y) (R.coeff 1) = 0 ∧
      MvPolynomial.eval (fun _ => y) (R.coeff 0) = 0 := by
    intro y hy
    obtain ⟨⟨hy1, hy2⟩, hyB⟩ := hy
    have hlt : (y - b) ^ 2 < r ^ 2 := by nlinarith
    set s := Real.sqrt (r ^ 2 - (y - b) ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs2 : s ^ 2 = r ^ 2 - (y - b) ^ 2 := Real.sq_sqrt (by linarith)
    have hzero : ∀ x : ℝ, (x - a) ^ 2 = s ^ 2 → evalPt x y R = 0 := by
      intro x hx
      have hc : (x - a) ^ 2 + (y - b) ^ 2 = r ^ 2 := by rw [hx, hs2]; ring
      rw [hRon x y hc]
      by_contra hne
      exact hyB ⟨(x, y), ⟨hc, hne⟩, rfl⟩
    have h1 := hzero (a + s) (by ring)
    have h2 := hzero (a - s) (by ring)
    rw [hRval] at h1 h2
    have hα : MvPolynomial.eval (fun _ => y) (R.coeff 1) * (2 * s) = 0 := by linear_combination h1 - h2
    have hα0 := (mul_eq_zero.mp hα).resolve_right (by positivity)
    refine ⟨hα0, ?_⟩
    rw [hα0, zero_mul, zero_add] at h1
    exact h1
  have hc1 : R.coeff 1 = 0 :=
    coeff_eq_zero_of_infinite (hGood.mono fun y hy => (hkey y hy).1)
  have hc0 : R.coeff 0 = 0 :=
    coeff_eq_zero_of_infinite (hGood.mono fun y hy => (hkey y hy).2)
  have hR0 : R = 0 := by rw [hRform, hc1, hc0]; simp
  rw [← hR, hR0, zero_add] at hdiv
  exact ⟨_, hdiv.symm⟩

/-- Two distinct circles with positive radius meet in finitely many points. -/
theorem inter_finite {c c' : ℝ × ℝ × ℝ} (hc : 0 < c.2.2) (hc' : 0 < c'.2.2) (hne : c ≠ c') :
    {z : ℝ × ℝ | (z.1 - c.1) ^ 2 + (z.2 - c.2.1) ^ 2 = c.2.2 ^ 2 ∧
      (z.1 - c'.1) ^ 2 + (z.2 - c'.2.1) ^ 2 = c'.2.2 ^ 2}.Finite := by
  by_contra hinf
  obtain ⟨T, hT, hT3⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨p1, p2, p3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hT3
  have hm : ∀ p ∈ ({p1, p2, p3} : Finset (ℝ × ℝ)),
      (p.1 - c.1) ^ 2 + (p.2 - c.2.1) ^ 2 = c.2.2 ^ 2 ∧
      (p.1 - c'.1) ^ 2 + (p.2 - c'.2.1) ^ 2 = c'.2.2 ^ 2 := fun p hp => hT (by simpa using hp)
  have e1 := hm p1 (by simp)
  have e2 := hm p2 (by simp)
  have e3 := hm p3 (by simp)
  have hne' : ∀ {p q : ℝ × ℝ}, p ≠ q → p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    intro p q h
    by_contra hc
    push Not at hc
    exact h (Prod.ext hc.1 hc.2)
  obtain ⟨ha, hb⟩ := center_eq_of_three _ _ _ _ _ _ _ _ _ _ _ _ e1.1 e2.1 e3.1 e1.2 e2.2 e3.2
    (hne' h12) (hne' h13) (hne' h23)
  have hr : c.2.2 = c'.2.2 := by
    have h := e1.1
    rw [ha, hb, e1.2] at h
    exact ((sq_eq_sq₀ hc'.le hc.le).mp h).symm
  exact hne (Prod.ext ha (Prod.ext hb hr))

/-- Circles on which `G ≠ 0` has only finitely many nonzero points number at most `deg_x G / 2`. -/
theorem two_mul_card_le_natDegree (K : Finset (ℝ × ℝ × ℝ)) :
    ∀ G : Cf[X], G ≠ 0 → (∀ c ∈ K, 0 < c.2.2) →
      (∀ c ∈ K, {z : ℝ × ℝ | (z.1 - c.1) ^ 2 + (z.2 - c.2.1) ^ 2 = c.2.2 ^ 2 ∧
        evalPt z.1 z.2 G ≠ 0}.Finite) → 2 * K.card ≤ G.natDegree := by
  classical
  induction K using Finset.induction_on with
  | empty => intros; simp
  | insert c K hcK ih =>
    intro G hG hpos hfin
    obtain ⟨H, rfl⟩ := qc_dvd_of_vanish (hpos c (Finset.mem_insert_self c K)) G
      (hfin c (Finset.mem_insert_self c K))
    have hH : H ≠ 0 := by rintro rfl; exact hG (mul_zero _)
    have hdeg : (qc c.1 c.2.1 c.2.2 * H).natDegree = 2 + H.natDegree := by
      rw [(monic_qc _ _ _).natDegree_mul' hH, natDegree_qc]
    have hK := ih H hH (fun c' hc' => hpos c' (Finset.mem_insert_of_mem hc')) fun c' hc' => by
      have hcc' : c' ≠ c := fun h => hcK (h ▸ hc')
      refine ((hfin c' (Finset.mem_insert_of_mem hc')).union
        (inter_finite (hpos c' (Finset.mem_insert_of_mem hc')) (hpos c (Finset.mem_insert_self c K))
          hcc')).subset ?_
      rintro z ⟨hz, hzH⟩
      by_cases hzc : (z.1 - c.1) ^ 2 + (z.2 - c.2.1) ^ 2 = c.2.2 ^ 2
      · exact Or.inr ⟨hz, hzc⟩
      · refine Or.inl ⟨hz, ?_⟩
        rw [evalPt_mul, evalPt_qc]
        exact mul_ne_zero (sub_ne_zero.mpr hzc) hzH
    rw [Finset.card_insert_of_notMem hcK, hdeg]
    omega

/-- A nonzero polynomial of total degree at most `D` contains at most `D / 2` circles. -/
theorem two_mul_card_circles_le {F : MvPolynomial (Fin 2) ℝ} (hF0 : F ≠ 0) {D : ℕ}
    (hF : F.totalDegree ≤ D) (K : Finset (ℝ × ℝ × ℝ)) (hpos : ∀ c ∈ K, 0 < c.2.2)
    (hin : ∀ c ∈ K, ∀ z : Fin 2 → ℝ, OnCircle c.1 c.2.1 c.2.2 z → MvPolynomial.eval z F = 0) :
    2 * K.card ≤ D := by
  set G : Cf[X] := MvPolynomial.finSuccEquiv ℝ 1 F
  have hG : G ≠ 0 := by
    intro h
    exact hF0 ((MvPolynomial.finSuccEquiv ℝ 1).injective (h.trans (map_zero _).symm))
  have hev : ∀ x y : ℝ, evalPt x y G = MvPolynomial.eval ![x, y] F := by
    intro x y
    have h := MvPolynomial.eval_eq_eval_mv_eval' (fun _ : Fin 1 => y) x F
    have hxy : (Fin.cons x (fun _ : Fin 1 => y) : Fin (1 + 1) → ℝ) = ![x, y] := by
      funext i; fin_cases i <;> rfl
    rw [hxy] at h
    rw [h]
    rfl
  have h := two_mul_card_le_natDegree K G hG hpos fun c hc => by
    refine Set.Finite.subset Set.finite_empty ?_
    rintro z ⟨hz, hzne⟩
    exact hzne (by rw [hev]; exact hin c hc _ (by simpa [OnCircle] using hz))
  have hdeg : G.natDegree ≤ D := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree F 0).trans hF
  omega

end LeanAportes.Erdos1208.Incidence
