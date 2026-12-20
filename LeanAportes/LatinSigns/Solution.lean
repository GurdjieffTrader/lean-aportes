/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib

@[expose] public section

/-! The definitions `LatinSquare`, `rowPerm`, `colPerm`, `sign`, `numEven` and `numOdd`, the instance
`Fintype (LatinSquare n)` and the statement `alon_tarsi.variants.square_root_cancellation` are copied
verbatim from google-deepmind/formal-conjectures (commit eba4bb653),
FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean and
FormalConjectures/Other/EvenOddLatinSquares.lean, without the `@[category]` attribute.

* [Al17] L. Alpoge, *Square-root cancellation for the signs of Latin squares*. Combinatorica 37
  (2017), pp. 137--142. arXiv:1412.7574. -/

variable {n : ℕ}

/--
A latin square of order `n` is an `n × n` matrix with entries in `Fin n` such that each symbol
appears exactly once in every row and exactly once in every column.
-/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  /-- Each row is a permutation of `Fin n`. -/
  row_injective : ∀ i, Function.Injective (mat i)
  /-- Each column is a permutation of `Fin n`. -/
  col_injective : ∀ j, Function.Injective (mat.transpose j)

set_option backward.isDefEq.respectTransparency false in
/--
There are finitely many latin squares of order `n`, since each is determined by a matrix in
the finite type `Matrix (Fin n) (Fin n) (Fin n)`. This is useful for defining the maximum number of
transversals over all latin squares of order `n`.
-/
instance : Fintype (LatinSquare n) :=
  Fintype.ofEquiv
    {mat : Matrix (Fin n) (Fin n) (Fin n) //
      (∀ i, Function.Injective (mat i)) ∧ (∀ j, Function.Injective (mat.transpose j))}
    { toFun     := fun ⟨mat, h⟩ => ⟨mat, h.1, h.2⟩
      invFun    := fun L => ⟨L.mat, L.row_injective, L.col_injective⟩
      left_inv  := fun _ => rfl
      right_inv := fun _ => rfl }

namespace EvenOddLatinSquares

/-- The `i`-th row of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def rowPerm (L : LatinSquare n) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat i) (Finite.injective_iff_bijective.mp (L.row_injective i))

/-- The `j`-th column of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def colPerm (L : LatinSquare n) (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat.transpose j) (Finite.injective_iff_bijective.mp (L.col_injective j))

/-- The sign of a latin square: the product of the signs of all its rows and all its columns. -/
noncomputable def sign (L : LatinSquare n) : ℤˣ :=
  (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)

/-- The number $ELS(n)$ of even latin squares of order $n$. -/
noncomputable def numEven (n : ℕ) : ℕ := Nat.card {L : LatinSquare n // sign L = 1}

/-- The number $OLS(n)$ of odd latin squares of order $n$. -/
noncomputable def numOdd (n : ℕ) : ℕ := Nat.card {L : LatinSquare n // sign L = -1}

end EvenOddLatinSquares

/-!
# Square-root cancellation for the signs of Latin squares

Alpoge (Combinatorica 37, 2017): the numbers of even and odd Latin squares of order `n` differ by at
most `L(n) ^ (1 / 2 + o(1))`, where `L(n)` is the number of Latin squares of order `n`.

* `abs_signed_le`: the difference is at most `n ^ (n² / 2)`. Up to a sign it is the average of
  `det ε ^ n * ∏ ε i j` over the `n × n` matrices `ε` with entries `1` and `-1`, and Hadamard's
  inequality bounds each determinant by `n ^ (n / 2)`.
* `permanent_ge`: the permanent of a doubly stochastic matrix is at least `exp (-n)`, a weak form of
  van der Waerden's conjecture, with Gurvits's proof by the capacity of stable polynomials
  (`coeff_ge`).
* `card_rect_ge`: hence `L(n)` is at least `(n! / exp n) ^ n`, adding one row at a time.
-/

namespace LatinSigns

open Finset Equiv Function

/- ### The capacity of a stable polynomial -/

section Capacity

open MvPolynomial

/-- The polynomial has no zero with all real parts nonnegative and one of them positive. -/
def Stable {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, 0 ≤ (z i).re) → (∃ i, 0 < (z i).re) → aeval z f ≠ 0

/-- The polynomial in the first variable when the others take the values `z`. -/
noncomputable def slice {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ} (z : Fin n → A)
    (f : MvPolynomial (Fin (n + 1)) ℝ) : Polynomial A :=
  (finSuccEquiv ℝ n f).map (aeval z : MvPolynomial (Fin n) ℝ →ₐ[ℝ] A).toRingHom

lemma eval_slice {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ} (z : Fin n → A) (w : A)
    (f : MvPolynomial (Fin (n + 1)) ℝ) :
    (slice z f).eval w = aeval (Fin.cons w z : Fin (n + 1) → A) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [slice, finSuccEquiv_apply]
  | add p q hp hq =>
    simp only [slice, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [slice, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

lemma coeff_slice {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ} (z : Fin n → A)
    (f : MvPolynomial (Fin (n + 1)) ℝ) (i : ℕ) :
    (slice z f).coeff i = aeval z ((finSuccEquiv ℝ n f).coeff i) := by
  simp [slice]

/-- For a homogeneous polynomial, the top coefficient of every slice is the value at `(1, 0)`. -/
lemma coeff_top {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ} (z : Fin n → A)
    {f : MvPolynomial (Fin (n + 1)) ℝ} (hf : f.IsHomogeneous (n + 1)) :
    (slice z f).coeff (n + 1) = aeval (Fin.cons 1 0 : Fin (n + 1) → A) f := by
  have h0 : ∀ i, (slice (0 : Fin n → A) f).coeff i =
      algebraMap ℝ A (f.coeff ((0 : Fin n →₀ ℕ).cons i)) := by
    intro i
    rw [coeff_slice, aeval_zero, ← finSuccEquiv_coeff_coeff]
    rfl
  have h1 : slice (0 : Fin n → A) f =
      Polynomial.monomial (n + 1) (algebraMap ℝ A (f.coeff ((0 : Fin n →₀ ℕ).cons (n + 1)))) := by
    ext i
    by_cases h : n + 1 = i
    · subst h
      simp [h0]
    · rw [h0, hf.coeff_eq_zero, map_zero, Polynomial.coeff_monomial]
      · simp [Finsupp.single_apply, h]
      · intro h2
        apply h
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at h2
        simp at h2
        omega
  have h2 : (finSuccEquiv ℝ n f).coeff (n + 1) =
      C (f.coeff ((0 : Fin n →₀ ℕ).cons (n + 1))) := by
    have h3 := hf.finSuccEquiv_coeff_isHomogeneous (n + 1) 0 (by omega)
    have h4 := (totalDegree_eq_zero_iff_eq_C (p := (finSuccEquiv ℝ n f).coeff (n + 1))).1
      (Nat.le_zero.1 h3.totalDegree_le)
    rw [h4, finSuccEquiv_coeff_coeff]
  rw [← eval_slice, h1, coeff_slice, h2, Polynomial.eval_monomial, one_pow, mul_one, aeval_C]

lemma aeval_smul_of_homogeneous {n d : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d)
    (c : ℂ) (z : Fin n → ℂ) : aeval (fun i => c * z i) f = c ^ d * aeval z f := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have h := hf (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
  simp_rw [mul_pow]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, h]
  ring

lemma re_sum_pos (s : Multiset ℂ) (h : ∀ w ∈ s, w.re < 0) :
    0 ≤ ((s.map fun w => 1 / (0 - w)).sum).re ∧
      (s ≠ 0 → 0 < ((s.map fun w => 1 / (0 - w)).sum).re) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := (ih fun w hw => h w (Multiset.mem_cons_of_mem hw)).1
    have h2 := h a (Multiset.mem_cons_self a s)
    have h3 : 0 < (1 / (0 - a)).re := by
      rw [zero_sub, one_div, Complex.inv_re, Complex.neg_re]
      refine div_pos (by linarith) (Complex.normSq_pos.2 ?_)
      intro h0
      rw [neg_eq_zero] at h0
      simp [h0] at h2
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
    exact ⟨by linarith, fun _ => by linarith⟩

variable {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}

lemma slice_eval_ne (hS : Stable f) {z : Fin n → ℂ} (h0 : ∀ i, 0 ≤ (z i).re)
    (h1 : ∃ i, 0 < (z i).re) {w : ℂ} (hw : 0 ≤ w.re) : (slice z f).eval w ≠ 0 := by
  rw [eval_slice]
  refine hS _ (fun i => ?_) ?_
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hw
    · simpa using h0 j
  · obtain ⟨i, hi⟩ := h1
    exact ⟨i.succ, by simpa using hi⟩

/-- Stability passes to the coefficient of the first power of the first variable. -/
lemma Stable.step (hf : f.IsHomogeneous (n + 1)) (hS : Stable f) :
    Stable ((finSuccEquiv ℝ n f).coeff 1) := by
  intro z h0 h1 hz
  set r := slice z f with hr
  have hne : ∀ w : ℂ, 0 ≤ w.re → r.eval w ≠ 0 := fun w hw => slice_eval_ne hS h0 h1 hw
  have hr0 := hne 0 (by simp)
  have htop : r.coeff (n + 1) ≠ 0 := by
    rw [hr, coeff_top z hf]
    refine hS _ (fun i => ?_) ⟨0, by simp⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hdeg : r.natDegree ≠ 0 := by
    have := Polynomial.le_natDegree_of_ne_zero htop
    omega
  have hs := (IsAlgClosed.splits r).eval_derivative_div_eval_of_ne_zero hr0
  have hd : r.derivative.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hr, coeff_slice]
    simp [hz]
  rw [hd, zero_div] at hs
  have hroots : r.roots ≠ 0 := by
    intro h
    apply hdeg
    rw [← (IsAlgClosed.splits r).natDegree_eq_card_roots.symm, h]
    rfl
  have h2 := (re_sum_pos r.roots fun w hw => by
    by_contra h
    exact hne w (not_lt.1 h) (Polynomial.isRoot_of_mem_roots hw)).2 hroots
  rw [← hs] at h2
  simp at h2

/-- The zeros of the slice at a positive point are negative real numbers. -/
lemma root_real (hf : f.IsHomogeneous (n + 1)) (hS : Stable f) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hn : Nonempty (Fin n)) {w : ℂ}
    (hw : (slice (fun i => (x i : ℂ)) f).eval w = 0) : w.im = 0 ∧ w.re < 0 := by
  have hre : w.re < 0 := by
    by_contra h
    exact slice_eval_ne hS (fun i => by simpa using (hx i).le)
      ⟨hn.some, by simpa using hx hn.some⟩ (not_lt.1 h) hw
  refine ⟨?_, hre⟩
  by_contra him
  have habs : 0 < ‖w‖ + w.re := by
    have h1 : |w.re| < ‖w‖ := Complex.abs_re_lt_norm.2 him
    have := neg_abs_le w.re
    linarith
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at him
  set c : ℂ := ‖w‖ + (starRingEnd ℂ) w with hc
  have hcre : c.re = ‖w‖ + w.re := by simp [hc]
  have hcw : (c * w).re = ‖w‖ * (w.re + ‖w‖) := by
    have h1 : c * w = ‖w‖ * w + (Complex.normSq w : ℂ) := by
      rw [hc, add_mul, mul_comm ((starRingEnd ℂ) w) w, Complex.mul_conj]
    rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  have h2 := aeval_smul_of_homogeneous hf c (Fin.cons w fun i => (x i : ℂ))
  rw [← eval_slice, hw, mul_zero] at h2
  refine hS _ (fun i => ?_) ⟨(hn.some).succ, ?_⟩ h2
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, hcw]
      exact mul_nonneg hw0.le (by linarith)
    · rw [Fin.cons_succ, Complex.re_mul_ofReal, hcre]
      exact mul_nonneg habs.le (hx j).le
  · rw [Fin.cons_succ, Complex.re_mul_ofReal, hcre]
    exact mul_pos habs (hx _)

/-- The capacity loses at most a factor `e` when the first variable is removed. -/
lemma capacity_step (hf : f.IsHomogeneous (n + 1)) (hS : Stable f) {a : ℝ} (ha : 0 < a)
    (hcap : ∀ x : Fin (n + 1) → ℝ, (∀ i, 0 < x i) → a * ∏ i, x i ≤ aeval x f)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    a * Real.exp (-1) * ∏ i, x i ≤ aeval x ((finSuccEquiv ℝ n f).coeff 1) := by
  have hcap' : ∀ t : ℝ, 0 < t → a * (t * ∏ i, x i) ≤ (slice x f).eval t := by
    intro t ht
    have h1 := hcap (Fin.cons t x) (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht
      · simpa using hx j)
    rwa [Fin.prod_cons, ← eval_slice] at h1
  have hP : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · obtain rfl : n = 0 := Fin.isEmpty_iff.1 hn
    have h1 := hcap (Fin.cons 1 0) (fun i => by
      refine Fin.cases ?_ (fun j => j.elim0) i
      simp)
    rw [← coeff_top x hf, coeff_slice] at h1
    refine le_trans ?_ h1
    have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    simp only [univ_eq_empty, prod_empty, Fin.prod_univ_succ, Fin.cons_zero, mul_one]
    nlinarith
  set z : Fin n → ℂ := fun i => (x i : ℂ) with hz
  set r := slice z f with hr
  have hcast : ∀ g : MvPolynomial (Fin n) ℝ, aeval z g = ((aeval x g : ℝ) : ℂ) := fun g => by
    have := (aeval_algebraMap_apply ℂ x g)
    rw [Complex.coe_algebraMap] at this
    exact this
  have hrt : ∀ t : ℝ, r.eval (t : ℂ) = (((slice x f).eval t : ℝ) : ℂ) := by
    intro t
    rw [hr, eval_slice, eval_slice]
    have := (aeval_algebraMap_apply ℂ (Fin.cons t x : Fin (n + 1) → ℝ) f)
    rw [Complex.coe_algebraMap] at this
    rw [← this]
    congr 2
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hz]
  have hroot : ∀ w ∈ r.roots, w.im = 0 ∧ w.re < 0 := fun w hw =>
    root_real hf hS hx hn (Polynomial.isRoot_of_mem_roots hw)
  have hr0 : r.eval 0 ≠ 0 := slice_eval_ne hS (fun i => by simpa [hz] using (hx i).le)
    ⟨hn.some, by simpa [hz] using hx hn.some⟩ (by simp)
  -- the reciprocals of the zeros, with the sign changed
  set m : Multiset ℝ := r.roots.map fun w => (-w.re)⁻¹ with hm
  have hmpos : ∀ c ∈ m, 0 < c := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hc
    exact inv_pos.2 (by linarith [(hroot w hw).2])
  have hwre : ∀ w ∈ r.roots, w = ((w.re : ℝ) : ℂ) := fun w hw =>
    Complex.ext (by simp) (by simpa using (hroot w hw).1)
  have hprod : ∀ t : ℝ, (slice x f).eval t = (slice x f).eval 0 * (m.map fun c => 1 + t * c).prod := by
    intro t
    have h1 := (IsAlgClosed.splits r).eq_prod_roots
    have h2 : ∀ u : ℂ, r.eval u = r.leadingCoeff * (r.roots.map fun w => u - w).prod := by
      intro u
      conv_lhs => rw [h1]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      simp
    have h3 : (r.roots.map fun w => (t : ℂ) - w).prod =
        (r.roots.map fun w => (0 : ℂ) - w).prod *
          (((m.map fun c => 1 + t * c).prod : ℝ) : ℂ) := by
      have h4 : (((m.map fun c => 1 + t * c).prod : ℝ) : ℂ) =
          (r.roots.map fun w => ((1 + t * (-w.re)⁻¹ : ℝ) : ℂ)).prod := by
        rw [hm, Multiset.map_map, ← Complex.ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
        rfl
      rw [h4, ← Multiset.prod_map_mul]
      refine congrArg _ (Multiset.map_congr rfl fun w hw => ?_)
      have h5 : w.re ≠ 0 := (hroot w hw).2.ne
      have h6 := hwre w hw
      generalize w.re = y at h5 h6
      subst h6
      norm_cast
      field_simp
      ring
    have h4 := hrt t
    have h5 := hrt 0
    rw [Complex.ofReal_zero] at h5
    rw [h2, h3, ← mul_assoc, ← h2, h5] at h4
    exact_mod_cast h4.symm
  have hder : aeval x ((finSuccEquiv ℝ n f).coeff 1) = (slice x f).eval 0 * m.sum := by
    have h1 := (IsAlgClosed.splits r).eval_derivative_div_eval_of_ne_zero hr0
    have h2 : r.derivative.eval 0 = ((aeval x ((finSuccEquiv ℝ n f).coeff 1) : ℝ) : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hr, coeff_slice,
        ← hcast]
      simp
    have h3 : (r.roots.map fun w => 1 / (0 - w)).sum = ((m.sum : ℝ) : ℂ) := by
      rw [hm, ← Complex.ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun w hw => ?_)
      conv_lhs => rw [hwre w hw]
      simp
    have h5 := hrt 0
    rw [Complex.ofReal_zero] at h5
    rw [h3, h2, div_eq_iff hr0, h5] at h1
    have h6 := mul_comm (m.sum : ℂ) (((slice x f).eval 0 : ℝ) : ℂ)
    rw [h6] at h1
    exact_mod_cast h1
  have hge : ∀ s : Multiset ℝ, (∀ c ∈ s, 0 < c) → ∀ t : ℝ, 0 < t →
      0 < (s.map fun c => 1 + t * c).prod ∧
      (s.map fun c => 1 + t * c).prod ≤ Real.exp (t * s.sum) := by
    intro s hs t ht
    induction s using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      obtain ⟨h1, h2⟩ := ih fun d hd => hs d (Multiset.mem_cons_of_mem hd)
      have h3 := mul_pos ht (hs c (Multiset.mem_cons_self c s))
      have h4 := Real.add_one_le_exp (t * c)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, mul_add, Real.exp_add]
      exact ⟨by positivity, mul_le_mul (by linarith) h2 h1.le (Real.exp_pos _).le⟩
  have hf0 : 0 < (slice x f).eval 0 := by
    have h1 := hcap' 1 one_pos
    rw [hprod 1] at h1
    have h2 := (hge m hmpos 1 one_pos).1
    by_contra h
    have h3 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) h2.le
    have : 0 < a * (1 * ∏ i, x i) := by positivity
    linarith
  -- there is at least one zero, since the slice grows
  have hsum : 0 < m.sum := by
    have h1 : 0 ≤ m.sum := Multiset.sum_nonneg fun c hc => (hmpos c hc).le
    refine lt_of_le_of_ne h1 fun h0 => ?_
    set T := ((slice x f).eval 0 + 1) / (a * ∏ i, x i) with hT
    have hTpos : 0 < T := by positivity
    have h2 := hcap' T hTpos
    rw [hprod T] at h2
    have h3 := (hge m hmpos T hTpos).2
    rw [← h0, mul_zero, Real.exp_zero] at h3
    have h4 : a * (T * ∏ i, x i) = (slice x f).eval 0 + 1 := by
      rw [hT]
      field_simp
    nlinarith
  have h1 := hcap' m.sum⁻¹ (inv_pos.2 hsum)
  rw [hprod] at h1
  have h2 := (hge m hmpos m.sum⁻¹ (inv_pos.2 hsum)).2
  rw [inv_mul_cancel₀ hsum.ne'] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hf0.le)
  rw [hder]
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  calc a * Real.exp (-1) * ∏ i, x i
      = (a * (m.sum⁻¹ * ∏ i, x i)) * (m.sum * Real.exp (-1)) := by field_simp
    _ ≤ ((slice x f).eval 0 * Real.exp 1) * (m.sum * Real.exp (-1)) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (slice x f).eval 0 * m.sum * (Real.exp (-1) * Real.exp 1) := by ring
    _ = _ := by rw [h4, mul_one]

end Capacity

open MvPolynomial in
/-- **Gurvits.** A stable homogeneous polynomial of degree `n` in `n` variables that is at least
`a * x₁ ⋯ xₙ` at the positive points has a coefficient of `x₁ ⋯ xₙ` of at least `a * exp (-n)`. -/
theorem coeff_ge : ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℝ) (a : ℝ), 0 < a → f.IsHomogeneous n →
    Stable f → (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → a * ∏ i, x i ≤ aeval x f) →
    a * Real.exp (-n) ≤ f.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) := by
  intro n
  induction n with
  | zero =>
    intro f a _ _ _ hcap
    have h1 := hcap 0 fun i => i.elim0
    rw [aeval_zero] at h1
    have h2 : (Finsupp.equivFunOnFinite.symm fun _ => 1 : Fin 0 →₀ ℕ) = 0 := Subsingleton.elim _ _
    rw [h2]
    simpa [constantCoeff_eq] using h1
  | succ n ih =>
    intro f a ha hf hS hcap
    have h1 := ih _ (a * Real.exp (-1)) (by positivity)
      (hf.finSuccEquiv_coeff_isHomogeneous 1 n (by omega)) (hS.step hf) (capacity_step hf hS ha hcap)
    rw [finSuccEquiv_coeff_coeff] at h1
    have h2 : (Finsupp.equivFunOnFinite.symm fun _ => 1 : Fin n →₀ ℕ).cons 1 =
        (Finsupp.equivFunOnFinite.symm fun _ => 1 : Fin (n + 1) →₀ ℕ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [h2, mul_assoc, ← Real.exp_add] at h1
    convert h1 using 3
    push_cast
    ring

/- ### Permanents of doubly stochastic matrices -/

lemma sum_bijective {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (F : (ι → ι) → M) :
    (∑ g : ι → ι, open Classical in if Bijective g then F g else 0) = ∑ σ : Perm ι, F σ := by
  classical
  rw [← sum_filter]
  symm
  refine sum_bij (fun σ _ => (σ : ι → ι)) (fun σ _ => by simp)
    (fun σ _ τ _ h => DFunLike.coe_injective h) (fun g hg => ?_) (fun σ _ => rfl)
  exact ⟨Equiv.ofBijective g (by simpa using hg), mem_univ _, rfl⟩

open MvPolynomial in
/-- The permanent is the coefficient of the product of the variables in the product of the rows. -/
lemma coeff_prod_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ i, ∑ j, C (A i j) * X j : MvPolynomial (Fin n) ℝ).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) =
      ∑ σ : Perm (Fin n), ∏ i, A i (σ i) := by
  classical
  rw [prod_univ_sum, Fintype.piFinset_univ, coeff_sum, ← sum_bijective fun g => ∏ i, A i (g i)]
  refine sum_congr rfl fun g _ => ?_
  have h1 : ∏ i, (C (A i (g i)) * X (g i) : MvPolynomial (Fin n) ℝ) =
      monomial (∑ i, Finsupp.single (g i) 1) (∏ i, A i (g i)) := by
    rw [monomial_sum_index, prod_mul_distrib, ← map_prod]
    rfl
  rw [h1, coeff_monomial]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    refine Finite.surjective_iff_bijective.1 fun j => ?_
    by_contra hj
    push Not at hj
    have h2 := DFunLike.congr_fun h j
    rw [Finsupp.finsetSum_apply] at h2
    simp [hj] at h2
  · intro h
    ext j
    rw [Finsupp.finsetSum_apply, Fintype.sum_bijective g h _ (fun i => Finsupp.single i 1 j)
      (fun _ => rfl)]
    simp [Finsupp.single_apply]

open MvPolynomial in
lemma permanent_ge_of_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 < A i j)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    Real.exp (-n) ≤ ∑ σ : Perm (Fin n), ∏ i, A i (σ i) := by
  rw [← coeff_prod_rows, ← one_mul (Real.exp _)]
  refine coeff_ge n _ 1 one_pos ?_ ?_ ?_
  · have h1 := IsHomogeneous.prod univ (fun i => ∑ j, C (A i j) * X j) (fun _ : Fin n => 1)
      (fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
        simpa using (isHomogeneous_C (Fin n) (A i j)).mul (isHomogeneous_X ℝ j))
    simpa using h1
  · intro z hz ⟨j, hj⟩
    rw [map_prod, prod_ne_zero_iff]
    intro i _ h
    have h1 := congrArg Complex.re h
    rw [map_sum, Complex.re_sum, Complex.zero_re] at h1
    have h2 : ∀ k, (aeval z (C (A i k) * X k : MvPolynomial (Fin n) ℝ)).re = A i k * (z k).re := by
      intro k
      simp
    simp_rw [h2] at h1
    have h3 := sum_pos' (s := univ) (f := fun k => A i k * (z k).re)
      (fun k _ => mul_nonneg (h0 i k).le (hz k)) ⟨j, mem_univ j, mul_pos (h0 i j) hj⟩
    linarith
  · intro x hx
    rw [map_prod, one_mul]
    have h1 : ∏ j, x j = ∏ i, ∏ j, x j ^ A i j := by
      rw [prod_comm]
      refine prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_sum_of_pos (hx j), hc, Real.rpow_one]
    rw [h1]
    refine prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => Real.rpow_nonneg (hx j).le _)
      fun i _ => ?_
    have h2 := Real.geom_mean_le_arith_mean_weighted univ (A i) x (fun j _ => (h0 i j).le) (hr i)
      (fun j _ => (hx j).le)
    simpa using h2

/-- A weak form of van der Waerden's conjecture: the permanent of a doubly stochastic matrix of
order `n` is at least `exp (-n)`. -/
theorem permanent_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    Real.exp (-n) ≤ ∑ σ : Perm (Fin n), ∏ i, A i (σ i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t i j => (1 - t) * A i j + t * (n : ℝ)⁻¹
  have hB : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Real.exp (-n) ≤ ∑ σ : Perm (Fin n), ∏ i, B t i (σ i) := by
    rintro t ⟨ht0, ht1⟩
    refine permanent_ge_of_pos (B t) (fun i j => ?_) (fun i => ?_) (fun j => ?_)
    · have h1 := mul_nonneg (sub_nonneg.2 ht1.le) (h0 i j)
      have h2 : 0 < t * (n : ℝ)⁻¹ := by positivity
      exact add_pos_of_nonneg_of_pos h1 h2
    · simp only [B]
      rw [sum_add_distrib, ← mul_sum, hr]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · simp only [B]
      rw [sum_add_distrib, ← mul_sum, hc]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
  have hcont : Continuous fun t : ℝ => ∑ σ : Perm (Fin n), ∏ i, B t i (σ i) := by
    simp only [B]
    fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h1 := ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) hB)
  simpa [B] using h1

/-- A `d`-regular system of `n` subsets of `Fin n` has at least `(d / e) ^ n` systems of distinct
representatives. -/
lemma card_perm_ge {n d : ℕ} (S : Fin n → Finset (Fin n)) (hr : ∀ i, (S i).card = d)
    (hc : ∀ j, (univ.filter fun i => j ∈ S i).card = d) :
    ((d : ℝ) * Real.exp (-1)) ^ n ≤ Fintype.card {σ : Perm (Fin n) // ∀ i, σ i ∈ S i} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Nonempty {σ : Perm (Fin 0) // ∀ i, σ i ∈ S i} := ⟨1, fun i => i.elim0⟩
      rw [pow_zero]
      exact_mod_cast Fintype.card_pos
    · rw [Nat.cast_zero, zero_mul, zero_pow hn.ne']
      positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := permanent_ge (fun i j => if j ∈ S i then (d : ℝ)⁻¹ else 0)
    (fun i j => by split_ifs <;> positivity)
    (fun i => by
      rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, hr, nsmul_eq_mul,
        mul_inv_cancel₀ hd'.ne'])
    (fun j => by rw [← sum_filter, sum_const, hc, nsmul_eq_mul, mul_inv_cancel₀ hd'.ne'])
  have h2 : ∀ σ : Perm (Fin n), (∏ i, if σ i ∈ S i then (d : ℝ)⁻¹ else 0) =
      if ∀ i, σ i ∈ S i then ((d : ℝ)⁻¹) ^ n else 0 := by
    intro σ
    split_ifs with h
    · rw [prod_congr rfl fun i _ => ite_eq_left (h i)]
      simp
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [h2] at h1
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype] at h1
  have h3 : Real.exp (-n) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h3, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h1
  rw [mul_pow, mul_comm]
  exact h1

/- ### Counting Latin rectangles -/

/-- Latin rectangles with `r` rows, each given as a permutation. -/
abbrev Rect (n r : ℕ) := {f : Fin r → Perm (Fin n) // ∀ c, Injective fun i => f i c}

lemma card_rect_succ {n r : ℕ} :
    (Fintype.card (Rect n r) : ℝ) * (((n - r : ℕ) : ℝ) * Real.exp (-1)) ^ n ≤
      Fintype.card (Rect n (r + 1)) := by
  let S : Rect n r → Fin n → Finset (Fin n) := fun f c => (univ.image fun i => f.1 i c)ᶜ
  have h1 : ∀ f : Rect n r, (((n - r : ℕ) : ℝ) * Real.exp (-1)) ^ n ≤
      Fintype.card {σ : Perm (Fin n) // ∀ c, σ c ∈ S f c} := by
    intro f
    refine card_perm_ge (S f) (fun c => ?_) (fun j => ?_)
    · rw [card_compl, card_image_of_injective _ (f.2 c)]
      simp
    · have h2 : (univ.filter fun c => j ∈ S f c) = (univ.image fun i => (f.1 i).symm j)ᶜ := by
        ext c
        simp only [S, mem_filter, mem_univ, true_and, mem_compl, mem_image, not_exists]
        refine forall_congr' fun x => not_congr ⟨fun h => ?_, fun h => ?_⟩
        · rw [← h, Equiv.symm_apply_apply]
        · rw [← h, Equiv.apply_symm_apply]
      rw [h2, card_compl, card_image_of_injective]
      · simp
      · intro i i' h
        simp only at h
        apply f.2 ((f.1 i).symm j)
        simp only [Equiv.apply_symm_apply]
        rw [h, Equiv.apply_symm_apply]
  let e : (Σ f : Rect n r, {σ : Perm (Fin n) // ∀ c, σ c ∈ S f c}) → Rect n (r + 1) := fun p =>
    ⟨Fin.cons p.2.1 p.1.1, fun c => by
      have h3 : (fun i => (Fin.cons p.2.1 p.1.1 : Fin (r + 1) → Perm (Fin n)) i c) =
          Fin.cons (p.2.1 c) fun i => p.1.1 i c := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [h3, Fin.cons_injective_iff]
      refine ⟨?_, p.1.2 c⟩
      have h4 := p.2.2 c
      simpa [S] using h4⟩
  have he : Injective e := by
    rintro ⟨⟨f, hf⟩, σ, hσ⟩ ⟨⟨g, hg⟩, τ, hτ⟩ h
    have h3 := Fin.cons_injective2 (Subtype.mk.inj h)
    obtain ⟨rfl, rfl⟩ := h3
    rfl
  have h2 := Fintype.card_le_of_injective e he
  rw [Fintype.card_sigma] at h2
  calc (Fintype.card (Rect n r) : ℝ) * (((n - r : ℕ) : ℝ) * Real.exp (-1)) ^ n
      = ∑ _f : Rect n r, (((n - r : ℕ) : ℝ) * Real.exp (-1)) ^ n := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ f : Rect n r, (Fintype.card {σ : Perm (Fin n) // ∀ c, σ c ∈ S f c} : ℝ) :=
        sum_le_sum fun f _ => h1 f
    _ ≤ _ := by exact_mod_cast h2

lemma card_rect_ge_prod {n r : ℕ} (hrn : r ≤ n) :
    ∏ i ∈ range r, (((n - i : ℕ) : ℝ) * Real.exp (-1)) ^ n ≤ Fintype.card (Rect n r) := by
  induction r with
  | zero =>
    have : Nonempty (Rect n 0) := ⟨Fin.elim0, fun c i => i.elim0⟩
    rw [prod_range_zero]
    exact_mod_cast Fintype.card_pos
  | succ r ih =>
    rw [prod_range_succ]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans
      card_rect_succ

/-- There are at least `(n / e²) ^ (n²)` Latin squares of order `n`. -/
lemma card_rect_ge (n : ℕ) :
    ((n : ℝ) * Real.exp (-2)) ^ (n * n) ≤ Fintype.card (Rect n n) := by
  refine le_trans ?_ (card_rect_ge_prod le_rfl)
  rw [prod_pow, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [prod_mul_distrib, prod_const, card_range]
  have h1 : ∏ i ∈ range n, ((n - i : ℕ) : ℝ) = (n.factorial : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have h2 : (n : ℝ) ^ n * Real.exp (-1) ^ n ≤ n.factorial := by
    have h3 := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : Real.exp (-1) ^ n * Real.exp n = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp
    calc (n : ℝ) ^ n * Real.exp (-1) ^ n
        ≤ (Real.exp n * n.factorial) * Real.exp (-1) ^ n :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (Real.exp (-1) ^ n * Real.exp n) * n.factorial := by ring
      _ = _ := by rw [h4, one_mul]
  rw [h1]
  have h5 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  rw [h5, mul_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/- ### The signed count -/

/-- Hadamard's inequality for matrices with entries `1` and `-1`. -/
lemma abs_det_sign_le {n : ℕ} (ε : Fin n → Fin n → ℤˣ) :
    |(Matrix.of fun i j => (((ε i j : ℤˣ) : ℤ) : ℝ)).det| ≤ √n ^ n := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    WithLp.toLp 2 fun j => (((ε i j : ℤˣ) : ℤ) : ℝ)
  have h1 := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl, Module.Basis.det_apply] at h1
  have h2 : (b.toBasis.toMatrix v) = (Matrix.of fun i j => (((ε i j : ℤˣ) : ℤ) : ℝ)).transpose := by
    ext i j
    simp [Module.Basis.toMatrix_apply, b, v]
  rw [h2, Matrix.det_transpose] at h1
  refine h1.trans (le_of_eq ?_)
  have h3 : ∀ i, ‖v i‖ = √n := by
    intro i
    rw [EuclideanSpace.norm_eq]
    congr 1
    have : ∀ j, ‖v i j‖ ^ 2 = 1 := by
      intro j
      rcases Int.units_eq_one_or (ε i j) with h | h <;> simp [v, h]
    rw [sum_congr rfl fun j _ => this j]
    simp
  rw [prod_congr rfl fun i _ => h3 i]
  simp

/-- Latin squares given by the permutation of each symbol, counted with the product of the signs. -/
noncomputable def signed (n : ℕ) : ℝ :=
  ∑ π : Fin n → Perm (Fin n), open Classical in
    if ∀ i, Injective fun s => π s i then ∏ s, ((Perm.sign (π s) : ℤ) : ℝ) else 0

lemma average {n : ℕ} (π : Fin n → Perm (Fin n)) :
    (∑ ε : Fin n → Fin n → ℤˣ, (∏ s, ∏ i, (((ε i (π s i) : ℤˣ) : ℤ) : ℝ)) *
      ∏ i, ∏ j, (((ε i j : ℤˣ) : ℤ) : ℝ)) =
    open Classical in if ∀ i, Injective fun s => π s i then
      (Fintype.card (Fin n → Fin n → ℤˣ) : ℝ) else 0 := by
  classical
  split_ifs with h
  · rw [sum_congr rfl (g := fun _ => (1 : ℝ)), sum_const, card_univ, nsmul_eq_mul, mul_one]
    intro ε _
    rw [prod_comm, ← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rw [Fintype.prod_bijective (fun s => π s i) (Finite.injective_iff_bijective.1 (h i)) _
      (fun j => (((ε i j : ℤˣ) : ℤ) : ℝ)) fun _ => rfl, ← prod_mul_distrib]
    refine prod_eq_one fun j _ => ?_
    rcases Int.units_eq_one_or (ε i j) with h | h <;> simp [h]
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    have h1 : ¬ Surjective fun s => π s i₀ := fun h => hi₀ (Finite.injective_iff_surjective.2 h)
    simp only [Surjective, not_forall, not_exists] at h1
    obtain ⟨j₀, hj₀⟩ := h1
    let δ : Fin n → Fin n → ℤˣ := fun i j => if i = i₀ ∧ j = j₀ then -1 else 1
    set F : (Fin n → Fin n → ℤˣ) → ℝ := fun ε => (∏ s, ∏ i, (((ε i (π s i) : ℤˣ) : ℤ) : ℝ)) *
      ∏ i, ∏ j, (((ε i j : ℤˣ) : ℤ) : ℝ) with hF
    have h2 : ∀ ε, F (δ * ε) = - F ε := by
      intro ε
      have h3 : ∀ s i, (δ * ε) i (π s i) = ε i (π s i) := by
        intro s i
        simp only [Pi.mul_apply, δ]
        rw [ite_eq_right, one_mul]
        rintro ⟨rfl, h⟩
        exact hj₀ s h
      have h4 : ∏ i, ∏ j, ((((δ * ε) i j : ℤˣ) : ℤ) : ℝ) = - ∏ i, ∏ j, (((ε i j : ℤˣ) : ℤ) : ℝ) := by
        simp only [Pi.mul_apply, Units.val_mul, Int.cast_mul, prod_mul_distrib]
        have h5 : ∏ i, ∏ j, (((δ i j : ℤˣ) : ℤ) : ℝ) = -1 := by
          rw [prod_eq_single i₀, prod_eq_single j₀]
          · simp [δ]
          · intro j _ hj
            simp [δ, hj]
          · simp
          · intro i _ hi
            exact prod_eq_one fun j _ => by simp [δ, hi]
          · simp
        rw [h5]
        ring
      simp only [hF, h3, h4]
      ring
    have h3 : ∑ ε, F (δ * ε) = ∑ ε, F ε := Equiv.sum_comp (Equiv.mulLeft δ) F
    simp_rw [h2, sum_neg_distrib] at h3
    linarith

/-- The signed count is at most `n ^ (n² / 2)`. -/
lemma abs_signed_le (n : ℕ) : |signed n| ≤ √n ^ (n * n) := by
  classical
  have hdet : ∀ ε : Fin n → Fin n → ℤˣ,
      (Matrix.of fun i j => (((ε i j : ℤˣ) : ℤ) : ℝ)).det ^ n = ∑ π : Fin n → Perm (Fin n),
        (∏ s, ((Perm.sign (π s) : ℤ) : ℝ)) * ∏ s, ∏ i, (((ε i (π s i) : ℤˣ) : ℤ) : ℝ) := by
    intro ε
    have h1 : (Matrix.of fun i j => (((ε i j : ℤˣ) : ℤ) : ℝ)).det ^ n =
        ∏ _s : Fin n, (Matrix.of fun i j => (((ε i j : ℤˣ) : ℤ) : ℝ)).det := by simp
    rw [h1, ← Matrix.det_transpose, Matrix.det_apply', prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun π _ => ?_
    rw [← prod_mul_distrib]
    rfl
  have h1 : (Fintype.card (Fin n → Fin n → ℤˣ) : ℝ) * signed n =
      ∑ ε : Fin n → Fin n → ℤˣ, (Matrix.of fun i j => (((ε i j : ℤˣ) : ℤ) : ℝ)).det ^ n *
        ∏ i, ∏ j, (((ε i j : ℤˣ) : ℤ) : ℝ) := by
    simp_rw [hdet, sum_mul]
    rw [sum_comm, signed, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    have h2 := average π
    simp_rw [mul_assoc]
    rw [← mul_sum, h2]
    split_ifs <;> ring
  have hpos : (0 : ℝ) < Fintype.card (Fin n → Fin n → ℤˣ) := by exact_mod_cast Fintype.card_pos
  have h2 : (Fintype.card (Fin n → Fin n → ℤˣ) : ℝ) * |signed n| ≤
      (Fintype.card (Fin n → Fin n → ℤˣ) : ℝ) * √n ^ (n * n) := by
    rw [← abs_of_pos hpos, ← abs_mul, h1, abs_of_pos hpos]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun ε _ => ?_
    have h3 : |∏ i, ∏ j, (((ε i j : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rw [abs_prod]
      refine prod_eq_one fun i _ => ?_
      rw [abs_prod]
      refine prod_eq_one fun j _ => ?_
      rcases Int.units_eq_one_or (ε i j) with h | h <;> simp [h]
    rw [abs_mul, h3, mul_one, abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_det_sign_le ε) n
  exact le_of_mul_le_mul_left h2 hpos

/- ### Latin squares and the permutations of their symbols -/

open EvenOddLatinSquares

/-- The cells of each symbol of a Latin square form a permutation. -/
noncomputable def symbols {n : ℕ} (L : LatinSquare n) (s : Fin n) : Perm (Fin n) :=
  Equiv.ofBijective (fun i => (rowPerm L i).symm s) (Finite.injective_iff_bijective.1 (by
    intro i i' h
    have h1 : L.mat i ((rowPerm L i).symm s) = s := (rowPerm L i).apply_symm_apply s
    have h2 : L.mat i' ((rowPerm L i').symm s) = s := (rowPerm L i').apply_symm_apply s
    simp only at h
    rw [← h] at h2
    exact L.col_injective _ (h1.trans h2.symm)))

lemma mat_symbols {n : ℕ} (L : LatinSquare n) (s i : Fin n) : L.mat i (symbols L s i) = s :=
  (rowPerm L i).apply_symm_apply s

lemma symbols_injective {n : ℕ} (L : LatinSquare n) (i : Fin n) :
    Injective fun s => symbols L s i := fun _ _ h => (rowPerm L i).symm.injective h

/-- Latin squares are the families of permutations that disagree everywhere. -/
noncomputable def squareEquiv (n : ℕ) : LatinSquare n ≃ Rect n n := by
  refine Equiv.ofBijective (fun L => ⟨symbols L, symbols_injective L⟩) ⟨?_, ?_⟩
  · intro L L' h
    have h1 : symbols L = symbols L' := Subtype.mk.inj h
    have h2 : L.mat = L'.mat := by
      refine funext fun i => funext fun j => ?_
      have h3 := mat_symbols L' (L.mat i j) i
      rw [← h1] at h3
      have h4 : symbols L (L.mat i j) i = j := (rowPerm L i).symm_apply_apply j
      rw [h4] at h3
      exact h3.symm
    cases L
    cases L'
    cases h2
    rfl
  · rintro ⟨π, hπ⟩
    let ρ : Fin n → Perm (Fin n) := fun i =>
      Equiv.ofBijective (fun s => π s i) (Finite.injective_iff_bijective.1 (hπ i))
    have hρ : ∀ i j, π ((ρ i).symm j) i = j := fun i j => (ρ i).apply_symm_apply j
    refine ⟨⟨fun i j => (ρ i).symm j, fun i => (ρ i).symm.injective, fun j i i' h => ?_⟩, ?_⟩
    · have h1 : (ρ i).symm j = (ρ i').symm j := h
      apply (π ((ρ i).symm j)).injective
      rw [hρ, h1, hρ]
    · refine Subtype.ext ?_
      ext1 s
      ext1 i
      change (rowPerm _ i).symm s = π s i
      rw [Equiv.symm_apply_eq]
      exact ((ρ i).symm_apply_apply s).symm

/-- The signs of the rows, the columns and the symbols multiply to a constant. -/
lemma sign_symbols {n : ℕ} (L : LatinSquare n) :
    sign L * ∏ s, Perm.sign (symbols L s) =
      Perm.sign (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n)) := by
  have key : prodCongrRight (rowPerm L) *
      (prodCongrLeft (fun t => (colPerm L t)⁻¹) * prodCongrRight (symbols L)) =
        (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n)) := by
    ext1 ⟨s, u⟩
    have h1 : (colPerm L (symbols L s u))⁻¹ s = u := by
      rw [Perm.inv_eq_iff_eq]
      exact (mat_symbols L s u).symm
    have h2 : rowPerm L u (symbols L s u) = s := mat_symbols L s u
    simp only [Perm.mul_apply, prodCongrRight_apply, prodCongrLeft_apply, h1, h2,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
  have ks := congrArg Perm.sign key
  simp only [Perm.sign_mul, Perm.sign_prodCongrRight, Perm.sign_prodCongrLeft, Perm.sign_inv] at ks
  rw [← ks, sign, mul_assoc]

lemma abs_sub_eq (n : ℕ) : |(numEven n : ℝ) - numOdd n| = |signed n| := by
  classical
  have h1 : (numEven n : ℝ) - numOdd n = ∑ L : LatinSquare n, ((sign L : ℤ) : ℝ) := by
    have h2 : ∀ L : LatinSquare n, ((sign L : ℤ) : ℝ) =
        (if sign L = 1 then 1 else 0) - (if sign L = -1 then 1 else 0) := by
      intro L
      rcases Int.units_eq_one_or (sign L) with h | h <;> simp [h]
    simp_rw [h2]
    rw [sum_sub_distrib, sum_boole, sum_boole, numEven, numOdd, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  set κ := Perm.sign (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n)) with hκ
  have h3 : signed n = ((κ : ℤ) : ℝ) * ∑ L : LatinSquare n, ((sign L : ℤ) : ℝ) := by
    rw [signed, ← sum_filter, Finset.sum_subtype (p := fun π : Fin n → Perm (Fin n) =>
      ∀ c, Injective fun i => π i c) _ (fun π => by simp), ← Equiv.sum_comp (squareEquiv n), mul_sum]
    refine sum_congr rfl fun L _ => ?_
    have h4 : ((∏ s, Perm.sign (symbols L s) : ℤˣ) : ℤ) = (κ : ℤ) * (sign L : ℤ) := by
      rw [hκ, ← sign_symbols L]
      rcases Int.units_eq_one_or (sign L) with h | h <;> simp [h]
    have h5 := congrArg (Int.cast (R := ℝ)) h4
    push_cast at h5
    exact h5
  rw [h1, h3, abs_mul]
  rcases Int.units_eq_one_or κ with h | h <;> simp [h]

/-- **Alpoge (2017).** The numbers of even and odd Latin squares of order `n` differ by at most
`L(n) ^ (1 / 2 + ε)` if `n` is large. -/
theorem square_root_cancellation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, |(numEven n : ℝ) - numOdd n| ≤
      (Fintype.card (LatinSquare n) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, (1 + 2 * ε) / ε ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlog, Filter.eventually_gt_atTop 0] with n h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_sub_eq]
  refine (abs_signed_le n).trans ?_
  rw [Fintype.card_congr (squareEquiv n)]
  have h2 : (0 : ℝ) < ((n : ℝ) * Real.exp (-2)) ^ (n * n) := by positivity
  refine le_trans ?_ (Real.rpow_le_rpow h2.le (card_rect_ge n) (by positivity))
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow h2, Real.log_pow,
    Real.log_pow, Real.log_sqrt hn'.le, Real.log_mul hn'.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [div_le_iff₀ hε] at h1
  have h3 : (0 : ℝ) ≤ ((n * n : ℕ) : ℝ) := by positivity
  have h4 : Real.log n / 2 ≤ (1 / 2 + ε) * (Real.log n + -2) := by nlinarith
  calc ((n * n : ℕ) : ℝ) * (Real.log n / 2)
      ≤ ((n * n : ℕ) : ℝ) * ((1 / 2 + ε) * (Real.log n + -2)) := mul_le_mul_of_nonneg_left h4 h3
    _ = _ := by ring

end LatinSigns

namespace EvenOddLatinSquares

/-- **Square-root cancellation.** $|ELS(n) - OLS(n)| \le L(n)^{1/2 + o(1)}$, where $L(n)$ is the
number of latin squares of order $n$ [Al17]. -/
theorem alon_tarsi.variants.square_root_cancellation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, |(numEven n : ℝ) - numOdd n| ≤
      (Fintype.card (LatinSquare n) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  exact LatinSigns.square_root_cancellation ε hε

end EvenOddLatinSquares

end
