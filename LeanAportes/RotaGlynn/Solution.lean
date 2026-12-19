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

/-! The statement `RotaBasisConjecture.rota_basis_conjecture.variants.prime_sub_one` is copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/Wikipedia/RotaBasisConjecture.lean,
without the `@[category]` attribute.

* [HR94] Huang, R. and Rota, G.-C., *On the relations of various conjectures on Latin squares and
  straightening coefficients*. Discrete Math. 128 (1994), 225-236.
* [Gly10] Glynn, D. G., *The conjectures of Alon-Tarsi and Rota in dimension prime minus one*.
  SIAM J. Discrete Math. 24 (2010), 394-399. -/

namespace RotaGlynn

open Equiv Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign of `g` if it is bijective, and zero otherwise. -/
noncomputable def sgn (g : ι → ι) : ℤ :=
  if h : Bijective g then (Perm.sign (ofBijective g h) : ℤ) else 0

lemma sgn_neg {g : ι → ι} (h : ¬ Bijective g) : sgn g = 0 := dite_eq_right h

lemma det_ind {R : Type*} [CommRing R] (g : ι → ι) :
    (Matrix.of fun r j => if r = g j then (1 : R) else 0).det = (sgn g : R) := by
  by_cases h : Bijective g
  · have : (Matrix.of fun r j => if r = g j then (1 : R) else 0)
        = (1 : Matrix ι ι R).submatrix id (ofBijective g h) := by
      ext r j; simp [Matrix.one_apply]
    rw [this, Matrix.det_permute', Matrix.det_one, mul_one, sgn, dite_eq_left h]
  · have hi : ¬ Injective g := fun hi => h (Finite.injective_iff_bijective.1 hi)
    simp only [Injective, not_forall] at hi
    obtain ⟨a, b, hab, hne⟩ := hi
    rw [Matrix.det_zero_of_column_eq hne (by intro k; simp [hab]), sgn, dite_eq_right h]; simp

lemma det_sel {R : Type*} [CommRing R] (A : Matrix ι ι R) (g : ι → ι) :
    (Matrix.of fun k j => A k (g j)).det = A.det * (sgn g : R) := by
  rw [← det_ind, ← Matrix.det_mul]; congr 1; ext k j; simp [Matrix.mul_apply]

/-- Latin squares counted with the product of their row and column signs. -/
noncomputable def L (ι : Type*) [Fintype ι] [DecidableEq ι] : ℤ :=
  ∑ τ : ι → Perm ι, (∏ j, (Perm.sign (τ j) : ℤ)) * ∏ i, sgn fun j => τ j i

/-- Onn's identity, a colorful version of the multiplicativity of the determinant. -/
lemma onn {R : Type*} [CommRing R] (A : ι → Matrix ι ι R) :
    ∑ σ : ι → Perm ι, (∏ i, ((Perm.sign (σ i) : ℤ) : R)) *
      ∏ j, (Matrix.of fun r i => A i (σ i j) r).det = (L ι : R) * ∏ i, (A i).det := by
  have h1 : ∀ σ : ι → Perm ι, ∏ j, (Matrix.of fun r i => A i (σ i j) r).det
      = ∑ τ : ι → Perm ι, (∏ j, ((Perm.sign (τ j) : ℤ) : R)) *
        ∏ i, ∏ j, A i (σ i j) (τ j i) := by
    intro σ
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun τ _ => ?_
    rw [prod_mul_distrib, prod_comm (f := fun i j => A i (σ i j) (τ j i))]
  have h2 : ∀ τ : ι → Perm ι, ∑ σ : ι → Perm ι, (∏ i, ((Perm.sign (σ i) : ℤ) : R)) *
      ∏ i, ∏ j, A i (σ i j) (τ j i) = ∏ i, ((A i).det * ((sgn fun j => τ j i : ℤ) : R)) := by
    intro τ
    have : ∀ i, (A i).det * ((sgn fun j => τ j i : ℤ) : R)
        = ∑ s : Perm ι, ((Perm.sign s : ℤ) : R) * ∏ j, A i (s j) (τ j i) := by
      intro i; rw [← det_sel, Matrix.det_apply']; rfl
    simp_rw [this]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp_rw [prod_mul_distrib]
  simp_rw [h1, mul_sum]
  rw [sum_comm, L, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  calc _ = (∏ j, ((Perm.sign (τ j) : ℤ) : R)) * ∑ σ : ι → Perm ι,
        (∏ i, ((Perm.sign (σ i) : ℤ) : R)) * ∏ i, ∏ j, A i (σ i j) (τ j i) := by
        rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    _ = _ := by rw [h2, prod_mul_distrib]; push_cast; ring

omit [DecidableEq ι] in
lemma lat_inv {π : ι → Perm ι} (h : ∀ i, Bijective fun s => π s i) (t : ι) :
    Bijective fun s => (π s)⁻¹ t := by
  refine Finite.injective_iff_bijective.1 fun s s' hs => ?_
  have hs : (π s)⁻¹ t = (π s')⁻¹ t := hs
  apply (h ((π s)⁻¹ t)).1
  change π s ((π s)⁻¹ t) = π s' ((π s)⁻¹ t)
  have e (u : ι) : π u ((π u)⁻¹ t) = t := (π u).apply_symm_apply t
  rw [e, hs, e]

/-- The row, column and symbol signs of a Latin square multiply to a constant. -/
lemma sign_rel (π : ι → Perm ι) :
    (∏ s, (Perm.sign (π s) : ℤ)) * ∏ i, sgn (fun s => (π s)⁻¹ i)
      = (Perm.sign (Equiv.prodComm ι ι) : ℤ) * ∏ i, sgn (fun s => π s i) := by
  by_cases h : ∀ i, Bijective fun s => π s i
  · have h' := lat_inv h
    simp only [sgn, dite_eq_left (h _), dite_eq_left (h' _)]
    have key : prodCongrRight (fun u => (ofBijective _ (h u))⁻¹) *
        (prodCongrLeft (fun t => ofBijective _ (h' t)) * prodCongrRight π)
        = (Equiv.prodComm ι ι : Perm (ι × ι)) := by
      ext1 ⟨s, u⟩
      have e1 : ((π s)⁻¹ (π s u)) = u := (π s).symm_apply_apply u
      have e2 : (ofBijective _ (h u))⁻¹ (π s u) = s := by
        rw [Perm.inv_eq_iff_eq]; rfl
      simp only [Perm.mul_apply, prodCongrRight_apply, prodCongrLeft_apply, ofBijective_apply, e1, e2,
        Equiv.prodComm_apply, Prod.swap_prod_mk]
    have ks := congrArg Perm.sign key
    simp only [Perm.sign_mul, Perm.sign_prodCongrRight, Perm.sign_prodCongrLeft, Perm.sign_inv] at ks
    rw [← ks]
    norm_cast
    set a := ∏ u, Perm.sign (ofBijective _ (h u))
    set b := ∏ t, Perm.sign (ofBijective _ (h' t))
    set c := ∏ s, Perm.sign (π s)
    calc c * b = (a * a) * (b * c) := by rw [Int.units_mul_self, one_mul, mul_comm]
      _ = a * (b * c) * a := by rw [mul_assoc, mul_comm]
  · have h' : ¬ ∀ i, Bijective fun s => (π s)⁻¹ i := fun h' => h (by
      have := lat_inv (π := fun s => (π s)⁻¹) h'
      simpa using this)
    push Not at h h'
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    have z1 : ∏ i, sgn (fun s => π s i) = 0 := prod_eq_zero (mem_univ i) (sgn_neg hi)
    have z2 : ∏ i, sgn (fun s => (π s)⁻¹ i) = 0 := prod_eq_zero (mem_univ j) (sgn_neg hj)
    rw [z1, z2, mul_zero, mul_zero]

/-- Latin squares counted with the sign of their rows only. -/
noncomputable def C (ι : Type*) [Fintype ι] [DecidableEq ι] : ℤ :=
  ∑ π : ι → Perm ι, if ∀ i, Bijective (fun s => π s i) then ∏ s, (Perm.sign (π s) : ℤ) else 0

/-- The transpose of a Latin square given by its rows. -/
noncomputable def tr (π : ι → Perm ι) (i : ι) : Perm ι :=
  if h : Bijective (fun s => π s i) then ofBijective _ h else 1

lemma tr_apply {π : ι → Perm ι} (h : ∀ i, Bijective fun s => π s i) (i s : ι) :
    tr π i s = π s i := by
  rw [tr, dite_eq_left (h i)]; rfl

lemma sum_transpose : ∑ π : ι → Perm ι, ∏ i, sgn (fun s => π s i) = C ι := by
  have h1 : ∀ π : ι → Perm ι, ∏ i, sgn (fun s => π s i)
      = if ∀ i, Bijective (fun s => π s i) then ∏ i, (Perm.sign (tr π i) : ℤ) else 0 := by
    intro π
    split_ifs with h
    · exact prod_congr rfl fun i _ => by rw [sgn, dite_eq_left (h i), tr, dite_eq_left (h i)]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (sgn_neg hi)
  have hl : ∀ π : ι → Perm ι, (∀ i, Bijective fun s => π s i) →
      ∀ i, Bijective fun s => tr π s i := by
    intro π h i
    simp only [tr_apply h]
    exact (π i).bijective
  have ht : ∀ π : ι → Perm ι, (∀ i, Bijective fun s => π s i) → tr (tr π) = π := by
    intro π h
    ext i s
    rw [tr_apply (hl π h), tr_apply h]
  simp_rw [h1]
  rw [C, ← sum_filter, ← sum_filter]
  refine sum_nbij' tr tr ?_ ?_ ?_ ?_ ?_
  · intro π h; simp only [mem_filter, mem_univ, true_and] at h ⊢; exact hl π h
  · intro π h; simp only [mem_filter, mem_univ, true_and] at h ⊢; exact hl π h
  · intro π h; simp only [mem_filter, mem_univ, true_and] at h; exact ht π h
  · intro π h; simp only [mem_filter, mem_univ, true_and] at h; exact ht π h
  · intro π _; rfl

lemma L_eq : L ι = (Perm.sign (Equiv.prodComm ι ι) : ℤ) * C ι := by
  rw [← sum_transpose, mul_sum, L, ← _root_.Equiv.sum_comp (Equiv.inv (ι → Perm ι))]
  refine sum_congr rfl fun π _ => ?_
  rw [← sign_rel]
  simp [Perm.sign_inv]

section modp

variable {p : ℕ} [hp : Fact p.Prime]

lemma sum_pow_pred : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have h2 := hp.out.two_le
  have : ∀ x : ZMod p, x ^ (p - 1) = 1 - if x = 0 then 1 else 0 := by
    intro x
    split_ifs with h
    · rw [h, zero_pow (by omega), sub_self]
    · rw [ZMod.pow_card_sub_one_eq_one h, sub_zero]
  simp_rw [this]
  simp

lemma pow_sum {e : ℕ} (he : e ≤ p - 1) :
    ∑ x : ZMod p, x ^ e * x ^ (p - 2) = if e = 1 then -1 else 0 := by
  have h2 := hp.out.two_le
  rcases e with _ | k
  · simp only [pow_zero, one_mul, zero_ne_one, ite_false]
    exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  · have e1 : ∀ x : ZMod p, x ^ (k + 1) * x ^ (p - 2) = x ^ k * x ^ (p - 1) := by
      intro x; rw [← pow_add, ← pow_add]; congr 1; omega
    simp_rw [e1]
    rcases k with _ | k
    · simpa using sum_pow_pred
    · rw [ite_eq_right (by omega)]
      have e2 : ∀ x : ZMod p, x ^ (k + 1) * x ^ (p - 1) = x ^ (k + 1) := by
        intro x
        by_cases h : x = 0
        · simp [h]
        · rw [ZMod.pow_card_sub_one_eq_one h, mul_one]
      simp_rw [e2]
      exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)

lemma mono {α S : Type*} [Fintype α] [DecidableEq α] [Fintype S] [DecidableEq S] (f : S → α)
    (he : ∀ a, #{s | f s = a} ≤ p - 1) :
    ∑ x : α → ZMod p, (∏ s, x (f s)) * ∏ a, x a ^ (p - 2)
      = if Bijective f then (-1) ^ Fintype.card α else 0 := by
  have h1 : ∀ x : α → ZMod p, (∏ s, x (f s)) * ∏ a, x a ^ (p - 2)
      = ∏ a, (x a ^ #{s | f s = a} * x a ^ (p - 2)) := by
    intro x
    rw [prod_mul_distrib, ← Finset.prod_fiberwise' univ f x]
    simp [prod_const]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : α => (univ : Finset (ZMod p)))
    (fun a x => x ^ #{s | f s = a} * x ^ (p - 2))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp_rw [pow_sum (he _)]
  have h3 : Bijective f ↔ ∀ a, #{s | f s = a} = 1 := by
    rw [Function.bijective_iff_existsUnique]
    refine forall_congr' fun a => ?_
    rw [card_eq_one]
    constructor
    · rintro ⟨s, hs, hu⟩
      exact ⟨s, by ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
                   exact ⟨hu t, fun h => h ▸ hs⟩⟩
    · rintro ⟨s, hs⟩
      have : ∀ t, f t = a ↔ t = s := fun t => by
        simpa using Finset.ext_iff.1 hs t
      exact ⟨s, (this s).2 rfl, fun t ht => (this t).1 ht⟩
  split_ifs with h
  · rw [prod_congr rfl fun a _ => ite_eq_left (h3.1 h a), prod_const, card_univ]
  · rw [h3] at h
    push Not at h
    obtain ⟨a, ha⟩ := h
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)

lemma card_bij : #{f : ι → ι | Bijective f} = (Fintype.card ι).factorial := by
  rw [← Fintype.card_perm, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun f => ofBijective f.1 f.2
      invFun := fun σ => ⟨σ, σ.bijective⟩
      left_inv := fun f => rfl
      right_inv := fun σ => by ext; rfl }

lemma S_eq (hc : Fintype.card ι = p - 1) (y : ι → ZMod p) :
    ∑ x : ι → ZMod p, (∑ j, x j * y j) ^ (p - 1) * ∏ j, x j ^ (p - 2)
      = ((-1) ^ (p - 1) * ((p - 1).factorial : ZMod p)) * ∏ j, y j := by
  have h1 : ∀ x : ι → ZMod p, (∑ j, x j * y j) ^ (p - 1)
      = ∑ f : ι → ι, (∏ s, x (f s)) * ∏ s, y (f s) := by
    intro x
    rw [← hc, ← card_univ, ← prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp_rw [prod_mul_distrib]
  simp_rw [h1, sum_mul]
  rw [sum_comm]
  have h2 : ∀ f : ι → ι, ∑ x : ι → ZMod p, (∏ s, x (f s)) * (∏ s, y (f s)) * ∏ j, x j ^ (p - 2)
      = if Bijective f then (-1) ^ (p - 1) * ∏ j, y j else 0 := by
    intro f
    have := mono (p := p) f (fun a => (card_le_univ _).trans hc.le)
    calc _ = (∏ s, y (f s)) * ∑ x : ι → ZMod p, (∏ s, x (f s)) * ∏ j, x j ^ (p - 2) := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = _ := by
          rw [this, hc]
          split_ifs with h
          · rw [h.prod_comp y, mul_comm]
          · rw [mul_zero]
  simp_rw [h2]
  rw [← sum_filter, sum_const, card_bij, hc, nsmul_eq_mul]
  ring

lemma sum_prod_pow (hc : Fintype.card ι = p - 1) :
    ∑ y : ι → ZMod p, ∏ j, y j ^ (p - 1) = (-1) ^ (p - 1) := by
  have h2 := Finset.prod_univ_sum (fun _ : ι => (univ : Finset (ZMod p)))
    (fun _ x => x ^ (p - 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp_rw [sum_pow_pred]
  rw [prod_const, card_univ, hc]

lemma det_pow (hc : Fintype.card ι = p - 1) (M : Matrix ι ι (ZMod p)) :
    ∑ y : ι → ZMod p, ∏ i, (M.mulVec y i) ^ (p - 1) = (-1) ^ (p - 1) * M.det ^ (p - 1) := by
  have h2 := hp.out.two_le
  by_cases h : M.det = 0
  · rw [h, zero_pow (by omega), mul_zero]
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    set g : (ι → ZMod p) → ZMod p := fun y => ∏ i, (M.mulVec y i) ^ (p - 1) with hg
    have inv : ∀ y, g (y + v) = g y := by
      intro y; simp only [hg, Matrix.mulVec_add, hMv, add_zero]
    have e := _root_.Equiv.sum_comp (Equiv.addRight v) (fun y => g y * y k)
    simp only [Equiv.coe_addRight, inv, Pi.add_apply, mul_add, sum_add_distrib, ← sum_mul] at e
    have e' : (∑ y, g y) * v k = 0 := by
      have := e; exact left_eq_add.1 this.symm
    exact (mul_eq_zero.1 e').resolve_right hk
  · rw [ZMod.pow_card_sub_one_eq_one h, mul_one, ← sum_prod_pow (p := p) hc]
    have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)
    have hb : Bijective M.mulVec :=
      Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_iff_isUnit.2 hu)
    exact hb.sum_comp (fun z : ι → ZMod p => ∏ i, z i ^ (p - 1))

/-- The sum over all matrices over `ZMod p` that is computed in two ways. -/
noncomputable def T (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ x : ι × ι → ZMod p, (Matrix.of fun i j => x (i, j)).det ^ (p - 1) * ∏ a, x a ^ (p - 2)

lemma T_ne (hc : Fintype.card ι = p - 1) : T ι p ≠ 0 := by
  have hs : ((-1 : ZMod p) ^ (p - 1)) * (-1) ^ (p - 1) = 1 := by
    rw [← mul_pow]; simp
  have h1 : T ι p = (-1) ^ (p - 1) * ∑ y : ι → ZMod p,
      ∏ _i : ι, ∑ z : ι → ZMod p, (∑ j, z j * y j) ^ (p - 1) * ∏ j, z j ^ (p - 2) := by
    have e1 : ∀ x : ι × ι → ZMod p, (Matrix.of fun i j => x (i, j)).det ^ (p - 1)
        = (-1) ^ (p - 1) * ∑ y : ι → ZMod p, ∏ i, (∑ j, x (i, j) * y j) ^ (p - 1) := by
      intro x
      have := det_pow hc (Matrix.of fun i j => x (i, j))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
      rw [this, ← mul_assoc, hs, one_mul]
    rw [T]
    simp_rw [e1, mul_assoc]
    rw [← mul_sum]
    congr 1
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← (Equiv.curry ι ι (ZMod p)).sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
    rfl
  rw [h1]
  simp_rw [S_eq hc, prod_const, card_univ, hc, mul_pow _ (∏ j, _ : ZMod p), ← prod_pow]
  rw [← mul_sum, sum_prod_pow hc, ZMod.wilsons_lemma]
  exact mul_ne_zero (by simp) (mul_ne_zero (pow_ne_zero _ (by simp)) (by simp))

lemma T_eq (hc : Fintype.card ι = p - 1) :
    T ι p = (C ι : ZMod p) * (-1) ^ Fintype.card (ι × ι) := by
  have h1 : ∀ x : ι × ι → ZMod p, (Matrix.of fun i j => x (i, j)).det ^ (p - 1)
      = ∑ π : ι → Perm ι, (∏ s, ((Perm.sign (π s) : ℤ) : ZMod p)) *
        ∏ q : ι × ι, x (q.2, π q.1 q.2) := by
    intro x
    rw [← Matrix.det_transpose, ← hc, ← card_univ, ← prod_const]
    simp_rw [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun π _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  have hb : ∀ π : ι → Perm ι, Bijective (fun q : ι × ι => (q.2, π q.1 q.2)) ↔
      ∀ i, Bijective fun s => π s i := by
    intro π
    rw [← Finite.injective_iff_bijective]
    constructor
    · intro h i
      refine Finite.injective_iff_bijective.1 fun s s' hs => ?_
      exact (Prod.ext_iff.1 (@h (s, i) (s', i) (Prod.ext rfl hs))).1
    · rintro h ⟨s, i⟩ ⟨s', i'⟩ hq
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 hq
      exact Prod.ext ((h _).1 h2) rfl
  rw [T, C]
  simp_rw [h1, sum_mul]
  rw [sum_comm, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun π _ => ?_
  have he : ∀ a : ι × ι, #{q : ι × ι | (q.2, π q.1 q.2) = a} ≤ p - 1 := by
    rintro ⟨i, j⟩
    rw [← hc, ← card_univ]
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    rintro ⟨s, k⟩ hk ⟨s', k'⟩ hk' hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hk hk'
    exact Prod.ext hs (hk.1.trans hk'.1.symm)
  have := mono (p := p) (fun q : ι × ι => (q.2, π q.1 q.2)) he
  simp_rw [mul_assoc]
  rw [← mul_sum, this]
  simp only [hb]
  split_ifs <;> simp

/-- The signed count of Latin squares of order `p - 1` is nonzero. -/
lemma L_ne (hc : Fintype.card ι = p - 1) : L ι ≠ 0 := by
  intro h
  rw [L_eq] at h
  have hC : C ι = 0 := (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  exact T_ne (p := p) hc (by rw [T_eq hc, hC]; simp)

end modp

theorem rota {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {p : ℕ} (hp : p.Prime) (hV : Module.finrank K V = p - 1)
    (B : Fin (p - 1) → Fin (p - 1) → V) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin (p - 1) → Equiv.Perm (Fin (p - 1)),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  have := Fact.mk hp
  have h2 := hp.two_le
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq K V hV
  have key : ∀ v : Fin (p - 1) → V, LinearIndependent K v ↔
      (Matrix.of fun i r => b.equivFun (v i) r).det ≠ 0 := by
    intro v
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_row_iff_isUnit]
    exact (LinearMap.linearIndependent_iff (v := v) b.equivFun.toLinearMap
      (LinearEquiv.ker _)).symm
  let A : Fin (p - 1) → Matrix (Fin (p - 1)) (Fin (p - 1)) K :=
    fun i => Matrix.of fun k r => b.equivFun (B i k) r
  have hne : (L (Fin (p - 1)) : K) * ∏ i, (A i).det ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 (L_ne (p := p) (by simp)))
      (prod_ne_zero_iff.2 fun i _ => (key _).1 (hB i))
  rw [← onn] at hne
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hne
  refine ⟨σ, fun j => (key _).2 ?_⟩
  have := prod_ne_zero_iff.1 (right_ne_zero_of_mul hσ) j (mem_univ j)
  rw [← Matrix.det_transpose] at this
  exact this

end RotaGlynn

namespace RotaBasisConjecture

open Function

/--
The vector space version holds in dimension $p - 1$ for every prime $p$, over every field of
characteristic zero [Gly10]. Glynn proves that the numbers of even and odd Latin squares of order
$p - 1$ differ, which implies the conjecture in that dimension by [HR94].
-/
theorem rota_basis_conjecture.variants.prime_sub_one {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {p : ℕ} (hp : p.Prime) (hV : Module.finrank K V = p - 1)
    (B : Fin (p - 1) → Fin (p - 1) → V) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin (p - 1) → Equiv.Perm (Fin (p - 1)),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  exact RotaGlynn.rota hp hV B hB

end RotaBasisConjecture

end
