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

public import Mathlib

@[expose] public section

/-! # A polynomial on a circle

For `F : MvPolynomial (Fin 2) ℝ` of total degree at most `D` and a circle on which `F` does not vanish
identically, `F` has at most `2D + 1` zeros on the circle, and the circle meets at most `2D + 2`
connected components of `{F ≠ 0}`. The circle is parametrized stereographically; `(1 + t²)^D F(φ t)`
is a polynomial in `t` of degree at most `2D`. -/

namespace LeanAportes.Erdos1208.Incidence

open Finset

/-- The circle of center `(a, b)` and radius `|r|`. -/
def OnCircle (a b r : ℝ) (z : Fin 2 → ℝ) : Prop := (z 0 - a) ^ 2 + (z 1 - b) ^ 2 = r ^ 2

/-- Stereographic parametrization of the circle; it misses the point `(a - r, b)`. -/
noncomputable def stereo (a b r t : ℝ) : Fin 2 → ℝ :=
  ![a + r * (1 - t ^ 2) / (1 + t ^ 2), b + 2 * r * t / (1 + t ^ 2)]

/-- The parameter of a point of the circle. -/
noncomputable def param (a b r : ℝ) (z : Fin 2 → ℝ) : ℝ := (z 1 - b) / (z 0 - a + r)

theorem one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

theorem stereo_zero (a b r t : ℝ) : stereo a b r t 0 = a + r * (1 - t ^ 2) / (1 + t ^ 2) := rfl
theorem stereo_one (a b r t : ℝ) : stereo a b r t 1 = b + 2 * r * t / (1 + t ^ 2) := rfl

theorem fin2_ext {z w : Fin 2 → ℝ} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem onCircle_stereo (a b r t : ℝ) : OnCircle a b r (stereo a b r t) := by
  unfold OnCircle
  rw [stereo_zero, stereo_one]
  have hw := one_add_sq_pos t
  field_simp
  ring

theorem param_stereo {a b r : ℝ} (hr : r ≠ 0) (t : ℝ) : param a b r (stereo a b r t) = t := by
  unfold param
  rw [stereo_zero, stereo_one]
  have hw := one_add_sq_pos t
  have : a + r * (1 - t ^ 2) / (1 + t ^ 2) - a + r = 2 * r / (1 + t ^ 2) := by
    field_simp; ring
  rw [this]
  field_simp
  ring

theorem stereo_injective {a b r : ℝ} (hr : r ≠ 0) : Function.Injective (stereo a b r) := by
  intro t t' h
  rw [← param_stereo (a := a) (b := b) hr t, h, param_stereo hr]

theorem stereo_param {a b r : ℝ} {z : Fin 2 → ℝ} (hz : OnCircle a b r z)
    (hq : z 0 - a + r ≠ 0) : stereo a b r (param a b r z) = z := by
  unfold OnCircle at hz
  unfold param
  set u := z 0 - a with hu
  set v := z 1 - b with hv
  have hw : 1 + (v / (u + r)) ^ 2 = 2 * r / (u + r) := by
    field_simp
    linear_combination hz
  have hr : r ≠ 0 := by
    intro h
    rw [h] at hz hq
    have : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact hq (by rw [this]; ring)
  apply fin2_ext
  · rw [stereo_zero, hw]
    have : 1 - (v / (u + r)) ^ 2 = 2 * u / (u + r) := by
      field_simp
      linear_combination -hz
    rw [this]
    field_simp
    simp only [hu]; ring
  · rw [stereo_one, hw]
    field_simp
    simp only [hv]; ring

theorem param_ne_of_ne {a b r : ℝ} {z : Fin 2 → ℝ} (hz : OnCircle a b r z)
    (hq : z ≠ ![a - r, b]) : z 0 - a + r ≠ 0 := by
  intro h
  apply hq
  unfold OnCircle at hz
  have h0 : z 0 = a - r := by linarith
  have : (z 1 - b) ^ 2 = 0 := by rw [h0] at hz; nlinarith
  have h1 : z 1 = b := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this; linarith
  exact fin2_ext (by simpa using h0) (by simpa using h1)

theorem continuous_stereo (a b r : ℝ) : Continuous (stereo a b r) := by
  apply continuous_pi
  intro i
  fin_cases i
  · show Continuous fun t => a + r * (1 - t ^ 2) / (1 + t ^ 2)
    exact continuous_const.add ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).div
      (continuous_const.add (continuous_pow 2)) fun t => (one_add_sq_pos t).ne')
  · show Continuous fun t => b + 2 * r * t / (1 + t ^ 2)
    exact continuous_const.add ((continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_pow 2)) fun t => (one_add_sq_pos t).ne')

open Polynomial in
/-- `(1 + t²)^D F(φ t)` as a polynomial in `t`. -/
noncomputable def restr (F : MvPolynomial (Fin 2) ℝ) (D : ℕ) (a b r : ℝ) : ℝ[X] :=
  ∑ s ∈ F.support, C (F.coeff s) * (C a * (1 + X ^ 2) + C r * (1 - X ^ 2)) ^ (s 0) *
    (C b * (1 + X ^ 2) + C (2 * r) * X) ^ (s 1) * (1 + X ^ 2) ^ (D - s 0 - s 1)

theorem support_deg_le {F : MvPolynomial (Fin 2) ℝ} {D : ℕ} (hF : F.totalDegree ≤ D)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ F.support) : s 0 + s 1 ≤ D := by
  have h := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  omega

theorem eval_restr {F : MvPolynomial (Fin 2) ℝ} {D : ℕ} (hF : F.totalDegree ≤ D) (a b r t : ℝ) :
    (restr F D a b r).eval t = (1 + t ^ 2) ^ D * MvPolynomial.eval (stereo a b r t) F := by
  rw [MvPolynomial.eval_eq', Finset.mul_sum, restr, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun s hs => ?_
  have hsD := support_deg_le hF hs
  have hw := one_add_sq_pos t
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_sub, Fin.prod_univ_two, stereo_zero,
    stereo_one]
  have hD : D = s 0 + s 1 + (D - s 0 - s 1) := by omega
  conv_rhs => rw [hD, pow_add, pow_add]
  have e0 : a + r * (1 - t ^ 2) / (1 + t ^ 2) = (a * (1 + t ^ 2) + r * (1 - t ^ 2)) / (1 + t ^ 2) := by
    field_simp
  have e1 : b + 2 * r * t / (1 + t ^ 2) = (b * (1 + t ^ 2) + 2 * r * t) / (1 + t ^ 2) := by
    field_simp
  rw [e0, e1, div_pow, div_pow]
  field_simp

open Polynomial in
theorem natDegree_restr (F : MvPolynomial (Fin 2) ℝ) {D : ℕ} (hF : F.totalDegree ≤ D) (a b r : ℝ) :
    (restr F D a b r).natDegree ≤ 2 * D := by
  unfold restr
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  have hsD := support_deg_le hF hs
  have hA : (C a * (1 + X ^ 2) + C r * (1 - X ^ 2) : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have hB : (C b * (1 + X ^ 2) + C (2 * r) * X : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have hW : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  calc _ ≤ (C (F.coeff s) * (C a * (1 + X ^ 2) + C r * (1 - X ^ 2)) ^ (s 0) *
        (C b * (1 + X ^ 2) + C (2 * r) * X) ^ (s 1)).natDegree +
        ((1 + X ^ 2 : ℝ[X]) ^ (D - s 0 - s 1)).natDegree := natDegree_mul_le
    _ ≤ ((C (F.coeff s) * (C a * (1 + X ^ 2) + C r * (1 - X ^ 2)) ^ (s 0)).natDegree +
        ((C b * (1 + X ^ 2) + C (2 * r) * X) ^ (s 1)).natDegree) +
        ((1 + X ^ 2 : ℝ[X]) ^ (D - s 0 - s 1)).natDegree := by gcongr; exact natDegree_mul_le
    _ ≤ (((C (F.coeff s)).natDegree + ((C a * (1 + X ^ 2) + C r * (1 - X ^ 2)) ^ (s 0)).natDegree) +
        ((C b * (1 + X ^ 2) + C (2 * r) * X) ^ (s 1)).natDegree) +
        ((1 + X ^ 2 : ℝ[X]) ^ (D - s 0 - s 1)).natDegree := by gcongr; exact natDegree_mul_le
    _ ≤ ((0 + s 0 * 2) + s 1 * 2) + (D - s 0 - s 1) * 2 := by
        gcongr
        · rw [natDegree_C]
        · exact natDegree_pow_le_of_le _ hA
        · exact natDegree_pow_le_of_le _ hB
        · exact natDegree_pow_le_of_le _ hW
    _ = 2 * D := by omega

/-- A finite set of reals separated by another finite set has at most one more element. -/
theorem card_le_of_between (R : Finset ℝ) :
    ∀ T : Finset ℝ, (∀ t ∈ T, ∀ t' ∈ T, t < t' → ∃ ρ ∈ R, t < ρ ∧ ρ < t') →
      T.card ≤ (R.filter fun ρ => ∃ t ∈ T, ρ < t).card + 1 := by
  intro T
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro hsep
    have ih' := ih fun t ht t' ht' h => hsep t (mem_insert_of_mem ht) t' (mem_insert_of_mem ht') h
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem has]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs; simp
    · obtain ⟨m, hm, hmax⟩ := s.exists_max_image id hs
      obtain ⟨ρ, hρ, hmρ, hρa⟩ := hsep m (mem_insert_of_mem hm) a (mem_insert_self a s) (ha m hm)
      have hsub : insert ρ (R.filter fun ρ => ∃ t ∈ s, ρ < t) ⊆
          R.filter fun ρ => ∃ t ∈ insert a s, ρ < t := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hρ, a, mem_insert_self a s, hρa⟩
        · obtain ⟨hxR, t, ht, hxt⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hxR, t, mem_insert_of_mem ht, hxt⟩
      have hnot : ρ ∉ R.filter fun ρ => ∃ t ∈ s, ρ < t := by
        intro h
        obtain ⟨-, t, ht, hρt⟩ := mem_filter.mp h
        have := hmax t ht
        simp only [id] at this
        linarith
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot] at this
      omega

theorem restr_ne_zero {F : MvPolynomial (Fin 2) ℝ} {D : ℕ} (hF : F.totalDegree ≤ D) {a b r t : ℝ}
    (ht : MvPolynomial.eval (stereo a b r t) F ≠ 0) : restr F D a b r ≠ 0 := by
  intro h
  have := eval_restr hF a b r t
  rw [h, Polynomial.eval_zero] at this
  exact (mul_ne_zero (pow_ne_zero _ (one_add_sq_pos t).ne') ht) this.symm

/-- Zeros of `F` on a circle on which `F` does not vanish identically. -/
theorem card_zeros_on_circle {F : MvPolynomial (Fin 2) ℝ} {D : ℕ} (hF : F.totalDegree ≤ D)
    {a b r : ℝ} (hr : r ≠ 0) {z₀ : Fin 2 → ℝ} (hz₀ : OnCircle a b r z₀)
    (hF₀ : MvPolynomial.eval z₀ F ≠ 0) (S : Finset (Fin 2 → ℝ))
    (hS : ∀ z ∈ S, OnCircle a b r z ∧ MvPolynomial.eval z F = 0) : S.card ≤ 2 * D + 1 := by
  classical
  -- choose the sign of the radius so that `z₀` is not the missing point
  obtain ⟨r', hr', hcirc, ht₀⟩ : ∃ r' : ℝ, r' ≠ 0 ∧ (∀ z, OnCircle a b r z ↔ OnCircle a b r' z) ∧
      z₀ 0 - a + r' ≠ 0 := by
    by_cases h : z₀ 0 - a + r = 0
    · refine ⟨-r, neg_ne_zero.mpr hr, fun z => by unfold OnCircle; rw [neg_sq], ?_⟩
      intro h'
      have : r = 0 := by linarith
      exact hr this
    · exact ⟨r, hr, fun z => Iff.rfl, h⟩
  have hz₀' := (hcirc z₀).mp hz₀
  have hG : restr F D a b r' ≠ 0 := by
    refine restr_ne_zero hF (t := param a b r' z₀) ?_
    rw [stereo_param hz₀' ht₀]
    exact hF₀
  set q : Fin 2 → ℝ := ![a - r', b]
  have hsplit : S.card ≤ (S.filter (· ≠ q)).card + 1 := by
    have := card_filter_add_card_filter_not (s := S) (· ≠ q)
    have h1 : (S.filter fun z => ¬ z ≠ q).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      simp only [mem_filter, not_not] at hx hy
      rw [hx.2, hy.2]
    omega
  have hroots : (S.filter (· ≠ q)).card ≤ (restr F D a b r').roots.toFinset.card := by
    refine card_le_card_of_injOn (param a b r') ?_ ?_
    · intro z hz
      obtain ⟨hzS, hzq⟩ := mem_filter.mp hz
      obtain ⟨hzc, hzF⟩ := hS z hzS
      have hzc' := (hcirc z).mp hzc
      have hne := param_ne_of_ne hzc' hzq
      simp only [mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hG, Polynomial.IsRoot.def, eval_restr hF, stereo_param hzc' hne, hzF,
        mul_zero]
    · intro z hz w hw h
      obtain ⟨hzS, hzq⟩ := mem_filter.mp hz
      obtain ⟨hwS, hwq⟩ := mem_filter.mp hw
      have hzc' := (hcirc z).mp (hS z hzS).1
      have hwc' := (hcirc w).mp (hS w hwS).1
      rw [← stereo_param hzc' (param_ne_of_ne hzc' hzq), ← stereo_param hwc' (param_ne_of_ne hwc' hwq)]
      exact congrArg _ h
  have hdeg : (restr F D a b r').roots.toFinset.card ≤ 2 * D :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (natDegree_restr F hF a b r'))
  omega

/-- A circle meets at most `2D + 2` connected components of `{F ≠ 0}`. -/
theorem card_components_on_circle {F : MvPolynomial (Fin 2) ℝ} {D : ℕ} (hF : F.totalDegree ≤ D)
    {a b r : ℝ} (_hr : r ≠ 0) (S : Finset (Fin 2 → ℝ))
    (hS : ∀ z ∈ S, OnCircle a b r z ∧ MvPolynomial.eval z F ≠ 0)
    (hdist : ∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      connectedComponentIn {y | MvPolynomial.eval y F ≠ 0} z ≠
        connectedComponentIn {y | MvPolynomial.eval y F ≠ 0} w) :
    S.card ≤ 2 * D + 2 := by
  classical
  set U : Set (Fin 2 → ℝ) := {y | MvPolynomial.eval y F ≠ 0}
  set q : Fin 2 → ℝ := ![a - r, b]
  have hsplit : S.card ≤ (S.filter (· ≠ q)).card + 1 := by
    have := card_filter_add_card_filter_not (s := S) (· ≠ q)
    have h1 : (S.filter fun z => ¬ z ≠ q).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      simp only [mem_filter, not_not] at hx hy
      rw [hx.2, hy.2]
    omega
  set S' := S.filter (· ≠ q)
  rcases S'.eq_empty_or_nonempty with hS' | ⟨z₀, hz₀⟩
  · rw [hS', card_empty] at hsplit; omega
  have hmem : ∀ z ∈ S', OnCircle a b r z ∧ MvPolynomial.eval z F ≠ 0 ∧ z 0 - a + r ≠ 0 := by
    intro z hz
    obtain ⟨hzS, hzq⟩ := mem_filter.mp hz
    exact ⟨(hS z hzS).1, (hS z hzS).2, param_ne_of_ne (hS z hzS).1 hzq⟩
  have hG : restr F D a b r ≠ 0 := by
    refine restr_ne_zero hF (t := param a b r z₀) ?_
    rw [stereo_param (hmem z₀ hz₀).1 (hmem z₀ hz₀).2.2]
    exact (hmem z₀ hz₀).2.1
  set R := (restr F D a b r).roots.toFinset
  set T := S'.image (param a b r)
  have hinj : Set.InjOn (param a b r) S' := by
    intro z hz w hw h
    rw [← stereo_param (hmem z hz).1 (hmem z hz).2.2, ← stereo_param (hmem w hw).1 (hmem w hw).2.2]
    exact congrArg _ h
  have hT : T.card = S'.card := card_image_of_injOn hinj
  have hTeval : ∀ t ∈ T, (restr F D a b r).eval t ≠ 0 := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    rw [eval_restr hF, stereo_param (hmem z hz).1 (hmem z hz).2.2]
    exact mul_ne_zero (pow_ne_zero _ (one_add_sq_pos _).ne') (hmem z hz).2.1
  have hsep : ∀ t ∈ T, ∀ t' ∈ T, t < t' → ∃ ρ ∈ R, t < ρ ∧ ρ < t' := by
    intro t ht t' ht' htt'
    by_contra hno
    push Not at hno
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht'
    have hIcc : ∀ s ∈ Set.Icc (param a b r z) (param a b r w), stereo a b r s ∈ U := by
      intro s hs
      show MvPolynomial.eval (stereo a b r s) F ≠ 0
      intro h0
      have hroot : (restr F D a b r).eval s = 0 := by rw [eval_restr hF, h0, mul_zero]
      rcases eq_or_lt_of_le hs.1 with h1 | h1
      · exact hTeval _ ht (h1 ▸ hroot)
      rcases eq_or_lt_of_le hs.2 with h2 | h2
      · exact hTeval _ ht' (h2 ▸ hroot)
      have hsR : s ∈ R := by
        simp only [R, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hG).mpr hroot
      exact absurd (hno s hsR h1) (not_le.mpr h2)
    have hpre : IsPreconnected (stereo a b r '' Set.Icc (param a b r z) (param a b r w)) :=
      isPreconnected_Icc.image _ (continuous_stereo a b r).continuousOn
    have hsub : stereo a b r '' Set.Icc (param a b r z) (param a b r w) ⊆ U := by
      rintro _ ⟨s, hs, rfl⟩
      exact hIcc s hs
    have hz' : z ∈ stereo a b r '' Set.Icc (param a b r z) (param a b r w) :=
      ⟨param a b r z, ⟨le_refl _, htt'.le⟩, stereo_param (hmem z hz).1 (hmem z hz).2.2⟩
    have hw' : w ∈ stereo a b r '' Set.Icc (param a b r z) (param a b r w) :=
      ⟨param a b r w, ⟨htt'.le, le_refl _⟩, stereo_param (hmem w hw).1 (hmem w hw).2.2⟩
    have hcc := hpre.subset_connectedComponentIn hz' hsub hw'
    have hzw : z ≠ w := by
      intro h
      rw [h] at htt'
      exact lt_irrefl _ htt'
    exact hdist z (mem_filter.mp hz).1 w (mem_filter.mp hw).1 hzw (connectedComponentIn_eq hcc)
  have hb := card_le_of_between R T hsep
  have hR : (R.filter fun ρ => ∃ t ∈ T, ρ < t).card ≤ 2 * D :=
    (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (natDegree_restr F hF a b r)))
  omega

end LeanAportes.Erdos1208.Incidence
