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

/-! # Discriminants of a polynomial in `ℝ³`, along the first coordinate

A polynomial `f` in `(s, x, y)` is a polynomial in `s` over `A = ℝ[x, y]`. Its irreducible factors
that involve `s` are primitive, so by Gauss's lemma they stay irreducible over the fraction field,
hence separable: the resultant with the derivative does not vanish. The product `R` of the leading
coefficients and these resultants is a nonzero polynomial in `(x, y)` of degree at most
`3 deg(f)²`, and over a point where `R` does not vanish every factor has its full degree in `s`
and only simple roots. -/

namespace LeanAportes.Erdos1208.Incidence

open Polynomial

/-- Polynomials in the plane. -/
abbrev A2 := MvPolynomial (Fin 2) ℝ

theorem totalDegree_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) A2) {e : ℕ}
    (h : ∀ i j, (M i j).totalDegree ≤ e) : M.det.totalDegree ≤ n * e := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hs : (((Equiv.Perm.sign σ : ℤ) : A2)).totalDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> simp
  rw [hs, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : Fin n, e := Finset.sum_le_sum fun i _ => h _ _
    _ = n * e := by simp

theorem natDegree_derivative_eq' {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : R[X]}
    (hp : p.natDegree ≠ 0) : (derivative p).natDegree = p.natDegree - 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_derivative_le p) ?_
  rw [coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr ?_) ?_
  · rintro rfl; simp at hp
  · exact_mod_cast Nat.succ_ne_zero (p.natDegree - 1)

/-- An irreducible factor that involves the variable is coprime to its derivative. -/
theorem resultant_derivative_ne_zero {g : A2[X]} (hg : Irreducible g) (hd : g.natDegree ≠ 0) :
    g.resultant (derivative g) ≠ 0 := by
  have hp : g.IsPrimitive := hg.isPrimitive hd
  have hK : Irreducible (g.map (algebraMap A2 (FractionRing A2))) :=
    (hp.irreducible_iff_irreducible_map_fraction_map).mp hg
  have hinj : Function.Injective (algebraMap A2 (FractionRing A2)) :=
    IsFractionRing.injective A2 (FractionRing A2)
  have h1 := resultant_ne_zero _ _ ((separable_def _).mp hK.separable)
  rw [derivative_map, natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at h1
  exact fun h => h1 (by rw [h, map_zero])

/-- Over a point where the leading coefficient and the resultant do not vanish, the factor keeps
its degree and has only simple roots. -/
theorem simple_of_eval_ne_zero {g : A2[X]} (hd : g.natDegree ≠ 0) (v : Fin 2 → ℝ)
    (hR : MvPolynomial.eval v (g.leadingCoeff * g.resultant (derivative g)) ≠ 0) :
    (g.map (MvPolynomial.eval v)).coeff g.natDegree ≠ 0 ∧
      ∀ s, (g.map (MvPolynomial.eval v)).eval s = 0 →
        (derivative (g.map (MvPolynomial.eval v))).eval s ≠ 0 := by
  set φ : A2 →+* ℝ := MvPolynomial.eval v
  rw [map_mul] at hR
  have hlc : φ g.leadingCoeff ≠ 0 := left_ne_zero_of_mul hR
  have hres : φ (g.resultant (derivative g)) ≠ 0 := right_ne_zero_of_mul hR
  have hc : (g.map φ).coeff g.natDegree ≠ 0 := by rwa [coeff_map]
  refine ⟨hc, ?_⟩
  have e1 : (g.map φ).natDegree = g.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
  have hd' : (g.map φ).natDegree ≠ 0 := by rwa [e1]
  have e2 : ((derivative g).map φ).natDegree = (derivative g).natDegree := by
    rw [← derivative_map, natDegree_derivative_eq' hd', natDegree_derivative_eq' hd, e1]
  have hne : (g.map φ).resultant (derivative (g.map φ)) ≠ 0 := by
    rw [derivative_map, e1, e2, resultant_map_map]
    exact hres
  have h0 : g.map φ ≠ 0 := fun h => hc (by rw [h, coeff_zero])
  have hcop : IsCoprime (g.map φ) (derivative (g.map φ)) := by
    by_contra h
    exact hne (resultant_eq_zero_iff.mpr ⟨Or.inl h0, h⟩)
  intro s hs hs'
  exact not_isUnit_X_sub_C s (hcop.isUnit_of_dvd' (dvd_iff_isRoot.mpr hs) (dvd_iff_isRoot.mpr hs'))

/-- Splitting off the first variable. -/
noncomputable abbrev eS : MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] A2[X] := MvPolynomial.finSuccEquiv ℝ 2

/-- The total degree of a polynomial in `s` over `A2`, as a polynomial in three variables. -/
noncomputable def tdeg (g : A2[X]) : ℕ := (eS.symm g).totalDegree

theorem totalDegree_coeff_le_tdeg (g : A2[X]) (i : ℕ) : (g.coeff i).totalDegree ≤ tdeg g := by
  by_cases hci : g.coeff i = 0
  · rw [hci, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (eS.symm g) i
      (by rwa [AlgEquiv.apply_symm_apply])
    rw [AlgEquiv.apply_symm_apply] at h
    unfold tdeg; omega

theorem natDegree_le_tdeg {g : A2[X]} (hg : g ≠ 0) : g.natDegree ≤ tdeg g := by
  have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (eS.symm g) g.natDegree
      (by rw [AlgEquiv.apply_symm_apply]; exact leadingCoeff_ne_zero.mpr hg)
  unfold tdeg; omega

theorem totalDegree_coeff_derivative_le (g : A2[X]) (i : ℕ) :
    ((derivative g).coeff i).totalDegree ≤ tdeg g := by
  rw [coeff_derivative]
  have e : ((i : A2) + 1) = MvPolynomial.C ((i : ℝ) + 1) := by simp
  rw [e]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact totalDegree_coeff_le_tdeg g (i + 1)

theorem totalDegree_sylvester_le (f g : A2[X]) (m n e : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ e) (hg : ∀ i, (g.coeff i).totalDegree ≤ e)
    (i j : Fin (m + n)) : ((sylvester f g m n) i j).totalDegree ≤ e := by
  unfold sylvester
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem totalDegree_resultant_derivative_le {g : A2[X]} (hg : g ≠ 0) :
    (g.resultant (derivative g)).totalDegree ≤ 2 * tdeg g * tdeg g := by
  unfold resultant
  refine (totalDegree_det_le _ fun i j => totalDegree_sylvester_le g (derivative g) _ _ _
    (totalDegree_coeff_le_tdeg g) (totalDegree_coeff_derivative_le g) i j).trans ?_
  have h1 := natDegree_le_tdeg hg
  have h2 : (derivative g).natDegree ≤ tdeg g := (natDegree_derivative_le g).trans (by omega)
  have : g.natDegree + (derivative g).natDegree ≤ 2 * tdeg g := by omega
  exact Nat.mul_le_mul_right _ this

theorem totalDegree_multiset_prod (s : Multiset (MvPolynomial (Fin 3) ℝ)) (h : ∀ p ∈ s, p ≠ 0) :
    s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      MvPolynomial.totalDegree_mul_of_isDomain (h a (Multiset.mem_cons_self a s))
        (Multiset.prod_ne_zero fun h0 => h 0 (Multiset.mem_cons_of_mem h0) rfl),
      ih fun p hp => h p (Multiset.mem_cons_of_mem hp)]

/-- **Discriminant of a polynomial in `ℝ³`.** The zero set of `f` over a point `v` of the plane is
that of `F₀` (factors free of `s`) or a root of one of the factors `g ∈ G`; off the zero set of
`R`, each `g` keeps its degree and has simple roots. -/
theorem exists_discriminant {f : MvPolynomial (Fin 3) ℝ} (hf : f ≠ 0) :
    ∃ (G : Finset A2[X]) (F₀ R : A2),
      (F₀ ≠ 0 ∧ F₀.totalDegree ≤ f.totalDegree ∧ ∑ g ∈ G, tdeg g ≤ f.totalDegree) ∧
      R ≠ 0 ∧ R.totalDegree ≤ 3 * f.totalDegree ^ 2 ∧
      (∀ g ∈ G, g.natDegree ≠ 0) ∧
      (∀ (s : ℝ) (v : Fin 2 → ℝ), MvPolynomial.eval (Fin.cons s v) f = 0 ↔
        MvPolynomial.eval v F₀ = 0 ∨ ∃ g ∈ G, (g.map (MvPolynomial.eval v)).eval s = 0) ∧
      (∀ v, MvPolynomial.eval v R ≠ 0 → ∀ g ∈ G,
        (g.map (MvPolynomial.eval v)).coeff g.natDegree ≠ 0 ∧
        ∀ s, (g.map (MvPolynomial.eval v)).eval s = 0 →
          (derivative (g.map (MvPolynomial.eval v))).eval s ≠ 0) := by
  classical
  obtain ⟨F, hFdef⟩ : ∃ F, F = eS f := ⟨_, rfl⟩
  have hF : F ≠ 0 := fun h => hf (eS.injective (by rw [← hFdef, h, map_zero]))
  obtain ⟨fs, hfs⟩ : ∃ fs, fs = UniqueFactorizationMonoid.factors F := ⟨_, rfl⟩
  have hirr : ∀ p ∈ fs, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_factor p (hfs ▸ hp)
  obtain ⟨u, hu⟩ := hfs ▸ UniqueFactorizationMonoid.factors_prod hF
  obtain ⟨G, hGdef⟩ : ∃ G : Finset A2[X], G = fs.toFinset.filter fun g => g.natDegree ≠ 0 :=
    ⟨_, rfl⟩
  obtain ⟨F₀, hF₀def⟩ : ∃ F₀ : A2,
      F₀ = ((fs.filter fun g => g.natDegree = 0).map fun g => g.coeff 0).prod := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : A2, R = ∏ g ∈ G, g.leadingCoeff * g.resultant (derivative g) :=
    ⟨_, rfl⟩
  have hG : ∀ g ∈ G, Irreducible g ∧ g.natDegree ≠ 0 := fun g hg => by
    rw [hGdef, Finset.mem_filter, Multiset.mem_toFinset] at hg
    exact ⟨hirr g hg.1, hg.2⟩
  have hfs0 : ∀ p ∈ fs, p ≠ 0 := fun p hp => (hirr p hp).ne_zero
  -- the degrees of the factors add up to at most that of `f`
  have hsum : (fs.map tdeg).sum ≤ f.totalDegree := by
    have h0' : ∀ p ∈ fs.map eS.symm, p ≠ 0 := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
      exact (map_ne_zero_iff eS.symm eS.symm.injective).mpr (hfs0 q hq)
    have e1 : (fs.map tdeg).sum = ((fs.map eS.symm).map MvPolynomial.totalDegree).sum := by
      rw [Multiset.map_map]; rfl
    have hp0 : eS.symm fs.prod ≠ 0 := by
      rw [map_multiset_prod]; exact Multiset.prod_ne_zero fun h => h0' 0 h rfl
    have hu0 : eS.symm (u : A2[X]) ≠ 0 :=
      (map_ne_zero_iff eS.symm eS.symm.injective).mpr u.ne_zero
    rw [e1, ← totalDegree_multiset_prod _ h0', ← map_multiset_prod]
    calc _ ≤ (eS.symm fs.prod).totalDegree + (eS.symm (u : A2[X])).totalDegree :=
          Nat.le_add_right _ _
      _ = (eS.symm fs.prod * eS.symm (u : A2[X])).totalDegree :=
          (MvPolynomial.totalDegree_mul_of_isDomain hp0 hu0).symm
      _ = f.totalDegree := by rw [← map_mul, hu, hFdef, AlgEquiv.symm_apply_apply]
  have hGsum : ∑ g ∈ G, tdeg g ≤ f.totalDegree := by
    refine le_trans ?_ hsum
    calc ∑ g ∈ G, tdeg g ≤ ∑ g ∈ fs.toFinset, tdeg g := by
          rw [hGdef]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ (fs.map tdeg).sum := by
          rw [Finset.sum_multiset_map_count]
          refine Finset.sum_le_sum fun g hg => ?_
          have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hg)
          rw [smul_eq_mul]
          exact Nat.le_mul_of_pos_left _ this
  refine ⟨G, F₀, R, ⟨?_, ?_, hGsum⟩, ?_, ?_, fun g hg => (hG g hg).2, ?_, ?_⟩
  · rw [hF₀def]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp h
    rw [Multiset.mem_filter] at hp
    exact hfs0 p hp.1 ((eq_C_of_natDegree_eq_zero hp.2).trans (by rw [hp0, map_zero]))
  · rw [hF₀def]
    refine (MvPolynomial.totalDegree_multiset_prod _).trans (le_trans ?_ hsum)
    rw [Multiset.map_map]
    calc _ ≤ ((fs.filter fun g => g.natDegree = 0).map tdeg).sum :=
          Multiset.sum_map_le_sum_map _ _ fun g _ => totalDegree_coeff_le_tdeg g 0
      _ ≤ (fs.map tdeg).sum := by
          conv_rhs => rw [← Multiset.filter_add_not (fun g : A2[X] => g.natDegree = 0) fs]
          rw [Multiset.map_add, Multiset.sum_add]
          exact Nat.le_add_right _ _
  · rw [hRdef]
    refine Finset.prod_ne_zero_iff.mpr fun g hg => mul_ne_zero ?_ ?_
    · exact leadingCoeff_ne_zero.mpr (hG g hg).1.ne_zero
    · exact resultant_derivative_ne_zero (hG g hg).1 (hG g hg).2
  · rw [hRdef]
    calc (∏ g ∈ G, g.leadingCoeff * g.resultant (derivative g)).totalDegree
        ≤ ∑ g ∈ G, (g.leadingCoeff * g.resultant (derivative g)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ g ∈ G, 3 * tdeg g * tdeg g := Finset.sum_le_sum fun g hg => by
          have hg0 := (hG g hg).1.ne_zero
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 : g.leadingCoeff.totalDegree ≤ tdeg g := totalDegree_coeff_le_tdeg g _
          have h2 := totalDegree_resultant_derivative_le hg0
          have h3 : 1 ≤ tdeg g :=
            (Nat.one_le_iff_ne_zero.mpr (hG g hg).2).trans (natDegree_le_tdeg hg0)
          nlinarith
      _ ≤ ∑ g ∈ G, 3 * tdeg g * f.totalDegree := Finset.sum_le_sum fun g hg => by
          have : tdeg g ≤ f.totalDegree :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg).trans hGsum
          exact Nat.mul_le_mul_left _ this
      _ = 3 * (∑ g ∈ G, tdeg g) * f.totalDegree := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 3 * f.totalDegree * f.totalDegree :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGsum)
      _ = 3 * f.totalDegree ^ 2 := by ring
  · intro s v
    set ψ : A2[X] →+* ℝ := (evalRingHom s).comp (mapRingHom (MvPolynomial.eval v))
    have hψ : ∀ p : A2[X], ψ p = (p.map (MvPolynomial.eval v)).eval s := fun p => by simp [ψ]
    have hψ0 : ∀ p : A2[X], p.natDegree = 0 → ψ p = MvPolynomial.eval v (p.coeff 0) := by
      intro p hd
      rw [hψ, eq_C_of_natDegree_eq_zero hd]
      simp
    have hF₀ : MvPolynomial.eval v F₀ = 0 ↔
        ∃ p ∈ fs, p.natDegree = 0 ∧ MvPolynomial.eval v (p.coeff 0) = 0 := by
      rw [hF₀def, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
        Multiset.mem_map]
      constructor
      · rintro ⟨p, hp, h0⟩
        rw [Multiset.mem_filter] at hp
        exact ⟨p, hp.1, hp.2, h0⟩
      · rintro ⟨p, hp, hd, h0⟩
        exact ⟨p, Multiset.mem_filter.mpr ⟨hp, hd⟩, h0⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval', ← hFdef, ← hψ, ← hu, map_mul]
    have hu0 : ψ (u : A2[X]) ≠ 0 := (u.isUnit.map ψ).ne_zero
    rw [mul_eq_zero, or_iff_left hu0, map_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.mem_map, hF₀]
    constructor
    · rintro ⟨p, hp, hp0⟩
      by_cases hd : p.natDegree = 0
      · exact Or.inl ⟨p, hp, hd, by rwa [hψ0 p hd] at hp0⟩
      · refine Or.inr ⟨p, ?_, by rwa [hψ] at hp0⟩
        rw [hGdef, Finset.mem_filter, Multiset.mem_toFinset]
        exact ⟨hp, hd⟩
    · rintro (⟨p, hp, hd, h0⟩ | ⟨g, hg, h0⟩)
      · exact ⟨p, hp, by rw [hψ0 p hd]; exact h0⟩
      · rw [hGdef, Finset.mem_filter, Multiset.mem_toFinset] at hg
        exact ⟨g, hg.1, by rw [hψ]; exact h0⟩
  · intro v hv g hg
    refine simple_of_eval_ne_zero (hG g hg).2 v ?_
    rw [hRdef, map_prod] at hv
    exact Finset.prod_ne_zero_iff.mp hv g hg

end LeanAportes.Erdos1208.Incidence
