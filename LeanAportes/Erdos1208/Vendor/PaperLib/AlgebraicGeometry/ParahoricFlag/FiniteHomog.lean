/- Adapted for LeanAportes: the declarations of `PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteHomog` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/AlgebraicGeometry/ParahoricFlag/FiniteHomog.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.PaperLib.AlgebraicGeometry.ParahoricFlag.CompleteIntersection
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.NoetherNormalization
public import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.KrullDimension.Integral

set_option maxSynthPendingDepth 3

public section

open MvPolynomial
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Parahoric

universe u v

section HomogIdeal

variable {k : Type u} [Field k]

private theorem homogeneousComponent_mul_eq_sum {σ : Type*} (d : ℕ)
    (F G : MvPolynomial σ k) :
    homogeneousComponent d (F * G) =
      ∑ a ∈ Finset.range (d + 1),
        homogeneousComponent a F * homogeneousComponent (d - a) G := by
  have hF : F = ∑ a ∈ Finset.range (F.totalDegree + d + 1), homogeneousComponent a F := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
      (by simp only [Finset.mem_range] at hn; omega)) fun n _ hn => ?_
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
  have hG : G = ∑ b ∈ Finset.range (G.totalDegree + d + 1), homogeneousComponent b G := by
    conv_lhs => rw [← sum_homogeneousComponent G]
    refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
      (by simp only [Finset.mem_range] at hn; omega)) fun n _ hn => ?_
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
  conv_lhs => rw [hF, hG, Finset.sum_mul]
  rw [map_sum]
  trans ∑ a ∈ Finset.range (F.totalDegree + d + 1),
      if a ≤ d then homogeneousComponent a F * homogeneousComponent (d - a) G else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, map_sum]
    by_cases had : a ≤ d
    · simp only [had, ↓reduceIte]
      rw [Finset.sum_eq_single (d - a)]
      · have hhom :
            (homogeneousComponent a F * homogeneousComponent (d - a) G).IsHomogeneous d := by
          have := (homogeneousComponent_isHomogeneous a F).mul
            (homogeneousComponent_isHomogeneous (d - a) G)
          rwa [Nat.add_sub_of_le had] at this
        exact homogeneousComponent_eq_self hhom
      · intro b _ hne
        have hhom := (homogeneousComponent_isHomogeneous a F).mul
          (homogeneousComponent_isHomogeneous b G)
        rw [homogeneousComponent_of_mem hhom]
        have hne' : d ≠ a + b := by omega
        simp [hne']
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · simp only [had, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hhom := (homogeneousComponent_isHomogeneous a F).mul
        (homogeneousComponent_isHomogeneous b G)
      rw [homogeneousComponent_of_mem hhom]
      have hne' : d ≠ a + b := by omega
      simp [hne']
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

/-- The homogenization of an affine ideal `I ⊆ k[Y₀, …, Y_{M-1}]` in chart `i`: the homogeneous
ideal of all polynomials whose homogeneous components dehomogenize into `I`. -/
def homogIdeal {M : ℕ} (i : Fin (M + 1)) (I : Ideal (MvPolynomial (Fin M) k)) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) where
  carrier := {F | ∀ d, TauCeti.dehomogenize i (homogeneousComponent d F) ∈ I}
  zero_mem' d := by simp
  add_mem' {F G} hF hG d := by
    rw [map_add, map_add]
    exact I.add_mem (hF d) (hG d)
  smul_mem' F {G} hG d := by
    change TauCeti.dehomogenize i (homogeneousComponent d (F * G)) ∈ I
    rw [homogeneousComponent_mul_eq_sum, map_sum]
    refine I.sum_mem fun a _ => ?_
    rw [map_mul]
    exact I.mul_mem_left _ (hG (d - a))
  is_homogeneous' d F hF := by
    intro e
    change TauCeti.dehomogenize i
      (homogeneousComponent e (GradedRing.proj (homogeneousSubmodule (Fin (M + 1)) k) d F)) ∈ I
    have hproj : GradedRing.proj (homogeneousSubmodule (Fin (M + 1)) k) d F =
        homogeneousComponent d F := by
      rw [GradedRing.proj_apply]
      exact MvPolynomial.decomposition.decompose'_apply F d
    rw [hproj, homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous d F)]
    split_ifs with hed
    · subst hed; exact hF e
    · simp

@[simp]
theorem mem_homogIdeal_iff {M : ℕ} (i : Fin (M + 1)) (I : Ideal (MvPolynomial (Fin M) k))
    (F : MvPolynomial (Fin (M + 1)) k) :
    F ∈ homogIdeal i I ↔
      ∀ d, TauCeti.dehomogenize i (homogeneousComponent d F) ∈ I :=
  Iff.rfl

theorem mem_homogIdeal_iff_of_isHomogeneous {M : ℕ} (i : Fin (M + 1))
    (I : Ideal (MvPolynomial (Fin M) k)) {F : MvPolynomial (Fin (M + 1)) k} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    F ∈ (homogIdeal i I).toIdeal ↔ TauCeti.dehomogenize i F ∈ I := by
  rw [HomogeneousIdeal.mem_iff, mem_homogIdeal_iff]
  constructor
  · intro h
    simpa [homogeneousComponent_eq_self hF] using h d
  · intro h e
    rw [homogeneousComponent_of_mem hF]
    split_ifs with he
    · exact h
    · simp

theorem X_notMem_homogIdeal {M : ℕ} (i : Fin (M + 1)) {I : Ideal (MvPolynomial (Fin M) k)}
    (hI : I ≠ ⊤) :
    X i ∉ (homogIdeal i I).toIdeal := by
  rw [mem_homogIdeal_iff_of_isHomogeneous i I (isHomogeneous_X k i)]
  simpa using mt (Ideal.eq_top_iff_one I).mpr hI

theorem homogIdeal_mono {M : ℕ} (i : Fin (M + 1)) {I J : Ideal (MvPolynomial (Fin M) k)}
    (h : I ≤ J) :
    (homogIdeal i I).toIdeal ≤ (homogIdeal i J).toIdeal :=
  fun _ hF d => h (hF d)

@[simp]
theorem map_dehomogenize_homogIdeal {M : ℕ} (i : Fin (M + 1))
    (I : Ideal (MvPolynomial (Fin M) k)) :
    (homogIdeal i I).toIdeal.map (TauCeti.dehomogenize i) = I := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, ← sum_homogeneousComponent F, map_sum]
    exact I.sum_mem fun d _ => hF d
  · intro p hp
    obtain ⟨q, hq_hom, hq_eq⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i
      (le_refl p.totalDegree)
    rw [← hq_eq]
    exact Ideal.mem_map_of_mem _ ((mem_homogIdeal_iff_of_isHomogeneous i I hq_hom).mpr (hq_eq ▸ hp))

theorem homogIdeal_injective {M : ℕ} (i : Fin (M + 1)) :
    Function.Injective (fun I : Ideal (MvPolynomial (Fin M) k) => (homogIdeal i I).toIdeal) := by
  intro I J h
  have := congrArg (Ideal.map (TauCeti.dehomogenize i)) h
  simpa only [map_dehomogenize_homogIdeal] using this

theorem isPrime_homogIdeal {M : ℕ} (i : Fin (M + 1)) (P : Ideal (MvPolynomial (Fin M) k))
    [hP : P.IsPrime] : (homogIdeal i P).toIdeal.IsPrime := by
  classical
  refine ⟨fun htop => ?_, fun {F G} hFG => ?_⟩
  · exact X_notMem_homogIdeal i hP.ne_top (htop.symm ▸ Submodule.mem_top)
  · by_contra hnot
    push Not at hnot
    obtain ⟨hF, hG⟩ := hnot
    rw [HomogeneousIdeal.mem_iff, mem_homogIdeal_iff] at hF hG
    push Not at hF hG
    let a := Nat.find hF
    let b := Nat.find hG
    have ha : TauCeti.dehomogenize i (homogeneousComponent a F) ∉ P := Nat.find_spec hF
    have hb : TauCeti.dehomogenize i (homogeneousComponent b G) ∉ P := Nat.find_spec hG
    have ha_min : ∀ c < a, TauCeti.dehomogenize i (homogeneousComponent c F) ∈ P := fun c hc =>
      by_contra (Nat.find_min hF hc)
    have hb_min : ∀ e < b, TauCeti.dehomogenize i (homogeneousComponent e G) ∈ P := fun e he =>
      by_contra (Nat.find_min hG he)
    have hsum : TauCeti.dehomogenize i (homogeneousComponent (a + b) (F * G)) ∈ P := hFG (a + b)
    rw [homogeneousComponent_mul_eq_sum, map_sum] at hsum
    have hrest : ∑ c ∈ (Finset.range (a + b + 1)).erase a,
        TauCeti.dehomogenize i
          (homogeneousComponent c F * homogeneousComponent (a + b - c) G) ∈ P := by
      refine P.sum_mem fun c hc => ?_
      rw [map_mul]
      have hne : c ≠ a := (Finset.mem_erase.mp hc).1
      have hc_lt : c < a + b + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hc).2
      by_cases hlt : c < a
      · exact P.mul_mem_right _ (ha_min c hlt)
      · exact P.mul_mem_left _ (hb_min (a + b - c) (by omega))
    have hmem_a : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem_a, Nat.add_sub_cancel_left] at hsum
    have hprod : TauCeti.dehomogenize i (homogeneousComponent a F) *
        TauCeti.dehomogenize i (homogeneousComponent b G) ∈ P := by
      rw [← map_mul]
      simpa using P.sub_mem hsum hrest
    exact (hP.mem_or_mem hprod).elim ha hb

private theorem map_C_eq_ker_mapRingHom' {A : Type u} [CommRing A] (r : Ideal A) :
    r.map Polynomial.C = RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk r)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro f hf
    rw [RingHom.mem_ker, Polynomial.coe_mapRingHom] at hf
    rw [f.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem _ fun n _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    have hcoeff := congrArg (fun p => p.coeff n) hf
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff

/-- Homogenizing a prime ideal raises the Krull dimension of the quotient by at least `1`. -/
theorem ringKrullDim_quotient_homogIdeal_ge {M : ℕ} (i : Fin (M + 1))
    (P : Ideal (MvPolynomial (Fin M) k)) :
    ringKrullDim (MvPolynomial (Fin M) k ⧸ P) + 1 ≤
      ringKrullDim (MvPolynomial (Fin (M + 1)) k ⧸ (homogIdeal i P).toIdeal) := by
  let H := homogIdeal i P
  let A := MvPolynomial (Fin M) k ⧸ H.toIdeal.map (TauCeti.dehomogenize i)
  have hAe : A ≃+* MvPolynomial (Fin M) k ⧸ P :=
    (Ideal.quotientEquivAlgOfEq k (map_dehomogenize_homogIdeal i P)).toRingEquiv
  rw [← ringKrullDim_eq_of_ringEquiv hAe]
  let S := MvPolynomial (Fin (M + 1)) k ⧸ H.toIdeal
  let L := Localization.Away (Polynomial.X : Polynomial A)
  have hL_le : ringKrullDim L ≤ ringKrullDim S := by
    rw [← ringKrullDim_eq_of_ringEquiv (coneAwayEquivLaurent H i).toRingEquiv]
    have hmono : Monotone
        (PrimeSpectrum.comap
          (algebraMap S (Localization.Away (Ideal.Quotient.mk H.toIdeal (X i))))) :=
      fun _ _ h => Ideal.comap_mono h
    exact Order.krullDim_le_of_strictMono _
      (hmono.strictMono_of_injective
        (PrimeSpectrum.localization_comap_injective
          (Localization.Away (Ideal.Quotient.mk H.toIdeal (X i)))
          (.powers (Ideal.Quotient.mk H.toIdeal (X i)))))
  refine le_trans ?_ hL_le
  change Order.krullDim (PrimeSpectrum A) + 1 ≤ Order.krullDim (PrimeSpectrum L)
  have hchain : ∀ l : LTSeries (PrimeSpectrum A),
      ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum L) := by
    intro l
    let q : Fin (l.length + 2) → Ideal (Polynomial A) := fun idx =>
      if h : idx.1 < l.length + 1 then
        (l ⟨idx.1, h⟩).asIdeal.map Polynomial.C
      else
        RingHom.ker ((Ideal.Quotient.mk l.last.asIdeal).comp (Polynomial.evalRingHom (1 : A)))
    have hq_prime : ∀ idx, (q idx).IsPrime := fun idx => by
      dsimp only [q]
      split_ifs with h
      · have _ : (l ⟨idx.1, h⟩).asIdeal.IsPrime := (l ⟨idx.1, h⟩).isPrime
        rw [map_C_eq_ker_mapRingHom']
        exact RingHom.ker_isPrime _
      · have _ : l.last.asIdeal.IsPrime := l.last.isPrime
        exact RingHom.ker_isPrime _
    have hq_notX : ∀ idx, Polynomial.X ∉ q idx := fun idx => by
      dsimp only [q]
      split_ifs with h
      · rw [map_C_eq_ker_mapRingHom', RingHom.mem_ker, Polynomial.coe_mapRingHom,
          Polynomial.map_X]
        intro h0
        have hc := congrArg (fun p : Polynomial _ => p.coeff 1) h0
        simp only [Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
        exact (l ⟨idx.1, h⟩).isPrime.ne_top
          ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hc))
      · rw [RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
          Polynomial.eval_X]
        intro h1
        exact l.last.isPrime.ne_top
          ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h1))
    have hq_strict : StrictMono q := by
      intro a b hab
      have hlt_a : a.1 < l.length + 1 := by omega
      by_cases hlt_b : b.1 < l.length + 1
      · dsimp only [q]
        simp only [hlt_a, hlt_b, ↓reduceDIte]
        have hlab : (l ⟨a.1, hlt_a⟩).asIdeal < (l ⟨b.1, hlt_b⟩).asIdeal :=
          l.strictMono (show (⟨a.1, hlt_a⟩ : Fin (l.length + 1)) < ⟨b.1, hlt_b⟩ from hab)
        refine lt_of_le_of_ne (Ideal.map_mono hlab.le) fun heq => hlab.ne ?_
        ext x
        have hx := congrArg (fun I : Ideal (Polynomial A) => Polynomial.C x ∈ I) heq
        simpa [map_C_eq_ker_mapRingHom', Polynomial.coe_mapRingHom,
          Ideal.Quotient.eq_zero_iff_mem] using hx
      · dsimp only [q]
        simp only [hlt_a, hlt_b, ↓reduceDIte]
        have hle_last : (l ⟨a.1, hlt_a⟩).asIdeal ≤ l.last.asIdeal := by
          by_cases hae : a.1 = l.length
          · change (l ⟨a.1, hlt_a⟩).asIdeal ≤ (l (Fin.last l.length)).asIdeal
            have heq_fin : (⟨a.1, hlt_a⟩ : Fin (l.length + 1)) = Fin.last l.length :=
              Fin.ext hae
            rw [heq_fin]
          · exact (l.strictMono (show (⟨a.1, hlt_a⟩ : Fin (l.length + 1)) < Fin.last l.length by
              exact Fin.mk_lt_mk.mpr (by omega))).le
        have hle_map : (l ⟨a.1, hlt_a⟩).asIdeal.map Polynomial.C ≤
            RingHom.ker ((Ideal.Quotient.mk l.last.asIdeal).comp
              (Polynomial.evalRingHom (1 : A))) := by
          rw [Ideal.map_le_iff_le_comap]
          intro x hx
          rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, Ideal.Quotient.eq_zero_iff_mem]
          exact hle_last hx
        refine lt_of_le_of_ne hle_map fun heq => ?_
        have hX1 : Polynomial.X - 1 ∈ RingHom.ker
            ((Ideal.Quotient.mk l.last.asIdeal).comp (Polynomial.evalRingHom (1 : A))) := by
          rw [RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
        rw [← heq, map_C_eq_ker_mapRingHom', RingHom.mem_ker, Polynomial.coe_mapRingHom,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at hX1
        have hc := congrArg (fun p : Polynomial _ => p.coeff 1) hX1
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_one,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
        exact (l ⟨a.1, hlt_a⟩).isPrime.ne_top
          ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hc))
    let lL : LTSeries (PrimeSpectrum L) :=
      { length := l.length + 1
        toFun := fun idx =>
          ⟨(q idx).map (algebraMap (Polynomial A) L),
            IsLocalization.isPrime_of_isPrime_disjoint (.powers Polynomial.X) L (q idx)
              (hq_prime idx)
              ((Ideal.disjoint_powers_iff_notMem Polynomial.X (hq_prime idx).isRadical).mpr
                (hq_notX idx))⟩
        step := fun i => by
          have hlt : q i.castSucc < q i.succ := hq_strict i.castSucc_lt_succ
          have hle : (q i.castSucc).map (algebraMap (Polynomial A) L) ≤
              (q i.succ).map (algebraMap (Polynomial A) L) := Ideal.map_mono hlt.le
          refine lt_of_le_of_ne hle fun heq => hlt.ne ?_
          have h1 := IsLocalization.under_map_of_isPrime_disjoint (.powers Polynomial.X) L
            (hq_prime i.castSucc)
            ((Ideal.disjoint_powers_iff_notMem Polynomial.X
              (hq_prime i.castSucc).isRadical).mpr (hq_notX i.castSucc))
          have h2 := IsLocalization.under_map_of_isPrime_disjoint (.powers Polynomial.X) L
            (hq_prime i.succ)
            ((Ideal.disjoint_powers_iff_notMem Polynomial.X
              (hq_prime i.succ).isRadical).mpr (hq_notX i.succ))
          rw [← h1, ← h2, heq] }
    exact Order.LTSeries.length_le_krullDim lL
  rcases isEmpty_or_nonempty (LTSeries (PrimeSpectrum A)) with hE | ⟨⟨l₀⟩⟩
  · rw [Order.krullDim, ciSup_of_empty]
    exact bot_le
  · cases hL : Order.krullDim (PrimeSpectrum L) with
    | bot =>
      have h0 := hchain l₀
      rw [hL] at h0
      exact absurd h0 (by simp)
    | coe v =>
      cases v with
      | top => exact le_top
      | coe n =>
        have hn : ∀ l : LTSeries (PrimeSpectrum A), l.length + 1 ≤ n := fun l => by
          have h := hchain l
          rw [hL] at h
          exact_mod_cast h
        have hpos : 1 ≤ n := by have := hn l₀; omega
        have hle : Order.krullDim (PrimeSpectrum A) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
          rw [Order.krullDim]
          refine iSup_le fun l => ?_
          have := hn l
          exact_mod_cast (show l.length ≤ n - 1 by omega)
        calc Order.krullDim (PrimeSpectrum A) + 1
            ≤ ((n - 1 : ℕ) : WithBot ℕ∞) + 1 := add_le_add hle le_rfl
          _ = ((n : ℕ) : WithBot ℕ∞) := by
              have : (n - 1) + 1 = n := Nat.sub_add_cancel hpos
              exact_mod_cast this

end HomogIdeal

section PointCounting

variable {k : Type u} [Field k]

end PointCounting

section FiltrationAndInterpolation

variable {k : Type u} [Field k]

end FiltrationAndInterpolation

end AlgebraicGeometry.Parahoric
