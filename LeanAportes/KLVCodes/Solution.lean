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

/-! The definitions `OpenQuantumProblem14.Hilb`, `OpenQuantumProblem14.Op` and
`OpenQuantumProblem14.CorrectsErrors` and the statement
`OpenQuantumProblem14.tough_error_models.variants.lower_bound_of_one_mem` are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/OpenQuantumProblems/14.lean,
without the `@[category]` attribute.

* E. Knill, R. Laflamme and L. Viola, *Theory of Quantum Error Correction for General Noise*,
  Phys. Rev. Lett. 84, 2525 (2000), arXiv:quant-ph/9908066. -/

noncomputable section

namespace OpenQuantumProblem14

/-- The $n$-dimensional Hilbert space $\mathbb{C}^n$. -/
abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Operators on $\mathbb{C}^n$. -/
abbrev Op (n : ℕ) := Hilb n →L[ℂ] Hilb n

/-- The code `C` corrects the error model `E` (the Knill–Laflamme condition): for all
$A, B \in E$ there is a scalar $s$ with $P_C A^* B P_C = s P_C$. -/
def CorrectsErrors {n : ℕ} (C : Submodule ℂ (Hilb n)) (E : Submodule ℂ (Op n)) : Prop :=
  ∀ A ∈ E, ∀ B ∈ E, ∃ s : ℂ,
    C.starProjection * (star A * B) * C.starProjection = s • C.starProjection

end OpenQuantumProblem14

/-! First, unit vectors `c j`, at least `n / e²` of them, are chosen greedily with `⟪A (c i), B (c j)⟫ = 0` for
`i ≠ j` and `A, B ∈ E`. To each one corresponds the point of `ℝ^(e²)` given by the real and imaginary parts of the
numbers `⟪A a (c j), A b (c j)⟫`, where `A a` is a basis of `E`. Tverberg's theorem splits these points into parts
whose convex hulls share a point, and each part gives one vector of the code. Tverberg's theorem is proved here with
Sarkaria's argument and Bárány's colourful Carathéodory theorem. -/

namespace KLVCodes

open Finset
open scoped Classical

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℝ x y

section Tverberg

/-- The point of minimal norm of a convex hull of finitely many points. -/
lemma exists_min_point {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Finite ι] [Nonempty ι] (f : ι → V) :
    ∃ p ∈ convexHull ℝ (Set.range f), ∀ x ∈ convexHull ℝ (Set.range f), ‖p‖ ^ 2 ≤ ⟪p, x⟫ := by
  have hc : IsCompact (convexHull ℝ (Set.range f)) := (Set.finite_range f).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (K := convexHull ℝ (Set.range f)) ⟨f (Classical.arbitrary ι), subset_convexHull ℝ _ ⟨_, rfl⟩⟩ hc.isComplete (convex_convexHull ℝ _) 0
  refine ⟨p, hp, fun x hx => ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hp).1 hmin x hx
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- Bárány's colourful Carathéodory theorem, for colour classes with sum zero. -/
lemma colorful {V ι γ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [Fintype γ] [Nonempty γ] (f : ι → γ → V)
    (hf : ∀ i, ∑ c, f i c = 0) (hcard : Module.finrank ℝ V < Fintype.card ι) :
    ∃ g : ι → γ, (0 : V) ∈ convexHull ℝ (Set.range fun i => f i (g i)) := by
  by_contra! hno
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  choose P hP hPmin using fun g : ι → γ => exists_min_point fun i => f i (g i)
  obtain ⟨g, hg⟩ := Finite.exists_min fun g => ‖P g‖
  set p := P g with hp
  have hp0 : p ≠ 0 := fun h => hno g (h ▸ hP g)
  have hpn : 0 < ‖p‖ ^ 2 := by positivity
  obtain ⟨κ, _, z, w, hz, haff, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull (hP g)
  have hzp : ∀ j, ‖p‖ ^ 2 ≤ ⟪p, z j⟫ := fun j =>
    hPmin g _ (subset_convexHull ℝ _ (hz ⟨j, rfl⟩))
  have hzeq : ∀ j, ⟪p, z j⟫ = ‖p‖ ^ 2 := by
    have h1 : ∑ j, w j * ‖p‖ ^ 2 = ∑ j, w j * ⟪p, z j⟫ := by
      have h0 : ⟪p, ∑ j, w j • z j⟫ = ∑ j, w j * ⟪p, z j⟫ := by
        rw [inner_sum]
        exact sum_congr rfl fun j _ => inner_smul_right _ _ _
      rw [← h0, hsum, ← hp, real_inner_self_eq_norm_sq, ← sum_mul, hw1, one_mul]
    have h2 := (sum_eq_sum_iff_of_le fun j _ =>
      mul_le_mul_of_nonneg_left (hzp j) (hw j).le).1 h1
    exact fun j => (mul_left_cancel₀ (hw j).ne' (h2 j (mem_univ j))).symm
  have hlin : LinearIndependent ℝ z := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ j
    refine affineIndependent_iff.1 haff univ μ ?_ hμ j (mem_univ j)
    have h1 : ⟪p, ∑ j, μ j • z j⟫ = (∑ j, μ j) * ‖p‖ ^ 2 := by
      rw [inner_sum, sum_mul]
      exact sum_congr rfl fun j _ => by rw [inner_smul_right, hzeq]
    rw [hμ, inner_zero_right] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hpn.ne'
  choose h hh using fun j => hz ⟨j, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ j, h j ≠ i₀ := by
    by_contra! hsurj
    have := Fintype.card_le_of_surjective h hsurj
    have := hlin.fintype_card_le_finrank
    omega
  obtain ⟨c, hc⟩ : ∃ c, ⟪p, f i₀ c⟫ ≤ 0 := by
    by_contra! hpos
    have h1 : ⟪p, ∑ c, f i₀ c⟫ = 0 := by rw [hf, inner_zero_right]
    rw [inner_sum] at h1
    exact absurd h1 (sum_pos (fun c _ => hpos c) univ_nonempty).ne'
  set g' := Function.update g i₀ c with hg'
  have hpg' : p ∈ convexHull ℝ (Set.range fun i => f i (g' i)) := by
    refine mem_convexHull_of_exists_fintype w z (fun j => (hw j).le) hw1 (fun j => ⟨h j, ?_⟩) hsum
    rw [← hh j, hg']
    simp only [Function.update_of_ne (hi₀ j)]
  have h1 := hPmin g' p hpg'
  have h2 := hPmin g' (f i₀ c) (subset_convexHull ℝ _ ⟨i₀, by simp [hg']⟩)
  have h3 : ‖p‖ ≤ ‖P g'‖ := hg g'
  have h4 : P g' = p := by
    have h5 : ‖P g' - p‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      have : ‖p‖ ^ 2 ≤ ‖P g'‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      linarith
    have h6 : ‖P g' - p‖ = 0 := by
      have := sq_nonneg ‖P g' - p‖
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 this)
    exact sub_eq_zero.1 (norm_eq_zero.1 h6)
  rw [h4] at h2
  linarith

/-- The vertices of a simplex with `s + 1` vertices around the origin of `ℝ^s`. -/
def σ {s : ℕ} : Option (Fin s) → Fin s → ℝ
  | none, _ => -1
  | some k, l => if k = l then 1 else 0

lemma sum_σ {s : ℕ} (l : Fin s) : ∑ c, σ c l = 0 := by
  simp [Fintype.sum_option, σ]

/-- Homogeneous coordinates. -/
def hom {κ : Type*} (x : κ → ℝ) : Option κ → ℝ
  | none => 1
  | some k => x k

/-- **Tverberg's theorem**: more than `s (d + 1)` points of `ℝ^d` can be split into `s + 1` parts whose
convex hulls share a point. -/
theorem tverberg {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ℕ) (x : ι → κ → ℝ)
    (hcard : s * (Fintype.card κ + 1) < Fintype.card ι) :
    ∃ (g : ι → Option (Fin s)) (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ c, ∑ i with g i = c, w i = 1) ∧
      ∀ c c' k, ∑ i with g i = c, w i * x i k = ∑ i with g i = c', w i * x i k := by
  let f : ι → Option (Fin s) → EuclideanSpace ℝ (Fin s × Option κ) := fun i c =>
    WithLp.toLp 2 fun q => σ c q.1 * hom (x i) q.2
  have hf : ∀ i, ∑ c, f i c = 0 := by
    intro i
    ext q
    change EuclideanSpace.proj (𝕜 := ℝ) q (∑ c, f i c) = 0
    rw [map_sum]
    change ∑ c, σ c q.1 * hom (x i) q.2 = 0
    rw [← sum_mul, sum_σ, zero_mul]
  obtain ⟨g, hg⟩ := colorful f hf (by simpa using hcard)
  obtain ⟨J, _, v, z, hv, hv1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hg
  choose h hh using hz
  let u : ι → ℝ := fun i => ∑ j with h j = i, v j
  have hu : ∀ i, 0 ≤ u i := fun i => sum_nonneg fun j _ => hv j
  have hsw : ∀ F : ι → ℝ, ∑ i, u i * F i = ∑ j, v j * F (h j) := by
    intro F
    rw [← sum_fiberwise univ h fun j => v j * F (h j)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
  have hcoord : ∀ l o, ∑ i, u i * (σ (g i) l * hom (x i) o) = 0 := by
    intro l o
    rw [hsw fun i => σ (g i) l * hom (x i) o]
    have := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (l, o)) hsum
    rw [map_sum, map_zero] at this
    rw [← this]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hh j]
    rfl
  let G : Option (Fin s) → Option κ → ℝ := fun c o => ∑ i with g i = c, u i * hom (x i) o
  have hG : ∀ l o, G (some l) o = G none o := by
    intro l o
    have h1 : ∀ i, u i * (σ (g i) l * hom (x i) o) =
        (if g i = some l then u i * hom (x i) o else 0) -
          (if g i = none then u i * hom (x i) o else 0) := by
      intro i
      rcases g i with _ | k
      · simp [σ]
      · by_cases hk : k = l
        · simp [σ, hk]
        · simp [σ, hk]
    have h2 := hcoord l o
    rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, ← sum_filter, ← sum_filter] at h2
    exact sub_eq_zero.1 h2
  have hG' : ∀ c o, G c o = G none o := by
    rintro (_ | l) o
    · rfl
    · exact hG l o
  have hu1 : ∑ i, u i = 1 := by
    have := hsw fun _ => 1
    simpa [hv1] using this
  have htot : (s + 1 : ℝ) * G none none = 1 := by
    have h1 : ∑ c, G c none = ∑ i, u i := by
      simp only [G, hom, mul_one]
      exact sum_fiberwise univ g u
    rw [hu1, sum_congr rfl fun c _ => hG' c none] at h1
    simpa using h1
  set W := G none none with hW
  have hWpos : 0 < W := by
    by_contra! hneg
    have : (0 : ℝ) < s + 1 := by positivity
    nlinarith
  refine ⟨g, fun i => u i / W, fun i => div_nonneg (hu i) hWpos.le, fun c => ?_, fun c c' k => ?_⟩
  · rw [← sum_div, div_eq_one_iff_eq hWpos.ne', hW, ← hG' c none]
    simp [G, hom]
  · have key : ∀ c, ∑ i with g i = c, u i / W * x i k = G c (some k) / W := by
      intro c
      simp only [G, hom, sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [key, key, hG' c, hG' c']

end Tverberg

open OpenQuantumProblem14

local notation "⟪" x ", " y "⟫c" => inner ℂ x y

variable {n e : ℕ}

/-- Greedy choice of unit vectors whose images under the operators `A a` are orthogonal. -/
lemma exists_orthogonal_images (A : Fin e → Op n) (m : ℕ) (hm : ∀ k < m, k * e ^ 2 < n) :
    ∃ c : Fin m → Hilb n, (∀ j, ‖c j‖ = 1) ∧
      ∀ i j, i ≠ j → ∀ a b, ⟪A a (c i), A b (c j)⟫c = 0 := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨c, hc1, hc⟩ := ih fun k hk => hm k (by omega)
    let v : Fin m × Fin e × Fin e → Hilb n := fun t => star (A t.2.1) (A t.2.2 (c t.1))
    let K : Submodule ℂ (Hilb n) := Submodule.span ℂ (Set.range v)
    have hK : Module.finrank ℂ K < n := by
      refine (finrank_range_le_card v).trans_lt ?_
      have := hm m (by omega)
      simpa [← sq] using this
    have hKo : Kᗮ ≠ ⊥ := by
      intro h
      rw [Submodule.orthogonal_eq_bot_iff] at h
      rw [h, finrank_top] at hK
      simp at hK
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
    set y' : Hilb n := ((‖y‖⁻¹ : ℝ) : ℂ) • y with hy'
    have hy'1 : ‖y'‖ = 1 := by
      rw [hy', norm_smul]
      simp [norm_ne_zero_iff.2 hy0]
    have hy'K : y' ∈ Kᗮ := Submodule.smul_mem _ _ hy
    have horth : ∀ j a b, ⟪A a y', A b (c j)⟫c = 0 := by
      intro j a b
      have h1 : ⟪v (j, a, b), y'⟫c = 0 :=
        (Submodule.mem_orthogonal _ _).1 hy'K _ (Submodule.subset_span ⟨_, rfl⟩)
      rw [← inner_conj_symm] at h1
      have h2 : ⟪y', v (j, a, b)⟫c = 0 := (map_eq_zero _).1 h1
      rw [← h2]
      simp only [v, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have horth' : ∀ j a b, ⟪A a (c j), A b y'⟫c = 0 := by
      intro j a b
      rw [← inner_conj_symm, horth, map_zero]
    refine ⟨Fin.snoc c y', fun j => ?_, fun i j hij a b => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using hy'1
      · simpa using hc1 j
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using horth j a b
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using horth' i a b
        | cast j => simpa using hc i j (fun h => hij (by rw [h])) a b

lemma inner_expand (A : Fin e → Op n) (x y : Fin e → ℂ) (u v : Hilb n) :
    ⟪(∑ a, x a • A a) u, (∑ b, y b • A b) v⟫c =
      ∑ a, ∑ b, (starRingEnd ℂ) (x a) * y b * ⟪A a u, A b v⟫c := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  try rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- **Knill, Laflamme and Viola, Theorem 4.** -/
theorem lower_bound (e n : ℕ) (E : Submodule ℂ (Op n))
    (hE : Module.finrank ℂ E = e) (h1 : (1 : Op n) ∈ E) :
    ∃ C : Submodule ℂ (Hilb n), CorrectsErrors C E ∧
      (n : ℝ) / (e ^ 2 * (e ^ 2 + 1)) ≤ Module.finrank ℂ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⊥, fun A _ B _ => ⟨0, by simp [Submodule.starProjection_bot]⟩, by simp⟩
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exfalso
      rw [Submodule.finrank_eq_zero] at hE
      rw [hE, Submodule.mem_bot] at h1
      have h2 := congrArg (fun T : Op n => T (EuclideanSpace.single ⟨0, hn⟩ 1)) h1
      have h3 := congrArg (fun y : Hilb n => y ⟨0, hn⟩) h2
      simp at h3
    · exact he
  set d := e ^ 2 with hd
  have hd0 : 0 < d := by positivity
  -- `m = ⌈n / d⌉` and `s + 1 = ⌈m / (d + 1)⌉`
  set m := (n - 1) / d + 1 with hmdef
  set s := (m - 1) / (d + 1) with hsdef
  have hm1 : ∀ k < m, k * d < n := by
    intro k hk
    have : k * d ≤ (n - 1) / d * d := Nat.mul_le_mul_right _ (by omega)
    have := Nat.div_mul_le_self (n - 1) d
    omega
  have hm2 : n ≤ m * d := by
    have := Nat.lt_div_mul_add (a := n - 1) hd0
    rw [hmdef, add_mul, one_mul]
    omega
  have hs1 : s * (d + 1) < m := by
    have := Nat.div_mul_le_self (m - 1) (d + 1)
    rw [← hsdef] at this
    have : 1 ≤ m := hmdef ▸ Nat.succ_pos _
    omega
  have hs2 : m ≤ (s + 1) * (d + 1) := by
    have := Nat.lt_div_mul_add (a := m - 1) (b := d + 1) (by omega)
    rw [← hsdef] at this
    have : 1 ≤ m := hmdef ▸ Nat.succ_pos _
    rw [add_mul, one_mul]
    omega
  have : Module.Free ℂ E := Module.Free.of_divisionRing ℂ E
  have : Module.Finite ℂ E := Module.finite_of_finrank_pos (by omega)
  let bas := Module.finBasisOfFinrankEq ℂ E hE
  let A : Fin e → Op n := fun a => (bas a : Op n)
  have hexp : ∀ T ∈ E, ∃ x : Fin e → ℂ, T = ∑ a, x a • A a := by
    intro T hT
    refine ⟨bas.repr ⟨T, hT⟩, ?_⟩
    have := congrArg E.subtype (bas.sum_repr ⟨T, hT⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  obtain ⟨c, hc1, hc⟩ := exists_orthogonal_images A m (by simpa [hd] using hm1)
  -- the points of `ℝ^(e²)`
  let x : Fin m → Fin e × Fin e → ℝ := fun j t =>
    if t.1 ≤ t.2 then (⟪A t.1 (c j), A t.2 (c j)⟫c).re else (⟪A t.1 (c j), A t.2 (c j)⟫c).im
  obtain ⟨g, w, hw, hw1, hwx⟩ := tverberg s x (by simpa [hd, sq] using hs1)
  let G : Option (Fin s) → Fin e → Fin e → ℂ := fun γ a b =>
    ∑ j with g j = γ, (w j : ℂ) * ⟪A a (c j), A b (c j)⟫c
  have hGre : ∀ γ a b, (G γ a b).re = ∑ j with g j = γ, w j * (⟪A a (c j), A b (c j)⟫c).re := by
    intro γ a b
    simp [G, Complex.re_sum]
  have hGim : ∀ γ a b, (G γ a b).im = ∑ j with g j = γ, w j * (⟪A a (c j), A b (c j)⟫c).im := by
    intro γ a b
    simp [G, Complex.im_sum]
  have hGconj : ∀ γ a b, (starRingEnd ℂ) (G γ a b) = G γ b a := by
    intro γ a b
    simp only [G, map_sum, map_mul, Complex.conj_ofReal]
    exact sum_congr rfl fun j _ => by rw [inner_conj_symm]
  have hre : ∀ γ γ' a b, a ≤ b → (G γ a b).re = (G γ' a b).re := by
    intro γ γ' a b hab
    have := hwx γ γ' (a, b)
    simp only [x, ite_eq_left hab] at this
    rw [hGre, hGre, this]
  have him : ∀ γ γ' a b, ¬ a ≤ b → (G γ a b).im = (G γ' a b).im := by
    intro γ γ' a b hab
    have := hwx γ γ' (a, b)
    simp only [x, ite_eq_right hab] at this
    rw [hGim, hGim, this]
  have hsymre : ∀ γ a b, (G γ a b).re = (G γ b a).re := by
    intro γ a b
    rw [← hGconj γ a b, Complex.conj_re]
  have hsymim : ∀ γ a b, (G γ a b).im = -(G γ b a).im := by
    intro γ a b
    rw [← hGconj γ a b, Complex.conj_im, neg_neg]
  have hGeq : ∀ γ γ' a b, G γ a b = G γ' a b := by
    intro γ γ' a b
    apply Complex.ext
    · rcases le_total a b with hab | hab
      · exact hre γ γ' a b hab
      · rw [hsymre γ, hsymre γ', hre γ γ' b a hab]
    · rcases lt_trichotomy a b with hab | rfl | hab
      · rw [hsymim γ, hsymim γ', him γ γ' b a (not_le.2 hab)]
      · have e1 := hsymim γ a a
        have e2 := hsymim γ' a a
        linarith
      · exact him γ γ' a b (not_le.2 hab)
  -- the code vectors
  let q : Option (Fin s) → Hilb n := fun γ => ∑ j with g j = γ, ((√(w j) : ℝ) : ℂ) • c j
  have hq : ∀ γ γ' a b, ⟪A a (q γ), A b (q γ')⟫c = if γ = γ' then G none a b else 0 := by
    intro γ γ' a b
    have e1 : ⟪A a (q γ), A b (q γ')⟫c = ∑ i with g i = γ, ∑ j with g j = γ',
        ((√(w i) : ℝ) : ℂ) * ((√(w j) : ℝ) : ℂ) * ⟪A a (c i), A b (c j)⟫c := by
      simp only [q, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      try rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e1]
    by_cases hγ : γ = γ'
    · subst hγ
      rw [ite_eq_left rfl, hGeq none γ]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_eq_single_of_mem i hi fun j _ hji => by rw [hc i j hji.symm, mul_zero],
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
    · rw [ite_eq_right hγ]
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := by
        rintro rfl
        exact hγ ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)
      rw [hc i j hij, mul_zero]
  have hqE : ∀ S ∈ E, ∀ T ∈ E, ∃ r : ℂ, ∀ γ γ', ⟪S (q γ), T (q γ')⟫c = if γ = γ' then r else 0 := by
    intro S hS T hT
    obtain ⟨xS, rfl⟩ := hexp S hS
    obtain ⟨xT, rfl⟩ := hexp T hT
    refine ⟨∑ a, ∑ b, (starRingEnd ℂ) (xS a) * xT b * G none a b, fun γ γ' => ?_⟩
    rw [inner_expand]
    simp only [hq]
    by_cases hγ : γ = γ'
    · simp [hγ]
    · simp [hγ]
  have hcorth : ∀ i j, i ≠ j → ⟪c i, c j⟫c = 0 := by
    intro i j hij
    obtain ⟨y, hy⟩ := hexp 1 h1
    have : ⟪(1 : Op n) (c i), (1 : Op n) (c j)⟫c = 0 := by
      rw [hy, inner_expand]
      exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [hc i j hij, mul_zero]
    simpa using this
  have hqo : ∀ γ γ', ⟪q γ, q γ'⟫c = if γ = γ' then 1 else 0 := by
    obtain ⟨r, hr⟩ := hqE 1 h1 1 h1
    have hr' : ∀ γ γ', ⟪q γ, q γ'⟫c = if γ = γ' then r else 0 := by
      intro γ γ'
      simpa using hr γ γ'
    have hr1 : r = 1 := by
      have e1 := hr' none none
      rw [ite_eq_left rfl] at e1
      rw [← e1]
      simp only [q, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have e2 : ((∑ j with g j = none, w j : ℝ) : ℂ) = 1 := by rw [hw1 none, Complex.ofReal_one]
      rw [← e2, Complex.ofReal_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_eq_single_of_mem i hi fun j _ hji => by
        simp [hcorth j i hji]]
      rw [inner_self_eq_norm_sq_to_K, hc1 i, ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hw i)]
      simp
    simpa [hr1] using hr'
  have hqon : Orthonormal ℂ q := orthonormal_iff_ite.2 hqo
  let C : Submodule ℂ (Hilb n) := Submodule.span ℂ (Set.range q)
  have hCdim : Module.finrank ℂ C = s + 1 := by
    have := finrank_span_eq_card hqon.linearIndependent
    simpa using this
  refine ⟨C, fun S hS T hT => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hqE S hS T hT
    have hmem : ∀ u ∈ C, ∀ v ∈ C, ⟪S u, T v⟫c = r * ⟪u, v⟫c := by
      intro u hu v hv
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨γ, rfl⟩ := hu
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨γ', rfl⟩ := hv
          rw [hr, hqo]
          by_cases hγ : γ = γ' <;> simp [hγ]
        | zero => simp
        | add v v' _ _ h h' => simp only [map_add, inner_add_right, h, h', mul_add]
        | smul t v _ h =>
          simp only [map_smul, inner_smul_right, h]
          ring
      | zero => simp
      | add u u' _ _ h h' => simp only [map_add, inner_add_left, h, h', mul_add]
      | smul t u _ h =>
        simp only [map_smul, inner_smul_left, h]
        ring
    refine ⟨r, ?_⟩
    ext1 y
    have hP : C.starProjection y ∈ C := Submodule.starProjection_apply_mem C y
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (C.smul_mem _ hP) fun v hv => ?_
    rw [← inner_conj_symm, inner_sub_right, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hmem v hv _ hP, inner_smul_right, sub_self, map_zero]
  · rw [hCdim]
    have h2 : n ≤ (s + 1) * (d * (d + 1)) := by
      calc n ≤ m * d := hm2
        _ ≤ (s + 1) * (d + 1) * d := Nat.mul_le_mul_right _ hs2
        _ = _ := by ring
    have h3 : (n : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((e : ℝ) ^ 2 * ((e : ℝ) ^ 2 + 1)) := by
      have : ((n : ℕ) : ℝ) ≤ (((s + 1) * (d * (d + 1)) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [hd] at this
      push_cast at this ⊢
      exact this
    exact (div_le_iff₀ (by positivity)).2 h3

end

end KLVCodes

namespace OpenQuantumProblem14

/-- Knill, Laflamme and Viola, Theorem 4, for an $e$-dimensional error model containing the
identity: the products $A^* B$ span a $*$-closed space of dimension $D \le e^2$ containing the
identity, so some code of dimension at least $\lceil \lceil n/D \rceil / (D + 1) \rceil \ge
n / (e^2(e^2 + 1))$ corrects the error model. -/
theorem tough_error_models.variants.lower_bound_of_one_mem (e n : ℕ) (E : Submodule ℂ (Op n))
    (hE : Module.finrank ℂ E = e) (h1 : (1 : Op n) ∈ E) :
    ∃ C : Submodule ℂ (Hilb n), CorrectsErrors C E ∧
      (n : ℝ) / (e ^ 2 * (e ^ 2 + 1)) ≤ Module.finrank ℂ C := by
  exact KLVCodes.lower_bound e n E hE h1

end OpenQuantumProblem14

end

end
