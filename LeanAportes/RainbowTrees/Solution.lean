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

/-! The definitions `IsRainbowCopy`, `rainbowEx` and `RainbowTuranDensityAlgebraic` and the statement
`rainbow_turan_density_tree_algebraic` are copied verbatim from google-deepmind/formal-conjectures (commit a5c40c8cb),
file FormalConjectures/Arxiv/2312.15956/RainbowTuranDensity.lean, without the `@[category]` attribute.
The last sentence of the docstring of `rainbowEx` is added here.

* S. Im, J. Kim, H. Lee and H. Seo, *On rainbow Turán Densities of Trees*, arXiv:2312.15956.
-/

open Filter Topology

namespace Arxiv.«2312.15956»

/-- `H` has a rainbow copy in the graph system `G`: there is an injective map `f` of the vertices of
`H` and an injective assignment $\psi$ of indices to the edges of `H` such that each edge $\{a, b\}$
of `H` is sent to an edge of the graph $G_{\psi(\{a, b\})}$. -/
def IsRainbowCopy {W V : Type*} {k : ℕ} (H : SimpleGraph W) (G : Fin k → SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧
    ∃ ψ : H.edgeSet → Fin k, Function.Injective ψ ∧
      ∀ (a b : W) (h : H.Adj a b),
        (G (ψ ⟨s(a, b), h⟩)).Adj (f a) (f b)

/-- The rainbow Turán number $\mathrm{ex}^*_k(n, H)$: the largest `m` such that some graph system of
`k` graphs on `n` vertices, each with at least `m` edges, has no rainbow copy of `H`. If there is no such `m`, as for
the graph `H` with one vertex and `n ≥ 1`, the value is 0, the supremum of the empty set in `ℕ`. -/
noncomputable def rainbowEx {W : Type*} (k n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup {m | ∃ G : Fin k → SimpleGraph (Fin n),
    (∀ i, m ≤ (G i).edgeSet.ncard) ∧ ¬ IsRainbowCopy H G}

/-- The rainbow Turán density $\pi^*_k(H) = \lim \mathrm{ex}^*_k(n, H) / C(n, 2)$ exists and is an
algebraic number. -/
def RainbowTuranDensityAlgebraic {W : Type*} (k : ℕ) (H : SimpleGraph W) : Prop :=
  ∃ π : ℝ, Tendsto (fun n : ℕ => (rainbowEx k n H : ℝ) / (n.choose 2 : ℝ)) atTop (𝓝 π) ∧
    IsAlgebraic ℚ π

end Arxiv.«2312.15956»

namespace RainbowTrees

open Arxiv.«2312.15956»

/-! ### Maxima of quadratic patterns are algebraic -/

section

open Polynomial IntermediateField

section Algebraic

variable (U : Ultrafilter ℝ)

/-- The germ `g` along the ultrafilter `U` converges to `a`. -/
def Near (a : ℝ) (g : (U : Filter ℝ).Germ ℝ) : Prop := g.Tendsto (𝓝 a)

variable {U}

lemma Near.add {a b : ℝ} {g h : (U : Filter ℝ).Germ ℝ} (hg : Near U a g) (hh : Near U b h) :
    Near U (a + b) (g + h) := by
  induction g using Germ.inductionOn; induction h using Germ.inductionOn
  exact Tendsto.add (Germ.coe_tendsto.1 hg) (Germ.coe_tendsto.1 hh)

lemma Near.mul {a b : ℝ} {g h : (U : Filter ℝ).Germ ℝ} (hg : Near U a g) (hh : Near U b h) :
    Near U (a * b) (g * h) := by
  induction g using Germ.inductionOn; induction h using Germ.inductionOn
  exact Tendsto.mul (Germ.coe_tendsto.1 hg) (Germ.coe_tendsto.1 hh)

lemma Near.inv {a : ℝ} (ha : a ≠ 0) {g : (U : Filter ℝ).Germ ℝ} (hg : Near U a g) :
    Near U a⁻¹ g⁻¹ := by
  induction g using Germ.inductionOn
  exact Tendsto.inv₀ (Germ.coe_tendsto.1 hg) ha

lemma near_const (a : ℝ) : Near U a (↑(fun _ : ℝ => a) : (U : Filter ℝ).Germ ℝ) :=
  Germ.coe_tendsto.2 tendsto_const_nhds

lemma Near.ne_zero {a : ℝ} (ha : a ≠ 0) {g : (U : Filter ℝ).Germ ℝ} (hg : Near U a g) : g ≠ 0 := by
  rintro rfl
  exact ha (tendsto_nhds_unique (Germ.coe_tendsto.1 hg) tendsto_const_nhds)

/-- A homomorphism of a simple extension that is near the inclusion on the base and on the
generator is near the inclusion everywhere. -/
lemma near_adjoin {K : Subfield ℝ} {φ : K →+* (U : Filter ℝ).Germ ℝ}
    (hφ : ∀ a : K, Near U a (φ a)) {α : ℝ} (ψ : K⟮α⟯ →+* (U : Filter ℝ).Germ ℝ)
    (h1 : ∀ a : K, ψ (algebraMap K K⟮α⟯ a) = φ a) (h2 : Near U α (ψ (AdjoinSimple.gen K α)))
    (x : K⟮α⟯) : Near U x (ψ x) := by
  obtain ⟨x, hx⟩ := x
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl := hx; exact h2
  | algebraMap a => exact (h1 a) ▸ hφ a
  | add x y hx hy ihx ihy =>
    have := ihx.add ihy
    rw [← map_add] at this
    exact this
  | inv x hx ih =>
    by_cases h0 : x = 0
    · subst h0
      have : (⟨(0 : ℝ)⁻¹, inv_mem hx⟩ : K⟮α⟯) = 0 := by ext; simp
      rw [this, map_zero]
      rw [ZeroMemClass.coe_zero]
      exact near_const 0
    · have := ih.inv h0
      rw [← map_inv₀] at this
      exact this
  | mul x y hx hy ihx ihy =>
    have := ihx.mul ihy
    rw [← map_mul] at this
    exact this

/-- `K` has a homomorphism to the germs that is near the inclusion. -/
def Lifts (U : Ultrafilter ℝ) (t : ℝ) (g : (U : Filter ℝ).Germ ℝ) (K : Subfield ℝ) : Prop :=
  ∃ φ : K →+* (U : Filter ℝ).Germ ℝ, (∀ a : K, Near U a (φ a)) ∧ ∀ h : t ∈ K, φ ⟨t, h⟩ = g

lemma extend_trans {K : Subfield ℝ} (φ : K →+* (U : Filter ℝ).Germ ℝ)
    (hφ : ∀ a : K, Near U a (φ a)) {α : ℝ} (hα : Transcendental K α)
    {β : (U : Filter ℝ).Germ ℝ} (hβ : Near U α β) :
    ∃ ψ : K⟮α⟯ →+* (U : Filter ℝ).Germ ℝ, (∀ a : K, ψ (algebraMap K K⟮α⟯ a) = φ a) ∧
      ψ (AdjoinSimple.gen K α) = β := by
  let e : K[X] →+* (U : Filter ℝ).Germ ℝ := eval₂RingHom φ β
  have hnear : ∀ p : K[X], Near U (aeval α p) (e p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using hp.add hq
    | monomial n a =>
      have hpow : ∀ n : ℕ, Near U (α ^ n) (β ^ n) := by
        intro n
        induction n with
        | zero => rw [pow_zero, pow_zero]; exact near_const 1
        | succ n ih => simpa [pow_succ] using ih.mul hβ
      have h : e (monomial n a) = φ a * β ^ n := by simp [e]
      rw [aeval_monomial, h]
      exact (hφ a).mul (hpow n)
  have hinj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra h0
    refine (hnear p).ne_zero ?_ hp
    exact fun h => h0 ((transcendental_iff.1 hα) p h)
  let L : RatFunc K →+* (U : Filter ℝ).Germ ℝ := IsFractionRing.lift (A := K[X]) (g := e) hinj
  have hL : ∀ p : K[X], L (algebraMap K[X] (RatFunc K) p) = e p :=
    fun p => IsFractionRing.lift_algebraMap hinj p
  let q := RatFunc.algEquivOfTranscendental α hα
  refine ⟨L.comp q.symm.toAlgHom.toRingHom, fun a => ?_, ?_⟩
  · change L (q.symm (algebraMap K K⟮α⟯ a)) = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), hL]
    simp [e]
  · change L (q.symm (AdjoinSimple.gen K α)) = _
    have : q.symm (AdjoinSimple.gen K α) = algebraMap K[X] (RatFunc K) X := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      simp [q]
    rw [this, hL]
    simp [e]

/-- Continuity of a simple root, along an ultrafilter. -/
lemma exists_root {K : Subfield ℝ} (φ : K →+* (U : Filter ℝ).Germ ℝ)
    (hφ : ∀ a : K, Near U a (φ a)) {α : ℝ} (f : K[X]) (h0 : aeval α f = 0)
    (h1 : aeval α (derivative f) ≠ 0) :
    ∃ β : (U : Filter ℝ).Germ ℝ, Near U α β ∧ eval₂ φ β f = 0 := by
  classical
  have hrep : ∀ i, ∃ c : ℝ → ℝ, (↑c : (U : Filter ℝ).Germ ℝ) = φ (f.coeff i) :=
    fun i => Quotient.exists_rep _
  choose c hc using hrep
  let F : ℝ → ℝ → ℝ := fun u y => ∑ i ∈ Finset.range (f.natDegree + 1), c i u * y ^ i
  have hFc : ∀ u, Continuous (F u) := fun u => by fun_prop
  have hlim : ∀ y, Tendsto (fun u => F u y) U (𝓝 (aeval y f)) := by
    intro y
    rw [aeval_eq_sum_range]
    refine tendsto_finsetSum _ fun i _ => ?_
    have : Tendsto (c i) U (𝓝 (f.coeff i : ℝ)) := by
      have := hφ (f.coeff i)
      rw [← hc i] at this
      exact Germ.coe_tendsto.1 this
    exact this.mul_const _
  have hg0 : (f.map (algebraMap K ℝ)).eval α = 0 := by rwa [eval_map_algebraMap]
  have hd : HasDerivAt (fun y => aeval y f) (aeval α (derivative f)) α := f.hasDerivAt_aeval α
  have hsmall : ∀ ε > 0, ∀ᶠ u in (U : Filter ℝ), ∃ y, |y - α| < ε ∧ F u y = 0 := by
    intro ε hε
    have hs := hd.tendsto_slope
    have hpos : ∀ᶠ y in 𝓝[≠] α, 0 < slope (fun y => aeval y f) α y * aeval α (derivative f) := by
      have := hs.mul_const (aeval α (derivative f))
      exact this.eventually_const_lt (mul_self_pos.2 h1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos
    obtain ⟨δ, hδ, hpos⟩ := hpos
    let r := min δ ε / 2
    have hr : 0 < r := by positivity
    have hrδ : r < δ := by have := min_le_left δ ε; simp only [r]; linarith
    have hrε : r < ε := by have := min_le_right δ ε; simp only [r]; linarith
    have ha := @hpos (α - r) (by simpa [abs_of_pos hr] using hrδ) (by simp [hr.ne'])
    have hb := @hpos (α + r) (by simpa [abs_of_pos hr] using hrδ) (by simp [hr.ne'])
    simp only [slope_def_field, h0, sub_zero] at ha hb
    have hab : aeval (α - r) f * aeval (α + r) f < 0 := by
      have h2 := mul_pos ha hb
      have h3 : (aeval (α - r) f / (α - r - α) * aeval α (derivative f)) *
          (aeval (α + r) f / (α + r - α) * aeval α (derivative f)) =
          -(aeval (α - r) f * aeval (α + r) f) * (aeval α (derivative f) / r) ^ 2 := by
        have : α - r - α = -r := by ring
        have h' : α + r - α = r := by ring
        rw [this, h']
        field_simp
      rw [h3] at h2
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (a := -(aeval (α - r) f * aeval (α + r) f))
        (by linarith) (sq_nonneg (aeval α (derivative f) / r))
      linarith
    filter_upwards [((hlim (α - r)).mul (hlim (α + r))).eventually_lt_const hab] with u hu
    have hivt := intermediate_value_uIcc (a := α - r) (b := α + r) (hFc u).continuousOn
    have h0m : (0 : ℝ) ∈ Set.uIcc (F u (α - r)) (F u (α + r)) := by
      rw [Set.mem_uIcc]
      rcases mul_neg_iff.1 hu with h | h
      · exact Or.inr ⟨h.2.le, h.1.le⟩
      · exact Or.inl ⟨h.1.le, h.2.le⟩
    obtain ⟨y, hy, hy0⟩ := hivt h0m
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact ⟨y, by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2], hy0⟩
  have hch : ∀ u, ∃ z, (∃ y, F u y = 0) → F u z = 0 ∧ ∀ y, F u y = 0 → |z - α| ≤ |y - α| := by
    intro u
    by_cases h : ∃ y, F u y = 0
    · obtain ⟨z, hz, hd⟩ := (isClosed_singleton.preimage (hFc u) :
        IsClosed (F u ⁻¹' {0})).exists_infDist_eq_dist h α
      refine ⟨z, fun _ => ⟨hz, fun y hy => ?_⟩⟩
      have := Metric.infDist_le_dist_of_mem (x := α) (show y ∈ F u ⁻¹' {0} from hy)
      rw [hd, dist_comm, dist_comm α y] at this
      exact this
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hch
  refine ⟨↑b, Germ.coe_tendsto.2 ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsmall ε hε] with u ⟨y, hy, hy0⟩
    exact ((hb u ⟨y, hy0⟩).2 y hy0).trans_lt hy
  · rw [eval₂_eq_sum_range]
    have : (∑ i ∈ Finset.range (f.natDegree + 1), φ (f.coeff i) * (↑b : (U : Filter ℝ).Germ ℝ) ^ i)
        = ↑(fun u => F u (b u)) := by
      have h := map_sum (Germ.coeRingHom (R := ℝ) (U : Filter ℝ)) (fun i => c i * b ^ i)
        (Finset.range (f.natDegree + 1))
      have h2 : (∑ i ∈ Finset.range (f.natDegree + 1), c i * b ^ i) = fun u => F u (b u) := by
        ext u; simp [F]
      rw [h2] at h
      refine Eq.trans ?_ h.symm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc i]
      rfl
    rw [this]
    refine Germ.coe_eq.2 ?_
    filter_upwards [hsmall 1 one_pos] with u ⟨y, _, hy0⟩
    exact (hb u ⟨y, hy0⟩).1

lemma lifts_adjoin {t : ℝ} {g : (U : Filter ℝ).Germ ℝ} {K : Subfield ℝ} (htK : t ∈ K)
    (hK : Lifts U t g K) (α : ℝ) : ∃ K' : Subfield ℝ, K ≤ K' ∧ α ∈ K' ∧ Lifts U t g K' := by
  obtain ⟨φ, hφ, ht⟩ := hK
  have key : ∃ ψ : K⟮α⟯ →+* (U : Filter ℝ).Germ ℝ, (∀ a : K, ψ (algebraMap K K⟮α⟯ a) = φ a) ∧
      Near U α (ψ (AdjoinSimple.gen K α)) := by
    by_cases hα : Transcendental K α
    · obtain ⟨ψ, h1, h2⟩ := extend_trans φ hφ hα (near_const α)
      exact ⟨ψ, h1, h2 ▸ near_const α⟩
    · have hint : IsIntegral K α := (not_not.1 hα : IsAlgebraic K α).isIntegral
      obtain ⟨β, hβ, h0⟩ := exists_root φ hφ (minpoly K α) (minpoly.aeval K α)
        ((minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval K α))
      let _ : Algebra K ((U : Filter ℝ).Germ ℝ) := φ.toAlgebra
      let pb := adjoin.powerBasis hint
      have hy : aeval β (minpoly K pb.gen) = 0 := by
        have : minpoly K pb.gen = minpoly K α := by
          simp [pb, minpoly_gen]
        rw [this, aeval_def]
        exact h0
      refine ⟨(pb.lift β hy).toRingHom, fun a => (pb.lift β hy).commutes a, ?_⟩
      have : pb.lift β hy (AdjoinSimple.gen K α) = β := pb.lift_gen β hy
      change Near U α (pb.lift β hy (AdjoinSimple.gen K α))
      rwa [this]
  obtain ⟨ψ, h1, h2⟩ := key
  refine ⟨K⟮α⟯.toSubfield, fun a ha => ?_, mem_adjoin_simple_self K α, ψ,
    near_adjoin hφ ψ h1 h2, fun h => ?_⟩
  · exact K⟮α⟯.algebraMap_mem ⟨a, ha⟩
  · rw [← ht htK, ← h1]
    rfl

/-- If `t` is transcendental, finitely many reals can be moved together with `t`, keeping all the
polynomial identities with rational coefficients among them. -/
lemma exists_lift {t : ℝ} (ht : Transcendental ℚ t) {g : (U : Filter ℝ).Germ ℝ} (hg : Near U t g)
    (s : Finset ℝ) : ∃ K : Subfield ℝ, t ∈ K ∧ (↑s : Set ℝ) ⊆ K ∧ Lifts U t g K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let K0 : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange
    let φ : K0 →+* (U : Filter ℝ).Germ ℝ :=
      ((Germ.coeRingHom (R := ℝ) (U : Filter ℝ)).comp (Pi.constRingHom ℝ ℝ)).comp K0.subtype
    have hφ : ∀ a : K0, Near U a (φ a) := fun a => near_const _
    have ht0 : Transcendental K0 t := by
      intro h
      apply ht
      have : Algebra.IsAlgebraic ℚ K0 := by
        refine ⟨fun a => ?_⟩
        obtain ⟨_, q, rfl⟩ := a
        exact isAlgebraic_algebraMap (R := ℚ) (A := K0) q
      exact h.restrictScalars ℚ
    obtain ⟨ψ, h1, h2⟩ := extend_trans φ hφ ht0 hg
    exact ⟨K0⟮t⟯.toSubfield, mem_adjoin_simple_self K0 t, by simp, ψ,
      near_adjoin hφ ψ h1 (h2 ▸ hg), fun _ => h2⟩
  | insert a s _ ih =>
    obtain ⟨K, htK, hs, hK⟩ := ih
    obtain ⟨K', hle, ha, hK'⟩ := lifts_adjoin htK hK a
    refine ⟨K', hle htK, ?_, hK'⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset ha (hs.trans hle)

end Algebraic

/-- The weight of a pattern `E` at the point `x`. -/
noncomputable def weight {Θ : Type*} [Fintype Θ] (E : Θ → Θ → Prop) (x : Θ → ℝ) : ℝ := by
  classical exact ∑ A, ∑ B, if E A B then x A * x B else 0

/-- The maximum over the simplex of the minimum of finitely many weights is algebraic. -/
theorem isAlgebraic_max {ι Θ : Type*} [Finite ι] [Fintype Θ] (E : ι → Θ → Θ → Prop) (x : Θ → ℝ)
    (t : ℝ) (hx : (∀ A, 0 ≤ x A) ∧ ∑ A, x A = 1) (h1 : ∀ i, t ≤ weight (E i) x)
    (h2 : ∀ y : Θ → ℝ, (∀ A, 0 ≤ y A) → ∑ A, y A = 1 → ∃ i, weight (E i) y ≤ t) : IsAlgebraic ℚ t := by
  classical
  by_contra ht
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] t)
  have hU : (U : Filter ℝ) ≤ 𝓝[>] t := Ultrafilter.of_le _
  have hg : Near U t (↑(id : ℝ → ℝ) : (U : Filter ℝ).Germ ℝ) :=
    Germ.coe_tendsto.2 (tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds))
  obtain ⟨K, htK, hs, φ, hφ, hφt⟩ := exists_lift ht hg (Finset.univ.image x)
  have hxK : ∀ A, x A ∈ K := fun A => hs (by simp)
  have hrep : ∀ A, ∃ c : ℝ → ℝ, (↑c : (U : Filter ℝ).Germ ℝ) = φ ⟨x A, hxK A⟩ :=
    fun A => Quotient.exists_rep _
  choose c hc using hrep
  have hcl : ∀ A, Tendsto (c A) U (𝓝 (x A)) := by
    intro A
    have := hφ ⟨x A, hxK A⟩
    rw [← hc A] at this
    exact Germ.coe_tendsto.1 this
  have hpos : ∀ᶠ u in (U : Filter ℝ), ∀ A, 0 ≤ c A u := by
    rw [eventually_all]
    intro A
    rcases (hx.1 A).eq_or_lt with h | h
    · have h3 : (⟨x A, hxK A⟩ : K) = 0 := Subtype.ext h.symm
      have h4 := hc A
      rw [h3, map_zero] at h4
      filter_upwards [Germ.coe_eq.1 (h4.trans Germ.coe_zero.symm)] with u hu
      exact hu.ge
    · filter_upwards [(hcl A).eventually_const_lt h] with u hu using hu.le
  have hsum : ∀ᶠ u in (U : Filter ℝ), ∑ A, c A u = 1 := by
    have h3 : (∑ A, (⟨x A, hxK A⟩ : K)) = 1 := by
      apply Subtype.ext
      push_cast
      exact hx.2
    have h4 := congrArg φ h3
    rw [map_sum, map_one] at h4
    have h5 := map_sum (Germ.coeRingHom (R := ℝ) (U : Filter ℝ)) c Finset.univ
    have h6 : (↑(∑ A, c A) : (U : Filter ℝ).Germ ℝ) = ↑(1 : ℝ → ℝ) := by
      refine h5.trans (Eq.trans ?_ h4)
      exact Finset.sum_congr rfl fun A _ => hc A
    filter_upwards [Germ.coe_eq.1 h6] with u hu
    simpa using hu
  have hw : ∀ i, ∀ᶠ u in (U : Filter ℝ), u ≤ weight (E i) (fun A => c A u) := by
    intro i
    rcases (h1 i).eq_or_lt with h | h
    · have h3 : (∑ A, ∑ B, if E i A B then (⟨x A, hxK A⟩ : K) * ⟨x B, hxK B⟩ else 0) = ⟨t, htK⟩ := by
        apply Subtype.ext
        change ((∑ A, ∑ B, if E i A B then (⟨x A, hxK A⟩ : K) * ⟨x B, hxK B⟩ else 0 : K) : ℝ) = t
        rw [h]
        push_cast [weight]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
        split_ifs <;> simp
      have h4 := congrArg φ h3
      rw [hφt htK] at h4
      have h6 : (↑(∑ A, ∑ B, if E i A B then c A * c B else 0) : (U : Filter ℝ).Germ ℝ) = ↑(id : ℝ → ℝ) := by
        rw [← h4]
        simp only [map_sum]
        refine (map_sum (Germ.coeRingHom (R := ℝ) (U : Filter ℝ)) _ _).trans ?_
        refine Finset.sum_congr rfl fun A _ => ?_
        refine (map_sum (Germ.coeRingHom (R := ℝ) (U : Filter ℝ)) _ _).trans ?_
        refine Finset.sum_congr rfl fun B _ => ?_
        split_ifs
        · rw [map_mul φ, ← hc A, ← hc B]; rfl
        · rw [map_zero φ]; rfl
      filter_upwards [Germ.coe_eq.1 h6] with u hu
      refine le_of_eq (Eq.trans hu.symm ?_)
      simp only [weight, Finset.sum_apply]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      split_ifs <;> simp
    · have h3 : Tendsto (fun u => weight (E i) (fun A => c A u)) U (𝓝 (weight (E i) x)) := by
        unfold weight
        refine tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun B _ => ?_
        split_ifs
        · exact (hcl A).mul (hcl B)
        · exact tendsto_const_nhds
      have h4 : Tendsto (id : ℝ → ℝ) U (𝓝 t) := Germ.coe_tendsto.1 hg
      filter_upwards [h4.eventually_lt h3 h] with u hu using hu.le
  have hgt : ∀ᶠ u in (U : Filter ℝ), t < u := hU self_mem_nhdsWithin
  obtain ⟨u, h3, h4, h5, h6⟩ := (hpos.and (hsum.and ((eventually_all.2 hw).and hgt))).exists
  obtain ⟨i, hi⟩ := h2 (fun A => c A u) h3 h4
  linarith [h5 i]

end

/-! ### Types of vertices and the greedy embedding -/

section

open Finset

section Core

variable {W V : Type*} [Fintype W] {k : ℕ}

/-- A rooted tree given by its parent function `p`; the edges are the pairs `{p c, c}` with
`c ≠ r`, and the level `l` decreases towards the root. -/
structure Rooted (W : Type*) where
  r : W
  p : W → W
  l : W → ℕ
  lt : ∀ c, c ≠ r → l (p c) < l c

variable (R : Rooted W) (G : Fin k → V → V → Prop)

/-- `Big χ c v`: the vertex `v` has at least `|W|` neighbours in colour `χ c` that can play the
part of `c`, together with everything below `c`. -/
inductive Big (χ : W → Fin k) : W → V → Prop
  | mk (c : W) (v : V) (s : Finset V) (h1 : Fintype.card W ≤ #s) (h2 : ∀ w ∈ s, G (χ c) v w)
      (h3 : ∀ w ∈ s, ∀ d, d ≠ R.r → R.p d = c → Big χ d w) : Big χ c v

/-- `w` can play the part of `c`. -/
def Rich (χ : W → Fin k) (c : W) (w : V) : Prop := ∀ d, d ≠ R.r → R.p d = c → Big R G χ d w

/-- The type of a vertex. -/
def type (v : V) : Set ((W → Fin k) × W) := {q | q.2 ≠ R.r ∧ Big R G q.1 q.2 v}

/-- `v` has a neighbour `w` in colour `i` that can play the part of some `c`, but fewer than `|W|`
such neighbours. -/
def Poor (i : Fin k) (v w : V) : Prop :=
  ∃ (χ : W → Fin k) (c : W), χ c = i ∧ G i v w ∧ Rich R G χ c w ∧ ¬ Big R G χ c v

/-- The system after deleting the poor pairs. -/
def Clean (i : Fin k) (v w : V) : Prop := G i v w ∧ ¬ Poor R G i v w ∧ ¬ Poor R G i w v

/-- The pattern on the types. -/
def pattern (i : Fin k) (A B : Set ((W → Fin k) × W)) : Prop :=
  ∃ v w, type R G v = A ∧ type R G w = B ∧ Clean R G i v w

/-- A rainbow homomorphism of the rooted tree. -/
def Hom {X : Type*} (E : Fin k → X → X → Prop) (χ : W → Fin k) (f : W → X) : Prop :=
  ∀ c, c ≠ R.r → E (χ c) (f (R.p c)) (f c)

omit [Fintype W] in
lemma Rooted.level_induction {P : W → Prop} [Finite W]
    (h : ∀ c, (∀ d, d ≠ R.r → R.p d = c → P d) → P c) (c : W) : P c := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ c, R.l c ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range R.l).bddAbove
    exact ⟨M, fun c => hM ⟨c, rfl⟩⟩
  suffices H : ∀ n c, M - R.l c ≤ n → P c from H _ c le_rfl
  intro n
  induction n with
  | zero =>
    intro c hc
    refine h c fun d hd hdc => ?_
    have := R.lt d hd
    have := hM d
    rw [hdc] at *
    omega
  | succ n ih =>
    intro c hc
    refine h c fun d hd hdc => ih d ?_
    have h1 := R.lt d hd
    have := hM d
    rw [hdc] at h1
    omega

/-- If the pattern has a rainbow homomorphism, some vertex can play the part of the root. -/
lemma exists_rich [Nonempty V] {χ : W → Fin k} {f : W → Set ((W → Fin k) × W)}
    (hf : Hom R (pattern R G) χ f) : ∃ v : V, Rich R G χ R.r v := by
  have key : ∀ c, c ≠ R.r → (χ, c) ∈ f (R.p c) := by
    intro c
    refine R.level_induction (P := fun c => c ≠ R.r → (χ, c) ∈ f (R.p c)) ?_ c
    intro c ih hc
    obtain ⟨v, w, hv, hw, h1, h2, -⟩ := hf c hc
    have hrich : Rich R G χ c w := by
      intro d hd hdc
      have := ih d hd hdc hd
      rw [hdc, ← hw] at this
      exact this.2
    rw [← hv]
    refine ⟨hc, ?_⟩
    by_contra hb
    exact h2 ⟨χ, c, rfl, h1, hrich, hb⟩
  by_cases h : ∃ c, c ≠ R.r ∧ R.p c = R.r
  · obtain ⟨c, hc, hcr⟩ := h
    obtain ⟨v, w, hv, -, -⟩ := hf c hc
    refine ⟨v, fun d hd hdr => ?_⟩
    have := key d hd
    rw [hdr, ← hcr, ← hv] at this
    exact this.2
  · push Not at h
    exact ⟨Classical.arbitrary V, fun d hd hdr => absurd hdr (h d hd)⟩

/-- Greedy embedding. -/
lemma exists_embedding {χ : W → Fin k} {v : V} (hv : Rich R G χ R.r v) :
    ∃ g : W → V, Function.Injective g ∧ Hom R G χ g := by
  classical
  suffices H : ∀ n, ∀ S : Finset W, #(univ \ S) = n → R.r ∈ S → (∀ c ∈ S, c ≠ R.r → R.p c ∈ S) →
      ∀ g : W → V, Set.InjOn g S → (∀ c ∈ S, Rich R G χ c (g c)) →
      (∀ c ∈ S, c ≠ R.r → G (χ c) (g (R.p c)) (g c)) →
      ∃ g : W → V, Function.Injective g ∧ Hom R G χ g by
    exact H _ {R.r} rfl (by simp) (by simp) (fun _ => v) (by simp) (by simpa using hv) (by simp)
  intro n
  induction n with
  | zero =>
    intro S hS _ _ g h1 _ h3
    have hS' : S = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hS
      exact univ_subset_iff.1 hS
    subst hS'
    exact ⟨g, by simpa using h1, fun c hc => h3 c (mem_univ _) hc⟩
  | succ n ih =>
    intro S hS hr hcl g h1 h2 h3
    have hne : (univ \ S).Nonempty := card_pos.1 (by omega)
    obtain ⟨c, hc, hmin⟩ := exists_min_image (univ \ S) R.l hne
    have hcS : c ∉ S := (mem_sdiff.1 hc).2
    have hcr : c ≠ R.r := fun h => hcS (h ▸ hr)
    have hpS : R.p c ∈ S := by
      by_contra h
      exact absurd (hmin (R.p c) (by simp [h])) (not_le.2 (R.lt c hcr))
    obtain ⟨_, _, s, hs1, hs2, hs3⟩ := h2 _ hpS c hcr rfl
    have hlt : #(S.image g) < #s := by
      refine lt_of_le_of_lt card_image_le (lt_of_lt_of_le ?_ hs1)
      exact card_lt_univ_of_notMem hcS
    obtain ⟨w, hws, hwS⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hg : ∀ a ∈ S, Function.update g c w a = g a :=
      fun a ha => Function.update_of_ne (fun h : a = c => hcS (h ▸ ha)) _ _
    have hgc : Function.update g c w c = w := Function.update_self _ _ _
    refine ih (insert c S) ?_ (mem_insert_of_mem hr) ?_ (Function.update g c w) ?_ ?_ ?_
    · rw [sdiff_insert, card_erase_of_mem hc, hS]; rfl
    · intro a ha har
      rcases mem_insert.1 ha with rfl | ha
      · exact mem_insert_of_mem hpS
      · exact mem_insert_of_mem (hcl a ha har)
    · rw [coe_insert, Set.injOn_insert (by simpa using hcS)]
      refine ⟨fun a ha b hb hab => ?_, ?_⟩
      · rw [hg a ha, hg b hb] at hab
        exact h1 ha hb hab
      · rintro ⟨a, ha, hab⟩
        rw [hgc, hg a ha] at hab
        exact hwS (hab ▸ mem_image_of_mem g ha)
    · intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · rw [hgc]; exact hs3 w hws
      · rw [hg a ha]; exact h2 a ha
    · intro a ha har
      rcases mem_insert.1 ha with rfl | ha
      · rw [hgc, hg _ hpS]; exact hs2 w hws
      · rw [hg a ha, hg _ (hcl a ha har)]; exact h3 a ha har

/-- Few pairs are deleted. -/
lemma card_poor_le [Fintype V] (i : Fin k) [DecidablePred fun q : V × V => Poor R G i q.1 q.2] :
    #{q : V × V | Poor R G i q.1 q.2} ≤
      Fintype.card V * (k ^ Fintype.card W * Fintype.card W * Fintype.card W) := by
  classical
  let N : V → (W → Fin k) × W → Finset V := fun v q =>
    if Big R G q.1 q.2 v then ∅ else univ.filter fun w => G (q.1 q.2) v w ∧ Rich R G q.1 q.2 w
  have hN : ∀ v q, #(N v q) ≤ Fintype.card W := by
    intro v q
    by_cases h : Big R G q.1 q.2 v
    · simp [N, h]
    · by_contra hlt
      apply h
      refine ⟨_, _, N v q, (not_le.1 hlt).le, fun w hw => ?_, fun w hw => ?_⟩
      · simp only [N, h, ite_false, mem_filter] at hw
        exact hw.2.1
      · simp only [N, h, ite_false, mem_filter] at hw
        exact hw.2.2
  calc #{q : V × V | Poor R G i q.1 q.2}
      ≤ #((univ : Finset V).sigma fun v => (univ : Finset ((W → Fin k) × W)).biUnion (N v)) := by
        refine card_le_card_of_injOn (fun q => ⟨q.1, q.2⟩) ?_ ?_
        · rintro ⟨v, w⟩ hq
          obtain ⟨χ, c, hi, h1, h2, h3⟩ := (mem_filter.1 hq).2
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, true_and, mem_biUnion]
          refine ⟨(χ, c), ?_⟩
          simp only [N, h3, ite_false, mem_filter, mem_univ, true_and]
          exact ⟨hi ▸ h1, h2⟩
        · rintro ⟨v, w⟩ _ ⟨v', w'⟩ _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
    _ = ∑ v : V, #((univ : Finset ((W → Fin k) × W)).biUnion (N v)) := card_sigma _ _
    _ ≤ ∑ _v : V, k ^ Fintype.card W * Fintype.card W * Fintype.card W := by
        refine sum_le_sum fun v _ => ?_
        refine (card_biUnion_le_card_mul _ _ _ fun q _ => hN v q).trans ?_
        rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    _ = _ := by simp

end Core

end

/-! ### Counting pairs -/

section

open Finset

section Counting

variable {V Θ : Type*} [Fintype V] [Fintype Θ]

lemma weight_nonneg (E : Θ → Θ → Prop) {x : Θ → ℝ} (hx : ∀ A, 0 ≤ x A) : 0 ≤ weight E x := by
  unfold weight
  refine sum_nonneg fun A _ => sum_nonneg fun B _ => ?_
  split_ifs
  · exact mul_nonneg (hx A) (hx B)
  · exact le_rfl

lemma weight_smul (E : Θ → Θ → Prop) (x : Θ → ℝ) (c : ℝ) :
    weight E (fun A => c * x A) = c ^ 2 * weight E x := by
  unfold weight
  rw [mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  split_ifs <;> ring

open Classical in
/-- The size of a part. -/
noncomputable def part (τ : V → Θ) (A : Θ) : ℝ := #{v | τ v = A}

omit [Fintype Θ] in
lemma part_nonneg (τ : V → Θ) (A : Θ) : 0 ≤ part τ A := by unfold part; positivity

lemma sum_pull (τ : V → Θ) (g : Θ → ℝ) : ∑ v, g (τ v) = ∑ A, part τ A * g A := by
  classical
  rw [← Finset.sum_fiberwise univ τ (fun v => g (τ v))]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_congr rfl (g := fun _ => g A) (fun v hv => by rw [(mem_filter.1 hv).2])]
  rw [sum_const, nsmul_eq_mul]
  unfold part
  congr!

lemma sum_part (τ : V → Θ) : ∑ A, part τ A = Fintype.card V := by
  simpa using (sum_pull τ (fun _ => 1)).symm

open Classical in
lemma card_pull (τ : V → Θ) (E : Θ → Θ → Prop) :
    (#{q : V × V | E (τ q.1) (τ q.2)} : ℝ) = weight E (part τ) := by
  have h : (#{q : V × V | E (τ q.1) (τ q.2)} : ℝ) =
      ∑ v, ∑ w, if E (τ v) (τ w) then (1 : ℝ) else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun v w => if E (τ v) (τ w) then (1 : ℝ) else 0)]
    simp
  rw [h, sum_pull τ (fun A => ∑ w, if E A (τ w) then (1 : ℝ) else 0)]
  unfold weight
  refine sum_congr rfl fun A _ => ?_
  rw [sum_pull τ (fun B => if E A B then (1 : ℝ) else 0), mul_sum]
  refine sum_congr rfl fun B _ => ?_
  split_ifs <;> ring

open Classical in
omit [Fintype Θ] in
lemma two_mul_ncard (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = #{q : V × V | G.Adj q.1 q.2} := by
  have h : #{q : V × V | G.Adj q.1 q.2} = ∑ v, G.degree v := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  rw [h, G.sum_degrees_eq_twice_card_edges, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

lemma exists_parts [Nonempty Θ] (n : ℕ) {x : Θ → ℝ} (h0 : ∀ A, 0 ≤ x A) (h1 : ∑ A, x A = 1) :
    ∃ τ : Fin n → Θ, ∀ A, n * x A - 1 ≤ part τ A := by
  classical
  let s : Θ → ℕ := fun A => ⌊(n : ℝ) * x A⌋₊
  have hs : Fintype.card (Σ A, Fin (s A)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    have : ((∑ A, s A : ℕ) : ℝ) ≤ n := by
      push_cast
      calc ∑ A, (s A : ℝ) ≤ ∑ A, (n : ℝ) * x A :=
            sum_le_sum fun A _ => Nat.floor_le (mul_nonneg n.cast_nonneg (h0 A))
        _ = n := by rw [← mul_sum, h1, mul_one]
    exact_mod_cast this
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hs
  let τ : Fin n → Θ := Function.extend j Sigma.fst (fun _ => Classical.arbitrary Θ)
  refine ⟨τ, fun A => ?_⟩
  have h2 : s A ≤ #{v | τ v = A} := by
    calc s A = #((univ : Finset (Fin (s A))).image fun a => j ⟨A, a⟩) := by
          rw [card_image_of_injective _ (fun a b h => by simpa using j.injective h)]
          simp
      _ ≤ _ := by
          refine card_le_card fun v hv => ?_
          obtain ⟨a, -, rfl⟩ := mem_image.1 hv
          simp only [mem_filter, mem_univ, true_and, τ]
          exact j.injective.extend_apply _ _ _
  have h3 : (s A : ℝ) ≤ part τ A := by
    unfold part
    exact_mod_cast (by convert h2 : s A ≤ _)
  have := Nat.lt_floor_add_one ((n : ℝ) * x A)
  change _ - 1 ≤ _
  have h4 : ((⌊(n : ℝ) * x A⌋₊ : ℕ) : ℝ) = (s A : ℝ) := rfl
  rw [h4] at this
  linarith

lemma weight_lower (E : Θ → Θ → Prop) {n : ℝ} {x y : Θ → ℝ} (hn : 0 ≤ n)
    (h0 : ∀ A, 0 ≤ x A) (h1 : ∀ A, x A ≤ 1) (hy : ∀ A, 0 ≤ y A) (hxy : ∀ A, n * x A - 1 ≤ y A) :
    n ^ 2 * weight E x - 2 * Fintype.card Θ ^ 2 * n ≤ weight E y := by
  classical
  have key : ∀ A B, (n * x A) * (n * x B) - 2 * n ≤ y A * y B := by
    intro A B
    have ha : 0 ≤ n * x A := mul_nonneg hn (h0 A)
    have hb : 0 ≤ n * x B := mul_nonneg hn (h0 B)
    have ha1 : n * x A ≤ n := mul_le_of_le_one_right hn (h1 A)
    have hb1 : n * x B ≤ n := mul_le_of_le_one_right hn (h1 B)
    have := hxy A
    have := hxy B
    have hyy := mul_nonneg (hy A) (hy B)
    by_cases h : 1 ≤ n * x A
    · by_cases h' : 1 ≤ n * x B
      · nlinarith [mul_le_mul (hxy A) (hxy B) (by linarith) (hy A)]
      · nlinarith
    · nlinarith
  have hsum : n ^ 2 * weight E x - 2 * Fintype.card Θ ^ 2 * n =
      ∑ A : Θ, ∑ B : Θ, ((n ^ 2 * if E A B then x A * x B else 0) - 2 * n) := by
    simp only [sum_sub_distrib, ← mul_sum, weight]
    simp
    ring
  rw [hsum]
  unfold weight
  refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
  split_ifs
  · have := key A B
    nlinarith
  · nlinarith

end Counting

lemma tendsto_density (a : ℕ → ℕ) (t D : ℝ) (h1 : ∀ n : ℕ, 1 ≤ n → t * n ^ 2 - D * n ≤ 2 * a n)
    (h2 : ∀ n : ℕ, 1 ≤ n → 2 * a n ≤ t * n ^ 2 + D * n) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n.choose 2 : ℝ)) atTop (𝓝 t) := by
  have hlim : ∀ c : ℝ, Tendsto (fun n : ℕ => t + c / ((n : ℝ) - 1)) atTop (𝓝 t) := by
    intro c
    have h : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add (h.const_div_atTop c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (t - D)) (hlim (t + D)) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < n - 1 := by linarith
    have hp0 : (0 : ℝ) < n := by linarith
    have e1 := h1 n (by omega)
    have e2 := h2 n (by omega)
    rw [Nat.cast_choose_two]
  · rw [← sub_nonneg]
    have : (a n : ℝ) / (n * (n - 1) / 2) - (t + (t - D) / (n - 1)) =
        (2 * a n - (t * n ^ 2 - D * n)) / (n * (n - 1)) := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  · rw [← sub_nonneg]
    have : (t + (t + D) / (n - 1)) - (a n : ℝ) / (n * (n - 1) / 2) =
        (t * n ^ 2 + D * n - 2 * a n) / (n * (n - 1)) := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)

end

/-! ### The upper and lower bounds -/

section

open Finset

section Bounds

variable {W : Type*} [Fintype W] {k : ℕ} (R : Rooted W)

/-- There is no rainbow copy of the rooted tree in `G`. -/
def NoCopy {V : Type*} (G : Fin k → SimpleGraph V) : Prop :=
  ∀ χ : W → Fin k, Set.InjOn χ {c | c ≠ R.r} →
    ∀ g : W → V, Function.Injective g → ¬ Hom R (fun i => (G i).Adj) χ g

/-- A symmetric pattern without a rainbow homomorphic image of the rooted tree. -/
def Free {Θ : Type*} (E : Fin k → Θ → Θ → Prop) : Prop :=
  (∀ i A B, E i A B → E i B A) ∧
    ∀ χ : W → Fin k, Set.InjOn χ {c | c ≠ R.r} → ∀ f : W → Θ, ¬ Hom R E χ f

lemma free_pattern {V : Type*} [Nonempty V] {G : Fin k → SimpleGraph V} (h : NoCopy R G) :
    Free R (pattern R fun i => (G i).Adj) := by
  refine ⟨?_, fun χ hχ f hf => ?_⟩
  · rintro i A B ⟨v, w, hv, hw, h1, h2, h3⟩
    exact ⟨w, v, hw, hv, h1.symm, h3, h2⟩
  · obtain ⟨v, hv⟩ := exists_rich R _ hf
    obtain ⟨g, hg, hg'⟩ := exists_embedding R _ hv
    exact h χ hχ g hg hg'

lemma ncard_le_weight [Fintype (Set ((W → Fin k) × W))] {V : Type*} [Fintype V]
    (G : Fin k → SimpleGraph V) (i : Fin k) :
    (2 * (G i).edgeSet.ncard : ℝ) ≤
      weight (pattern R (fun i => (G i).Adj) i) (part (type R fun i => (G i).Adj)) +
        2 * (Fintype.card V * (k ^ Fintype.card W * Fintype.card W * Fintype.card W) : ℕ) := by
  classical
  set A : Fin k → V → V → Prop := fun i => (G i).Adj
  have h1 := two_mul_ncard (G i)
  have h2 := card_poor_le R A i
  have h3 : #{q : V × V | Poor R A i q.2 q.1} = #{q : V × V | Poor R A i q.1 q.2} := by
    refine card_bij (fun q _ => q.swap) (fun q hq => ?_) (fun a _ b _ h => Prod.swap_injective h)
      fun q hq => ⟨q.swap, ?_, by simp⟩
    · simpa using hq
    · simpa using hq
  have h4 : #{q : V × V | (G i).Adj q.1 q.2} ≤
      #{q : V × V | pattern R A i (type R A q.1) (type R A q.2)} +
        (#{q : V × V | Poor R A i q.1 q.2} + #{q : V × V | Poor R A i q.2 q.1}) := by
    refine le_trans (card_le_card fun q hq => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have hq := (mem_filter.1 hq).2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases ha : Poor R A i q.1 q.2
    · exact Or.inr (Or.inl ha)
    by_cases hb : Poor R A i q.2 q.1
    · exact Or.inr (Or.inr hb)
    exact Or.inl ⟨q.1, q.2, rfl, rfl, hq, ha, hb⟩
  rw [← card_pull]
  have h5 : 2 * (G i).edgeSet.ncard ≤
      #{q : V × V | pattern R A i (type R A q.1) (type R A q.2)} +
        2 * (Fintype.card V * (k ^ Fintype.card W * Fintype.card W * Fintype.card W)) := by
    have h1' : 2 * (G i).edgeSet.ncard = #{q : V × V | (G i).Adj q.1 q.2} := by
      rw [h1]
    have h2' : #{q : V × V | Poor R A i q.1 q.2} ≤
      Fintype.card V * (k ^ Fintype.card W * Fintype.card W * Fintype.card W) := by
      convert h2
    omega
  exact_mod_cast (by convert h5)

/-- The upper bound. -/
lemma upper_bound [Fintype (Set ((W → Fin k) × W))] {n : ℕ} (hn : 1 ≤ n)
    {G : Fin k → SimpleGraph (Fin n)} {m : ℕ} (hm : ∀ i, m ≤ (G i).edgeSet.ncard)
    {t : ℝ} (ht : ∀ y : Set ((W → Fin k) × W) → ℝ, (∀ A, 0 ≤ y A) → ∑ A, y A = 1 →
      ∃ i, weight (pattern R (fun i => (G i).Adj) i) y ≤ t) :
    (2 * m : ℝ) ≤ t * n ^ 2 +
      (2 * (k ^ Fintype.card W * Fintype.card W * Fintype.card W) : ℕ) * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, hi⟩ := ht (fun A => (n : ℝ)⁻¹ * part (type R fun i => (G i).Adj) A)
    (fun A => mul_nonneg (by positivity) (part_nonneg _ _))
    (by rw [← mul_sum, sum_part, Fintype.card_fin, inv_mul_cancel₀ hn0.ne'])
  have h1 := ncard_le_weight R G i
  rw [weight_smul] at hi
  have h2 : weight (pattern R (fun i => (G i).Adj) i) (part (type R fun i => (G i).Adj)) ≤
      t * n ^ 2 := by
    have := mul_le_mul_of_nonneg_right hi (sq_nonneg (n : ℝ))
    rwa [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hn0.ne', one_pow, one_mul] at this
  have h3 : (m : ℝ) ≤ (G i).edgeSet.ncard := by exact_mod_cast hm i
  rw [Fintype.card_fin] at h1
  push_cast at h1 ⊢
  linarith

omit [Fintype W] in
/-- The lower bound: blow-ups of a pattern. -/
lemma lower_bound {Θ : Type*} [Fintype Θ] [Nonempty Θ] {E : Fin k → Θ → Θ → Prop}
    (hE : Free R E) {x : Θ → ℝ} (h0 : ∀ A, 0 ≤ x A) (h1 : ∑ A, x A = 1) {t : ℝ}
    (ht : ∀ i, t ≤ weight (E i) x) (n : ℕ) :
    ∃ G : Fin k → SimpleGraph (Fin n), NoCopy R G ∧ ∀ i,
      t * n ^ 2 - (2 * Fintype.card Θ ^ 2 + 1) * n ≤ 2 * ((G i).edgeSet.ncard : ℝ) := by
  classical
  obtain ⟨τ, hτ⟩ := exists_parts n h0 h1
  let G : Fin k → SimpleGraph (Fin n) := fun i =>
    { Adj := fun v w => v ≠ w ∧ E i (τ v) (τ w)
      symm := ⟨fun v w h => ⟨h.1.symm, hE.1 _ _ _ h.2⟩⟩
      loopless := ⟨fun v h => h.1 rfl⟩ }
  refine ⟨G, fun χ hχ g _ hg => hE.2 χ hχ (τ ∘ g) fun c hc => (hg c hc).2, fun i => ?_⟩
  have hx1 : ∀ A, x A ≤ 1 := fun A => h1 ▸ single_le_sum (fun B _ => h0 B) (mem_univ A)
  have h2 := weight_lower (E i) (n := n) n.cast_nonneg h0 hx1 (part_nonneg τ) hτ
  rw [← card_pull] at h2
  have h3 := two_mul_ncard (G i)
  have h4 : #{q : Fin n × Fin n | E i (τ q.1) (τ q.2)} ≤ 2 * (G i).edgeSet.ncard + n := by
    have hd : #((univ : Finset (Fin n)).image fun v => (v, v)) ≤ n :=
      card_image_le.trans (by simp)
    have h5 : #{q : Fin n × Fin n | E i (τ q.1) (τ q.2)} ≤
        #{q : Fin n × Fin n | (G i).Adj q.1 q.2} +
          #((univ : Finset (Fin n)).image fun v => (v, v)) := by
      refine le_trans (card_le_card fun q hq => ?_) (card_union_le _ _)
      have hq := (mem_filter.1 hq).2
      rw [mem_union]
      by_cases h : q.1 = q.2
      · exact Or.inr (mem_image.2 ⟨q.1, mem_univ _, Prod.ext rfl h⟩)
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, h, hq⟩)
    have h3' : 2 * (G i).edgeSet.ncard = #{q : Fin n × Fin n | (G i).Adj q.1 q.2} :=
      h3.trans (by congr!)
    omega
  have h6 : (#{q : Fin n × Fin n | E i (τ q.1) (τ q.2)} : ℝ) ≤
      2 * ((G i).edgeSet.ncard : ℝ) + n := by exact_mod_cast h4
  have h7 := mul_le_mul_of_nonneg_left (ht i) (sq_nonneg (n : ℝ))
  nlinarith [h2, h6, h7]

end Bounds

/-- For each pattern the maximum over the simplex of the least weight is attained. -/
lemma exists_max_weight {Θ : Type*} [Fintype Θ] [Nonempty Θ] {k : ℕ} (hk : 0 < k)
    (E : Fin k → Θ → Θ → Prop) :
    ∃ (x : Θ → ℝ) (t : ℝ), (∀ A, 0 ≤ x A) ∧ ∑ A, x A = 1 ∧ (∀ i, t ≤ weight (E i) x) ∧
      ∀ y : Θ → ℝ, (∀ A, 0 ≤ y A) → ∑ A, y A = 1 → ∃ i, weight (E i) y ≤ t := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let S : Set (Θ → ℝ) := {x | (∀ A, 0 ≤ x A) ∧ ∑ A, x A = 1}
  let F : (Θ → ℝ) → ℝ := fun x => univ.inf' univ_nonempty fun i => weight (E i) x
  have hF : Continuous F := by
    refine Continuous.finset_inf'_apply _ fun i _ => ?_
    unfold weight
    refine continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun B _ => ?_
    split_ifs <;> fun_prop
  have hSc : IsCompact S := by
    refine (isCompact_univ_pi fun _ : Θ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun x hx A _ => ⟨hx.1 A, hx.2 ▸ single_le_sum (fun B _ => hx.1 B) (mem_univ A)⟩
    have e : S = (⋂ A, {x : Θ → ℝ | 0 ≤ x A}) ∩ {x | ∑ A, x A = 1} := by
      ext x; simp [S]
    rw [e]
    exact (isClosed_iInter fun A => isClosed_le continuous_const (continuous_apply A)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hSn : S.Nonempty := by
    refine ⟨Pi.single (Classical.arbitrary Θ) 1, fun A => ?_, by simp⟩
    by_cases h : A = Classical.arbitrary Θ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  obtain ⟨x, hx, hmax⟩ := hSc.exists_isMaxOn hSn hF.continuousOn
  refine ⟨x, F x, hx.1, hx.2, fun i => inf'_le _ (mem_univ i), fun y h0 h1 => ?_⟩
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin k)) fun i => weight (E i) y
  exact ⟨i, hi ▸ hmax ⟨h0, h1⟩⟩

end

/-! ### Trees as rooted trees -/

section

open Finset

/-- A tree is the graph of a rooted tree. -/
lemma exists_rooted {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ R : Rooted W, ∃ e : {c // c ≠ R.r} ≃ T.edgeSet, ∀ c, (e c : Sym2 W) = s(R.p c, c) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨r⟩ := hT.1.nonempty
  have hp : ∀ c, ∃ d, c ≠ r → T.Adj d c ∧ T.dist d r < T.dist c r := by
    intro c
    by_cases hc : c = r
    · exact ⟨c, fun h => absurd hc h⟩
    · obtain ⟨w, hw⟩ := hT.1.exists_walk_length_eq_dist c r
      cases w with
      | nil => exact absurd rfl hc
      | cons h q =>
        rename_i d
        refine ⟨d, fun _ => ⟨h.symm, ?_⟩⟩
        have := SimpleGraph.dist_le q
        rw [SimpleGraph.Walk.length_cons] at hw
        omega
  choose p hp using hp
  let R : Rooted W := ⟨r, p, fun c => T.dist c r, fun c hc => (hp c hc).2⟩
  let e : {c // c ≠ R.r} → T.edgeSet := fun c => ⟨s(p c, c), (hp c c.2).1⟩
  have hinj : Function.Injective e := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩ h
    have h' : s(p c, c) = s(p d, d) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    rcases h' with h' | h'
    · exact Subtype.ext h'.2
    · have h1 := (hp c hc).2
      have h2 := (hp d hd).2
      rw [h'.1] at h1
      rw [← h'.2] at h2
      omega
  have hcard : Fintype.card {c // c ≠ R.r} = Fintype.card T.edgeSet := by
    have h1 := hT.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card] at h1
    have h2 : Fintype.card {c // c ≠ R.r} = Fintype.card W - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  exact ⟨R, Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2 ⟨hinj, hcard⟩),
    fun c => rfl⟩

/-- Rainbow copies in terms of the rooted tree. -/
lemma isRainbowCopy_iff {W V : Type*} {k : ℕ} (hk : 0 < k) {T : SimpleGraph W} (R : Rooted W)
    (e : {c // c ≠ R.r} ≃ T.edgeSet) (he : ∀ c, (e c : Sym2 W) = s(R.p c, c))
    (G : Fin k → SimpleGraph V) :
    IsRainbowCopy T G ↔ ∃ χ : W → Fin k, Set.InjOn χ {c | c ≠ R.r} ∧
      ∃ g : W → V, Function.Injective g ∧ Hom R (fun i => (G i).Adj) χ g := by
  classical
  constructor
  · rintro ⟨f, hf, ψ, hψ, h⟩
    refine ⟨fun c => if hc : c ≠ R.r then ψ (e ⟨c, hc⟩) else ⟨0, hk⟩, ?_, f, hf, fun c hc => ?_⟩
    · intro c hc d hd hcd
      simp only [Set.mem_ofPred_eq] at hc hd
      simp only [hc, hd, ne_eq, not_false_eq_true, dite_true] at hcd
      exact congrArg Subtype.val (e.injective (hψ hcd))
    · have hadj : T.Adj (R.p c) c := by
        have := (e ⟨c, hc⟩).2
        rwa [he] at this
      have h1 := h _ _ hadj
      have h2 : (⟨s(R.p c, c), hadj⟩ : T.edgeSet) = e ⟨c, hc⟩ := Subtype.ext (he ⟨c, hc⟩).symm
      rw [h2] at h1
      simpa only [hc, ne_eq, not_false_eq_true, dite_true] using h1
  · rintro ⟨χ, hχ, g, hg, h⟩
    refine ⟨g, hg, fun a => χ (e.symm a), fun a b hab => ?_, fun a b hab => ?_⟩
    · exact e.symm.injective (Subtype.ext (hχ (e.symm a).2 (e.symm b).2 hab))
    · obtain ⟨c, hc⟩ : ∃ c, c = e.symm ⟨s(a, b), hab⟩ := ⟨_, rfl⟩
      have h1 := h c c.2
      have h2 := he c
      rw [hc, Equiv.apply_symm_apply, ← hc, Sym2.eq_iff] at h2
      change (G (χ (e.symm ⟨s(a, b), hab⟩))).Adj (g a) (g b)
      rw [← hc]
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [h2, h3]; exact h1
      · rw [h2, h3]; exact h1.symm

end

end RainbowTrees

namespace Arxiv.«2312.15956»

open Finset RainbowTrees

/-- The conjecture holds when $H$ is a tree. -/
theorem rainbow_turan_density_tree_algebraic (k : ℕ) (hk : 0 < k) {W : Type} [Finite W]
    (T : SimpleGraph W) (hT : T.IsTree) : RainbowTuranDensityAlgebraic k T := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨R, e, he⟩ := exists_rooted hT
  have hcopy : ∀ {V : Type} (G : Fin k → SimpleGraph V), ¬ IsRainbowCopy T G ↔ NoCopy R G := by
    intro V G
    rw [isRainbowCopy_iff hk R e he]
    unfold NoCopy
    push Not
    rfl
  let Θ := Set ((W → Fin k) × W)
  have : Finite Θ := inferInstanceAs (Finite (Set ((W → Fin k) × W)))
  let _ : Fintype (Set ((W → Fin k) × W)) := Fintype.ofFinite _
  let _ : Fintype Θ := inferInstanceAs (Fintype (Set ((W → Fin k) × W)))
  have : Nonempty Θ := ⟨(∅ : Set ((W → Fin k) × W))⟩
  let P := {E : Fin k → Θ → Θ → Prop // Free R E}
  by_cases hP : Nonempty P
  · choose x t h0 h1 h2 h3 using fun E : P => exists_max_weight hk E.1
    obtain ⟨E, hE⟩ := Finite.exists_max t
    refine ⟨t E, ?_, isAlgebraic_max E.1 (x E) (t E) ⟨h0 E, h1 E⟩ (h2 E) (h3 E)⟩
    have ht0 : 0 ≤ t E := by
      obtain ⟨i, hi⟩ := h3 E (x E) (h0 E) (h1 E)
      exact (weight_nonneg _ (h0 E)).trans hi
    let C : ℕ := 2 * (k ^ Fintype.card W * Fintype.card W * Fintype.card W)
    have hC : (0 : ℝ) ≤ C := C.cast_nonneg
    let D : ℝ := C + (2 * Fintype.card Θ ^ 2 + 1)
    have hD1 : (C : ℝ) ≤ D := by
      have : (0 : ℝ) ≤ 2 * Fintype.card Θ ^ 2 + 1 := by positivity
      simp only [D]
      linarith
    have hD2 : (2 * Fintype.card Θ ^ 2 + 1 : ℝ) ≤ D := by simp only [D]; linarith
    have hub : ∀ n : ℕ, 1 ≤ n → ∀ m ∈ {m | ∃ G : Fin k → SimpleGraph (Fin n),
        (∀ i, m ≤ (G i).edgeSet.ncard) ∧ ¬ IsRainbowCopy T G},
        (2 * m : ℝ) ≤ t E * n ^ 2 + C * n := by
      rintro n hn m ⟨G, hG, hT⟩
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let E' : P := ⟨_, free_pattern R ((hcopy G).1 hT)⟩
      refine upper_bound R hn hG fun y hy0 hy1 => ?_
      obtain ⟨i, hi⟩ := h3 E' y hy0 hy1
      exact ⟨i, hi.trans (hE E')⟩
    refine tendsto_density _ (t E) D (fun n hn => ?_) fun n hn => ?_
    · obtain ⟨G, hG, hG'⟩ := lower_bound R E.2 (h0 E) (h1 E) (h2 E) n
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      obtain ⟨i, hi⟩ := Finite.exists_min fun i => (G i).edgeSet.ncard
      have hbdd : BddAbove {m | ∃ G : Fin k → SimpleGraph (Fin n),
          (∀ i, m ≤ (G i).edgeSet.ncard) ∧ ¬ IsRainbowCopy T G} := by
        refine ⟨⌈t E * n ^ 2 + C * n⌉₊, fun m hm => ?_⟩
        have h4 := hub n hn m hm
        have h5 := Nat.le_ceil (t E * n ^ 2 + C * n)
        have h6 : (0 : ℝ) ≤ m := m.cast_nonneg
        exact (Nat.cast_le (α := ℝ)).1 (le_trans (by linarith) h5)
      have hle : (G i).edgeSet.ncard ≤ rainbowEx k n T :=
        le_csSup hbdd ⟨G, hi, (hcopy G).2 hG⟩
      have hle' : ((G i).edgeSet.ncard : ℝ) ≤ rainbowEx k n T := by exact_mod_cast hle
      have := hG' i
      have := mul_le_mul_of_nonneg_right hD2 (n.cast_nonneg (α := ℝ))
      linarith
    · have hfin : (2 * rainbowEx k n T : ℝ) ≤ t E * n ^ 2 + C * n := by
        unfold rainbowEx
        rcases Set.eq_empty_or_nonempty {m | ∃ G : Fin k → SimpleGraph (Fin n),
          (∀ i, m ≤ (G i).edgeSet.ncard) ∧ ¬ IsRainbowCopy T G} with h | h
        · rw [h]
          simp only [csSup_empty, Nat.bot_eq_zero, Nat.cast_zero, mul_zero]
          positivity
        · refine hub n hn _ (Nat.sSup_mem h ⟨⌈t E * n ^ 2 + C * n⌉₊, fun m hm => ?_⟩)
          have h4 := hub n hn m hm
          have h5 := Nat.le_ceil (t E * n ^ 2 + C * n)
          have h6 : (0 : ℝ) ≤ m := m.cast_nonneg
          exact (Nat.cast_le (α := ℝ)).1 (le_trans (by linarith) h5)
      have := mul_le_mul_of_nonneg_right hD1 (n.cast_nonneg (α := ℝ))
      linarith
  · refine ⟨0, tendsto_const_nhds.congr' ?_, isAlgebraic_zero⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : {m | ∃ G : Fin k → SimpleGraph (Fin n),
        (∀ i, m ≤ (G i).edgeSet.ncard) ∧ ¬ IsRainbowCopy T G} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro m ⟨G, -, hT⟩
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact hP ⟨⟨_, free_pattern R ((hcopy G).1 hT)⟩⟩
    rw [rainbowEx, h]
    simp

end Arxiv.«2312.15956»

namespace RainbowTuranDensity

open Arxiv.«2312.15956» in
/-- The statement of `rainbow_turan_density_tree_algebraic` under a name without quoted components, which is the one
that the comparator configuration lists. -/
theorem tree_algebraic (k : ℕ) (hk : 0 < k) {W : Type} [Finite W]
    (T : SimpleGraph W) (hT : T.IsTree) : RainbowTuranDensityAlgebraic k T := by
  exact rainbow_turan_density_tree_algebraic k hk T hT

end RainbowTuranDensity
