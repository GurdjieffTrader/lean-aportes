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

/-! The statement `erdos_1120.variants.exists_path` is copied verbatim from
google-deepmind/formal-conjectures (commit eba4bb653), FormalConjectures/ErdosProblems/1120.lean,
without the `@[category]` attribute.

* [Ha74] W. K. Hayman, *Research problems in function theory: new problems*. Proceedings of the
  Symposium on Complex Analysis (Canterbury, 1973), London Math. Soc. Lecture Note Ser. 12 (1974),
  pp. 155--180.
* [erdosproblems.com/1120](https://www.erdosproblems.com/1120) -/

/-!
# Erdős 1120: a path from `0` to the unit circle where `|f| ≤ 1`

Clunie and Netanyahu (personal communication, reported by Hayman in 1974): if `f` is a monic complex
polynomial with all its roots in the closed unit disc, then the set where `|f| ≤ 1` contains a path
that joins `0` to the unit circle.

Let `g` be the product of the factors `1 - conj a * z` over the roots `a` of `f`. Then `|f| ≤ |g|` on
the closed unit disc (`norm_eval_le`), `g 0 = 1`, and `g` has no zero in the open disc. It is enough
to find the path where `|g| ≤ 1` (`exists_path`). If `g` is constant, take a radius. Otherwise `|g|`
takes values less than `1` on a short segment that starts at `0` (`exists_descent`). Let `U` be the
component of the set where `|z| < 1` and `|g z| < 1` that contains the end of that segment. By the
maximum principle for `1 / g`, the closure of `U` has a point of the unit circle where `|g| < 1`, and
this point is joined to `U` by a segment.
-/

namespace Erdos1120Path

open Polynomial Metric Set Filter Topology ComplexConjugate

lemma norm_sub_le {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖z - a‖ ≤ ‖1 - conj a * z‖ := by
  have h1 : a.re * a.re + a.im * a.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) ha
  have h2 : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The polynomial with the factors `1 - conj a * z`. -/
noncomputable def dual (s : Multiset ℂ) : ℂ[X] := (s.map fun a => 1 - C (conj a) * X).prod

lemma norm_eval_le {z : ℂ} (hz : ‖z‖ ≤ 1) (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≤ 1) :
    ‖((s.map fun a => X - C a).prod).eval z‖ ≤ ‖(dual s).eval z‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [dual]
  | cons a s ih =>
    have h1 := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have h2 := norm_sub_le (hs a (Multiset.mem_cons_self a s)) hz
    simp only [dual, Multiset.map_cons, Multiset.prod_cons, eval_mul, norm_mul, eval_sub, eval_X,
      eval_C, eval_one] at h1 ⊢
    exact mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _)

lemma dual_zero (s : Multiset ℂ) : (dual s).eval 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [dual]
  | cons a s ih =>
    simp only [dual, Multiset.map_cons, Multiset.prod_cons, eval_mul] at ih ⊢
    rw [ih]
    simp

lemma dual_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≤ 1) :
    (dual s).eval z ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [dual]
  | cons a s ih =>
    have h1 := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    simp only [dual, Multiset.map_cons, Multiset.prod_cons, eval_mul] at h1 ⊢
    refine mul_ne_zero ?_ h1
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    intro h
    have h2 : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h2
    have h3 := mul_le_mul_of_nonneg_right (hs a (Multiset.mem_cons_self a s)) (norm_nonneg z)
    linarith

/-- A nonconstant analytic function with value `1` at `0` has modulus less than `1` along a short
segment that starts at `0`. -/
lemma exists_descent {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 1)
    (hne : ¬ ∀ᶠ z in 𝓝 0, g z = 1) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ ‖g z‖ < 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖g (t * z)‖ ≤ 1 := by
  have h1 : ¬ ∀ᶠ z in 𝓝 0, g z - 1 = 0 := fun h => hne (h.mono fun z hz => sub_eq_zero.1 hz)
  obtain ⟨n, h, hh, hh0, hgh⟩ :=
    (hg.sub analyticAt_const).exists_eventuallyEq_pow_smul_nonzero_iff.2 h1
  simp only [Pi.sub_apply, sub_zero, smul_eq_mul] at hgh
  have hn : n ≠ 0 := by
    rintro rfl
    have := hgh.self_of_nhds
    rw [h0, sub_self, pow_zero, one_mul] at this
    exact hh0 this.symm
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(h 0)⁻¹) (Nat.pos_of_ne_zero hn)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hr
    exact neg_ne_zero.2 (inv_ne_zero hh0) hr.symm
  -- along the direction `r`, the function is `1 + t ^ n * w t` with `w t` close to `-1`
  have hray : Tendsto (fun t : ℝ => (t : ℂ) * r) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => (t : ℂ) * r := by fun_prop
    simpa using this.tendsto 0
  have hw : Tendsto (fun t : ℝ => r ^ n * h (t * r)) (𝓝 0) (𝓝 (-1)) := by
    have h2 : r ^ n * h 0 = -1 := by
      rw [hr, neg_mul, inv_mul_cancel₀ hh0]
    rw [← h2]
    exact (hh.continuousAt.tendsto.comp hray).const_mul _
  have hball : ∀ᶠ t : ℝ in 𝓝 0, ‖r ^ n * h (t * r) - (-1)‖ < 1 / 2 := by
    have := hw.eventually (ball_mem_nhds (-1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    simpa only [mem_ball, dist_eq_norm] using this
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ) * r‖ < 1 := by
    have := hray.eventually (ball_mem_nhds (0 : ℂ) one_pos)
    simpa only [mem_ball, dist_zero_right] using this
  have hall := (hray.eventually hgh).and (hball.and (hsmall.and (gt_mem_nhds (one_pos : (0 : ℝ) < 1))))
  obtain ⟨ε, hε, hεall⟩ := Metric.eventually_nhds_iff.1 hall
  have key : ∀ t : ℝ, 0 < t → t < ε → ‖g (t * r)‖ < 1 := by
    intro t ht htε
    obtain ⟨h3, h4, -, h6⟩ := hεall (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos ht])
    have hs0 : 0 < t ^ n := pow_pos ht n
    have hs1 : t ^ n ≤ 1 := pow_le_one₀ ht.le h6.le
    have h5 : g (t * r) = ((1 - t ^ n : ℝ) : ℂ) + (t ^ n : ℝ) * (r ^ n * h (t * r) - (-1)) := by
      rw [← sub_add_cancel (g (t * r)) 1, h3]
      push_cast
      ring
    calc ‖g (t * r)‖ ≤ ‖((1 - t ^ n : ℝ) : ℂ)‖ + ‖((t ^ n : ℝ) : ℂ) * (r ^ n * h (t * r) - (-1))‖ := by
          rw [h5]
          exact norm_add_le _ _
      _ = (1 - t ^ n) + t ^ n * ‖r ^ n * h (t * r) - (-1)‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hs0.le]
      _ < 1 := by nlinarith
  refine ⟨((ε / 2 : ℝ) : ℂ) * r, ?_, key _ (by linarith) (by linarith), ?_⟩
  · exact (hεall (y := ε / 2) (by
      rw [Real.dist_0_eq_abs, abs_of_pos (by linarith)]
      linarith)).2.2.1
  · rintro t ⟨ht0, ht1⟩
    rcases ht0.eq_or_lt with rfl | ht0
    · simp [h0]
    · have h3 := key (t * (ε / 2)) (by positivity) (by nlinarith)
      rw [← mul_assoc, ← Complex.ofReal_mul]
      exact h3.le

theorem exists_path {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : g 0 = 1)
    (hne : ∀ z, ‖z‖ < 1 → g z ≠ 0) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ JoinedIn {z | ‖z‖ ≤ 1 ∧ ‖g z‖ ≤ 1} 0 w := by
  by_cases hconst : ∀ᶠ z in 𝓝 0, g z = 1
  · have h1 : g = fun _ => 1 := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0)
      (fun z _ => hg.analyticAt z) (fun z _ => analyticAt_const) hconst
    refine ⟨1, norm_one, JoinedIn.of_segment_subset fun z hz => ⟨?_, by simp [h1]⟩⟩
    have h2 : segment ℝ (0 : ℂ) 1 ⊆ closedBall 0 1 :=
      (convex_closedBall (0 : ℂ) 1).segment_subset (by simp) (by simp)
    simpa using h2 hz
  obtain ⟨z₁, hz₁, hgz₁, hseg⟩ := exists_descent (hg.analyticAt 0) h0 hconst
  set O : Set ℂ := {z | ‖z‖ < 1 ∧ ‖g z‖ < 1} with hO
  have hOopen : IsOpen O :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt hg.continuous.norm continuous_const)
  have hz₁O : z₁ ∈ O := ⟨hz₁, hgz₁⟩
  set U := connectedComponentIn O z₁ with hU
  have hUO : U ⊆ O := connectedComponentIn_subset O z₁
  have hUopen : IsOpen U := hOopen.connectedComponentIn
  have hz₁U : z₁ ∈ U := mem_connectedComponentIn hz₁O
  have hUcl : closure U ⊆ closedBall 0 1 := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    simpa using (hUO hz).1.le
  -- a point of `O` in the closure of `U` is in `U`
  have hcl : ∀ w ∈ closure U, w ∈ O → w ∈ U := by
    intro w hw hwO
    have h1 : IsPreconnected (insert w U) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hw subset_closure)
    exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hz₁U) (insert_subset hwO hUO)
      (mem_insert _ _)
  obtain ⟨w, hwU, hw1, hgw⟩ : ∃ w ∈ closure U, ‖w‖ = 1 ∧ ‖g w‖ < 1 := by
    by_contra hno
    push Not at hno
    have hle : ∀ w ∈ closure U, ‖w‖ ≤ 1 := fun w hw => by simpa using hUcl hw
    have hne' : ∀ w ∈ closure U, g w ≠ 0 := by
      intro w hw h
      rcases (hle w hw).eq_or_lt with h1 | h1
      · have := hno w hw h1
        rw [h, norm_zero] at this
        linarith
      · exact hne w h1 h
    have h1 : ∀ w ∈ frontier U, ‖g⁻¹ w‖ ≤ 1 := by
      intro w hw
      have hw' : w ∈ closure U := frontier_subset_closure hw
      have h2 : 1 ≤ ‖g w‖ := by
        rcases (hle w hw').eq_or_lt with h1 | h1
        · exact hno w hw' h1
        · by_contra h2
          have h3 := hcl w hw' ⟨h1, not_le.1 h2⟩
          rw [hUopen.frontier_eq] at hw
          exact hw.2 h3
      rw [Pi.inv_apply, norm_inv]
      exact inv_le_one_of_one_le₀ h2
    have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le
      ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (subset_closure.trans hUcl))
      (hg.diffContOnCl.inv hne') h1 (subset_closure hz₁U)
    rw [Pi.inv_apply, norm_inv] at h2
    have h3 : 0 < ‖g z₁‖ := norm_pos_iff.2 (hne z₁ hz₁)
    have h4 := (one_lt_inv₀ h3).2 hgz₁
    linarith
  -- a ball around `w` where `|g| < 1`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hg.continuous.norm continuous_const) w hgw
  obtain ⟨z₂, hz₂U, hz₂⟩ := Metric.mem_closure_iff.1 hwU ε hε
  have hpath : IsPathConnected U :=
    hUopen.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hz₁O)
  refine ⟨w, hw1, ?_⟩
  have h1 : JoinedIn {z | ‖z‖ ≤ 1 ∧ ‖g z‖ ≤ 1} 0 z₁ := by
    refine JoinedIn.of_segment_subset fun z hz => ?_
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have h2 : (1 - t) • (0 : ℂ) + t • z₁ = t * z₁ := by simp
    simp only [h2, mem_ofPred_eq]
    refine ⟨?_, hseg t ht⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg z₁]
  have h2 : JoinedIn {z | ‖z‖ ≤ 1 ∧ ‖g z‖ ≤ 1} z₁ z₂ :=
    (hpath.joinedIn z₁ hz₁U z₂ hz₂U).mono fun z hz => ⟨(hUO hz).1.le, (hUO hz).2.le⟩
  have h3 : JoinedIn {z | ‖z‖ ≤ 1 ∧ ‖g z‖ ≤ 1} z₂ w := by
    refine JoinedIn.of_segment_subset fun z hz => ⟨?_, ?_⟩
    · have h4 : segment ℝ z₂ w ⊆ closedBall 0 1 :=
        (convex_closedBall (0 : ℂ) 1).segment_subset (by simpa using (hUO hz₂U).1.le)
          (by simp [hw1])
      simpa using h4 hz
    · have h4 : segment ℝ z₂ w ⊆ ball w ε :=
        (convex_ball w ε).segment_subset (by rw [mem_ball, dist_comm]; exact hz₂)
          (mem_ball_self hε)
      exact (show ‖g z‖ < 1 from hball (h4 hz)).le
  exact (h1.trans h2).trans h3

theorem exists_path_poly (f : ℂ[X]) (hf : f.Monic) (hroots : f.rootSet ℂ ⊆ closedBall 0 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ γ : Path (0 : ℂ) w, range γ ⊆ {z | ‖f.eval z‖ ≤ 1} := by
  have hs : ∀ a ∈ f.roots, ‖a‖ ≤ 1 := by
    intro a ha
    have h1 : a ∈ f.rootSet ℂ := by
      rw [mem_rootSet]
      refine ⟨hf.ne_zero, ?_⟩
      rw [coe_aeval_eq_eval]
      exact (mem_roots hf.ne_zero).1 ha
    simpa using hroots h1
  obtain ⟨w, hw, hj⟩ := exists_path (g := fun z => (dual f.roots).eval z)
    (dual f.roots).differentiable (dual_zero _) fun z hz => dual_ne_zero hz _ hs
  refine ⟨w, hw, hj.somePath, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨h1, h2⟩ := hj.somePath_mem t
  have h3 := norm_eval_le h1 f.roots hs
  rw [← (IsAlgClosed.splits f).eq_prod_roots_of_monic hf] at h3
  exact h3.trans h2

end Erdos1120Path

open Polynomial

namespace Erdos1120

/-- Clunie and Netanyahu (personal communication, reported in [Ha74]): $E$ always contains a path
joining $0$ to the unit circle. -/
theorem erdos_1120.variants.exists_path (f : ℂ[X]) (hf : f.Monic)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall 0 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ γ : Path (0 : ℂ) w, Set.range γ ⊆ {z | ‖f.eval z‖ ≤ 1} := by
  exact Erdos1120Path.exists_path_poly f hf hroots

end Erdos1120

end
