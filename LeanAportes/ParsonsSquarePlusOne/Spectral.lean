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

public import LeanAportes.ParsonsSquarePlusOne.Counting

@[expose] public section

/-! With `A` the adjacency matrix and `P` the permutation matrix of `far`,
`A² + P = qI + J`. An eigenvalue of `A` is `q + 1` or satisfies `(q - λ²)² = 1`; the traces of
`A`, `A²`, `A³` and `A⁴` give multiplicity one to `q + 1`, and the remaining sums of square roots
of `q - 1` and `q + 1` are integer multiples of `√(q - 1)` and `√(q + 1)`. This leaves only
`q = 5`, with no vertex adjacent to its far vertex. -/

open Finset Matrix

namespace ParsonsSqSucc

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

theorem pow_eq_conj (hA : A.IsHermitian) (k : ℕ) :
    A ^ k = (hA.eigenvectorUnitary : Matrix n n ℝ) * diagonal (fun i => hA.eigenvalues i ^ k) *
      star (hA.eigenvectorUnitary : Matrix n n ℝ) := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U := (hA.eigenvectorUnitary : Matrix n n ℝ)
  set ev := hA.eigenvalues
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  induction k with
  | zero => simp [hU']
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rw [hs]
    have : diagonal (fun i => ev i ^ (k + 1)) =
        diagonal (fun i => ev i ^ k) * diagonal (RCLike.ofReal ∘ ev) := by
      rw [diagonal_mul_diagonal]; congr 1
    rw [this]
    calc U * diagonal (fun i => ev i ^ k) * star U *
          (U * diagonal (RCLike.ofReal ∘ ev) * star U)
        = U * diagonal (fun i => ev i ^ k) * (star U * U) *
          diagonal (RCLike.ofReal ∘ ev) * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem trace_pow (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, hA.eigenvalues i ^ k := by
  rw [pow_eq_conj hA k, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]

end ParsonsSqSucc

open Finset Matrix SimpleGraph

namespace ParsonsSqSucc

/-- The all-ones matrix. -/
abbrev Jm (V : Type*) : Matrix V V ℝ := of fun _ _ => 1

namespace Hyp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
variable (h : Hyp G q)
include h

/-- The permutation matrix of the far map. -/
noncomputable def P : Matrix V V ℝ := of fun v x => if x = h.far v then 1 else 0

theorem sq_add_P :
    G.adjMatrix ℝ * G.adjMatrix ℝ + h.P = (q : ℝ) • (1 : Matrix V V ℝ) + Jm V := by
  ext v x
  rw [Matrix.add_apply, Matrix.add_apply, adjMatrix_mul_apply, Matrix.smul_apply, Matrix.one_apply,
    P, of_apply]
  simp only [adjMatrix_apply, Jm, of_apply]
  rw [sum_boole, h.card_common]
  by_cases hxv : x = v
  · subst hxv
    have := h.far_ne x
    simp [this.symm]
  · by_cases hxf : x = h.far v
    · have := h.far_ne v
      simp [hxf, this, this.symm]
    · simp [hxv, hxf, Ne.symm hxv]

theorem P_mul_P : h.P * h.P = 1 := by
  ext v x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [P, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (h.far v)]
  · rw [h.far_far]; simp [eq_comm]
  · intro j _ hj; simp [hj]
  · simp

theorem P_mul_J : h.P * Jm V = Jm V := by
  ext v x
  simp [Matrix.mul_apply, P]

theorem adj_mul_J : G.adjMatrix ℝ * Jm V = ((q : ℝ) + 1) • Jm V := by
  ext v x
  rw [adjMatrix_mul_apply, Matrix.smul_apply]
  simp [h.degree v]

theorem J_mul_adj : Jm V * G.adjMatrix ℝ = ((q : ℝ) + 1) • Jm V := by
  ext v x
  rw [mul_adjMatrix_apply, Matrix.smul_apply]
  simp [h.degree x]

theorem J_mul_P : Jm V * h.P = Jm V := by
  ext v x
  rw [Matrix.mul_apply]
  simp only [P, of_apply, one_mul]
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have : (univ.filter fun y => x = h.far y) = {h.far x} := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro rfl; rw [h.far_far]
    · rintro rfl; rw [h.far_far]
  rw [this, card_singleton]; simp

omit [DecidableEq V] h in
theorem J_mul_J : Jm V * Jm V = (Fintype.card V : ℝ) • Jm V := by
  ext v x; simp [Matrix.mul_apply]

/-- The number of vertices adjacent to their far vertex. -/
noncomputable def m₁ : ℕ := #(univ.filter fun v => G.Adj v (h.far v))

theorem trace_adj_P : (G.adjMatrix ℝ * h.P).trace = h.m₁ := by
  rw [Matrix.trace, m₁, natCast_card_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  simp only [P, of_apply, mul_ite, mul_one, mul_zero, adjMatrix_apply]
  rw [Finset.sum_ite, sum_const_zero, add_zero]
  have : (univ.filter fun y => v = h.far y) = {h.far v} := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro rfl; rw [h.far_far]
    · rintro rfl; rw [h.far_far]
  rw [this, sum_singleton]

theorem m₁_odd (hq : Odd q) : h.m₁ = 0 := by
  rw [m₁, card_eq_zero, filter_eq_empty_iff]
  intro v _ ha
  have := h.even_degree_sub v
  simp only [ha, ↓reduceIte] at this
  obtain ⟨r, hr⟩ := hq
  obtain ⟨s, hs⟩ := this
  omega

theorem m₁_even (hq : Even q) : h.m₁ = Fintype.card V := by
  rw [m₁, ← card_univ]
  congr 1
  rw [filter_eq_self]
  intro v _
  by_contra ha
  have := h.even_degree_sub v
  simp only [ha, ↓reduceIte] at this
  obtain ⟨r, hr⟩ := hq
  obtain ⟨s, hs⟩ := this
  omega

end Hyp

end ParsonsSqSucc

open Finset Matrix SimpleGraph

namespace ParsonsSqSucc

/-- A sum of square roots of `c` with signs is an integer multiple of `√c`. -/
theorem sum_sq_int {ι : Type*} (T : Finset ι) (x : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hx : ∀ i ∈ T, x i ^ 2 = c) : ∃ k : ℤ, (∑ i ∈ T, x i) ^ 2 = c * (k : ℝ) ^ 2 := by
  classical
  set s := Real.sqrt c
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc
  let ε : ι → ℤ := fun i => if x i = s then 1 else -1
  have hε : ∀ i ∈ T, x i = (ε i : ℝ) * s := by
    intro i hi
    have : x i ^ 2 = s ^ 2 := by rw [hs2]; exact hx i hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · simp [ε, h]
    · by_cases hc' : x i = s
      · simp [ε, hc']
      · simp [ε, h]
  refine ⟨∑ i ∈ T, ε i, ?_⟩
  rw [sum_congr rfl hε, ← sum_mul, mul_pow, hs2]; push_cast; ring

/-- Arithmetic for odd `q`. -/
theorem arith_odd (q : ℕ) (hq : 2 ≤ q) (ho : Odd q) (α : ℤ)
    (h : ((q : ℤ) + 1) ^ 2 = ((q : ℤ) - 1) * α ^ 2) : q = 5 := by
  have hdvd : ((q : ℤ) - 1) ∣ 4 := ⟨α ^ 2 - q - 3, by linear_combination h⟩
  have hle : (q : ℤ) - 1 ≤ 4 := Int.le_of_dvd (by norm_num) hdvd
  obtain ⟨r, hr⟩ := ho
  have : q = 3 ∨ q = 5 := by omega
  rcases this with rfl | rfl
  · norm_num at h
    have h1 : α ≤ 2 := by nlinarith
    have h2 : -2 ≤ α := by nlinarith
    interval_cases α <;> omega
  · rfl

/-- Arithmetic for even `q`. -/
theorem arith_even (q : ℕ) (hq : 2 ≤ q) (he : Even q) (β : ℤ)
    (h : ((q : ℤ) ^ 2 + q + 2) ^ 2 = 4 * ((q : ℤ) + 1) * β ^ 2) : False := by
  have hdvd : ((q : ℤ) + 1) ∣ 4 :=
    ⟨4 * β ^ 2 - q * (q ^ 2 + q + 4), by linear_combination h⟩
  have hle : (q : ℤ) + 1 ≤ 4 := Int.le_of_dvd (by norm_num) hdvd
  obtain ⟨r, hr⟩ := he
  have : q = 2 := by omega
  subst this
  norm_num at hdvd

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

namespace Hyp

variable (h : Hyp G q)
include h

theorem sq_eq : G.adjMatrix ℝ * G.adjMatrix ℝ = (q : ℝ) • (1 : Matrix V V ℝ) + Jm V - h.P := by
  rw [← h.sq_add_P]; abel

/-- **Spectral consequence**: under the standing hypotheses, `q = 5` and no vertex is adjacent
to its far vertex. -/
theorem q_eq_five : q = 5 ∧ h.m₁ = 0 := by
  set A := G.adjMatrix ℝ with hAdef
  have hA : A.IsHermitian := isHermitian_iff_isSymm.2 (G.isSymm_adjMatrix)
  set ev := hA.eigenvalues with hev
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hNq : N = (q : ℝ) ^ 2 + q + 2 := by rw [hN, h.card]; push_cast; ring
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h.two_le
  have hsq : A * A = (q : ℝ) • (1 : Matrix V V ℝ) + Jm V - h.P := h.sq_eq
  have hPP := h.P_mul_P
  have hPJ := h.P_mul_J
  have hJP := h.J_mul_P
  have hAJ : A * Jm V = ((q : ℝ) + 1) • Jm V := h.adj_mul_J
  have hJA : Jm V * A = ((q : ℝ) + 1) • Jm V := h.J_mul_adj
  have hJJ : Jm V * Jm V = N • Jm V := Hyp.J_mul_J
  -- eigenvalues
  have hroot : ∀ i, ev i = q + 1 ∨ ((q : ℝ) - ev i ^ 2) ^ 2 = 1 := by
    intro i
    set w := ⇑(hA.eigenvectorBasis i) with hwdef
    have hw : A *ᵥ w = ev i • w := hA.mulVec_eigenvectorBasis i
    have hw0 : w ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| hA.eigenvectorBasis.orthonormal.ne_zero i
    have h1 : (Jm V * A) *ᵥ w = ev i • (Jm V *ᵥ w) := by rw [← mulVec_mulVec, hw, mulVec_smul]
    rw [hJA, smul_mulVec] at h1
    by_cases hJw : Jm V *ᵥ w = 0
    · right
      have hPw : h.P *ᵥ w = ((q : ℝ) - ev i ^ 2) • w := by
        have : h.P = (q : ℝ) • (1 : Matrix V V ℝ) + Jm V - A * A := by rw [hsq]; abel
        rw [this, sub_mulVec, add_mulVec, ← mulVec_mulVec, hw, mulVec_smul, hw, hJw, smul_mulVec,
          one_mulVec, smul_smul, add_zero, sub_smul, sq]
      have h2 : (h.P * h.P) *ᵥ w = w := by rw [hPP, one_mulVec]
      rw [← mulVec_mulVec, hPw, mulVec_smul, hPw, smul_smul] at h2
      have h3 : ((((q : ℝ) - ev i ^ 2) * ((q : ℝ) - ev i ^ 2)) - 1) • w = 0 := by
        rw [sub_smul, h2, one_smul, sub_self]
      rcases smul_eq_zero.1 h3 with h4 | h4
      · nlinarith
      · exact absurd h4 hw0
    · left
      have h4 : ((q : ℝ) + 1 - ev i) • (Jm V *ᵥ w) = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.1 h4 with h5 | h5
      · linarith
      · exact absurd h5 hJw
  -- traces
  have hsq2 : A ^ 2 = (q : ℝ) • (1 : Matrix V V ℝ) + Jm V - h.P := by rw [sq, hsq]
  have trJ : (Jm V).trace = N := by simp [Matrix.trace, hN]
  have trP : h.P.trace = 0 := by
    simp only [Matrix.trace, diag_apply, Hyp.P, of_apply]
    exact sum_eq_zero fun v _ => by simp [(h.far_ne v).symm]
  have tr1 : ∑ i, ev i = 0 := by
    have := trace_pow hA 1
    simp only [pow_one] at this
    rw [← hev] at this
    rw [← this, hAdef, trace_adjMatrix]
  have tr2 : ∑ i, ev i ^ 2 = ((q : ℝ) + 1) * N := by
    rw [← trace_pow hA 2, hsq2, trace_sub, trace_add, trace_smul, trace_one, trJ, trP, ← hN]
    simp; ring
  have tr3 : ∑ i, ev i ^ 3 = ((q : ℝ) + 1) * N - h.m₁ := by
    rw [← trace_pow hA 3, pow_succ', hsq2, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, hAJ, trace_sub, trace_add, trace_smul, trace_smul, trJ, hAdef,
      h.trace_adj_P, trace_adjMatrix]
    simp
  have tr4 : ∑ i, ev i ^ 4 = N * ((q : ℝ) ^ 2 + 2 * q + N - 1) := by
    rw [← trace_pow hA 4, show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsq2]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hPP, hPJ, hJP, hJJ,
      trace_add, trace_sub, trace_smul, trace_one, trJ, trP, smul_eq_mul]
    rw [← hN]; ring
  have hg : ∀ i, ev i ^ 4 - 2 * q * ev i ^ 2 + ((q : ℝ) ^ 2 - 1) =
      if ev i = (q : ℝ) + 1 then N * (N - 2) else 0 := by
    intro i; split_ifs with hi
    · rw [hi, hNq]; ring
    · have := (hroot i).resolve_left hi; nlinarith [this]
  have hS1 : #(univ.filter fun i => ev i = (q : ℝ) + 1) = 1 := by
    have e : ∑ i, (ev i ^ 4 - 2 * q * ev i ^ 2 + ((q : ℝ) ^ 2 - 1)) = N * (N - 2) := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, tr4, tr2, sum_const, card_univ,
        nsmul_eq_mul, ← hN]; ring
    rw [sum_congr rfl (fun i _ => hg i), sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul] at e
    have hpos : 0 < N * (N - 2) := by rw [hNq]; nlinarith
    have := mul_right_cancel₀ hpos.ne' (e.trans (one_mul _).symm)
    exact_mod_cast this
  -- split the eigenvalues
  set S := univ.filter fun i => ev i = (q : ℝ) + 1 with hS
  set T := univ.filter fun i => ¬ ev i = (q : ℝ) + 1 with hT
  set Tm := T.filter fun i => ev i ^ 2 = (q : ℝ) - 1 with hTm
  set Tp := T.filter fun i => ¬ ev i ^ 2 = (q : ℝ) - 1 with hTp
  have hTp2 : ∀ i ∈ Tp, ev i ^ 2 = (q : ℝ) + 1 := by
    intro i hi
    simp only [hTp, hT, mem_filter, mem_univ, true_and] at hi
    have := (hroot i).resolve_left hi.1
    have h' : ((q : ℝ) - ev i ^ 2 - 1) * ((q : ℝ) - ev i ^ 2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd (by linarith) hi.2
    · linarith
  have hTm2 : ∀ i ∈ Tm, ev i ^ 2 = (q : ℝ) - 1 := by
    intro i hi; exact (mem_filter.1 hi).2
  set X := ∑ i ∈ Tm, ev i
  set Y := ∑ i ∈ Tp, ev i
  have hSsum : ∀ f : ℝ → ℝ, ∑ i ∈ S, f (ev i) = f ((q : ℝ) + 1) := by
    intro f
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), sum_const, hS1, one_smul]
  have hsplit : ∀ f : V → ℝ, ∑ i, f i = ∑ i ∈ S, f i + (∑ i ∈ Tm, f i + ∑ i ∈ Tp, f i) := by
    intro f
    rw [sum_filter_add_sum_filter_not, hS, hT, sum_filter_add_sum_filter_not]
  have e1 : (q : ℝ) + 1 + (X + Y) = 0 := by
    have := hsplit ev
    have h2 := hSsum (fun x => x)
    rw [tr1, h2] at this; linarith
  have e3 : ((q : ℝ) + 1) ^ 3 + (((q : ℝ) - 1) * X + ((q : ℝ) + 1) * Y) =
      ((q : ℝ) + 1) * N - h.m₁ := by
    have := hsplit (fun i => ev i ^ 3)
    rw [tr3, hSsum (fun x => x ^ 3)] at this
    rw [this]
    congr 2
    · rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
      rw [pow_succ, hTm2 i hi]
    · rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
      rw [pow_succ, hTp2 i hi]
  have hX : 2 * X = h.m₁ - 2 * ((q : ℝ) + 1) := by rw [hNq] at e3; nlinarith
  have hY : 2 * Y = - h.m₁ := by linarith
  obtain ⟨α, hα⟩ := sum_sq_int Tm ev ((q : ℝ) - 1) (by linarith) hTm2
  obtain ⟨β, hβ⟩ := sum_sq_int Tp ev ((q : ℝ) + 1) (by linarith) hTp2
  rcases Nat.even_or_odd q with he | ho
  · exfalso
    have hm := h.m₁_even he
    have hR : ((q : ℝ) ^ 2 + q + 2) ^ 2 = 4 * ((q : ℝ) + 1) * (β : ℝ) ^ 2 := by
      have : (2 * Y) ^ 2 = 4 * ((q : ℝ) + 1) * (β : ℝ) ^ 2 := by rw [mul_pow, hβ]; ring
      rw [hY, hm, h.card] at this; push_cast at this; linarith
    exact arith_even q h.two_le he β (by exact_mod_cast hR)
  · have hm := h.m₁_odd ho
    refine ⟨?_, hm⟩
    have hR : ((q : ℝ) + 1) ^ 2 = ((q : ℝ) - 1) * (α : ℝ) ^ 2 := by
      rw [hm] at hX; push_cast at hX
      have : X = -((q : ℝ) + 1) := by linarith
      have this' : (∑ i ∈ Tm, ev i) = -((q : ℝ) + 1) := this
      rw [← hα, this']; ring
    exact arith_odd q h.two_le ho α (by exact_mod_cast hR)

end Hyp

end ParsonsSqSucc
