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

/-! The definitions `alternatingBraidWord`, `relators` and `ofMatrix` and the statement `spherical_torsion_free` are
copied verbatim from google-deepmind/formal-conjectures (commit 44bd286c5), file
FormalConjectures/Wikipedia/ArtinTitsGroup.lean, without the `@[category]` attribute. `Monoid.IsTorsionFree` comes
from FormalConjecturesForMathlib/GroupTheory/Torsion.lean at the same commit.

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273-302.
* E. Brieskorn and K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245-271.
-/

/-- A predicate on a monoid saying that only `1` has finite order. -/
@[to_additive /-- A predicate on an additive monoid saying that only `0` has finite order. -/]
def Monoid.IsTorsionFree (G : Type*) [Monoid G] : Prop :=
  ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g

namespace ArtinTitsGroup

/-- Alternating word $a b a b \cdots$ of length $m$ on generators $a, b \in B$ inside
`FreeGroup B`. -/
def alternatingBraidWord {B : Type*} (a b : B) : ℕ → FreeGroup B
  | 0 => 1
  | m + 1 => FreeGroup.of a * alternatingBraidWord b a m

/-- Defining relators of the Artin–Tits group attached to `M : CoxeterMatrix B`, where `M i j = 0`
represents $m_{ij} = \infty$ and imposes no braid relation. -/
def relators {B : Type*} (M : CoxeterMatrix B) : Set (FreeGroup B) :=
  {r | ∃ i j : B, 2 ≤ M i j ∧
    r = alternatingBraidWord i j (M i j) * (alternatingBraidWord j i (M i j))⁻¹}

/-- The Artin–Tits group $A(M)$ presented by the braid relations of `M : CoxeterMatrix B`. -/
abbrev ofMatrix {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  PresentedGroup (relators M)

end ArtinTitsGroup

namespace ArtinSpherical

/-! ### The order of a product of two simple reflections -/

section

open Module Polynomial Polynomial.Chebyshev Real

variable {B : Type*}

/-- `cos (π / m)`, with value `1` at `m = 0`, which encodes `m = ∞`. -/
noncomputable def cc (m : ℕ) : ℝ := Real.cos (π / m)

noncomputable def root (M : CoxeterMatrix B) (i : B) : Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun j => -2 * cc (M i j))

lemma root_single (M : CoxeterMatrix B) (i j : B) :
    root M i (Finsupp.single j 1) = -2 * cc (M i j) := by simp [root]

lemma root_self (M : CoxeterMatrix B) (i : B) : root M i (Finsupp.single i 1) = 2 := by
  rw [root_single, M.diagonal]; simp [cc]

noncomputable def geo (M : CoxeterMatrix B) (i : B) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  Module.reflection (root_self M i)

lemma tval (M : CoxeterMatrix B) (i j : B) :
    root M i (Finsupp.single j 1) * root M j (Finsupp.single i 1) - 2
      = 2 * Real.cos (2 * (π / M i j)) := by
  rw [root_single, root_single, M.symmetric j i, Real.cos_two_mul]; unfold cc; ring

lemma sin_pos_of {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (π / m) := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

lemma S_add (θ : ℝ) (n : ℤ) :
    ((S ℝ n).eval (2 * Real.cos (2 * θ)) + (S ℝ (n - 1)).eval (2 * Real.cos (2 * θ))) * Real.sin θ
      = Real.sin ((2 * n + 1) * θ) := by
  by_cases hc : Real.cos θ = 0
  · have h2 : Real.cos (2 * θ) = -1 := by rw [Real.cos_two_mul, hc]; norm_num
    have key : ∀ n : ℕ, (S ℝ (n : ℤ)).eval (-2 : ℝ) = (-1) ^ n * (n + 1) ∧
        (S ℝ ((n : ℤ) - 1)).eval (-2 : ℝ) = - (-1) ^ n * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · have := S_add_one ℝ (n : ℤ)
          push_cast
          rw [this]; simp only [eval_sub, eval_mul, eval_X, ih.1, ih.2]; ring
        · push_cast; rw [show (n : ℤ) + 1 - 1 = n by ring, ih.1]; ring
    have s2 : Real.sin (2 * θ) = 0 := by rw [Real.sin_two_mul, hc]; ring
    have h3 : ∀ n : ℕ, Real.sin (2 * n * θ) = 0 ∧ Real.cos (2 * n * θ) = (-1) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have : (2 * ((n + 1 : ℕ) : ℝ) * θ) = 2 * n * θ + 2 * θ := by push_cast; ring
        rw [this, Real.sin_add, Real.cos_add, ih.1, ih.2, h2, s2]
        constructor <;> ring
    rw [h2, show (2 : ℝ) * -1 = -2 by norm_num]
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [(key k).1, (key k).2, show (2 * ((k : ℤ) : ℝ) + 1) * θ = 2 * k * θ + θ by push_cast; ring,
        Real.sin_add, (h3 k).1, (h3 k).2]; ring
    · cases k with
      | zero => simp
      | succ k =>
        have a1 : (S ℝ (-((k + 1 : ℕ) : ℤ))).eval (-2 : ℝ) = - (S ℝ ((k : ℤ) - 1)).eval (-2) := by
          have := S_neg_sub_two ℝ ((k : ℤ) - 1)
          rw [show -((k + 1 : ℕ) : ℤ) = -((k : ℤ) - 1) - 2 by push_cast; ring, this, eval_neg]
        have a2 : (S ℝ (-((k + 1 : ℕ) : ℤ) - 1)).eval (-2 : ℝ) = - (S ℝ (k : ℤ)).eval (-2) := by
          have := S_neg_sub_two ℝ (k : ℤ)
          rw [show -((k + 1 : ℕ) : ℤ) - 1 = -(k : ℤ) - 2 by push_cast; ring, this, eval_neg]
        rw [a1, a2, (key k).1, (key k).2,
          show (2 * ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1) * θ = -(2 * k * θ + θ) by push_cast; ring,
          Real.sin_neg, Real.sin_add, (h3 k).1, (h3 k).2]; ring
  · have h1 := S_two_mul_real_cos (2 * θ) n
    have h2 := S_two_mul_real_cos (2 * θ) (n - 1)
    have hs : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have : 2 * Real.cos θ * (((S ℝ n).eval (2 * Real.cos (2 * θ))
        + (S ℝ (n - 1)).eval (2 * Real.cos (2 * θ))) * Real.sin θ)
        = 2 * Real.cos θ * Real.sin ((2 * n + 1) * θ) := by
      have e1 : ((n : ℝ) + 1) * (2 * θ) = (2 * n + 1) * θ + θ := by ring
      have e2 : (((n - 1 : ℤ) : ℝ) + 1) * (2 * θ) = (2 * n + 1) * θ - θ := by push_cast; ring
      rw [e1, Real.sin_add, hs] at h1
      rw [e2, Real.sin_sub, hs] at h2
      linear_combination h1 + h2
    exact mul_left_cancel₀ (by simpa using hc) this

lemma S_even (θ : ℝ) (n : ℤ) :
    (S ℝ (n - 1)).eval (2 * Real.cos (2 * θ)) * Real.sin (2 * θ) = Real.sin (2 * n * θ) := by
  have := S_two_mul_real_cos (2 * θ) (n - 1)
  rw [this]; congr 1; push_cast; ring

lemma geo_pow (M : CoxeterMatrix B) (i j : B) : (geo M i * geo M j) ^ M i j = 1 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [M.diagonal, pow_one]
    exact LinearEquiv.ext fun v => Module.involutive_reflection (root_self M i) v
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  rcases Nat.lt_or_ge (M i j) 2 with h | h
  · have : M i j = 0 := by omega
    rw [this, pow_zero]
  have hs := sin_pos_of h
  have hm0 : (M i j : ℝ) ≠ 0 := by positivity
  have hpi : (M i j : ℝ) * (π / M i j) = π := by field_simp
  apply LinearEquiv.ext
  intro z
  have F := Module.reflection_mul_reflection_pow_apply (root_self M i) (root_self M j) (M i j) z
    _ (tval M i j).symm
  change ((Module.reflection (root_self M i) * Module.reflection (root_self M j)) ^ M i j) z = z
  rw [F]
  set θ := π / (M i j : ℝ) with hθ
  rcases Nat.even_or_odd' (M i j) with ⟨p, hp | hp⟩
  · rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · have hp1 : p = 1 := by omega
      have hM : M i j = 2 := by omega
      have r1 : root M i (Finsupp.single j 1) = 0 := by rw [root_single, hM]; simp [cc]
      have r2 : root M j (Finsupp.single i 1) = 0 := by
        rw [root_single, M.symmetric j i, hM]; simp [cc]
      have ht : (2 * Real.cos (2 * θ) : ℝ) = -2 := by
        rw [hθ, hM]; push_cast; rw [show 2 * (π / 2) = π by ring]; simp
      rw [ht, r1, r2, hM]
      norm_num [S_one, S_zero]
      module
    · have e1 : ((M i j : ℤ) - 1) / 2 = (p : ℤ) - 1 := by rw [hp]; push_cast; omega
      have e2 : ((M i j : ℤ) - 2) / 2 = (p : ℤ) - 1 := by rw [hp]; push_cast; omega
      have z0 : (S ℝ ((p : ℤ) - 1)).eval (2 * Real.cos (2 * θ)) = 0 := by
        have h2 := S_even θ p
        have : 2 * ((p : ℤ) : ℝ) * θ = π := by rw [← hpi, hp]; push_cast; ring
        rw [this, Real.sin_pi] at h2
        refine (mul_eq_zero.1 h2).resolve_right (ne_of_gt ?_)
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        have : 2 * θ = π / p := by rw [hθ, hp]; push_cast; field_simp
        rw [this]; exact sin_pos_of hp2
      rw [e1, e2, z0]; simp
  · have e1 : ((M i j : ℤ) - 1) / 2 = (p : ℤ) := by rw [hp]; push_cast; omega
    have e2 : ((M i j : ℤ) - 2) / 2 = (p : ℤ) - 1 := by rw [hp]; push_cast; omega
    have e3 : ((M i j : ℤ)) / 2 = (p : ℤ) := by rw [hp]; push_cast; omega
    have e4 : ((M i j : ℤ) - 3) / 2 = (p : ℤ) - 1 := by rw [hp]; push_cast; omega
    have z0 : (S ℝ (p : ℤ)).eval (2 * Real.cos (2 * θ))
        + (S ℝ ((p : ℤ) - 1)).eval (2 * Real.cos (2 * θ)) = 0 := by
      have h2 := S_add θ p
      have : (2 * ((p : ℤ) : ℝ) + 1) * θ = π := by rw [← hpi, hp]; push_cast; ring
      rw [this, Real.sin_pi] at h2
      exact (mul_eq_zero.1 h2).resolve_right hs.ne'
    rw [e1, e2, e3, e4, z0]; simp

variable {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The product of two different simple reflections has order exactly `M i j`. -/
theorem dvd_of_pow_eq_one {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : (cs.simple i * cs.simple j) ^ k = 1) : M i j ∣ k := by
  let φ := cs.lift ⟨geo M, geo_pow M⟩
  have h1 : (geo M i * geo M j) ^ k = 1 := by
    have := congrArg φ hk
    rw [map_pow, map_mul, map_one] at this
    rwa [show φ (cs.simple i) = geo M i from cs.lift_apply_simple _ i,
      show φ (cs.simple j) = geo M j from cs.lift_apply_simple _ j] at this
  have F := Module.reflection_mul_reflection_pow_apply_self (root_self M i) (root_self M j) k
    _ (tval M i j).symm
  have F' : Finsupp.single i (1 : ℝ) = _ := (congrArg (· (Finsupp.single i (1 : ℝ))) h1).symm.trans F
  have c1 := congrArg (fun v : B →₀ ℝ => v i) F'
  have c2 := congrArg (fun v : B →₀ ℝ => v j) F'
  simp [hij, hij.symm, root_single, M.symmetric j i] at c1 c2
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  rcases Nat.lt_or_ge (M i j) 2 with h | h
  · have h0 : M i j = 0 := by omega
    rw [h0] at c1 c2 ⊢
    simp [cc] at c1 c2
    simp only [zero_dvd_iff]; exact c2
  · have hs := sin_pos_of h
    set θ := π / (M i j : ℝ) with hθ
    have a1 := S_add θ k
    have a2 := S_even θ k
    rw [← c1, one_mul] at a1
    have a3 : Real.sin (2 * k * θ) = 0 := by
      push_cast at a2
      rw [← a2, Real.sin_two_mul]
      rcases c2 with c2 | c2
      · rw [c2]; ring
      · have : Real.cos θ = 0 := c2
        rw [this]; ring
    have a4 : Real.cos (2 * k * θ) = 1 := by
      push_cast at a1
      rw [show (2 * (k : ℝ) + 1) * θ = 2 * k * θ + θ by ring, Real.sin_add, a3] at a1
      have : Real.sin θ * (Real.cos (2 * k * θ) - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hs.ne'
      linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 a4
    have hm0 : (M i j : ℝ) ≠ 0 := by positivity
    have : (k : ℝ) = n * M i j := by
      have hp := Real.pi_ne_zero
      rw [hθ] at hn
      field_simp at hn
      linarith
    have : (k : ℤ) = n * (M i j : ℤ) := by exact_mod_cast this
    exact Int.natCast_dvd_natCast.1 ⟨n, by rw [this]; ring⟩

end

/-! ### The reflection cocycle and the weak order -/

section

open CoxeterSystem

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open Classical in
/-- One step of the reflection cocycle. -/
noncomputable def step (i : B) : Function.End (W × ZMod 2) := fun p =>
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

open Classical in
lemma step_mul_pow (i j : B) (n : ℕ) (x : W) (e : ZMod 2) :
    ((step cs i * step cs j) ^ n) (x, e) =
      ((cs.simple i * cs.simple j) ^ n * x * ((cs.simple i * cs.simple j) ^ n)⁻¹,
        e + ∑ l ∈ Finset.range (2 * n),
          if x = cs.simple j * (cs.simple i * cs.simple j) ^ l then 1 else 0) := by
  induction n with
  | zero => simp only [pow_zero, one_mul, inv_one, mul_one, mul_zero, Finset.range_zero, Finset.sum_empty, add_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change step cs i (step cs j (((step cs i * step cs j) ^ n) (x, e))) = _
    rw [ih]
    set r := cs.simple i * cs.simple j with hr
    have hj : cs.simple j * cs.simple j = 1 := cs.simple_mul_simple_self j
    have hi : cs.simple i * cs.simple i = 1 := cs.simple_mul_simple_self i
    have hc : ∀ l : ℕ, r ^ l * cs.simple j * r ^ l = cs.simple j := by
      intro l
      induction l with
      | zero => simp
      | succ l ihl =>
        calc r ^ (l + 1) * cs.simple j * r ^ (l + 1) = r * (r ^ l * cs.simple j * r ^ l) * r := by
              nth_rw 1 [pow_succ']; rw [pow_succ]; simp only [mul_assoc]
          _ = cs.simple j := by
            rw [ihl, hr, mul_assoc (cs.simple i), hj, mul_one, ← mul_assoc, hi, one_mul]
    have q1 : (r ^ n * x * (r ^ n)⁻¹ = cs.simple j) ↔ x = cs.simple j * r ^ (2 * n) := by
      rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq]
      have : (r ^ n)⁻¹ * (cs.simple j * r ^ n) = cs.simple j * r ^ (2 * n) := by
        rw [inv_mul_eq_iff_eq_mul]
        rw [two_mul, pow_add, ← mul_assoc, ← mul_assoc, hc n]
      rw [this]
    have q2 : (cs.simple j * (r ^ n * x * (r ^ n)⁻¹) * cs.simple j = cs.simple i) ↔
        x = cs.simple j * r ^ (2 * n + 1) := by
      have e0 : (cs.simple j * (r ^ n * x * (r ^ n)⁻¹) * cs.simple j = cs.simple i) ↔
          r ^ n * x * (r ^ n)⁻¹ = cs.simple j * r := by
        rw [hr]
        generalize r ^ n * x * (r ^ n)⁻¹ = X
        constructor
        · intro h
          rw [← h]
          simp only [mul_assoc, hj, mul_one]
          simp only [← mul_assoc, hj, one_mul]
        · intro h
          rw [h]
          simp only [mul_assoc, hj, mul_one]
          simp only [← mul_assoc, hj, one_mul]
      rw [e0, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq]
      have : (r ^ n)⁻¹ * (cs.simple j * r * r ^ n) = cs.simple j * r ^ (2 * n + 1) := by
        rw [inv_mul_eq_iff_eq_mul]
        have := hc n
        calc cs.simple j * r * r ^ n = (r ^ n * cs.simple j * r ^ n) * r * r ^ n := by rw [this]
          _ = _ := by rw [show 2 * n + 1 = n + 1 + n by ring, pow_add, pow_add, pow_one]; group
      rw [this]
    ext1
    · simp only [step]
      rw [pow_succ']
      have : (cs.simple j)⁻¹ = cs.simple j := cs.inv_simple j
      have : (cs.simple i)⁻¹ = cs.simple i := cs.inv_simple i
      simp only [mul_inv_rev, hr, cs.inv_simple, mul_assoc]
    · simp only [step]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        if_congr q1 rfl rfl]
      simp only [q2]
      ring

lemma step_liftable : M.IsLiftable (step cs) := by
  classical
  intro i j
  funext p
  obtain ⟨x, e⟩ := p
  rw [step_mul_pow, cs.simple_mul_simple_pow]
  change _ = (x, e)
  rw [two_mul, Finset.sum_range_add]
  simp only [pow_add, cs.simple_mul_simple_pow, one_mul, inv_one, mul_one]
  rw [CharTwo.add_self_eq_zero, add_zero]

/-- The reflection cocycle as an action of `W`. -/
noncomputable def coc : W →* Function.End (W × ZMod 2) := cs.lift ⟨step cs, step_liftable cs⟩

noncomputable def nn (w x : W) : ZMod 2 := (coc cs w (x, 0)).2

lemma coc_simple (i : B) : coc cs (cs.simple i) = step cs i :=
  cs.lift_apply_simple (step_liftable cs) i

lemma coc_apply (w x : W) (e : ZMod 2) :
    coc cs w (x, e) = (w * x * w⁻¹, e + nn cs w x) := by
  classical
  induction w using cs.simple_induction_left generalizing x e with
  | one =>
    rw [nn, map_one]
    change (x, e) = (1 * x * 1⁻¹, e + 0)
    simp
  | mul_simple_left w i ih =>
    have h : ∀ e, coc cs (cs.simple i * w) (x, e) =
        (cs.simple i * w * x * (cs.simple i * w)⁻¹,
          e + nn cs w x + if w * x * w⁻¹ = cs.simple i then 1 else 0) := by
      intro e
      rw [map_mul, coc_simple]
      change step cs i (coc cs w (x, e)) = _
      rw [ih]; simp [step, mul_assoc]
    rw [h]
    have : nn cs (cs.simple i * w) x = nn cs w x + if w * x * w⁻¹ = cs.simple i then 1 else 0 := by
      rw [nn, h]; simp
    rw [this, add_assoc]

lemma nn_mul (u v x : W) : nn cs (u * v) x = nn cs v x + nn cs u (v * x * v⁻¹) := by
  rw [nn, map_mul]
  change (coc cs u (coc cs v (x, 0))).2 = _
  rw [coc_apply, coc_apply]; simp

lemma nn_one (x : W) : nn cs 1 x = 0 := by rw [nn, map_one]; rfl

open Classical in
lemma nn_simple (i : B) (x : W) : nn cs (cs.simple i) x = if x = cs.simple i then 1 else 0 := by
  rw [nn, coc_simple]; simp [step]

open Classical in
lemma nn_word (ω : List B) (x : W) :
    nn cs (cs.wordProd ω) x = ((cs.rightInvSeq ω).count x : ZMod 2) := by
  induction ω with
  | nil => simp [nn_one]
  | cons i ω ih =>
    rw [cs.wordProd_cons, nn_mul, ih, nn_simple, CoxeterSystem.rightInvSeq, List.count_cons]
    have : (cs.wordProd ω * x * (cs.wordProd ω)⁻¹ = cs.simple i) ↔
        ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω == x) = true := by
      rw [beq_iff_eq, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, mul_assoc, eq_comm]
    rw [if_congr this rfl rfl]; push_cast; rfl

lemma nn_refl {t : W} (ht : cs.IsReflection t) : nn cs t t = 1 := by
  obtain ⟨g, i, rfl⟩ := ht
  have h1 : nn cs (g * g⁻¹) (g * cs.simple i * g⁻¹) = 0 := by rw [mul_inv_cancel, nn_one]
  rw [nn_mul] at h1
  rw [nn_mul, nn_mul]
  have e1 : g⁻¹ * (g * cs.simple i * g⁻¹) * g⁻¹⁻¹ = cs.simple i := by group
  rw [e1] at h1 ⊢
  have e2 : cs.simple i * cs.simple i * (cs.simple i)⁻¹ = cs.simple i := by group
  rw [e2, nn_simple, ite_eq_left rfl]
  linear_combination h1

lemma nn_reflection {w x : W} (h : nn cs w x ≠ 0) : cs.IsReflection x := by
  classical
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  rw [nn_word] at h
  exact cs.isReflection_of_mem_rightInvSeq ω
    (List.count_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; rfl)))

lemma zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma nn_iff {w t : W} (ht : cs.IsReflection t) :
    nn cs w t = 1 ↔ cs.length (w * t) < cs.length w := by
  classical
  have key : ∀ w, nn cs w t = 1 → cs.length (w * t) < cs.length w := by
    intro w h
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    rw [nn_word] at h
    have hm : t ∈ cs.rightInvSeq ω :=
      List.count_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; simp at h)
    exact (cs.isRightInversion_of_mem_rightInvSeq hω hm).2
  refine ⟨key w, fun h => ?_⟩
  by_contra h0
  have h0 := (zmod2 (nn cs w t)).resolve_right h0
  have := key (w * t) (by
    rw [nn_mul, nn_refl cs ht, mul_inv_cancel_right, h0, add_zero])
  rw [mul_assoc, ht.mul_self, mul_one] at this
  omega

/-- Left inversions. -/
def N (w : W) : Set W := {t | nn cs w⁻¹ t = 1}

lemma mem_N {w t : W} : t ∈ N cs w ↔ nn cs w⁻¹ t = 1 := Iff.rfl

lemma N_reflection {w t : W} (h : t ∈ N cs w) : cs.IsReflection t :=
  nn_reflection cs (w := w⁻¹) (by rw [mem_N] at h; rw [h]; decide)

lemma mem_N_iff {w t : W} (ht : cs.IsReflection t) :
    t ∈ N cs w ↔ cs.length (t * w) < cs.length w := by
  rw [mem_N, nn_iff cs ht, ← cs.length_inv w, ← cs.length_inv (t * w), mul_inv_rev, ht.inv]

lemma mem_N_mul {u v t : W} :
    t ∈ N cs (u * v) ↔ (t ∈ N cs u ∧ u⁻¹ * t * u ∉ N cs v) ∨ (t ∉ N cs u ∧ u⁻¹ * t * u ∈ N cs v) := by
  simp only [mem_N, mul_inv_rev, nn_mul, inv_inv]
  generalize nn cs u⁻¹ t = a
  generalize nn cs v⁻¹ (u⁻¹ * t * u) = b
  revert a b; decide

lemma N_word {ω : List B} (hω : cs.IsReduced ω) : N cs (cs.wordProd ω) = {t | t ∈ cs.leftInvSeq ω} := by
  classical
  ext t
  rw [mem_N, ← cs.wordProd_reverse, nn_word, cs.rightInvSeq_reverse, List.count_reverse]
  by_cases h : t ∈ cs.leftInvSeq ω
  · rw [List.count_eq_one_of_mem hω.nodup_leftInvSeq h]; simpa using h
  · rw [List.count_eq_zero_of_not_mem h]; simpa using h

lemma N_finite (w : W) : (N cs w).Finite := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [N_word cs hω]; exact List.finite_toSet _

lemma N_ncard (w : W) : (N cs w).ncard = cs.length w := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [N_word cs hω, hω.eq, ← cs.length_leftInvSeq ω, ← List.toFinset_card_of_nodup hω.nodup_leftInvSeq,
    ← Set.ncard_coe_finset]
  congr 1; ext; simp

/-- Weak order: `u` is a prefix of `w`. -/
def Le (u w : W) : Prop := cs.length u + cs.length (u⁻¹ * w) = cs.length w

theorem le_iff {u w : W} : Le cs u w ↔ N cs u ⊆ N cs w := by
  classical
  let f : W → W := fun t => u * t * u⁻¹
  have hf : Function.Injective f := fun a b h => by simpa [f] using h
  have hB : (f '' N cs (u⁻¹ * w)).ncard = cs.length (u⁻¹ * w) := by
    rw [Set.ncard_image_of_injective _ hf, N_ncard]
  have hmem : ∀ t, t ∈ f '' N cs (u⁻¹ * w) ↔ u⁻¹ * t * u ∈ N cs (u⁻¹ * w) := by
    intro t
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [f, mul_assoc] using hx
    · intro h; exact ⟨_, h, by simp [f, mul_assoc]⟩
  have hw : ∀ t, t ∈ N cs w ↔ (t ∈ N cs u ∧ t ∉ f '' N cs (u⁻¹ * w)) ∨
      (t ∉ N cs u ∧ t ∈ f '' N cs (u⁻¹ * w)) := by
    intro t
    rw [hmem]
    have := mem_N_mul cs (u := u) (v := u⁻¹ * w) (t := t)
    rwa [mul_inv_cancel_left] at this
  have fu := N_finite cs u
  have fB : (f '' N cs (u⁻¹ * w)).Finite := (N_finite cs _).image f
  rw [Le, ← N_ncard cs u, ← hB, ← N_ncard cs w]
  constructor
  · intro h
    have hsub : N cs w ⊆ N cs u ∪ f '' N cs (u⁻¹ * w) := by
      intro t ht; rcases (hw t).1 ht with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    have h1 := Set.ncard_union_le (N cs u) (f '' N cs (u⁻¹ * w))
    have h2 := Set.eq_of_subset_of_ncard_le hsub (by omega) (fu.union fB)
    rw [h2]; exact Set.subset_union_left
  · intro h
    have hd : Disjoint (N cs u) (f '' N cs (u⁻¹ * w)) := by
      rw [Set.disjoint_left]; intro t h1 h2
      rcases (hw t).1 (h h1) with h' | h'
      · exact h'.2 h2
      · exact h'.1 h1
    rw [← Set.ncard_union_eq hd fu fB]
    congr 1; ext t
    rw [hw, Set.mem_union]
    have : t ∈ N cs u → t ∉ f '' N cs (u⁻¹ * w) := fun a b => Set.disjoint_left.1 hd a b
    tauto

lemma le_refl' (u : W) : Le cs u u := by simp [Le]
lemma one_le' (u : W) : Le cs 1 u := by simp [Le]
lemma le_trans' {u v w : W} (h1 : Le cs u v) (h2 : Le cs v w) : Le cs u w :=
  (le_iff cs).2 (((le_iff cs).1 h1).trans ((le_iff cs).1 h2))
lemma le_length {u v : W} (h : Le cs u v) : cs.length u ≤ cs.length v := by
  unfold Le at h; omega
lemma eq_of_le_of_length {u v : W} (h : Le cs u v) (hl : cs.length v ≤ cs.length u) : u = v := by
  unfold Le at h
  have : cs.length (u⁻¹ * v) = 0 := by omega
  rw [cs.length_eq_zero_iff, inv_mul_eq_one] at this
  exact this

lemma le_mul_iff {u v : W} : Le cs u (u * v) ↔ cs.length (u * v) = cs.length u + cs.length v := by
  rw [Le, inv_mul_cancel_left, eq_comm]

lemma le_shift {u v w : W} (h1 : Le cs u (u * v)) (h2 : Le cs (u * v) w) : Le cs v (u⁻¹ * w) := by
  unfold Le at *
  have a := cs.length_mul_le v (v⁻¹ * (u⁻¹ * w))
  have b := cs.length_mul_le u (u⁻¹ * w)
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] at *
  omega

lemma le_unshift {u v w : W} (h1 : Le cs u w) (h2 : Le cs v (u⁻¹ * w)) :
    Le cs u (u * v) ∧ Le cs (u * v) w := by
  unfold Le at *
  have a := cs.length_mul_le (u * v) (v⁻¹ * (u⁻¹ * w))
  have b := cs.length_mul_le u v
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] at *
  omega

lemma simple_mem_N {i : B} {w : W} : cs.simple i ∈ N cs w ↔ Le cs (cs.simple i) w := by
  rw [mem_N_iff cs (cs.isReflection_simple i), Le, cs.length_simple, cs.inv_simple]
  rcases cs.length_simple_mul w i with h | h <;> omega

end

/-! ### Joins and meets in the weak order, and Matsumoto's theorem -/

section

open CoxeterSystem

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The alternating word `i j i ⋯` of length `n`, starting with `i`. -/
def altw (i j : B) : ℕ → List B
  | 0 => []
  | n + 1 => i :: altw j i n

@[simp] lemma altw_length (i j : B) (n : ℕ) : (altw i j n).length = n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp [altw, ih]

lemma altw_eq (i j : B) (n : ℕ) :
    altw i j n = if Even n then alternatingWord i j n else alternatingWord j i n := by
  induction n generalizing i j with
  | zero => simp [altw, alternatingWord]
  | succ n ih =>
    rw [altw, ih j i]
    by_cases h : Even n
    · simp [h, alternatingWord_succ', Nat.even_add_one]
    · simp [h, alternatingWord_succ', Nat.even_add_one]

lemma altw_braid (i j : B) : cs.wordProd (altw i j (M i j)) = cs.wordProd (altw j i (M i j)) := by
  have h := cs.wordProd_braidWord_eq i j
  unfold braidWord at h
  rw [M.symmetric j i] at h
  rw [altw_eq, altw_eq]
  split_ifs
  · exact h
  · exact h.symm

lemma altw_not_reduced {i j : B} (h0 : M i j ≠ 0) {n : ℕ} (hn : M i j < n) :
    ¬ cs.IsReduced (altw i j n) := by
  rw [altw_eq]
  split_ifs
  · exact cs.not_isReduced_alternatingWord i j h0 hn
  · exact cs.not_isReduced_alternatingWord j i (by rwa [M.symmetric j i]) (by rwa [M.symmetric j i])

lemma altw_pow (i j : B) (n : ℕ) :
    cs.wordProd (altw i j n) = (cs.simple i * cs.simple j) ^ n * cs.wordProd (altw j i n) := by
  induction n generalizing i j with
  | zero => simp [altw]
  | succ n ih =>
    have h : ∀ n : ℕ, cs.simple i * (cs.simple j * cs.simple i) ^ n
        = (cs.simple i * cs.simple j) ^ n * cs.simple i := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', mul_assoc _ _ (cs.simple i), ← ih]; simp only [mul_assoc]
    rw [altw, altw, cs.wordProd_cons, cs.wordProd_cons, ih j i, ← mul_assoc, h, pow_succ]
    simp only [mul_assoc]
    rw [cs.simple_mul_simple_cancel_left]

/-- Elements that are products of `s_i` and `s_j`. -/
def Dih (i j : B) (g : W) : Prop := ∃ ω : List B, (∀ k ∈ ω, k = i ∨ k = j) ∧ cs.wordProd ω = g

variable {cs} in
lemma Dih.mul {i j : B} {g h : W} (hg : Dih cs i j g) (hh : Dih cs i j h) : Dih cs i j (g * h) := by
  obtain ⟨a, ha, rfl⟩ := hg
  obtain ⟨b, hb, rfl⟩ := hh
  exact ⟨a ++ b, fun k hk => (List.mem_append.1 hk).elim (ha k) (hb k), cs.wordProd_append _ _⟩

variable {cs} in
lemma Dih.inv {i j : B} {g : W} (hg : Dih cs i j g) : Dih cs i j g⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := hg
  exact ⟨a.reverse, fun k hk => ha k (List.mem_reverse.1 hk), cs.wordProd_reverse _⟩

lemma dih_left (i j : B) : Dih cs i j (cs.simple i) := ⟨[i], by simp, by simp⟩
lemma dih_right (i j : B) : Dih cs i j (cs.simple j) := ⟨[j], by simp, by simp⟩
lemma dih_one (i j : B) : Dih cs i j 1 := ⟨[], by simp, by simp⟩

/-- Deletion inside the dihedral subgroup. -/
lemma Dih.reduced {i j : B} {g : W} (hg : Dih cs i j g) :
    ∃ ω : List B, (∀ k ∈ ω, k = i ∨ k = j) ∧ cs.wordProd ω = g ∧ cs.IsReduced ω := by
  obtain ⟨ω, hω, rfl⟩ := hg
  induction ω with
  | nil => exact ⟨[], by simp, rfl, by simp [CoxeterSystem.IsReduced]⟩
  | cons k ω ih =>
    obtain ⟨ρ, h1, h2, h3⟩ := ih fun l hl => hω l (List.mem_cons_of_mem _ hl)
    have hk := hω k List.mem_cons_self
    by_cases hr : cs.IsReduced (k :: ρ)
    · exact ⟨k :: ρ, by simpa [hk] using h1, by rw [cs.wordProd_cons, cs.wordProd_cons, h2], hr⟩
    · have hl : cs.length (cs.simple k * cs.wordProd ρ) + 1 = cs.length (cs.wordProd ρ) := by
        rcases cs.length_simple_mul (cs.wordProd ρ) k with h | h
        · exact absurd (by rw [CoxeterSystem.IsReduced, cs.wordProd_cons, h, h3.eq, List.length_cons]) hr
        · exact h
      have hm : cs.simple k ∈ N cs (cs.wordProd ρ) :=
        (mem_N_iff cs (cs.isReflection_simple k)).2 (by omega)
      rw [N_word cs h3] at hm
      obtain ⟨n, hn, he⟩ := List.getElem_of_mem hm
      have hn' : n < ρ.length := by simpa using hn
      have := cs.getD_leftInvSeq_mul_wordProd ρ n
      rw [List.getD_eq_getElem _ _ hn, he] at this
      refine ⟨ρ.eraseIdx n, fun l hl => h1 l (List.mem_of_mem_eraseIdx hl), ?_, ?_⟩
      · rw [← this, cs.wordProd_cons, h2]
      · rw [CoxeterSystem.IsReduced, ← this, List.length_eraseIdx_of_lt hn', ← h3.eq]; omega

lemma reduced_tail {k : B} {ω : List B} (h : cs.IsReduced (k :: ω)) : cs.IsReduced ω := by
  simpa using h.drop 1

lemma reduced_cons_mem {k : B} {ω : List B} (h : cs.IsReduced (k :: ω)) :
    cs.simple k ∈ N cs (cs.wordProd (k :: ω)) := by
  rw [N_word cs h]; simp [leftInvSeq]

lemma reduced_cons_of_le {k : B} {ω : List B} {w : W} (hw : cs.simple k ∈ N cs w)
    (hω : cs.IsReduced ω) (he : cs.wordProd ω = cs.simple k * w) :
    cs.wordProd (k :: ω) = w ∧ cs.IsReduced (k :: ω) := by
  have h1 : cs.wordProd (k :: ω) = w := by
    rw [cs.wordProd_cons, he, cs.simple_mul_simple_cancel_left]
  refine ⟨h1, ?_⟩
  have := (mem_N_iff cs (cs.isReflection_simple k)).1 hw
  have h2 := cs.length_simple_mul w k
  rw [CoxeterSystem.IsReduced, h1, List.length_cons, ← hω.eq, he]; omega

lemma alternating_of_reduced {i j : B} {ω : List B} (h1 : ∀ k ∈ ω, k = i ∨ k = j)
    (h2 : cs.IsReduced (i :: ω)) : i :: ω = altw i j (ω.length + 1) := by
  induction ω generalizing i j with
  | nil => rfl
  | cons k ω ih =>
    rcases h1 k List.mem_cons_self with rfl | rfl
    · exfalso
      have h3 : cs.length (cs.wordProd (k :: k :: ω)) = _ := h2
      rw [cs.wordProd_cons, cs.wordProd_cons, cs.simple_mul_simple_cancel_left] at h3
      have := cs.length_wordProd_le ω
      simp at h3; omega
    · rw [altw]
      congr 1
      exact ih (fun l hl => (h1 l (List.mem_cons_of_mem _ hl)).symm) (reduced_tail cs h2)

lemma dih_alt {i j : B} {a : W} (ha : Dih cs i j a) (hi : cs.simple i ∈ N cs a) :
    a = cs.wordProd (altw i j (cs.length a)) ∧ cs.length a ≠ 0 := by
  obtain ⟨ω, h1, h2, h3⟩ := ((dih_left cs i j).mul ha).reduced
  obtain ⟨h4, h5⟩ := reduced_cons_of_le cs hi h3 h2
  have h6 := alternating_of_reduced cs h1 h5
  have h7 : cs.length a = ω.length + 1 := by rw [← h4, h5.eq]; rfl
  rw [h7, ← h6, h4]; simp

lemma dih_descent {i j : B} {g : W} (hg : Dih cs i j g) (h1 : cs.simple i ∉ N cs g)
    (h2 : cs.simple j ∉ N cs g) : g = 1 := by
  obtain ⟨ω, a, rfl, c⟩ := hg.reduced
  cases ω with
  | nil => rfl
  | cons k ω =>
    have := reduced_cons_mem cs c
    rcases a k List.mem_cons_self with rfl | rfl
    · exact absurd this h1
    · exact absurd this h2

/-- If neither `s_i` nor `s_j` is a left descent of `y`, no reflection of the dihedral subgroup is a
left inversion of `y`. -/
lemma dih_not_mem {i j : B} {y : W} (h1 : cs.simple i ∉ N cs y) (h2 : cs.simple j ∉ N cs y)
    {r : W} (hr : Dih cs i j r) : r ∉ N cs y := by
  classical
  have hex : ∃ n, ∃ g, Dih cs i j g ∧ cs.length (g * y) = n := ⟨_, 1, dih_one cs i j, rfl⟩
  obtain ⟨g, hg, hl⟩ := Nat.find_spec hex
  have hmin : ∀ h, Dih cs i j h → cs.length (g * y) ≤ cs.length (h * y) := fun h hh => by
    rw [hl]; exact Nat.find_min' hex ⟨h, hh, rfl⟩
  have key : ∀ r, Dih cs i j r → r ∉ N cs (g * y) := by
    intro r hr hm
    have a := (mem_N_iff cs (N_reflection cs hm)).1 hm
    have b := hmin (r * g) (hr.mul hg)
    rw [mul_assoc] at b; omega
  have h3 : ∀ r, Dih cs i j r → (r ∈ N cs y ↔ r ∈ N cs g⁻¹) := by
    intro r hr
    have a := mem_N_mul cs (u := g⁻¹) (v := g * y) (t := r)
    rw [inv_mul_cancel_left] at a
    have b := key _ ((hg.inv.inv.mul hr).mul hg.inv)
    tauto
  have h4 : g⁻¹ = 1 := dih_descent cs hg.inv (fun h => h1 ((h3 _ (dih_left cs i j)).2 h))
    (fun h => h2 ((h3 _ (dih_right cs i j)).2 h))
  rw [h3 r hr, h4]
  simp [mem_N, nn_one]

/-- If `s_i` and `s_j` are both prefixes of `z`, so is the longest element of their dihedral
subgroup. -/
theorem dihedral {i j : B} (hij : i ≠ j) {z : W} (hi : cs.simple i ∈ N cs z)
    (hj : cs.simple j ∈ N cs z) :
    M i j ≠ 0 ∧ cs.IsReduced (altw i j (M i j)) ∧ Le cs (cs.wordProd (altw i j (M i j))) z := by
  classical
  let P : ℕ → Prop := fun n => ∃ a, Dih cs i j a ∧ Le cs a z ∧ cs.length a = n
  have hP0 : P 0 := ⟨1, dih_one cs i j, one_le' cs z, by simp⟩
  have hb : ∀ n, P n → n ≤ cs.length z := by rintro n ⟨a, -, h, rfl⟩; exact le_length cs h
  obtain ⟨a, ha, haz, hal⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (cs.length z)) hP0
  have hmax : ∀ b, Dih cs i j b → Le cs b z → cs.length b ≤ cs.length a := fun b h1 h2 => by
    rw [hal]; exact Nat.le_findGreatest (le_length cs h2) ⟨b, h1, h2, rfl⟩
  have key : ∀ k, Dih cs i j (cs.simple k) → cs.simple k ∉ N cs (a⁻¹ * z) := by
    intro k hk hm
    obtain ⟨h1, h2⟩ := le_unshift cs haz ((simple_mem_N cs).1 hm)
    have h3 := hmax _ (ha.mul hk) h2
    rw [le_mul_iff, cs.length_simple] at h1
    omega
  have h1 := key i (dih_left cs i j)
  have h2 := key j (dih_right cs i j)
  have h3 : ∀ k, Dih cs i j (cs.simple k) → cs.simple k ∈ N cs z → cs.simple k ∈ N cs a := by
    intro k hk hm
    have h := mem_N_mul cs (u := a) (v := a⁻¹ * z) (t := cs.simple k)
    rw [mul_inv_cancel_left] at h
    have := dih_not_mem cs h1 h2 ((ha.inv.mul hk).mul ha)
    tauto
  have ai := dih_alt cs ha (h3 i (dih_left cs i j) hi)
  have ha' : Dih cs j i a := by
    obtain ⟨ω, x, y⟩ := ha; exact ⟨ω, fun k hk => (x k hk).symm, y⟩
  have aj := dih_alt cs ha' (h3 j (dih_right cs i j) hj)
  have hp := altw_pow cs i j (cs.length a)
  rw [← ai.1, ← aj.1] at hp
  have hd := dvd_of_pow_eq_one cs hij (mul_eq_right.1 hp.symm)
  have h0 : M i j ≠ 0 := fun h => ai.2 (by rwa [h, zero_dvd_iff] at hd)
  have hred : cs.IsReduced (altw i j (cs.length a)) := by rw [CoxeterSystem.IsReduced, ← ai.1, altw_length]
  have hle : cs.length a ≤ M i j := by
    by_contra h; exact altw_not_reduced cs h0 (by omega) hred
  have he : cs.length a = M i j :=
    le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero ai.2) hd)
  rw [he] at ai hred
  exact ⟨h0, hred, by rw [← ai.1]; exact haz⟩

/-- Conditional joins in the weak order. -/
theorem exists_join {z u v : W} (hu : Le cs u z) (hv : Le cs v z) :
    ∃ j, Le cs u j ∧ Le cs v j ∧ ∀ y, Le cs u y → Le cs v y → Le cs j y := by
  induction hn : cs.length z using Nat.strong_induction_on generalizing z u v with
  | _ n ih =>
  -- joins of elements that share a first letter
  have same : ∀ (i : B) {u v : W}, Le cs u z → Le cs v z → Le cs (cs.simple i) u →
      Le cs (cs.simple i) v → ∃ j, Le cs u j ∧ Le cs v j ∧ ∀ y, Le cs u y → Le cs v y → Le cs j y := by
    intro i u v hu hv iu iv
    have sh : ∀ {x y : W}, Le cs (cs.simple i) x → Le cs x y →
        Le cs ((cs.simple i)⁻¹ * x) ((cs.simple i)⁻¹ * y) := by
      intro x y h1 h2
      apply le_shift cs <;> rwa [mul_inv_cancel_left]
    have hz := le_trans' cs iu hu
    have hlt : cs.length ((cs.simple i)⁻¹ * z) < n := by
      unfold Le at hz; rw [cs.length_simple] at hz; omega
    obtain ⟨j, h1, h2, h3⟩ := ih _ hlt (sh iu hu) (sh iv hv) rfl
    have up : ∀ {x y : W}, Le cs (cs.simple i) x → Le cs (cs.simple i) y →
        Le cs ((cs.simple i)⁻¹ * x) ((cs.simple i)⁻¹ * y) → Le cs x y := by
      intro x y _ h1 h2
      have := (le_unshift cs h1 h2).2
      rwa [mul_inv_cancel_left] at this
    have hjz := h3 _ (sh iu hu) (sh iv hv)
    have hj := (le_unshift cs hz hjz).1
    refine ⟨cs.simple i * j, up iu hj (by rwa [inv_mul_cancel_left]),
      up iv hj (by rwa [inv_mul_cancel_left]), fun y h4 h5 => ?_⟩
    have iy := le_trans' cs iu h4
    exact up hj iy (by rw [inv_mul_cancel_left]; exact h3 _ (sh iu h4) (sh iv h5))
  by_cases hu1 : u = 1
  · exact ⟨v, by rw [hu1]; exact one_le' cs v, le_refl' cs v, fun y _ h => h⟩
  by_cases hv1 : v = 1
  · exact ⟨u, le_refl' cs u, by rw [hv1]; exact one_le' cs u, fun y h _ => h⟩
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hu1
  obtain ⟨k, hk⟩ := cs.exists_leftDescent_of_ne_one hv1
  have iu : Le cs (cs.simple i) u :=
    (simple_mem_N cs).1 ((mem_N_iff cs (cs.isReflection_simple i)).2 hi)
  have kv : Le cs (cs.simple k) v :=
    (simple_mem_N cs).1 ((mem_N_iff cs (cs.isReflection_simple k)).2 hk)
  by_cases hik : i = k
  · subst hik; exact same i hu hv iu kv
  have dd : ∀ y, Le cs (cs.simple i) y → Le cs (cs.simple k) y →
      Le cs (cs.wordProd (altw i k (M i k))) y := fun y h1 h2 =>
    (dihedral cs hik ((simple_mem_N cs).2 h1) ((simple_mem_N cs).2 h2)).2.2
  obtain ⟨h0, hr, hd⟩ := dihedral cs hik ((simple_mem_N cs).2 (le_trans' cs iu hu))
    ((simple_mem_N cs).2 (le_trans' cs kv hv))
  have hr' : cs.IsReduced (altw k i (M i k)) := by
    have h := hr.eq
    rw [altw_length] at h
    rw [CoxeterSystem.IsReduced, ← altw_braid, altw_length, h]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have di : Le cs (cs.simple i) (cs.wordProd (altw i k (M i k))) := by
    rw [← simple_mem_N]; rw [hm] at hr ⊢; exact reduced_cons_mem cs hr
  have dk : Le cs (cs.simple k) (cs.wordProd (altw i k (M i k))) := by
    rw [← simple_mem_N, altw_braid]; rw [hm] at hr' ⊢; exact reduced_cons_mem cs hr'
  obtain ⟨j1, a1, a2, a3⟩ := same i hu hd iu di
  obtain ⟨j, b1, b2, b3⟩ := same k (a3 z hu hd) hv (le_trans' cs dk a2) kv
  refine ⟨j, le_trans' cs a1 b1, b2, fun y h1 h2 => b3 y (a3 y h1 ?_) h2⟩
  exact dd y (le_trans' cs iu h1) (le_trans' cs kv h2)

/-- Meets in the weak order. -/
theorem exists_meet (u v : W) :
    ∃ m, Le cs m u ∧ Le cs m v ∧ ∀ d, Le cs d u → Le cs d v → Le cs d m := by
  classical
  let P : ℕ → Prop := fun n => ∃ a, Le cs a u ∧ Le cs a v ∧ cs.length a = n
  have hP0 : P 0 := ⟨1, one_le' cs u, one_le' cs v, by simp⟩
  obtain ⟨m, h1, h2, h3⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (cs.length u)) hP0
  refine ⟨m, h1, h2, fun d h4 h5 => ?_⟩
  obtain ⟨j, a, b, c⟩ := exists_join cs h1 h4
  have hj : cs.length j ≤ cs.length m := by
    rw [h3]; exact Nat.le_findGreatest (le_length cs (c u h1 h4)) ⟨j, c u h1 h4, c v h2 h5, rfl⟩
  rwa [eq_of_le_of_length cs a hj]

/-- The longest element of a finite Coxeter group is above everything in the weak order. -/
theorem exists_longest [Finite W] : ∃ w₀ : W, ∀ w, Le cs w w₀ := by
  obtain ⟨w₀, h⟩ := Finite.exists_max cs.length
  refine ⟨w₀, fun w => (le_iff cs).2 fun t ht => ?_⟩
  have hr := N_reflection cs ht
  rw [mem_N_iff cs hr]
  have h1 := h (t * w₀)
  have h2 := hr.length_mul_right_ne w₀
  omega

/-- Matsumoto's theorem: a map to a monoid that respects the braid relations takes the same value on
two reduced words of the same element. -/
theorem matsumoto {G : Type*} [Monoid G] (f : B → G)
    (hf : ∀ i j, i ≠ j → M i j ≠ 0 →
      ((altw i j (M i j)).map f).prod = ((altw j i (M i j)).map f).prod)
    {ω ρ : List B} (hω : cs.IsReduced ω) (hρ : cs.IsReduced ρ)
    (h : cs.wordProd ω = cs.wordProd ρ) : (ω.map f).prod = (ρ.map f).prod := by
  induction hn : ω.length using Nat.strong_induction_on generalizing ω ρ with
  | _ n ih =>
  have hl : ω.length = ρ.length := by rw [← hω.eq, ← hρ.eq, h]
  match ω, ρ, hl with
  | [], [], _ => rfl
  | i :: ω, k :: ρ, hl =>
    simp only [List.length_cons, add_left_inj] at hl hn
    -- two reduced words with the same first letter
    have same : ∀ (i : B) (a b : List B), a.length < n → cs.IsReduced (i :: a) →
        cs.IsReduced (i :: b) → cs.wordProd (i :: a) = cs.wordProd (i :: b) →
        ((i :: a).map f).prod = ((i :: b).map f).prod := by
      intro i a b ha h1 h2 h3
      rw [cs.wordProd_cons, cs.wordProd_cons] at h3
      simp only [List.map_cons, List.prod_cons]
      rw [ih _ ha (reduced_tail cs h1) (reduced_tail cs h2) (mul_left_cancel h3) rfl]
    by_cases hik : i = k
    · subst hik; exact same i ω ρ (by omega) hω hρ h
    obtain ⟨h0, hr, hd⟩ := dihedral cs hik (reduced_cons_mem cs hω)
      (by rw [h]; exact reduced_cons_mem cs hρ)
    obtain ⟨τ, ht1, ht2⟩ := cs.exists_isReduced
      ((cs.wordProd (altw i k (M i k)))⁻¹ * cs.wordProd (i :: ω))
    have e1 : cs.wordProd (altw i k (M i k) ++ τ) = cs.wordProd (i :: ω) := by
      rw [cs.wordProd_append, ← ht2, mul_inv_cancel_left]
    have e2 : cs.wordProd (altw k i (M i k) ++ τ) = cs.wordProd (i :: ω) := by
      rw [cs.wordProd_append, ← altw_braid, ← cs.wordProd_append, e1]
    have l1 : (altw i k (M i k) ++ τ).length = cs.length (cs.wordProd (i :: ω)) := by
      unfold Le at hd
      rw [hr.eq, ht2, ht1.eq, altw_length] at hd
      rw [List.length_append, altw_length, hd]
    have r1 : cs.IsReduced (altw i k (M i k) ++ τ) := by rw [CoxeterSystem.IsReduced, e1, l1]
    have r2 : cs.IsReduced (altw k i (M i k) ++ τ) := by
      rw [CoxeterSystem.IsReduced, e2, ← l1]; simp
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have x1 : ((i :: ω).map f).prod = ((altw i k (M i k) ++ τ).map f).prod := by
      rw [hm] at r1 e1 ⊢
      exact same i ω _ (by omega) hω r1 e1.symm
    have x2 : ((k :: ρ).map f).prod = ((altw k i (M i k) ++ τ).map f).prod := by
      rw [hm] at r2 e2 ⊢
      exact same k ρ _ (by omega) hρ r2 (h.symm.trans e2.symm)
    rw [x1, x2, List.map_append, List.map_append, List.prod_append, List.prod_append,
      hf i k hik h0]

end

/-! ### The Artin monoid -/

section

open CoxeterSystem

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The braid relations, as a relation on the free monoid. -/
def brel (M : CoxeterMatrix B) (a b : FreeMonoid B) : Prop :=
  ∃ i j, 2 ≤ M i j ∧ a = FreeMonoid.ofList (altw i j (M i j)) ∧
    b = FreeMonoid.ofList (altw j i (M i j))

/-- The Artin monoid. -/
abbrev AM (M : CoxeterMatrix B) := PresentedMonoid (brel M)

/-- The generators of the Artin monoid. -/
def gen (M : CoxeterMatrix B) (i : B) : AM M := PresentedMonoid.of (brel M) i

lemma mk_ofList (ω : List B) :
    PresentedMonoid.mk (brel M) (FreeMonoid.ofList ω) = (ω.map (gen M)).prod := by
  induction ω with
  | nil => rfl
  | cons i ω ih =>
    rw [FreeMonoid.ofList_cons, map_mul, ih, List.map_cons, List.prod_cons]; rfl

lemma gen_braid (i j : B) (hij : i ≠ j) (h0 : M i j ≠ 0) :
    ((altw i j (M i j)).map (gen M)).prod = ((altw j i (M i j)).map (gen M)).prod := by
  rw [← mk_ofList, ← mk_ofList]
  have := M.off_diagonal i j hij
  exact PresentedMonoid.mk_eq_mk_of_rel ⟨i, j, by omega, rfl, rfl⟩

theorem AM.induction {P : AM M → Prop} (one : P 1) (mul : ∀ i x, P x → P (gen M i * x))
    (x : AM M) : P x := by
  induction x using PresentedMonoid.inductionOn with
  | _ a =>
    induction a using FreeMonoid.recOn with
    | ofList ω =>
      induction ω with
      | nil => exact one
      | cons i ω ih => exact mul i _ ih

/-- Extension of a map that respects the braid relations. -/
def AM.lift {G : Type*} [Monoid G] (f : B → G)
    (hf : ∀ i j, 2 ≤ M i j →
      ((altw i j (M i j)).map f).prod = ((altw j i (M i j)).map f).prod) : AM M →* G :=
  PresentedMonoid.lift f (by
    rintro _ _ ⟨i, j, h, rfl, rfl⟩
    rw [FreeMonoid.lift_ofList, FreeMonoid.lift_ofList]; exact hf i j h)

lemma AM.lift_gen {G : Type*} [Monoid G] (f : B → G) (hf) (i : B) :
    AM.lift (M := M) f hf (gen M i) = f i := rfl

/-- The length on the Artin monoid. -/
noncomputable def len (M : CoxeterMatrix B) : AM M →* Multiplicative ℕ :=
  AM.lift (fun _ => Multiplicative.ofAdd 1) (by intro i j _; simp)

lemma len_gen_mul (i : B) (x : AM M) :
    (len M (gen M i * x)).toAdd = 1 + (len M x).toAdd := by
  rw [map_mul, toAdd_mul]; rfl

lemma eq_one_of_len {x : AM M} (h : (len M x).toAdd = 0) : x = 1 := by
  induction x using AM.induction with
  | one => rfl
  | mul i x _ => rw [len_gen_mul] at h; omega

lemma len_dvd {x y : AM M} (h : x ∣ y) : (len M x).toAdd ≤ (len M y).toAdd := by
  obtain ⟨c, rfl⟩ := h; rw [map_mul, toAdd_mul]; omega

/-- Matsumoto's section from the Coxeter group to the Artin monoid. -/
noncomputable def sec (w : W) : AM M :=
  ((cs.exists_isReduced w).choose.map (gen M)).prod

lemma sec_word {ω : List B} (h : cs.IsReduced ω) :
    sec cs (cs.wordProd ω) = (ω.map (gen M)).prod := by
  have := (cs.exists_isReduced (cs.wordProd ω)).choose_spec
  exact matsumoto cs (gen M) gen_braid this.1 h this.2.symm

lemma sec_one : sec cs 1 = 1 := by
  have := sec_word cs (ω := []) (by simp [CoxeterSystem.IsReduced])
  simpa using this

lemma sec_simple (i : B) : sec cs (cs.simple i) = gen M i := by
  have := sec_word cs (ω := [i]) (by simp [CoxeterSystem.IsReduced])
  simpa using this

lemma sec_mul {u v : W} (h : Le cs u (u * v)) : sec cs (u * v) = sec cs u * sec cs v := by
  obtain ⟨a, ha, rfl⟩ := cs.exists_isReduced u
  obtain ⟨b, hb, rfl⟩ := cs.exists_isReduced v
  rw [le_mul_iff, ← cs.wordProd_append, ha.eq, hb.eq, ← List.length_append] at h
  rw [← cs.wordProd_append, sec_word cs h, sec_word cs ha, sec_word cs hb, List.map_append,
    List.prod_append]

/-- The meet in the weak order. -/
noncomputable def meet (u v : W) : W := (exists_meet cs u v).choose
lemma meet_left (u v : W) : Le cs (meet cs u v) u := (exists_meet cs u v).choose_spec.1
lemma meet_right (u v : W) : Le cs (meet cs u v) v := (exists_meet cs u v).choose_spec.2.1
lemma le_meet {u v d : W} (h1 : Le cs d u) (h2 : Le cs d v) : Le cs d (meet cs u v) :=
  (exists_meet cs u v).choose_spec.2.2 d h1 h2

lemma le_antisymm' {u v : W} (h1 : Le cs u v) (h2 : Le cs v u) : u = v :=
  eq_of_le_of_length cs h1 (le_length cs h2)

lemma add_split {u v z : W} (h : Le cs (u * v) (u * v * z)) (h' : Le cs u (u * v)) :
    Le cs v (v * z) ∧ Le cs u (u * (v * z)) := by
  simp only [le_mul_iff] at *
  have a := cs.length_mul_le v z
  have b := cs.length_mul_le u (v * z)
  rw [mul_assoc] at h
  omega

lemma add_join {u v z : W} (h : Le cs v (v * z)) (h1 : Le cs u (u * v))
    (h2 : Le cs u (u * (v * z))) : Le cs (u * v) (u * v * z) := by
  simp only [le_mul_iff] at *
  rw [mul_assoc]; omega

variable [Finite W]

/-- The longest element. -/
noncomputable def top : W := (exists_longest cs).choose
lemma le_top' (w : W) : Le cs w (top cs) := (exists_longest cs).choose_spec w

lemma le_co_iff {u v : W} : Le cs v (u⁻¹ * top cs) ↔ Le cs u (u * v) :=
  ⟨fun h => (le_unshift cs (le_top' cs u) h).1, fun h => le_shift cs h (le_top' cs _)⟩

/-- The part of `w` that `u` absorbs. -/
noncomputable def ab (u w : W) : W := meet cs w (u⁻¹ * top cs)

lemma ab_le (u w : W) : Le cs (ab cs u w) w := meet_left cs _ _
lemma ab_add (u w : W) : Le cs u (u * ab cs u w) := (le_co_iff cs).1 (meet_right cs _ _)
lemma le_ab {u w d : W} (h1 : Le cs d w) (h2 : Le cs u (u * d)) : Le cs d (ab cs u w) :=
  le_meet cs h1 ((le_co_iff cs).2 h2)

/-- Associativity of the absorption. -/
lemma ab_mul {u v : W} (h : Le cs u (u * v)) (w : W) :
    ab cs u (v * ab cs v w) = v * ab cs (u * v) w := by
  have h0 := add_split cs (ab_add cs (u * v) w) h
  have h1 : Le cs (ab cs (u * v) w) (ab cs v w) := le_ab cs (ab_le cs _ _) h0.1
  apply le_antisymm' cs
  · have hv : Le cs v (ab cs u (v * ab cs v w)) := le_ab cs (ab_add cs v w) h
    set t := ab cs u (v * ab cs v w) with ht
    have e : t = v * (v⁻¹ * t) := by rw [mul_inv_cancel_left]
    rw [e] at hv ⊢
    have h2 : Le cs (v⁻¹ * t) (ab cs v w) := by
      have := le_shift cs hv (by rw [← e]; exact ab_le cs _ _ : Le cs _ (v * ab cs v w))
      rwa [inv_mul_cancel_left] at this
    have h3 : Le cs (v⁻¹ * t) (ab cs (u * v) w) := by
      refine le_ab cs (le_trans' cs h2 (ab_le cs _ _)) (add_join cs hv h ?_)
      rw [← e]; exact ab_add cs _ _
    have h4 := le_unshift cs (u := v) (v := v⁻¹ * t) (w := v * ab cs (u * v) w) h0.1
      (by rwa [inv_mul_cancel_left])
    exact h4.2
  · refine le_ab cs ?_ h0.2
    exact (le_unshift cs (ab_add cs v w) (by rwa [inv_mul_cancel_left])).2

/-- The action of `u ∈ W` on pairs (head, tail). -/
noncomputable def act (u : W) : Function.End (W × AM M) := fun p =>
  (u * ab cs u p.1, sec cs ((ab cs u p.1)⁻¹ * p.1) * p.2)

lemma act_mul {u v : W} (h : Le cs u (u * v)) : act cs (u * v) = act cs u * act cs v := by
  funext ⟨w, y⟩
  change _ = act cs u (act cs v (w, y))
  simp only [act, ab_mul cs h, mul_assoc]
  congr 1
  rw [← mul_assoc]
  congr 1
  have h0 := add_split cs (ab_add cs (u * v) w) h
  have h1 : Le cs (ab cs (u * v) w) (ab cs v w) := le_ab cs (ab_le cs _ _) h0.1
  have h2 := ab_le cs v w
  set a := ab cs (u * v) w
  set b := ab cs v w
  rw [show (v * a)⁻¹ * (v * b) = a⁻¹ * b by group, ← sec_mul]
  · congr 1; group
  · have := le_shift cs (u := a) (v := a⁻¹ * b) (w := w) (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left])
    rwa [show a⁻¹ * b * (b⁻¹ * w) = a⁻¹ * w by group]

lemma act_one : act cs 1 = 1 := by
  funext ⟨w, y⟩
  have : ab cs 1 w = w := le_antisymm' cs (ab_le cs _ _)
    (le_ab cs (le_refl' cs w) (one_le' cs _))
  change act cs 1 (w, y) = (w, y)
  simp [act, this, sec_one]

lemma act_word {ω : List B} (h : cs.IsReduced ω) :
    (ω.map fun i => act cs (cs.simple i)).prod = act cs (cs.wordProd ω) := by
  induction ω with
  | nil => simp [act_one]
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, ih (reduced_tail cs h), cs.wordProd_cons, act_mul]
    rw [← cs.wordProd_cons, ← simple_mem_N]; exact reduced_cons_mem cs h

lemma top_dihedral {i j : B} (hij : i ≠ j) :
    M i j ≠ 0 ∧ cs.IsReduced (altw i j (M i j)) := by
  have h := dihedral cs hij ((simple_mem_N cs).2 (le_top' cs (cs.simple i)))
    ((simple_mem_N cs).2 (le_top' cs (cs.simple j)))
  exact ⟨h.1, h.2.1⟩

/-- The action of the Artin monoid on pairs (head, tail). -/
noncomputable def rho : AM M →* Function.End (W × AM M) :=
  AM.lift (fun i => act cs (cs.simple i)) (by
    intro i j h
    have hij : i ≠ j := by rintro rfl; rw [M.diagonal] at h; omega
    have a := (top_dihedral cs hij).2
    have b := (top_dihedral cs hij.symm).2
    rw [M.symmetric j i] at b
    rw [act_word cs a, act_word cs b, altw_braid])

lemma rho_gen (i : B) : rho cs (gen M i) = act cs (cs.simple i) := rfl

lemma rho_sec (w : W) : rho cs (sec cs w) = act cs w := by
  obtain ⟨ω, h, rfl⟩ := cs.exists_isReduced w
  rw [sec_word cs h, map_list_prod, List.map_map, ← act_word cs h]; rfl

lemma act_eval (u w : W) (y : AM M) :
    sec cs (act cs u (w, y)).1 * (act cs u (w, y)).2 = sec cs u * (sec cs w * y) := by
  simp only [act]
  rw [sec_mul cs (ab_add cs u w), mul_assoc, ← mul_assoc (sec cs (ab cs u w)), ← sec_mul,
    mul_inv_cancel_left]
  rw [mul_inv_cancel_left]; exact ab_le cs _ _

lemma rho_eval (x : AM M) (p : W × AM M) :
    sec cs (rho cs x p).1 * (rho cs x p).2 = x * (sec cs p.1 * p.2) := by
  induction x using AM.induction with
  | one => simp [map_one]; rfl
  | mul i x ih =>
    rw [map_mul, rho_gen]
    change sec cs (act cs (cs.simple i) (rho cs x p)).1 * (act cs (cs.simple i) (rho cs x p)).2 = _
    rw [act_eval, ih, sec_simple, mul_assoc]

/-- The greatest simple prefix, and the rest. -/
noncomputable def hd (x : AM M) : W := (rho cs x (1, 1)).1
noncomputable def tl (x : AM M) : AM M := (rho cs x (1, 1)).2

lemma hd_tl (x : AM M) : sec cs (hd cs x) * tl cs x = x := by
  have := rho_eval cs x (1, 1)
  simpa [sec_one, hd, tl] using this

lemma rho_sec_mul (w : W) (y : AM M) :
    rho cs (sec cs w * y) (1, 1) = act cs w (hd cs y, tl cs y) := by
  rw [map_mul, rho_sec]; rfl

lemma hd_sec_mul (w : W) (y : AM M) : hd cs (sec cs w * y) = w * ab cs w (hd cs y) := by
  rw [hd, rho_sec_mul]; rfl

lemma tl_eq {w : W} {x y : AM M} (h : x = sec cs w * y) (hw : hd cs x = w) : tl cs x = y := by
  have h1 : ab cs w (hd cs y) = 1 := by
    rw [h, hd_sec_mul] at hw; exact mul_eq_left.1 hw
  rw [h, tl, rho_sec_mul]
  simp only [act, h1]
  simpa using hd_tl cs y

lemma sec_dvd_iff {u : W} {x : AM M} : sec cs u ∣ x ↔ Le cs u (hd cs x) := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [hd_sec_mul]; exact ab_add cs _ _
  · intro h
    refine ⟨sec cs (u⁻¹ * hd cs x) * tl cs x, ?_⟩
    rw [← mul_assoc, ← sec_mul, mul_inv_cancel_left, hd_tl]
    rwa [mul_inv_cancel_left]

lemma sec_cancel {w : W} {b c : AM M} (h : sec cs w * b = sec cs w * c) : b = c := by
  have hb := hd_sec_mul cs w b
  have hc := hd_sec_mul cs w c
  have hz : ab cs w (hd cs b) = ab cs w (hd cs c) := by
    rw [← h, hb] at hc; exact mul_left_cancel hc
  obtain ⟨b', hb'⟩ := (sec_dvd_iff cs).2 (ab_le cs w (hd cs b))
  obtain ⟨c', hc'⟩ := (sec_dvd_iff cs).2 (ab_le cs w (hd cs c))
  have ha := ab_add cs w (hd cs b)
  have h1 : tl cs (sec cs w * b) = b' := by
    refine tl_eq cs ?_ hb
    rw [sec_mul cs ha, mul_assoc, ← hb']
  have h2 : tl cs (sec cs w * b) = c' := by
    refine tl_eq cs ?_ hb
    rw [sec_mul cs ha, mul_assoc, hz, ← hc', h]
  rw [hb', hc', hz, ← h1, ← h2]

include cs in
theorem AM_cancel (a : AM M) {b c : AM M} (h : a * b = a * c) : b = c := by
  induction a using AM.induction generalizing b c with
  | one => simpa using h
  | mul i a ih =>
    rw [mul_assoc, mul_assoc, ← sec_simple cs] at h
    exact ih (sec_cancel cs h)

include cs in
lemma dvd_cancel {a b c : AM M} (h : a * b ∣ a * c) : b ∣ c := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, AM_cancel cs a (by rw [hd, mul_assoc])⟩

def HasLcm (d e : AM M) : Prop := ∃ m, d ∣ m ∧ e ∣ m ∧ ∀ z, d ∣ z → e ∣ z → m ∣ z

lemma lcm_sec (e : AM M) (u : W) : HasLcm (sec cs u) e := by
  induction e using AM.induction generalizing u with
  | one => exact ⟨_, dvd_rfl, one_dvd _, fun z h _ => h⟩
  | mul i e ih =>
    obtain ⟨j, h1, h2, h3⟩ := exists_join cs (le_top' cs u) (le_top' cs (cs.simple i))
    have hj : sec cs j = gen M i * sec cs ((cs.simple i)⁻¹ * j) := by
      rw [← sec_simple cs, ← sec_mul, mul_inv_cancel_left]
      rwa [mul_inv_cancel_left]
    obtain ⟨m, a, b, c⟩ := ih ((cs.simple i)⁻¹ * j)
    have huj : sec cs u ∣ sec cs j :=
      ⟨sec cs (u⁻¹ * j), by rw [← sec_mul, mul_inv_cancel_left]; rwa [mul_inv_cancel_left]⟩
    refine ⟨gen M i * m, huj.trans (by rw [hj]; exact mul_dvd_mul_left _ a),
      mul_dvd_mul_left _ b, fun z hz1 hz2 => ?_⟩
    have hz3 : sec cs j ∣ z := by
      rw [sec_dvd_iff] at hz1 ⊢
      refine h3 _ hz1 ((sec_dvd_iff cs).1 ?_)
      rw [sec_simple]; exact (Dvd.intro _ rfl).trans hz2
    obtain ⟨z', rfl⟩ := (Dvd.intro _ rfl : gen M i ∣ gen M i * e).trans hz2
    rw [hj] at hz3
    exact mul_dvd_mul_left _ (c z' (dvd_cancel cs hz3) (dvd_cancel cs hz2))

include cs in
theorem has_lcm (d e : AM M) : HasLcm d e := by
  induction d using AM.induction generalizing e with
  | one => exact ⟨e, one_dvd _, dvd_rfl, fun z _ h => h⟩
  | mul i d ih =>
    obtain ⟨m, ⟨f, rfl⟩, b, c⟩ := lcm_sec cs e (cs.simple i)
    rw [sec_simple] at b c
    obtain ⟨g, a', b', c'⟩ := ih f
    refine ⟨gen M i * g, mul_dvd_mul_left _ a', b.trans (mul_dvd_mul_left _ b'), fun z h1 h2 => ?_⟩
    have h3 := c z ((Dvd.intro _ rfl).trans h1) h2
    obtain ⟨z', rfl⟩ := (Dvd.intro _ rfl : gen M i ∣ gen M i * d).trans h1
    exact mul_dvd_mul_left _ (c' z' (dvd_cancel cs h1) (dvd_cancel cs h3))

include cs in
/-- Every nonempty set has a greatest common left divisor. -/
theorem exists_gcd (X : Set (AM M)) (hX : X.Nonempty) :
    ∃ g, (∀ x ∈ X, g ∣ x) ∧ ∀ d, (∀ x ∈ X, d ∣ x) → d ∣ g := by
  classical
  obtain ⟨x₀, hx₀⟩ := hX
  let P : ℕ → Prop := fun n => ∃ g, (∀ x ∈ X, g ∣ x) ∧ (len M g).toAdd = n
  have hP0 : P 0 := ⟨1, fun x _ => one_dvd x, by simp⟩
  obtain ⟨g, h1, h2⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (len M x₀).toAdd) hP0
  refine ⟨g, h1, fun d hd => ?_⟩
  obtain ⟨m, a, ⟨c, rfl⟩, e⟩ := has_lcm cs d g
  have h3 : ∀ x ∈ X, g * c ∣ x := fun x hx => e x (hd x hx) (h1 x hx)
  have h4 : (len M (g * c)).toAdd ≤ (len M g).toAdd := by
    rw [h2]; exact Nat.le_findGreatest (len_dvd (h3 x₀ hx₀)) ⟨_, h3, rfl⟩
  have h5 : c = 1 := eq_one_of_len (by rw [map_mul, toAdd_mul] at h4; omega)
  rwa [h5, mul_one] at a

lemma top_sq : top cs * top cs = 1 := by
  have h := le_top' cs (top cs)⁻¹
  have := eq_of_le_of_length cs h (by rw [cs.length_inv])
  nth_rw 1 [← this]; exact inv_mul_cancel _

lemma sec_top (u : W) : sec cs (top cs) = sec cs u * sec cs (u⁻¹ * top cs) := by
  rw [← sec_mul, mul_inv_cancel_left]; rw [mul_inv_cancel_left]; exact le_top' cs u

/-- Conjugation by the longest element permutes the simple reflections. -/
lemma top_conj (i : B) : ∃ j, cs.simple i * top cs = top cs * cs.simple j ∧
    gen M i * sec cs (top cs) = sec cs (top cs) * gen M j := by
  have h1 : cs.length (top cs * cs.simple i * top cs) = 1 := by
    have a := le_top' cs (cs.simple i)
    have b := le_top' cs (top cs * cs.simple i)
    unfold Le at a b
    rw [cs.length_simple] at a
    have e : (top cs * cs.simple i)⁻¹ * top cs = cs.simple i := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, cs.inv_simple]
    rw [e, cs.length_simple] at b
    have c := le_top' cs ((top cs * cs.simple i * top cs)⁻¹)
    unfold Le at c
    rw [inv_inv, cs.length_inv, mul_assoc _ (top cs), top_sq, mul_one] at c
    omega
  obtain ⟨j, hj⟩ := cs.length_eq_one_iff.1 h1
  have h2 : cs.simple i * top cs = top cs * cs.simple j := by
    rw [← hj, ← mul_assoc, ← mul_assoc, top_sq, one_mul]
  refine ⟨j, h2, ?_⟩
  have h3 := sec_top cs (cs.simple i)
  have e : top cs = (cs.simple i)⁻¹ * top cs * cs.simple j := by
    rw [cs.inv_simple, h2, mul_assoc, cs.simple_mul_simple_self, mul_one]
  have h4 : sec cs (top cs) = sec cs ((cs.simple i)⁻¹ * top cs) * gen M j := by
    rw [← sec_simple cs j, ← sec_mul, ← e]
    rw [← e]; exact le_top' cs _
  rw [sec_simple] at h3
  conv_rhs => rw [h3, mul_assoc, ← h4]

/-- The square of the fundamental element. -/
noncomputable def cen : AM M := sec cs (top cs) * sec cs (top cs)

lemma cen_gen (i : B) : gen M i * cen cs = cen cs * gen M i := by
  obtain ⟨j, h1, h2⟩ := top_conj cs i
  obtain ⟨k, h3, h4⟩ := top_conj cs j
  have : k = i := by
    have e : cs.simple k = cs.simple i := by
      have : top cs * (top cs * cs.simple k) = cs.simple i * (top cs * top cs) := by
        rw [← h3, ← mul_assoc, ← h1, mul_assoc]
      rwa [← mul_assoc, top_sq, one_mul, mul_one] at this
    have a := reduced_cons_mem cs (k := k) (ω := []) (by simp [CoxeterSystem.IsReduced])
    by_contra hne
    have d := top_dihedral cs hne
    have hM : M k i ∣ 1 := dvd_of_pow_eq_one cs hne (by
      rw [e, pow_one, cs.simple_mul_simple_self])
    exact M.off_diagonal k i hne (Nat.dvd_one.1 hM)
  subst this
  rw [cen, ← mul_assoc, h2, mul_assoc, h4, mul_assoc]

lemma cen_comm (x : AM M) : x * cen cs = cen cs * x := by
  induction x using AM.induction with
  | one => simp
  | mul i x ih => rw [mul_assoc, ih, ← mul_assoc, cen_gen, mul_assoc]

/-- A generator divides the central element on both sides. -/
lemma cen_quot (i : B) : ∃ q, gen M i * q = cen cs ∧ q * gen M i = cen cs := by
  have h3 := sec_top cs (cs.simple i)
  rw [sec_simple] at h3
  refine ⟨sec cs ((cs.simple i)⁻¹ * top cs) * sec cs (top cs), ?_, ?_⟩
  · rw [← mul_assoc, ← h3, cen]
  · have h : gen M i * (sec cs ((cs.simple i)⁻¹ * top cs) * sec cs (top cs)) = cen cs := by
      rw [← mul_assoc, ← h3, cen]
    exact AM_cancel cs (gen M i) (by rw [← mul_assoc, h, cen_comm])

end

/-! ### The Artin group -/

section

open CoxeterSystem

open ArtinTitsGroup
variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma hom_alt {G : Type*} [Group G] (φ : FreeGroup B →* G) (i j : B) (n : ℕ) :
    φ (alternatingBraidWord i j n) = ((altw i j n).map fun k => φ (FreeGroup.of k)).prod := by
  induction n generalizing i j with
  | zero => simp [alternatingBraidWord, altw]
  | succ n ih => rw [alternatingBraidWord, map_mul, ih]; simp [altw]

/-- The canonical map from the Artin monoid to the Artin group. -/
def toGrp (M : CoxeterMatrix B) : AM M →* ofMatrix M :=
  AM.lift (fun i => PresentedGroup.of i) (by
    intro i j h
    have := PresentedGroup.one_of_mem (rels := relators M) ⟨i, j, h, rfl⟩
    rw [map_mul, map_inv, mul_inv_eq_one, hom_alt, hom_alt] at this
    exact this)

lemma toGrp_gen (i : B) : toGrp M (gen M i) = PresentedGroup.of i := rfl

variable [Finite W]

/-- Fractions `x / C ^ k`, where `C` is the central element. -/
def frac : Setoid (AM M × ℕ) where
  r p q := cen cs ^ q.2 * p.1 = cen cs ^ p.2 * q.1
  iseqv := by
    refine ⟨fun _ => rfl, fun h => h.symm, ?_⟩
    rintro ⟨x, k⟩ ⟨y, l⟩ ⟨z, n⟩ h1 h2
    simp only at h1 h2 ⊢
    refine AM_cancel cs (cen cs ^ l) ?_
    calc cen cs ^ l * (cen cs ^ n * x) = cen cs ^ n * (cen cs ^ l * x) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm]
      _ = cen cs ^ k * (cen cs ^ n * y) := by
          rw [h1, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm]
      _ = cen cs ^ l * (cen cs ^ k * z) := by
          rw [h2, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm]

lemma cen_pow_comm (k : ℕ) (x : AM M) : x * cen cs ^ k = cen cs ^ k * x :=
  ((Commute.pow_right (show Commute x (cen cs) from cen_comm cs x)) k)

/-- Left multiplication on fractions, with a shift of the denominator. -/
def fmul (a : AM M) (n : ℕ) : Quotient (frac cs) → Quotient (frac cs) :=
  Quotient.map (fun p => (a * p.1, p.2 + n)) (by
    rintro ⟨x, k⟩ ⟨y, l⟩ h
    change cen cs ^ l * x = cen cs ^ k * y at h
    change cen cs ^ (l + n) * (a * x) = cen cs ^ (k + n) * (a * y)
    rw [← mul_assoc, ← mul_assoc, ← cen_pow_comm, ← cen_pow_comm, mul_assoc, mul_assoc,
      add_comm l, add_comm k, pow_add, pow_add, mul_assoc, mul_assoc, h])

lemma fmul_fmul {a b : AM M} (h : a * b = cen cs) (p : Quotient (frac cs)) (m n : ℕ)
    (hmn : m + n = 1) : fmul cs a m (fmul cs b n p) = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    obtain ⟨x, k⟩ := p
    apply Quotient.sound
    change cen cs ^ k * (a * (b * x)) = cen cs ^ (k + n + m) * x
    rw [← mul_assoc a, h, ← mul_assoc, ← pow_succ, show k + n + m = k + 1 by omega]

/-- The generators act on fractions by permutations. -/
noncomputable def gperm (i : B) : Equiv.Perm (Quotient (frac cs)) where
  toFun := fmul cs (gen M i) 0
  invFun := fmul cs (cen_quot cs i).choose 1
  left_inv p := fmul_fmul cs (cen_quot cs i).choose_spec.2 p 1 0 rfl
  right_inv p := fmul_fmul cs (cen_quot cs i).choose_spec.1 p 0 1 rfl

lemma gperm_word (ω : List B) (x : AM M) (k : ℕ) :
    (ω.map (gperm cs)).prod ⟦(x, k)⟧ = ⟦((ω.map (gen M)).prod * x, k)⟧ := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, List.map_cons, List.prod_cons,
      mul_assoc]
    rfl

/-- The action of the Artin group on fractions. -/
noncomputable def gact : ofMatrix M →* Equiv.Perm (Quotient (frac cs)) :=
  PresentedGroup.toGroup (f := gperm cs) (by
    rintro r ⟨i, j, h, rfl⟩
    rw [map_mul, map_inv, mul_inv_eq_one, hom_alt, hom_alt]
    simp only [FreeGroup.lift_apply_of]
    ext p
    induction p using Quotient.inductionOn with
    | _ p =>
      obtain ⟨x, k⟩ := p
      have hij : i ≠ j := by rintro rfl; rw [M.diagonal] at h; omega
      have e : ∀ ω : List B, (ω.map fun k => gperm cs k) = ω.map (gperm cs) := fun _ => rfl
      rw [e, e, gperm_word, gperm_word, gen_braid i j hij (by omega)])

lemma gact_toGrp (x y : AM M) (k : ℕ) : gact cs (toGrp M x) ⟦(y, k)⟧ = ⟦(x * y, k)⟧ := by
  induction x using AM.induction with
  | one => simp
  | mul i x ih =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, ih, toGrp_gen, mul_assoc]
    have : gact cs (PresentedGroup.of i) = gperm cs i := PresentedGroup.toGroup.of _
    rw [this]; rfl

include cs in
/-- The Artin monoid embeds in the Artin group. -/
theorem toGrp_injective : Function.Injective (toGrp M) := by
  intro x y h
  have h1 := gact_toGrp cs x 1 0
  rw [h, gact_toGrp] at h1
  have h2 : cen cs ^ 0 * (y * 1) = cen cs ^ 0 * (x * 1) := Quotient.exact h1
  simpa using h2.symm

lemma toGrp_cen_comm (b : ofMatrix M) : Commute (toGrp M (cen cs)) b := by
  induction b using PresentedGroup.induction_on with
  | _ z =>
    induction z using FreeGroup.induction_on with
    | one => rw [map_one]; exact Commute.one_right _
    | of i =>
      change toGrp M (cen cs) * toGrp M (gen M i) = toGrp M (gen M i) * toGrp M (cen cs)
      rw [← map_mul, ← map_mul, cen_gen]
    | inv_of i h => rw [map_inv]; exact h.inv_right
    | mul x y h1 h2 => rw [map_mul]; exact h1.mul_right h2

/-- Every element of the Artin group is a fraction with central denominator. -/
lemma exists_frac (b : ofMatrix M) : ∃ k x, toGrp M (cen cs) ^ k * b = toGrp M x := by
  induction b using PresentedGroup.induction_on with
  | _ z =>
    have key : ∀ a b : ofMatrix M, (∃ k x, toGrp M (cen cs) ^ k * a = toGrp M x) →
        (∃ k x, toGrp M (cen cs) ^ k * b = toGrp M x) →
        ∃ k x, toGrp M (cen cs) ^ k * (a * b) = toGrp M x := by
      rintro a b ⟨k, x, h1⟩ ⟨l, y, h2⟩
      refine ⟨k + l, x * y, ?_⟩
      rw [map_mul, ← h1, ← h2, pow_add]
      have := ((toGrp_cen_comm cs a).pow_left l).eq
      calc _ = toGrp M (cen cs) ^ k * (toGrp M (cen cs) ^ l * a) * b := by simp only [mul_assoc]
        _ = _ := by rw [this]; simp only [mul_assoc]
    induction z using FreeGroup.induction_on with
    | one => exact ⟨0, 1, by simp⟩
    | of i => exact ⟨0, gen M i, by rw [pow_zero, one_mul]; rfl⟩
    | inv_of i _ =>
      obtain ⟨q, h1, h2⟩ := cen_quot cs i
      refine ⟨1, q, ?_⟩
      rw [map_inv, pow_one, mul_inv_eq_iff_eq_mul, ← h2, map_mul]; rfl
    | mul x y h1 h2 => rw [map_mul]; exact key _ _ h1 h2

lemma exists_frac_range (b : ofMatrix M) (n : ℕ) :
    ∃ k, ∀ i < n, ∃ x, toGrp M (cen cs) ^ k * b ^ i = toGrp M x := by
  induction n with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, y, hl⟩ := exists_frac cs (b ^ n)
    refine ⟨k + l, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · obtain ⟨x, hx⟩ := hk i h
      exact ⟨cen cs ^ l * x, by rw [add_comm, pow_add, mul_assoc, hx, map_mul, map_pow]⟩
    · exact ⟨cen cs ^ k * y, by rw [pow_add, mul_assoc, hl, map_mul, map_pow]⟩

include cs in
/-- An element of finite order in an Artin group of spherical type is trivial. -/
theorem eq_one_of_pow_eq_one (b : ofMatrix M) {m : ℕ} (hm : 0 < m) (hb : b ^ m = 1) : b = 1 := by
  set C := toGrp M (cen cs) with hC
  obtain ⟨K, hK⟩ := exists_frac_range cs b m
  have hK' : ∀ i : ℕ, ∃ x, C ^ K * b ^ i = toGrp M x := fun i => by
    rw [pow_eq_pow_mod i hb]; exact hK _ (Nat.mod_lt _ hm)
  choose x hx using hK'
  have hcom : ∀ (n : ℕ) (a : ofMatrix M), C ^ n * a = a * C ^ n := fun n a =>
    ((toGrp_cen_comm cs a).pow_left n).eq
  obtain ⟨g, hg1, hg2⟩ := exists_gcd cs (Set.range x) ⟨x 0, 0, rfl⟩
  -- the greatest lower bound of the powers of `b`
  set u : ofMatrix M := (C ^ K)⁻¹ * toGrp M g with hu
  have hu' : C ^ K * u = toGrp M g := by rw [hu, mul_inv_cancel_left]
  have low : ∀ i, ∃ p, u * toGrp M p = b ^ i := by
    intro i
    obtain ⟨p, hp⟩ := hg1 (x i) ⟨i, rfl⟩
    exact ⟨p, by rw [hu, mul_assoc, ← map_mul, ← hp, ← hx, inv_mul_cancel_left]⟩
  have great : ∀ z : ofMatrix M, (∀ i, ∃ p, z * toGrp M p = b ^ i) → ∃ p, z * toGrp M p = u := by
    intro z hz
    choose p hp using hz
    obtain ⟨L, d, hd⟩ := exists_frac cs (C ^ K * z)
    have h1 : ∀ i, d * p i = cen cs ^ L * x i := by
      intro i
      apply toGrp_injective cs
      rw [map_mul, map_mul, map_pow, ← hd, ← hx, ← hp]; simp only [mul_assoc]
    obtain ⟨g', a1, a2⟩ := exists_gcd cs (Set.range fun i => cen cs ^ L * x i) ⟨_, 0, rfl⟩
    obtain ⟨h, rfl⟩ := a2 (cen cs ^ L) (by rintro _ ⟨i, rfl⟩; exact Dvd.intro _ rfl)
    have h2 : h ∣ g := hg2 h (by
      rintro _ ⟨i, rfl⟩; exact dvd_cancel cs (a1 _ ⟨i, rfl⟩))
    obtain ⟨q, hq⟩ := (a2 d (by rintro _ ⟨i, rfl⟩; exact ⟨p i, (h1 i).symm⟩)).trans
      (mul_dvd_mul_left (cen cs ^ L) h2)
    refine ⟨q, ?_⟩
    have h3 := congrArg (toGrp M) hq
    rw [map_mul, map_mul, map_pow, ← hd, ← hu', ← hC] at h3
    have h4 : C ^ L * (C ^ K * u) = C ^ L * (C ^ K * (z * toGrp M q)) := by
      rw [h3]; simp only [mul_assoc]
    exact (mul_left_cancel (mul_left_cancel h4)).symm
  obtain ⟨p, hp⟩ := great (b * u) (fun i => by
    obtain ⟨p, hp⟩ := low (i + (m - 1))
    refine ⟨p, ?_⟩
    rw [mul_assoc, hp, ← pow_succ', show i + (m - 1) + 1 = i + m by omega, pow_add, hb, mul_one])
  obtain ⟨q, hq⟩ := great (b⁻¹ * u) (fun i => by
    obtain ⟨p, hp⟩ := low (i + 1)
    exact ⟨p, by rw [mul_assoc, hp, pow_succ', inv_mul_cancel_left]⟩)
  have h1 : u * toGrp M (q * p) = u := by
    have : u * toGrp M q = b * u := by
      calc u * toGrp M q = b * (b⁻¹ * u * toGrp M q) := by simp only [mul_assoc, mul_inv_cancel_left]
        _ = b * u := by rw [hq]
    rw [map_mul, ← mul_assoc, this, hp]
  have h2 : q * p = 1 := toGrp_injective cs (by rw [mul_eq_left.1 h1, map_one])
  have h3 : p = 1 := by
    apply eq_one_of_len
    have := congrArg (fun a => (len M a).toAdd) h2
    simp only [map_mul, toAdd_mul, map_one, toAdd_one] at this
    omega
  rw [h3, map_one, mul_one] at hp
  exact mul_eq_right.1 hp

end

end ArtinSpherical

namespace ArtinTitsGroup

/-- **Deligne–Brieskorn–Saito Theorem** (1972): Every spherical-type Artin–Tits group—one whose
associated Coxeter group `M.Group` is finite—is torsion-free. -/
theorem spherical_torsion_free {B : Type} [Finite B] (M : CoxeterMatrix B)
    (hfin : Finite M.Group) :
    Monoid.IsTorsionFree (ofMatrix M) := by
  intro g hg hf
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  exact hg (ArtinSpherical.eq_one_of_pow_eq_one M.toCoxeterSystem g hn h)

end ArtinTitsGroup
