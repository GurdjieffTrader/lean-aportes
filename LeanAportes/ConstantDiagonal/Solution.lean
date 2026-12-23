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

/-! The definitions `LatinSquare`, `rowPerm`, `colPerm` and `sign`, the instance
`Fintype (LatinSquare n)` and the statement `alon_tarsi.variants.const_diag_prime` are copied
verbatim from google-deepmind/formal-conjectures (commit 74ceaac19),
FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean and
FormalConjectures/Other/EvenOddLatinSquares.lean, without the `@[category]` attribute.

* [Dr98] A. A. Drisko, *Proof of the Alon-Tarsi conjecture for `n = 2^r p`*, Electron. J. Combin. 5
  (1998), R28.
* [SW12] D. S. Stones and I. M. Wanless, *How not to prove the Alon-Tarsi conjecture*, Nagoya
  Math. J. 205 (2012), 1-24.

The proof counts modulo `p`, as in [Dr98]. Renaming the symbols, one may assume that the first row
is `0, 1, …, p - 1` and the diagonal is `0` (`Normal`, `splitEquiv`). Shift the rows and the columns
by one place and rename the symbols so that the first row is again `0, 1, …, p - 1` (`step`). This
map keeps the sign, and its `p`-th iterate is the identity (`step_iterate`). Its only fixed point is
the square `j - i` (`eq_table`). The number of normal squares of one sign is therefore `1` modulo
`p`, and the number of those of the other sign is `0` modulo `p` (`card_normalSq`). -/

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

end EvenOddLatinSquares

open Equiv EvenOddLatinSquares

namespace ConstantDiagonal

variable {n : ℕ}

lemma rowPerm_mat (L : LatinSquare n) (i j : Fin n) : rowPerm L i j = L.mat i j := rfl

lemma ext_mat {L M : LatinSquare n} (h : ∀ i j, L.mat i j = M.mat i j) : L = M := by
  cases L
  cases M
  congr 1
  funext i j
  exact h i j

/-- Permute the rows and the columns of `L` by `σ` and its symbols by `τ`. -/
def act (σ τ : Perm (Fin n)) (L : LatinSquare n) : LatinSquare n where
  mat i j := τ (L.mat (σ i) (σ j))
  row_injective i := τ.injective.comp ((L.row_injective (σ i)).comp σ.injective)
  col_injective j := τ.injective.comp ((L.col_injective (σ j)).comp σ.injective)

lemma act_mat (σ τ : Perm (Fin n)) (L : LatinSquare n) (i j : Fin n) :
    (act σ τ L).mat i j = τ (L.mat (σ i) (σ j)) := rfl

/-- The sign is preserved: `σ` and `τ` enter in `2 n` permutations each. -/
lemma sign_act (σ τ : Perm (Fin n)) (L : LatinSquare n) : sign (act σ τ L) = sign L := by
  have hr : ∀ i, rowPerm (act σ τ L) i = τ * rowPerm L (σ i) * σ := fun i => by ext j; rfl
  have hc : ∀ j, colPerm (act σ τ L) j = τ * colPerm L (σ j) * σ := fun j => by ext i; rfl
  have h1 : ∏ i, Perm.sign (rowPerm (act σ τ L) i) =
      (Perm.sign τ * Perm.sign σ) ^ n * ∏ i, Perm.sign (rowPerm L i) := by
    rw [← Equiv.prod_comp σ (fun i => Perm.sign (rowPerm L i))]
    simp only [hr, map_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
    exact mul_right_comm _ _ _
  have h2 : ∏ j, Perm.sign (colPerm (act σ τ L) j) =
      (Perm.sign τ * Perm.sign σ) ^ n * ∏ j, Perm.sign (colPerm L j) := by
    rw [← Equiv.prod_comp σ (fun j => Perm.sign (colPerm L j))]
    simp only [hc, map_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
    exact mul_right_comm _ _ _
  rw [sign, sign, h1, h2, mul_mul_mul_comm, Int.units_mul_self, one_mul]

variable [NeZero n]

/-- The squares with first row `0, 1, …, n - 1` and zeros on the diagonal. -/
def Normal (L : LatinSquare n) : Prop := (∀ j, L.mat 0 j = j) ∧ ∀ i, L.mat i i = 0

/-- Rename the symbols so that the first row becomes `0, 1, …, n - 1`. -/
noncomputable def norm (L : LatinSquare n) : LatinSquare n := act 1 (rowPerm L 0)⁻¹ L

lemma norm_mat (L : LatinSquare n) (i j : Fin n) :
    (norm L).mat i j = (rowPerm L 0)⁻¹ (L.mat i j) := rfl

lemma norm_spec (L : LatinSquare n) (i j : Fin n) : L.mat 0 ((norm L).mat i j) = L.mat i j := by
  rw [norm_mat, ← rowPerm_mat]
  exact Equiv.apply_symm_apply _ _

lemma normal_norm {L : LatinSquare n} (h : ∃ c, ∀ i, L.mat i i = c) : Normal (norm L) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun j => L.row_injective 0 (norm_spec L 0 j), fun i => L.row_injective 0 ?_⟩
  rw [norm_spec, hc, hc]

lemma sign_norm (L : LatinSquare n) : sign (norm L) = sign L := sign_act _ _ _

lemma norm_eq {L : LatinSquare n} (h : ∀ j, L.mat 0 j = j) : norm L = L :=
  ext_mat fun i j => by rw [← norm_spec L i j, h]

/-- Renaming the symbols first does not change the normal form. -/
lemma norm_act_one (τ : Perm (Fin n)) (L : LatinSquare n) : norm (act 1 τ L) = norm L := by
  refine ext_mat fun i j => (act 1 τ L).row_injective 0 ?_
  rw [norm_spec, act_mat, act_mat]
  exact congrArg τ (norm_spec L i j).symm

/-- Shift the rows and the columns by `c`. -/
def shift (c : Fin n) (L : LatinSquare n) : LatinSquare n := act (Equiv.addRight c) 1 L

lemma shift_mat (c : Fin n) (L : LatinSquare n) (i j : Fin n) :
    (shift c L).mat i j = L.mat (i + c) (j + c) := rfl

lemma norm_shift_norm (c : Fin n) (L : LatinSquare n) :
    norm (shift c (norm L)) = norm (shift c L) :=
  norm_act_one (rowPerm L 0)⁻¹ (shift c L)

/-- The map on normal squares whose fixed points are counted. -/
noncomputable def step (L : LatinSquare n) : LatinSquare n := norm (shift 1 L)

lemma step_iterate {L : LatinSquare n} (h : Normal L) (k : ℕ) :
    step^[k] L = norm (shift (k • (1 : Fin n)) L) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero, id, zero_smul]
    have : shift 0 L = L := ext_mat fun i j => by rw [shift_mat, add_zero, add_zero]
    rw [this, norm_eq h.1]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step, norm_shift_norm]
    congr 1
    refine ext_mat fun i j => ?_
    rw [shift_mat, shift_mat, shift_mat, succ_nsmul', add_assoc, add_assoc]

lemma normal_step {L : LatinSquare n} (h : Normal L) : Normal (step L) :=
  normal_norm ⟨0, fun i => h.2 (i + 1)⟩

lemma sign_step (L : LatinSquare n) : sign (step L) = sign L :=
  (sign_norm _).trans (sign_act _ _ _)

/-- The addition table of `Fin n`, read as `j - i`. -/
def table (n : ℕ) [NeZero n] : LatinSquare n where
  mat i j := j - i
  row_injective _ := sub_left_injective
  col_injective _ := sub_right_injective

lemma normal_table : Normal (table n) := ⟨fun j => sub_zero j, fun i => sub_self i⟩

lemma step_table : step (table n) = table n := by
  have : shift 1 (table n) = table n := ext_mat fun i j => add_sub_add_right_eq_sub j i 1
  rw [step, this, norm_eq normal_table.1]

lemma nsmul_one_self (n : ℕ) [NeZero n] : n • (1 : Fin n) = 0 := by
  have := card_nsmul_eq_zero (x := (1 : Fin n))
  rwa [Fintype.card_fin] at this

lemma val_nsmul_one (i : Fin n) : i.val • (1 : Fin n) = i := by
  have h : ∀ (k : ℕ) (hk : k < n), k • (1 : Fin n) = ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rw [zero_smul]; rfl
    | succ k ih =>
      intro hk
      rw [succ_nsmul, ih (by omega)]
      refine Fin.ext ?_
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hk]
  exact h i.val i.isLt

/-- For prime `p` the only normal square fixed by `step` is the addition table. -/
lemma eq_table {p : ℕ} [hp : Fact p.Prime] {L : LatinSquare p} (h : Normal L)
    (hfix : step L = L) : L = table p := by
  set ρ := rowPerm (shift 1 L) 0 with hρ
  have h1 : ∀ i j, L.mat (i + 1) (j + 1) = ρ (L.mat i j) := by
    intro i j
    have h2 := norm_spec (shift 1 L) i j
    change (shift 1 L).mat 0 ((step L).mat i j) = _ at h2
    rw [hfix] at h2
    exact h2.symm
  have h2 : ∀ (k : ℕ) i j, L.mat (i + k • 1) (j + k • 1) = ρ^[k] (L.mat i j) := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      rw [succ_nsmul, ← add_assoc, ← add_assoc, h1, ih, Function.iterate_succ_apply']
  have h3 : ρ^[p ^ 1] = id := by
    funext x
    have h4 := h2 p 0 x
    rw [nsmul_one_self, add_zero, add_zero, h.1 x] at h4
    rw [pow_one]
    exact h4.symm
  have h0 : ρ 0 = 0 := by rw [← h.2 0, ← h1, h.2, h.2]
  have h4 := Perm.card_fixedPoints_modEq h3
  rw [Fintype.card_fin] at h4
  have h5 : p ∣ Fintype.card (Function.fixedPoints ρ) :=
    (Nat.modEq_zero_iff_dvd).1 (h4.symm.trans (by simp [Nat.ModEq]))
  have h6 : 0 < Fintype.card (Function.fixedPoints ρ) := Fintype.card_pos_iff.2 ⟨⟨0, h0⟩⟩
  have h7 : ∀ x, ρ x = x := by
    intro x
    have h8 : Fintype.card (Function.fixedPoints ρ) = Fintype.card (Fin p) :=
      le_antisymm (Fintype.card_subtype_le _)
        ((Fintype.card_fin p).trans_le (Nat.le_of_dvd h6 h5))
    by_contra hx
    exact (Fintype.card_subtype_lt (p := fun y => y ∈ Function.fixedPoints ρ) (x := x) hx).ne h8
  have h8 : ∀ (k : ℕ) y, ρ^[k] y = y := fun k y => Function.iterate_fixed (h7 y) k
  refine ext_mat fun i j => ?_
  have h9 := h2 i.val 0 (j - i)
  rw [h8, h.1, val_nsmul_one, zero_add, sub_add_cancel] at h9
  exact h9

/-- Normal squares with a given sign. -/
abbrev NormalSq (n : ℕ) [NeZero n] (ε : ℤˣ) : Type := {L : LatinSquare n // Normal L ∧ sign L = ε}

/-- `step` on the normal squares of sign `ε`. -/
noncomputable def stepSq (ε : ℤˣ) (L : NormalSq n ε) : NormalSq n ε :=
  ⟨step L.1, normal_step L.2.1, (sign_step L.1).trans L.2.2⟩

lemma stepSq_iterate (ε : ℤˣ) (k : ℕ) (L : NormalSq n ε) :
    ((stepSq ε)^[k] L).1 = step^[k] L.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- Modulo `p`, the normal squares of sign `ε` are as many as the addition tables of that sign. -/
lemma card_normalSq {p : ℕ} [hp : Fact p.Prime] (ε : ℤˣ) :
    Nat.card (NormalSq p ε) ≡ (if sign (table p) = ε then 1 else 0) [MOD p] := by
  classical
  have hiter : (stepSq (n := p) ε)^[p ^ 1] = id := by
    funext L
    refine Subtype.ext ?_
    rw [stepSq_iterate, step_iterate L.2.1, pow_one]
    have : shift 0 L.1 = L.1 := ext_mat fun i j => by rw [shift_mat, add_zero, add_zero]
    rw [nsmul_one_self, this, norm_eq L.2.1.1]
    rfl
  rw [Nat.card_eq_fintype_card]
  have e := Perm.card_fixedPoints_modEq hiter
  have hfix : ∀ L : NormalSq p ε, L ∈ Function.fixedPoints (stepSq ε) → L.1 = table p :=
    fun L hL => eq_table L.2.1 (congrArg Subtype.val hL)
  have key : Fintype.card (Function.fixedPoints (stepSq (n := p) ε)) =
      if sign (table p) = ε then 1 else 0 := by
    split_ifs with h
    · refine Fintype.card_eq_one_iff.2
        ⟨⟨⟨table p, normal_table, h⟩, Subtype.ext step_table⟩, fun L => ?_⟩
      exact Subtype.ext (Subtype.ext (hfix L.1 L.2))
    · refine Fintype.card_eq_zero_iff.2 ⟨fun L => h ?_⟩
      rw [← hfix L.1 L.2]
      exact L.1.2.2
  rwa [key] at e

/-- A square with constant diagonal is a normal one with its symbols renamed. -/
noncomputable def splitEquiv (n : ℕ) [NeZero n] (ε : ℤˣ) :
    {L : LatinSquare n // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = ε} ≃
      Perm (Fin n) × NormalSq n ε where
  toFun L := (rowPerm L.1 0, ⟨norm L.1, normal_norm L.2.1, (sign_norm L.1).trans L.2.2⟩)
  invFun x := ⟨act 1 x.1 x.2.1, ⟨x.1 0, fun i => congrArg x.1 (x.2.2.1.2 i)⟩,
    (sign_act _ _ _).trans x.2.2.2⟩
  left_inv L := Subtype.ext (ext_mat fun i j => norm_spec L.1 i j)
  right_inv x := by
    obtain ⟨τ, M, hM, hs⟩ := x
    refine Prod.ext (Equiv.ext fun j => congrArg τ (hM.1 j)) (Subtype.ext ?_)
    exact (norm_act_one τ M).trans (norm_eq hM.1)

/-- **Drisko's theorem.** -/
theorem const_diag_prime (p : ℕ) (hp : p.Prime) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro h
  rw [Nat.card_congr (splitEquiv p 1), Nat.card_congr (splitEquiv p (-1)), Nat.card_prod,
    Nat.card_prod] at h
  have h1 := Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  have h2 := (card_normalSq (p := p) 1).symm.trans (h1 ▸ card_normalSq (p := p) (-1))
  have h3 : ¬ 1 ≡ 0 [MOD p] := fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.modEq_zero_iff_dvd).1 h))
  rcases Int.units_eq_one_or (sign (table p)) with h4 | h4
  · rw [h4] at h2
    exact h3 (by simpa using h2)
  · rw [h4] at h2
    exact h3 (by simpa using h2.symm)

end ConstantDiagonal

namespace EvenOddLatinSquares

/-- Zappa's extension holds for every prime order [Dr98]. This part of [Dr98] remains valid
[SW12, p. 7]. -/
theorem alon_tarsi.variants.const_diag_prime (p : ℕ) (hp : p.Prime) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  exact ConstantDiagonal.const_diag_prime p hp

end EvenOddLatinSquares

end
