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

/-! The statements `kahn_permanent_conjecture.variants.half` and
`kahn_permanent_conjecture.variants.three_quarters` are copied verbatim from
google-deepmind/formal-conjectures (commit cadec7f0d),
FormalConjectures/Other/KahnPermanentConjecture.lean, without the `@[category]` attribute.

* [Yu99] Y. Yu, *The permanent rank of a matrix*, J. Combin. Theory Ser. A 85 (1999),
  pp. 237--242. Theorem numbers refer to the preprint version, DIMACS Technical Report 98-42. -/

open Matrix

namespace KahnPermanentConjecture

end KahnPermanentConjecture

/-!
# The permanent rank of a matrix

Yu (J. Combin. Theory Ser. A 85, 1999): a nonsingular `n × n` matrix has a square submatrix of size at
least `n / 2` with nonzero permanent, and for nonsingular `A` and `B` the matrix `[A B]` has one of
size at least `3 n / 4`.

Both bounds come from one exchange argument (`extend`), as in the paper. Take a `k × k` submatrix with
nonzero permanent and more than `k` linearly independent columns outside it. If no such column extended
it to size `k + 1`, then a combination of these columns that vanishes on the `k` chosen rows would
vanish on every other row as well: in the extended matrix its column has a single entry that can be
nonzero, and the permanent is that entry times the permanent of the submatrix. So the columns would
stay independent after restriction to `k` rows, which is impossible.

For `A` alone this gives `n - k ≤ k` at a maximal submatrix. For `[A B]`, start from a submatrix of `A`
of size `k₀ ≥ n / 2` and add columns of `B` as long as possible: `n - (k - k₀) ≤ k`.
-/

namespace PermanentRank

open Finset Matrix

variable {F : Type*} [Field F]

/-- The permanent of a matrix whose first column vanishes below the corner. -/
theorem permanent_corner {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (h : ∀ a : Fin k, M a.succ 0 = 0) :
    M.permanent = M 0 0 * (M.submatrix Fin.succ Fin.succ).permanent := by
  unfold permanent
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
  rw [sum_eq_zero (s := (univ : Finset (Fin k))) fun a _ => sum_eq_zero fun σ _ => by
    rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero, h a, zero_mul]]
  rw [add_zero, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
  simp [Equiv.Perm.decomposeFin_symm_apply_succ]

/-- The submatrix of `A` on the rows `i, r 0, r 1, …`, preceded by the column `x`. -/
def bord {n k : ℕ} (A : Fin n → Fin k → F) (r : Fin k → Fin n) (i : Fin n) (x : Fin n → F) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  fun a b => Fin.cases (motive := fun _ => F) (x (Fin.cons (α := fun _ => Fin n) i r a))
    (fun b => A (Fin.cons (α := fun _ => Fin n) i r a) b) b

theorem permanent_bord_sum {n k : ℕ} {J : Type*} [Fintype J] (A : Fin n → Fin k → F)
    (r : Fin k → Fin n) (i : Fin n) (g : J → F) (x : J → Fin n → F) :
    (bord A r i (∑ j, g j • x j)).permanent = ∑ j, g j * (bord A r i (x j)).permanent := by
  simp only [permanent, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Fin.prod_univ_succ, bord, Fin.cases_zero, Fin.cases_succ, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]

/-- Independent columns none of which extends a submatrix of size `k` number at most `k`. -/
theorem card_le {n k : ℕ} {J : Type*} [Fintype J] (A : Fin n → Fin k → F) (r : Fin k → Fin n)
    (hr : (Matrix.of fun a b => A (r a) b).permanent ≠ 0) (x : J → Fin n → F)
    (hx : LinearIndependent F x)
    (h : ∀ i, (∀ a, r a ≠ i) → ∀ j, (bord A r i (x j)).permanent = 0) : Fintype.card J ≤ k := by
  have hli : LinearIndependent F fun j a => x j (r a) := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro g hg
    refine hx g (funext fun i => ?_)
    have h0 : ∀ a, (∑ j, g j • x j) (r a) = 0 := fun a => by
      have := congrFun hg a
      simpa using this
    by_cases hi : ∃ a, r a = i
    · obtain ⟨a, rfl⟩ := hi
      exact h0 a
    · have h1 : (bord A r i (∑ j, g j • x j)).permanent = 0 := by
        rw [permanent_bord_sum]
        exact sum_eq_zero fun j _ => by rw [h i (fun a ha => hi ⟨a, ha⟩) j, mul_zero]
      rw [permanent_corner _ fun a => by simpa [bord] using h0 a] at h1
      exact (mul_eq_zero.1 h1).resolve_right hr
  simpa using hli.fintype_card_le_finrank

/-- A submatrix of size `k` with nonzero permanent can be extended by one of more than `k`
independent columns outside it. -/
theorem extend {n k : ℕ} {C J : Type*} [Fintype J] (M : Matrix (Fin n) C F) (r : Fin k ↪ Fin n)
    (c : Fin k ↪ C) (hp : (M.submatrix r c).permanent ≠ 0) (f : J → C) (hf : ∀ j a, c a ≠ f j)
    (hli : LinearIndependent F fun j i => M i (f j)) (hk : k < Fintype.card J) :
    ∃ (j : J) (r' : Fin (k + 1) ↪ Fin n) (c' : Fin (k + 1) ↪ C),
      (M.submatrix r' c').permanent ≠ 0 ∧ c' 0 = f j ∧ ∀ a : Fin k, c' a.succ = c a := by
  by_contra hno
  refine absurd (card_le (fun i b => M i (c b)) r hp _ hli fun i hi j => ?_) (not_le.2 hk)
  by_contra hne
  refine hno ⟨j, ⟨Fin.cons (α := fun _ => Fin n) i r, Fin.cons_injective_iff.2
    ⟨fun ⟨a, ha⟩ => hi a ha, r.injective⟩⟩, ⟨Fin.cons (α := fun _ => C) (f j) c,
    Fin.cons_injective_iff.2 ⟨fun ⟨a, ha⟩ => hf j a ha, c.injective⟩⟩, ?_, rfl, fun a => rfl⟩
  convert hne using 2
  ext a b
  refine Fin.cases ?_ (fun b => ?_) b <;> rfl

theorem exists_max {P : ℕ → Prop} {n : ℕ} (h0 : ∃ k, P k) (hn : ∀ k, P k → k ≤ n) :
    ∃ k, P k ∧ ¬ P (k + 1) := by
  classical
  obtain ⟨k, hk⟩ := h0
  refine ⟨Nat.findGreatest P n, Nat.findGreatest_spec (hn k hk) hk, fun h => ?_⟩
  have := Nat.le_findGreatest (hn _ h) h
  omega

/-- **Yu.** A nonsingular matrix has permanent rank at least `n / 2`. -/
theorem half (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) :
    ∃ k, n ≤ 2 * k ∧ ∃ r c : Fin k ↪ Fin n, (A.submatrix r c).permanent ≠ 0 := by
  obtain ⟨k, ⟨r, c, hp⟩, hmax⟩ := exists_max (n := n)
    (P := fun k => ∃ r c : Fin k ↪ Fin n, (A.submatrix r c).permanent ≠ 0)
    ⟨0, Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, by simp [permanent_isEmpty]⟩
    fun k ⟨r, _⟩ => by simpa using Fintype.card_le_of_embedding r
  refine ⟨k, ?_, r, c, hp⟩
  by_contra hlt
  have hcard : n ≤ Fintype.card {j // ∀ a, c a ≠ j} + k := by
    rw [Fintype.card_subtype]
    calc n = (univ : Finset (Fin n)).card := by simp
      _ ≤ (univ.filter (fun j => ∀ a, c a ≠ j) ∪ univ.image c).card := by
          refine card_le_card fun j _ => ?_
          by_cases h : ∃ a, c a = j
          · exact mem_union_right _ (by simpa using h)
          · exact mem_union_left _ (by simpa using h)
      _ ≤ _ := (card_union_le _ _).trans (by
          have := card_image_le (s := (univ : Finset (Fin k))) (f := c)
          simp only [card_univ, Fintype.card_fin] at this
          omega)
  obtain ⟨_, r', c', hp', -⟩ := extend A r c hp (J := {j // ∀ a, c a ≠ j}) (fun j => j.1)
    (fun j a => j.2 a)
    ((Matrix.linearIndependent_cols_of_det_ne_zero hA).comp _ Subtype.val_injective) (by omega)
  exact hmax ⟨r', c', hp'⟩

/-- **Yu.** For nonsingular `A` and `B`, the matrix `[A B]` has permanent rank at least `3 n / 4`. -/
theorem three_quarters (F : Type) [Field F] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ∃ k, 3 * n ≤ 4 * k ∧ ∃ (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin n ⊕ Fin n),
      ((fromCols A B).submatrix r c).permanent ≠ 0 := by
  obtain ⟨k₀, hk₀, r₀, c₀, hp₀⟩ := half F n A hA
  obtain ⟨k, ⟨r, c, hp, hc⟩, hmax⟩ := exists_max (n := n)
    (P := fun k => ∃ (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin n ⊕ Fin n),
      ((fromCols A B).submatrix r c).permanent ≠ 0 ∧
        (∑ a, if (c a).isRight then 1 else 0) + k₀ = k)
    ⟨k₀, r₀, c₀.trans Function.Embedding.inl, hp₀, by simp⟩
    fun k ⟨r, _⟩ => by simpa using Fintype.card_le_of_embedding r
  refine ⟨k, ?_, r, c, hp⟩
  by_contra hlt
  have hcard : n ≤ Fintype.card {j : Fin n // ∀ a, c a ≠ Sum.inr j} +
      ∑ a, if (c a).isRight then 1 else 0 := by
    rw [Fintype.card_subtype, ← card_filter]
    calc n = (univ : Finset (Fin n)).card := by simp
      _ ≤ (univ.filter (fun j => ∀ a, c a ≠ Sum.inr j) ∪
            (univ.filter fun a => (c a).isRight).image fun a => Sum.elim id id (c a)).card := by
          refine card_le_card fun j _ => ?_
          by_cases h : ∃ a, c a = Sum.inr j
          · obtain ⟨a, ha⟩ := h
            exact mem_union_right _ (mem_image.2 ⟨a, by simp [ha], by simp [ha]⟩)
          · exact mem_union_left _ (by simpa using h)
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  obtain ⟨j, r', c', hp', h0, hs⟩ := extend (fromCols A B) r c hp
    (J := {j : Fin n // ∀ a, c a ≠ Sum.inr j}) (fun j => Sum.inr j.1) (fun j a => j.2 a)
    ((Matrix.linearIndependent_cols_of_det_ne_zero hB).comp _ Subtype.val_injective) (by omega)
  refine hmax ⟨r', c', hp', ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [h0, hs, Sum.isRight_inr, ite_true]
  omega

end PermanentRank

namespace KahnPermanentConjecture

/-- A nonsingular $n \times n$ matrix has a $k \times k$ submatrix with nonzero permanent for
some $k \ge n/2$ [Yu99, Theorem 1.3]. -/
theorem kahn_permanent_conjecture.variants.half (F : Type) [Field F] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) :
    ∃ k, n ≤ 2 * k ∧ ∃ r c : Fin k ↪ Fin n, (A.submatrix r c).permanent ≠ 0 := by
  exact PermanentRank.half F n A hA

/-- For nonsingular $n \times n$ matrices $A$ and $B$, the matrix $[A \; B]$ has a $k \times k$
submatrix with nonzero permanent for some $k \ge 3n/4$ [Yu99, Theorem 2.3]. -/
theorem kahn_permanent_conjecture.variants.three_quarters (F : Type) [Field F] (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ∃ k, 3 * n ≤ 4 * k ∧ ∃ (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin n ⊕ Fin n),
      ((fromCols A B).submatrix r c).permanent ≠ 0 := by
  exact PermanentRank.three_quarters F n A B hA hB

end KahnPermanentConjecture

end
