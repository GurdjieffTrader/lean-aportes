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

/-! `SimpleGraph.hypercube` is copied from google-deepmind/formal-conjectures (commit e67fd72ee),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean. Only the proof that adjacency
is symmetric is different: the original one, `by simp [eq_comm]`, leaves an auxiliary lemma with the
name of the module, which Comparator would read as a difference. The statement
`ruskey_savage.variants.two_factor` is copied verbatim from
FormalConjectures/Other/RuskeySavage.lean at the same commit, without the `@[category]` attribute.

* [Fi19] Fink, J. (2019). "Matchings extend into 2-factors in hypercubes." *Combinatorica* 39,
  pp. 77--84.

The proof here writes down a fractional 2-factor and rounds it. Give every edge of `Qₙ` the weight
`2 / n`. For every 4-cycle of `Qₙ` that contains an edge of the matching `M`, add
`δ = (n - 2) / (n (n - 1))` to that edge and to the opposite one, and subtract `δ` from the other
two. The sum at every vertex stays equal to `2`. An edge of `M` lies in `n - 1` such 4-cycles
and gets weight `2 / n + (n - 1) δ = 1`. Any other edge loses `δ` at most twice, once for each end
that `M` covers, so its weight stays between `2 / n - 2 δ ≥ 0` and `1` (`weight_nonneg`,
`weight_le_one`). Since `Qₙ` is bipartite, a weighting by numbers in `[0, 1]` with integer sums at
the vertices can be rounded to a `0`-`1` weighting with the same sums that keeps the edges of weight
`1` (`exists_rounding`, from Hall's theorem). The edges of weight `1` after rounding form a 2-factor
that contains `M`.
-/

namespace SimpleGraph

open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)).trans h
  loopless.irrefl _ := by simp

end SimpleGraph

open Finset SimpleGraph

namespace RuskeySavage

/-! ### Rounding a fractional 2-factor of a bipartite graph -/

/-- A nonnegative matrix with all row and column sums equal to `1` has a bijection between its
rows and columns supported on nonzero entries. -/
theorem exists_bijective_support {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → κ → ℚ) (h0 : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ j, ∑ i, w i j = 1) :
    ∃ f : ι → κ, Function.Bijective f ∧ ∀ i, w i (f i) ≠ 0 := by
  classical
  have hall : ∀ s : Finset ι, #s ≤ #(s.biUnion fun i ↦ {j | w i j ≠ 0}) := by
    intro s
    set T := s.biUnion fun i ↦ ({j | w i j ≠ 0} : Finset κ) with hT
    have h1 : (#s : ℚ) = ∑ i ∈ s, ∑ j ∈ T, w i j := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_one, ← hr i]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      by_contra hne
      exact hj (Finset.mem_biUnion.2 ⟨i, hi, by simpa using hne⟩)
    have h2 : ∑ i ∈ s, ∑ j ∈ T, w i j ≤ (#T : ℚ) := by
      rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Nat.cast_one, ← hc j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ h0 i j
    exact_mod_cast h1.trans_le h2
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hcard : Fintype.card ι = Fintype.card κ := by
    have h : ∑ i, ∑ j, w i j = ∑ j, ∑ i, w i j := Finset.sum_comm
    simp only [hr, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩,
    fun i ↦ by simpa using hm i⟩

/-- The matrix of the capacity gadget: every pair `(a, b)` appears once as a row and once as a
column, and every vertex appears twice. -/
def gadget {α β : Type*} [DecidableEq α] [DecidableEq β] (x : α → β → ℚ) :
    (α × Fin 2) ⊕ (α × β) → (β × Fin 2) ⊕ (α × β) → ℚ
  | .inl _, .inl _ => 0
  | .inl p, .inr e => if p.1 = e.1 then x e.1 e.2 / 2 else 0
  | .inr e, .inl q => if q.1 = e.2 then x e.1 e.2 / 2 else 0
  | .inr e, .inr e' => if e = e' then 1 - x e.1 e.2 else 0

/-- A matrix with entries in `[0, 1]` and all row and column sums equal to `2` can be rounded to a
`0`-`1` matrix with the same sums, keeping the entries equal to `0` or `1`. -/
theorem exists_rounding {α β : Type*} [Fintype α] [Fintype β] (x : α → β → ℚ)
    (h0 : ∀ a b, 0 ≤ x a b) (h1 : ∀ a b, x a b ≤ 1) (hr : ∀ a, ∑ b, x a b = 2)
    (hc : ∀ b, ∑ a, x a b = 2) :
    ∃ F : α → β → Prop, (∀ a, {b | F a b}.ncard = 2) ∧ (∀ b, {a | F a b}.ncard = 2) ∧
      (∀ a b, F a b → x a b ≠ 0) ∧ ∀ a b, x a b = 1 → F a b := by
  classical
  obtain ⟨f, ⟨hinj, hsurj⟩, hf⟩ := exists_bijective_support (gadget x)
    (by
      rintro (p | e) (q | e') <;> simp only [gadget]
      · exact le_rfl
      · split_ifs
        · exact div_nonneg (h0 _ _) (by norm_num)
        · exact le_rfl
      · split_ifs
        · exact div_nonneg (h0 _ _) (by norm_num)
        · exact le_rfl
      · split_ifs
        · exact sub_nonneg.2 (h1 _ _)
        · exact le_rfl)
    (by
      rintro (p | e)
      · simp [gadget, Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_div, hr]
      · simp [gadget, Fintype.sum_sum_type, Fintype.sum_prod_type, -Finset.sum_const,
          Fin.sum_univ_two, Finset.sum_add_distrib])
    (by
      rintro (q | e)
      · simp [gadget, Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_div, hc]
      · simp [gadget, Fintype.sum_sum_type, Fintype.sum_prod_type, -Finset.sum_const,
          Fin.sum_univ_two, Finset.sum_add_distrib])
  have row : ∀ a (i : Fin 2), ∃ b, f (.inl (a, i)) = .inr (a, b) := by
    intro a i
    have h := hf (.inl (a, i))
    rcases hy : f (.inl (a, i)) with q | ⟨a', b⟩
    · simp [hy, gadget] at h
    · rw [hy] at h
      have : a = a' := by
        by_contra hne
        simp [gadget, hne] at h
      exact ⟨b, by rw [this]⟩
  have edge : ∀ a b, f (.inr (a, b)) = .inr (a, b) ∨
      (∃ j, f (.inr (a, b)) = .inl (b, j)) ∧ x a b ≠ 0 := by
    intro a b
    have h := hf (.inr (a, b))
    rcases hy : f (.inr (a, b)) with ⟨b', j⟩ | e
    · rw [hy] at h
      have hb : b' = b := by
        by_contra hne
        simp [gadget, hne] at h
      subst hb
      exact .inr ⟨⟨j, rfl⟩, fun hx ↦ by simp [gadget, hx] at h⟩
    · rw [hy] at h
      left
      by_contra hne
      have : (a, b) ≠ e := fun he ↦ hne (by rw [he])
      simp [gadget, this] at h
  choose g hg using row
  have col : ∀ b (j : Fin 2), ∃ a, f (.inr (a, b)) = .inl (b, j) := by
    intro b j
    obtain ⟨y, hy⟩ := hsurj (.inl (b, j))
    rcases y with ⟨a, i⟩ | ⟨a, b'⟩
    · simp [hg] at hy
    · rcases edge a b' with h | ⟨⟨j', h⟩, -⟩
      · simp [h] at hy
      · rw [h] at hy
        obtain ⟨rfl, rfl⟩ : b' = b ∧ j' = j := by simpa using hy
        exact ⟨a, h⟩
  choose k hk using col
  refine ⟨fun a b ↦ f (.inr (a, b)) ≠ .inr (a, b), fun a ↦ ?_, fun b ↦ ?_, fun a b h ↦ ?_,
    fun a b hx hF ↦ ?_⟩
  · have : {b | f (.inr (a, b)) ≠ .inr (a, b)} = Set.range (g a) := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · intro hF
        obtain ⟨y, hy⟩ := hsurj (.inr (a, b))
        rcases y with ⟨a', i⟩ | ⟨a', b'⟩
        · rw [hg] at hy
          obtain ⟨rfl, h⟩ : a' = a ∧ g a' i = b := by simpa using hy
          exact ⟨i, h⟩
        · rcases edge a' b' with h | ⟨⟨j, h⟩, -⟩
          · have he : (a', b') = (a, b) := by
              rw [h] at hy
              simpa using hy
            rw [he] at hy
            exact absurd hy hF
          · simp [h] at hy
      · rintro ⟨i, rfl⟩ h
        have := hinj (h.trans (hg a i).symm)
        simp at this
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ ?_]
    · simp [Set.ncard_univ]
    · intro i j hij
      have := hinj ((hg a i).trans (by rw [hij]; exact (hg a j).symm))
      simpa using this
  · have : {a | f (.inr (a, b)) ≠ .inr (a, b)} = Set.range (k b) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · intro hF
        rcases edge a b with h | ⟨⟨j, h⟩, -⟩
        · exact absurd h hF
        · have := hinj ((hk b j).trans h.symm)
          exact ⟨j, by simpa using this⟩
      · rintro ⟨j, rfl⟩ h
        rw [hk] at h
        simp at h
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ ?_]
    · simp [Set.ncard_univ]
    · intro i j hij
      have h : (Sum.inl (b, i) : (β × Fin 2) ⊕ (α × β)) = .inl (b, j) := by
        rw [← hk b i, ← hk b j, hij]
      simpa using h
  · rcases edge a b with h' | ⟨-, h'⟩
    · exact absurd h' h
    · exact h'
  · have h := hf (.inr (a, b))
    rw [hF] at h
    simp [gadget, hx] at h

/-! ### The hypercube -/

variable {n : ℕ}

/-- The neighbour of `v` in direction `i`. -/
def flip (v : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update v i (!v i)

theorem flip_same (v : Fin n → Bool) (i : Fin n) : flip v i i = !v i := by simp [flip]

theorem flip_of_ne (v : Fin n → Bool) {i j : Fin n} (h : j ≠ i) : flip v i j = v j := by
  simp [flip, h]

theorem flip_flip (v : Fin n → Bool) (i : Fin n) : flip (flip v i) i = v := by
  ext j
  by_cases h : j = i
  · subst h; simp [flip_same]
  · simp [flip_of_ne _ h]

theorem flip_comm (v : Fin n → Bool) (i j : Fin n) : flip (flip v i) j = flip (flip v j) i := by
  by_cases hij : i = j
  · rw [hij]
  ext k
  by_cases hi : k = i
  · subst hi; simp [flip_same, flip_of_ne _ hij]
  · by_cases hj : k = j
    · subst hj; simp [flip_same, flip_of_ne _ hi]
    · simp [flip_of_ne _ hi, flip_of_ne _ hj]

theorem flip_injective (v : Fin n → Bool) : Function.Injective (flip v) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  rw [flip_same, flip_of_ne _ hij] at this
  simp at this

theorem adj_iff {u v : Fin n → Bool} : (hypercube n).Adj u v ↔ ∃ i, v = flip u i := by
  change #{i | u i ≠ v i} = 1 ↔ _
  rw [Finset.card_eq_one]
  refine exists_congr fun i ↦ ?_
  constructor
  · intro h
    ext j
    have hj := Finset.ext_iff.1 h j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
    by_cases hji : j = i
    · subst hji
      have := hj.2 rfl
      rw [flip_same]
      revert this
      cases u j <;> cases v j <;> simp
    · rw [flip_of_ne _ hji]
      by_contra hne
      exact hji (hj.1 (Ne.symm hne))
  · rintro rfl
    ext j
    by_cases hji : j = i
    · subst hji; simp [flip_same]
    · simp [flip_of_ne _ hji, hji]

/-- The sign of a vertex, which gives the two sides of the hypercube. -/
def sign (v : Fin n → Bool) : ℤ := ∏ i, if v i then -1 else 1

theorem sign_flip (v : Fin n → Bool) (i : Fin n) : sign (flip v i) = -sign v := by
  unfold sign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase univ (fun i ↦ if v i then (-1 : ℤ) else 1) (Finset.mem_univ i)]
  have : ∏ j ∈ univ.erase i, (if flip v i j then (-1 : ℤ) else 1) =
      ∏ j ∈ univ.erase i, if v j then (-1 : ℤ) else 1 :=
    Finset.prod_congr rfl fun j hj ↦ by rw [flip_of_ne _ (Finset.ne_of_mem_erase hj)]
  rw [this, flip_same]
  cases v i <;> simp

theorem sign_ne_zero (v : Fin n → Bool) : sign v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ ↦ by split_ifs <;> norm_num

/-- The even side of the hypercube. -/
def IsEven (v : Fin n → Bool) : Prop := 0 < sign v

theorem isEven_flip (v : Fin n → Bool) (i : Fin n) : IsEven (flip v i) ↔ ¬ IsEven v := by
  unfold IsEven
  rw [sign_flip]
  have := sign_ne_zero v
  omega

/-! ### The weights -/

section Weights

variable (m : (Fin n → Bool) → Fin n → Prop)

open Classical in
/-- The contribution to the edge at `v` in direction `i` of the square at `v` in directions `i`
and `j`: `1` if the square has an edge of the matching in direction `i`, `-1` if it has one in
direction `j`, and `0` otherwise. -/
noncomputable def square (v : Fin n → Bool) (i j : Fin n) : ℚ :=
  (if m v i ∨ m (flip v j) i then 1 else 0) - if m v j ∨ m (flip v i) j then 1 else 0

/-- The weight of the edge at `v` in direction `i`. -/
noncomputable def weight (v : Fin n → Bool) (i : Fin n) : ℚ :=
  2 / n + (n - 2) / (n * (n - 1)) * ∑ j, square m v i j

theorem sum_weight (hn : 2 ≤ n) (v : Fin n → Bool) : ∑ i, weight m v i = 2 := by
  have h : ∑ i, ∑ j, square m v i j = 0 := by
    have h1 : ∑ i, ∑ j, square m v i j = ∑ i, ∑ j, square m v j i := Finset.sum_comm
    have h2 : ∑ i, ∑ j, square m v j i = -∑ i, ∑ j, square m v i j := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [square]; ring
    linarith
  have hn' : (n : ℚ) ≠ 0 := by positivity
  simp only [weight, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  simp
  field_simp

variable (hs : ∀ v i, m v i → m (flip v i) i) (hu : ∀ v i j, m v i → m v j → i = j)

include hs in
theorem weight_flip (v : Fin n → Bool) (i : Fin n) : weight m (flip v i) i = weight m v i := by
  classical
  have hs' : ∀ v i, m (flip v i) i ↔ m v i := fun v i ↦
    ⟨fun h ↦ by simpa [flip_flip] using hs _ _ h, hs v i⟩
  unfold weight
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : m (flip v i) i ∨ m (flip (flip v i) j) i ↔ m v i ∨ m (flip v j) i := by
    rw [flip_comm, hs', hs']
  have h2 : m (flip v i) j ∨ m (flip (flip v i) i) j ↔ m v j ∨ m (flip v i) j := by
    rw [flip_flip, or_comm]
  exact congrArg₂ (· - ·) (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

include hs hu in
theorem weight_of_mem (hn : 2 ≤ n) {v : Fin n → Bool} {i : Fin n} (h : m v i) :
    weight m v i = 1 := by
  have hsq : ∀ j, square m v i j = if j = i then 0 else 1 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [square]
    · have h1 : ¬ m v j := fun h' ↦ hj (hu _ _ _ h' h)
      have h2 : ¬ m (flip v i) j := fun h' ↦ hj (hu _ _ _ h' (hs _ _ h))
      simp [square, h, h1, h2, hj]
  have hsum : ∑ j, square m v i j = n - 1 := by
    simp only [hsq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℚ)) fun j hj ↦ by
      simp [Finset.ne_of_mem_erase hj]]
    simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h3 : (n : ℚ) ≠ 0 := by positivity
  have h4 : (n : ℚ) - 1 ≠ 0 := by linarith
  rw [weight, hsum]
  field_simp
  ring

theorem weight_le_one (hn : 2 ≤ n) (v : Fin n → Bool) (i : Fin n) : weight m v i ≤ 1 := by
  have hsq : ∀ j, square m v i j ≤ if j = i then 0 else 1 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [square]
    · simp only [square, hj, ite_false]
      split_ifs <;> norm_num
  have hsum : ∑ j, square m v i j ≤ n - 1 := by
    refine (Finset.sum_le_sum fun j _ ↦ hsq j).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℚ)) fun j hj ↦ by
      simp [Finset.ne_of_mem_erase hj]]
    simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℚ) < n := by positivity
  have h4 : (0 : ℚ) < n - 1 := by linarith
  have hd : (0 : ℚ) ≤ (n - 2) / (n * (n - 1)) := div_nonneg (by linarith) (by positivity)
  calc weight m v i ≤ 2 / n + (n - 2) / (n * (n - 1)) * (n - 1) := by
        unfold weight; gcongr
    _ = 1 := by field_simp; ring

include hu in
theorem weight_nonneg (hn : 2 ≤ n) (v : Fin n → Bool) (i : Fin n) : 0 ≤ weight m v i := by
  classical
  have hone : ∀ u : Fin n → Bool, ∑ j, (if m u j then (1 : ℚ) else 0) ≤ 1 := by
    intro u
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb ↦
      hu u a b (by simpa using ha) (by simpa using hb)
  have hsum : -2 ≤ ∑ j, square m v i j := by
    have h : ∑ j, -((if m v j then (1 : ℚ) else 0) + if m (flip v i) j then 1 else 0) ≤
        ∑ j, square m v i j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      unfold square
      by_cases h1 : m v j <;> by_cases h2 : m (flip v i) j <;> simp only [h1, h2] <;>
        split_ifs <;> norm_num
      simp_all
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib] at h
    linarith [hone v, hone (flip v i)]
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℚ) < n := by positivity
  have h4 : (0 : ℚ) < n - 1 := by linarith
  have hd : (0 : ℚ) ≤ (n - 2) / (n * (n - 1)) := div_nonneg (by linarith) (by positivity)
  calc (0 : ℚ) ≤ 2 / (n * (n - 1)) := by positivity
    _ = 2 / n + (n - 2) / (n * (n - 1)) * (-2) := by field_simp; ring
    _ ≤ weight m v i := by unfold weight; gcongr

end Weights

/-- Every matching of $Q_n$, $n \ge 2$, extends to a $2$-factor, that is, a spanning subgraph
in which every vertex has degree $2$ [Fi19]. -/
theorem ruskey_savage.variants.two_factor (n : ℕ) (hn : 2 ≤ n) (M : (hypercube n).Subgraph)
    (hM : M.IsMatching) :
    ∃ F : (hypercube n).Subgraph, F.IsSpanning ∧ (∀ v, (F.neighborSet v).ncard = 2) ∧
      M.edgeSet ⊆ F.edgeSet := by
  classical
  set m : (Fin n → Bool) → Fin n → Prop := fun v i ↦ M.Adj v (flip v i) with hm
  have hs : ∀ v i, m v i → m (flip v i) i := fun v i h ↦ by
    simpa [hm, flip_flip] using h.symm
  have hu : ∀ v i j, m v i → m v j → i = j := fun v i j h h' ↦
    flip_injective v (hM.eq_of_adj_left h h')
  let A := {v : Fin n → Bool // IsEven v}
  let B := {v : Fin n → Bool // ¬ IsEven v}
  let x : A → B → ℚ := fun a b ↦ ∑ i, if flip a.1 i = b.1 then weight m a.1 i else 0
  have hx : ∀ (a : A) (b : B) i, flip a.1 i = b.1 → x a b = weight m a.1 i := by
    intro a b i h
    simp only [x]
    rw [Finset.sum_eq_single i]
    · simp [h]
    · intro j _ hj
      rw [ite_eq_right]
      exact fun h' ↦ hj (flip_injective _ (h'.trans h.symm))
    · simp
  have hx' : ∀ (a : A) (b : B), x a b ≠ 0 → ∃ i, flip a.1 i = b.1 := by
    intro a b h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨i, by by_contra hne; simp [hne] at hi⟩
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_rounding x
    (fun a b ↦ Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact weight_nonneg m hu hn _ _
      · exact le_rfl)
    (fun a b ↦ by
      by_cases h : x a b = 0
      · rw [h]; exact zero_le_one
      · obtain ⟨i, hi⟩ := hx' a b h
        rw [hx a b i hi]
        exact weight_le_one m hn _ _)
    (fun a ↦ by
      simp only [x]
      rw [Finset.sum_comm, ← sum_weight m hn a.1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single ⟨flip a.1 i, by rw [isEven_flip]; exact not_not.2 a.2⟩]
      · simp
      · intro b _ hb
        rw [ite_eq_right]
        exact fun h ↦ hb (Subtype.ext h.symm)
      · simp)
    (fun b ↦ by
      simp only [x]
      rw [Finset.sum_comm, ← sum_weight m hn b.1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single ⟨flip b.1 i, by rw [isEven_flip]; exact b.2⟩]
      · simp [flip_flip, weight_flip m hs]
      · intro a _ ha
        rw [ite_eq_right]
        exact fun h ↦ ha (Subtype.ext (by simp [← h, flip_flip]))
      · simp)
  have hadj : ∀ a b, F a b → (hypercube n).Adj a.1 b.1 := fun a b h ↦ by
    obtain ⟨i, hi⟩ := hx' a b (hF3 a b h)
    exact adj_iff.2 ⟨i, hi.symm⟩
  let H : (hypercube n).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ ∃ a b, F a b ∧ (u = a.1 ∧ v = b.1 ∨ u = b.1 ∧ v = a.1)
      adj_sub := by
        rintro u v ⟨a, b, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hadj a b h
        · exact (hadj a b h).symm
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨by
        rintro u v ⟨a, b, h, h' | h'⟩
        · exact ⟨a, b, h, .inr h'.symm⟩
        · exact ⟨a, b, h, .inl h'.symm⟩⟩ }
  refine ⟨H, fun v ↦ Set.mem_univ v, fun v ↦ ?_, ?_⟩
  · by_cases hv : IsEven v
    · have : H.neighborSet v = Subtype.val '' {b | F ⟨v, hv⟩ b} := by
        ext w
        constructor
        · rintro ⟨a, b, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨b, h, rfl⟩
          · exact absurd hv b.2
        · rintro ⟨b, h, rfl⟩
          exact ⟨_, b, h, .inl ⟨rfl, rfl⟩⟩
      rw [this, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hF1 _
    · have : H.neighborSet v = Subtype.val '' {a | F a ⟨v, hv⟩} := by
        ext w
        constructor
        · rintro ⟨a, b, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact absurd a.2 hv
          · exact ⟨a, h, rfl⟩
        · rintro ⟨a, h, rfl⟩
          exact ⟨a, _, h, .inr ⟨rfl, rfl⟩⟩
      rw [this, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hF2 _
  · have key : ∀ u v, M.Adj u v → IsEven u → H.Adj u v := by
      intro u v h hev
      obtain ⟨i, rfl⟩ := adj_iff.1 h.adj_sub
      have hb : ¬ IsEven (flip u i) := by rw [isEven_flip]; exact not_not.2 hev
      refine ⟨⟨u, hev⟩, ⟨_, hb⟩, hF4 _ _ ?_, .inl ⟨rfl, rfl⟩⟩
      rw [hx ⟨u, hev⟩ ⟨_, hb⟩ i rfl]
      exact weight_of_mem m hs hu hn h
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro h
      rw [Subgraph.mem_edgeSet] at h ⊢
      by_cases hev : IsEven u
      · exact key u v h hev
      · refine (key v u h.symm ?_).symm
        obtain ⟨i, rfl⟩ := adj_iff.1 h.adj_sub
        rw [isEven_flip]
        exact hev

end RuskeySavage
