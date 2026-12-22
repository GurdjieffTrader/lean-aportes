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

@[expose] public noncomputable section

/-! # Fractional packings of shortest directed cycles

Let `G` be a digraph on a finite set without directed cycles of length at most `m`, and put
`n = m + 1`. A fractional packing of cycles of length `n` with total weight `F` gives a random closed
walk `(x₀, …, x_{n-1})`: choose a cycle with probability proportional to its weight and a uniform
starting point. Every arc is the pair `(x_i, x_{i+1})` with probability at most `1 / (n F)`, so each of
these pairs has entropy at least `log (n F)`.

Among all the distributions on `n`-tuples with the same consecutive pairs `(x_i, x_{i+1})`, take one of
largest entropy (`exists_max`). Fix a distance `d` with `2 ≤ d ≤ n - 2`. Given `(x_j, x_{j+d})`, the two
arcs of the index cycle that join `j` and `j + d` can be resampled independently without changing the
consecutive pairs, and that does not lower the entropy, so in the maximal distribution they are already
independent. This writes the entropy of the whole tuple as `H(I) + H(J) - H(x_j, x_{j+d})`. Comparing
with submodularity for the same arcs displaced by one step, and adding over all `j`, the entropies of
the pairs at distance `d` add up to at least the entropies of the consecutive pairs (`exists_max`), so
some pair at distance `d` has entropy at least `log (n F)` and takes at least `n F` values (`packing`).

Such a value `(u, v)` has a walk of length `d` from `u` to `v` and one of length `n - d` back. Since `G`
is `m`-free, `u` and `v` are distinct and nonadjacent, and the pair determines `d`. There are `m - 2`
distances, so `(m - 2) n F` is at most the number of ordered nonadjacent pairs, `2 γ(G)`.
-/

open Finset Real

universe u

namespace ShortCyclePacking

/-- `c` is a closed walk of length `n` in `G`: there is an arc from `c i` to `c (i + 1)` for every `i`,
with indices modulo `n`. -/
def IsClosedWalk {V : Type*} {n : ℕ} (G : Digraph V) (c : ZMod n → V) : Prop :=
  ∀ i, G.Adj (c i) (c (i + 1))

/-- `G` is `m`-free: it has no directed cycle of length at most `m`. Loops are cycles of length `1`
and pairs of opposite arcs are cycles of length `2`. -/
def IsFree {V : Type*} (G : Digraph V) (m : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → ¬ ∃ c : ZMod k → V, Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i + 1))

/-- The graph of the pairs of distinct vertices that are joined by no arc. -/
def nonAdjGraph {V : Type*} (G : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `γ(G)`: the number of unordered pairs of distinct vertices that are joined by no arc. -/
def nonAdjCount {V : Type*} (G : Digraph V) : ℕ := (nonAdjGraph G).edgeSet.ncard

section Marginals
variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

open scoped Classical in
/-- The image of the weight `p` under `g`. -/
def M (p : Ω → ℝ) (g : Ω → α) (a : α) : ℝ := ∑ ω with g ω = a, p ω

/-- Entropy of the image of `p` under `g`. -/
def H (p : Ω → ℝ) (g : Ω → α) : ℝ := ∑ a, negMulLog (M p g a)

lemma sum_M (p : Ω → ℝ) (g : Ω → α) (F : α → ℝ) : ∑ a, F a * M p g a = ∑ ω, F (g ω) * p ω := by
  classical
  rw [← Finset.sum_fiberwise univ g (fun ω => F (g ω) * p ω)]
  refine sum_congr rfl fun a _ => ?_
  rw [M, mul_sum]
  refine sum_congr (by ext; simp) fun ω hω => ?_
  rw [(mem_filter.1 hω).2]

lemma M_eq (p : Ω → ℝ) (g : Ω → α) (a : α) [DecidableEq α] :
    M p g a = ∑ ω, (if g ω = a then (1 : ℝ) else 0) * p ω := by
  classical
  rw [M, sum_filter]; refine sum_congr rfl fun ω _ => ?_
  by_cases h : g ω = a <;> simp [h]

lemma M_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : Ω → α) (a : α) : 0 ≤ M p g a :=
  sum_nonneg fun ω _ => hp ω

lemma le_M {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : Ω → α) (ω : Ω) : p ω ≤ M p g (g ω) := by
  classical
  exact single_le_sum (f := p) (fun i _ => hp i) (by simp)

lemma exists_of_M {p : Ω → ℝ} {g : Ω → α} {a : α} (h : M p g a ≠ 0) : ∃ ω, g ω = a ∧ p ω ≠ 0 := by
  classical
  obtain ⟨ω, h1, h2⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨ω, (mem_filter.1 h1).2, h2⟩

lemma H_eq (p : Ω → ℝ) (g : Ω → α) : H p g = ∑ ω, -(log (M p g (g ω)) * p ω) := by
  rw [sum_neg_distrib, ← sum_M p g (fun a => log (M p g a)), ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [negMulLog]; ring

lemma sum_M_one (p : Ω → ℝ) (g : Ω → α) : ∑ a, M p g a = ∑ ω, p ω := by
  simpa using sum_M p g (fun _ => 1)

/-- If every image has weight at most `1 / L`, the entropy is at least `log L`. -/
lemma log_le_H {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) (g : Ω → α) {L : ℝ} (hL : 0 < L)
    (h : ∀ a, M p g a ≤ 1 / L) : log L ≤ H p g := by
  rw [H_eq, ← mul_one (log L), ← h1, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rcases (hp ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h2 : 0 < M p g (g ω) := h0.trans_le (le_M hp g ω)
    have h3 := log_le_log h2 (h (g ω))
    rw [one_div, log_inv] at h3
    nlinarith

/-- An image supported on `T` has entropy at most `log T.card`. -/
lemma H_le_log {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) (g : Ω → α) (T : Finset α)
    (h : ∀ ω, p ω ≠ 0 → g ω ∈ T) : H p g ≤ log T.card := by
  classical
  have hM : ∀ a ∉ T, M p g a = 0 := by
    intro a ha; by_contra h0
    obtain ⟨ω, rfl, h2⟩ := exists_of_M h0
    exact ha (h ω h2)
  have hs : ∑ a ∈ T, M p g a = 1 := by
    rw [← h1, ← sum_M_one p g]
    exact sum_subset (subset_univ _) fun a _ ha => hM a ha
  have hc : (0 : ℝ) < T.card := by
    rcases T.eq_empty_or_nonempty with rfl | h0
    · simp at hs
    · exact_mod_cast h0.card_pos
  have hH : H p g = ∑ a ∈ T, negMulLog (M p g a) :=
    (sum_subset (subset_univ _) fun a _ ha => by simp [hM a ha]).symm
  have key : ∀ a ∈ T, negMulLog (M p g a) ≤ log T.card * M p g a + (1 / T.card - M p g a) := by
    intro a _
    rcases (M_nonneg hp g a).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h2 := log_le_sub_one_of_pos (show 0 < 1 / (T.card * M p g a) by positivity)
      rw [one_div, log_inv, log_mul hc.ne' h0.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h0.le
      have h4 : M p g a * ((T.card * M p g a)⁻¹ - 1) = 1 / T.card - M p g a := by field_simp
      rw [h4] at h3
      rw [negMulLog]; nlinarith
  rw [hH]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, hs, sum_sub_distrib, hs, sum_const, nsmul_eq_mul]
  have : (T.card : ℝ) * (1 / T.card) = 1 := by field_simp
  linarith

end Marginals

section Glue
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]

/-- Restriction to a set of indices. -/
def r (I : Finset ι) (ω : ι → V) : I → V := fun k => ω k

/-- The conditionally independent recombination of the two restrictions of `p` to `I` and `J`. -/
def K (p : (ι → V) → ℝ) (I J D : Finset ι) (ω : ι → V) : ℝ :=
  M p (r I) (r I ω) * M p (r J) (r J ω) / M p (r D) (r D ω)

variable {p : (ι → V) → ℝ} {I J D : Finset ι}

lemma K_comm (p : (ι → V) → ℝ) (I J D : Finset ι) : K p I J D = K p J I D := by
  ext ω; simp only [K]; rw [mul_comm (M p (r I) _)]

lemma K_nonneg (hp : ∀ ω, 0 ≤ p ω) (ω : ι → V) : 0 ≤ K p I J D ω :=
  div_nonneg (mul_nonneg (M_nonneg hp _ _) (M_nonneg hp _ _)) (M_nonneg hp _ _)

lemma M_fiber (hU : ∀ k, k ∈ I ∨ k ∈ J) (hD : ∀ k, k ∈ D ↔ k ∈ I ∧ k ∈ J) (ω₀ : ι → V) [DecidableEq V] :
    ∑ ω with r I ω = r I ω₀, M p (r J) (r J ω) = M p (r D) (r D ω₀) := by
  classical
  have h1 : M p (r D) (r D ω₀) = ∑ c : J → V with (∀ k (h : k ∈ J), k ∈ I → c ⟨k, h⟩ = ω₀ k),
      M p (r J) c := by
    rw [M_eq, sum_filter]
    have := sum_M p (r J) (fun c => if (∀ k (h : k ∈ J), k ∈ I → c ⟨k, h⟩ = ω₀ k) then (1 : ℝ) else 0)
    simp only [ite_mul, one_mul, zero_mul] at this ⊢
    rw [this]
    refine sum_congr rfl fun ω _ => ?_
    have : (r D ω = r D ω₀) ↔ ∀ k (h : k ∈ J), k ∈ I → r J ω ⟨k, h⟩ = ω₀ k := by
      constructor
      · intro h k hk hk'
        exact congrFun h ⟨k, (hD k).2 ⟨hk', hk⟩⟩
      · intro h; ext ⟨k, hk⟩
        exact h k ((hD k).1 hk).2 ((hD k).1 hk).1
    simp only [this]
  rw [h1]
  refine sum_bij' (fun ω _ => r J ω) (fun c _ k => if h : k ∈ J then c ⟨k, h⟩ else ω₀ k) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    intro k hk hk'
    exact congrFun hω ⟨k, hk'⟩
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    ext ⟨k, hk⟩
    by_cases h : k ∈ J
    · simp [r, h, hc k h hk]
    · simp [r, h]
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    ext k
    by_cases h : k ∈ J
    · simp [r, h]
    · have := congrFun hω ⟨k, (hU k).resolve_right h⟩
      simp only [r] at this
      simp [h, this]
  · intro c _
    ext ⟨k, hk⟩
    simp [r, hk]
  · intro ω _; rfl

lemma sum_K (hp : ∀ ω, 0 ≤ p ω) (hU : ∀ k, k ∈ I ∨ k ∈ J) (hD : ∀ k, k ∈ D ↔ k ∈ I ∧ k ∈ J)
    (F : (I → V) → ℝ) : ∑ ω, F (r I ω) * K p I J D ω = ∑ ω, F (r I ω) * p ω := by
  classical
  rw [← sum_M p (r I) F, ← Finset.sum_fiberwise univ (r I) (fun ω => F (r I ω) * K p I J D ω)]
  refine sum_congr rfl fun a _ => ?_
  by_cases hV : ∃ ω₀ : ι → V, r I ω₀ = a
  · obtain ⟨ω₀, rfl⟩ := hV
    have hDI : ∀ ω, r I ω = r I ω₀ → r D ω = r D ω₀ := by
      intro ω h; ext ⟨k, hk⟩
      exact congrFun h ⟨k, ((hD k).1 hk).1⟩
    have h1 : ∑ ω with r I ω = r I ω₀, F (r I ω) * K p I J D ω =
        F (r I ω₀) * (M p (r I) (r I ω₀) / M p (r D) (r D ω₀)) *
          ∑ ω with r I ω = r I ω₀, M p (r J) (r J ω) := by
      rw [mul_sum]
      refine sum_congr rfl fun ω hω => ?_
      have h := (mem_filter.1 hω).2
      rw [K, h, hDI ω h]; ring
    rw [h1, M_fiber hU hD]
    by_cases h0 : M p (r D) (r D ω₀) = 0
    · have h2 : M p (r I) (r I ω₀) = 0 := by
        by_contra h3
        obtain ⟨ω, h4, h5⟩ := exists_of_M h3
        have h6 := le_M hp (r D) ω
        rw [hDI ω h4, h0] at h6
        exact h5 (le_antisymm h6 (hp ω))
      rw [h0, h2]; simp
    · field_simp
  · have h2 : (univ.filter fun ω : ι → V => r I ω = a) = ∅ :=
      filter_eq_empty_iff.2 fun ω _ h => hV ⟨ω, h⟩
    have h3 : M p (r I) a = 0 := by
      by_contra h3
      obtain ⟨ω, h4, -⟩ := exists_of_M h3
      exact hV ⟨ω, h4⟩
    rw [h2, h3]; simp

/-- Entropy of `p` itself. -/
def h₀ (p : (ι → V) → ℝ) : ℝ := ∑ ω, negMulLog (p ω)

lemma K_pos (hp : ∀ ω, 0 ≤ p ω) {ω : ι → V} (h : K p I J D ω ≠ 0) :
    0 < M p (r I) (r I ω) ∧ 0 < M p (r J) (r J ω) ∧ 0 < M p (r D) (r D ω) := by
  simp only [K, ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] at h
  exact ⟨(M_nonneg hp _ _).lt_of_ne' h.1.1, (M_nonneg hp _ _).lt_of_ne' h.1.2,
    (M_nonneg hp _ _).lt_of_ne' h.2⟩

lemma h₀_K (hp : ∀ ω, 0 ≤ p ω) (hU : ∀ k, k ∈ I ∨ k ∈ J) (hD : ∀ k, k ∈ D ↔ k ∈ I ∧ k ∈ J) :
    h₀ (K p I J D) = H p (r I) + H p (r J) - H p (r D) := by
  have e1 := sum_K (J := J) hp hU hD (fun a => log (M p (r I) a))
  have e2 := sum_K (p := p) (I := J) (J := I) (D := D) hp (fun k => (hU k).symm)
    (fun k => (hD k).trans and_comm) (fun a => log (M p (r J) a))
  rw [K_comm] at e2
  have e3 := sum_K (J := J) hp hU hD
    (fun a => log (M p (r D) (fun k => a ⟨k, ((hD k).1 k.2).1⟩)))
  change ∑ ω, log (M p (r D) (r D ω)) * K p I J D ω = ∑ ω, log (M p (r D) (r D ω)) * p ω at e3
  rw [H_eq, H_eq, H_eq, sum_neg_distrib, sum_neg_distrib, sum_neg_distrib, ← e1, ← e2, ← e3, h₀,
    ← sub_eq_zero]
  simp only [sub_neg_eq_add, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_eq_zero fun ω _ => ?_
  by_cases h : K p I J D ω = 0
  · simp [h]
  · obtain ⟨h1, h2, h3⟩ := K_pos hp h
    have : log (K p I J D ω) = log (M p (r I) (r I ω)) + log (M p (r J) (r J ω)) -
        log (M p (r D) (r D ω)) := by
      rw [K, log_div (mul_pos h1 h2).ne' h3.ne', log_mul h1.ne' h2.ne']
    rw [negMulLog, this]; ring

/-- Submodularity of entropy. -/
lemma submod (hp : ∀ ω, 0 ≤ p ω) (hU : ∀ k, k ∈ I ∨ k ∈ J) (hD : ∀ k, k ∈ D ↔ k ∈ I ∧ k ∈ J) :
    h₀ p + H p (r D) ≤ H p (r I) + H p (r J) := by
  have e1 : ∑ ω, K p I J D ω = ∑ ω, p ω := by simpa using sum_K (J := J) hp hU hD (fun _ => 1)
  have key : ∀ ω, negMulLog (p ω) + -(log (M p (r D) (r D ω)) * p ω) ≤
      -(log (M p (r I) (r I ω)) * p ω) + -(log (M p (r J) (r J ω)) * p ω) + (K p I J D ω - p ω) := by
    intro ω
    rcases (hp ω).eq_or_lt with h0 | h0
    · have := K_nonneg (I := I) (J := J) (D := D) hp ω
      rw [← h0]; simpa using this
    · have h1 := h0.trans_le (le_M hp (r I) ω)
      have h2 := h0.trans_le (le_M hp (r J) ω)
      have h3 := h0.trans_le (le_M hp (r D) ω)
      have hK : 0 < K p I J D ω := div_pos (mul_pos h1 h2) h3
      have h4 := log_le_sub_one_of_pos (div_pos hK h0)
      rw [log_div hK.ne' h0.ne', K, log_div (mul_pos h1 h2).ne' h3.ne', log_mul h1.ne' h2.ne'] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 h0.le
      have h6 : p ω * (M p (r I) (r I ω) * M p (r J) (r J ω) / M p (r D) (r D ω) / p ω - 1) =
          K p I J D ω - p ω := by rw [K]; field_simp
      rw [h6] at h5
      rw [negMulLog]; nlinarith
  have := sum_le_sum fun ω (_ : ω ∈ univ) => key ω
  simp only [sum_add_distrib, sum_sub_distrib, e1, sub_self, add_zero] at this
  rw [H_eq p (r D), H_eq p (r I), H_eq p (r J), h₀]; exact this

lemma M_K (hp : ∀ ω, 0 ≤ p ω) (hU : ∀ k, k ∈ I ∨ k ∈ J) (hD : ∀ k, k ∈ D ↔ k ∈ I ∧ k ∈ J)
    {E : Finset ι} (hE : E ⊆ I) (e : E → V) : M (K p I J D) (r E) e = M p (r E) e := by
  classical
  rw [M_eq, M_eq]
  exact sum_K (J := J) hp hU hD
    (fun a => if (fun k : E => a ⟨k, hE k.2⟩) = e then (1 : ℝ) else 0)

end Glue

section Max
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty ι]

/-- Among the weights with the same restrictions to the `E i`, the one of largest entropy satisfies
the inequality between the entropies on the sets `D j` and on the sets `E j`. -/
theorem exists_max (I J D E : ι → Finset ι) (ρ κ : Equiv.Perm ι)
    (hU : ∀ j k, k ∈ I j ∨ k ∈ J j) (hD : ∀ j k, k ∈ D j ↔ k ∈ I j ∧ k ∈ J j)
    (hUρ : ∀ j k, k ∈ I j ∨ k ∈ J (ρ j)) (hE : ∀ j k, k ∈ E (κ j) ↔ k ∈ I j ∧ k ∈ J (ρ j))
    (hc : ∀ j i, E i ⊆ I j ∨ E i ⊆ J j) (p₀ : (ι → V) → ℝ) (h0 : ∀ ω, 0 ≤ p₀ ω)
    (h1 : ∑ ω, p₀ ω = 1) :
    ∃ p : (ι → V) → ℝ, (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧
      (∀ i e, M p (r (E i)) e = M p₀ (r (E i)) e) ∧
      ∑ j, H p (r (E j)) ≤ ∑ j, H p (r (D j)) := by
  classical
  set S : Set ((ι → V) → ℝ) := {p | (∀ ω, 0 ≤ p ω) ∧ ∀ i e, M p (r (E i)) e = M p₀ (r (E i)) e} with hS
  have mass : ∀ p ∈ S, ∑ ω, p ω = 1 := by
    intro p hp
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← sum_M_one p (r (E i)), ← h1, ← sum_M_one p₀ (r (E i))]
    exact sum_congr rfl fun e _ => hp.2 i e
  have hcl : IsClosed S := by
    have : S = (⋂ ω, {p | 0 ≤ p ω}) ∩ ⋂ i, ⋂ e, {p | M p (r (E i)) e = M p₀ (r (E i)) e} := by
      ext p; simp [hS]
    rw [this]
    refine (isClosed_iInter fun ω => isClosed_le continuous_const (continuous_apply ω)).inter
      (isClosed_iInter fun i => isClosed_iInter fun e => isClosed_eq ?_ continuous_const)
    simp only [M]; fun_prop
  have hcpt : IsCompact S := by
    refine (isCompact_univ_pi (X := fun _ : ι → V => ℝ) (s := fun _ => Set.Icc (0 : ℝ) 1)
      fun _ => isCompact_Icc).of_isClosed_subset hcl ?_
    intro p hp ω _
    refine ⟨hp.1 ω, ?_⟩
    rw [← mass p hp]
    exact single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ ω)
  have hcont : Continuous (h₀ : ((ι → V) → ℝ) → ℝ) := by
    have := continuous_negMulLog
    unfold h₀; fun_prop
  obtain ⟨p, hp, hmax⟩ := hcpt.exists_isMaxOn ⟨p₀, h0, fun _ _ => rfl⟩ hcont.continuousOn
  refine ⟨p, hp.1, mass p hp, hp.2, ?_⟩
  have a1 : ∀ j, H p (r (I j)) + H p (r (J j)) - h₀ p ≤ H p (r (D j)) := by
    intro j
    have hK : K p (I j) (J j) (D j) ∈ S := by
      refine ⟨K_nonneg hp.1, fun i e => ?_⟩
      rcases hc j i with h | h
      · rw [M_K hp.1 (hU j) (hD j) h]; exact hp.2 i e
      · rw [K_comm, M_K hp.1 (fun k => (hU j k).symm) (fun k => (hD j k).trans and_comm) h]
        exact hp.2 i e
    have := hmax hK
    simp only [Set.mem_setOf_eq] at this
    rw [h₀_K hp.1 (hU j) (hD j)] at this
    linarith
  have a2 : ∀ j, h₀ p + H p (r (E (κ j))) ≤ H p (r (I j)) + H p (r (J (ρ j))) := fun j =>
    submod hp.1 (hUρ j) (hE j)
  have b1 := sum_le_sum fun j (_ : j ∈ univ) => a1 j
  have b2 := sum_le_sum fun j (_ : j ∈ univ) => a2 j
  simp only [sum_add_distrib, sum_sub_distrib] at b1 b2
  rw [Equiv.sum_comp ρ (fun j => H p (r (J j))), Equiv.sum_comp κ (fun j => H p (r (E j)))] at b2
  linarith

end Max

section Walks
variable {V : Type*} [Fintype V] {n : ℕ} [NeZero n]

lemma sum_rot (i : ZMod n) (g : (ZMod n → V) → ℝ) : ∑ c : ZMod n → V, g (fun k => c (k + i)) = ∑ c, g c := by
  classical
  exact Equiv.sum_comp (Equiv.arrowCongr (Equiv.addRight i).symm (Equiv.refl V)) g

open scoped Classical in
theorem packing (G : Digraph V) (s : ZMod n) (I J : ZMod n → Finset (ZMod n)) (u v : ZMod n)
    (hU : ∀ j k, k ∈ I j ∨ k ∈ J j)
    (hD : ∀ j k, k ∈ ({j, j + s} : Finset (ZMod n)) ↔ k ∈ I j ∧ k ∈ J j)
    (hUρ : ∀ j k, k ∈ I j ∨ k ∈ J (j + u))
    (hE : ∀ j k, k ∈ ({j + v, j + v + 1} : Finset (ZMod n)) ↔ k ∈ I j ∧ k ∈ J (j + u))
    (hc : ∀ j i, ({i, i + 1} : Finset (ZMod n)) ⊆ I j ∨ ({i, i + 1} : Finset (ZMod n)) ⊆ J j)
    (N : Finset (V × V)) (hN : ∀ c : ZMod n → V, IsClosedWalk G c → ∀ j, (c j, c (j + s)) ∈ N)
    (f : (ZMod n → V) → ℝ) (hf : ∀ c, 0 ≤ f c) (hW : ∀ c, f c ≠ 0 → IsClosedWalk G c)
    (hcap : ∀ a b, ∑ c, f c * ((univ.filter fun i => c i = a ∧ c (i + 1) = b).card : ℝ) ≤ 1) :
    n * ∑ c, f c ≤ N.card := by
  have hF0 : 0 ≤ ∑ c, f c := sum_nonneg fun c _ => hf c
  rcases hF0.eq_or_lt with hF | hF
  · rw [← hF]; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set L : ℝ := n * ∑ c, f c with hLdef
  have hL : 0 < L := mul_pos hn hF
  set E : ZMod n → Finset (ZMod n) := fun j => {j, j + 1} with hEdef
  let p₀ : (ZMod n → V) → ℝ := fun c => (∑ i : ZMod n, f (fun k => c (k + i))) / L
  have h0 : ∀ c, 0 ≤ p₀ c := fun c => div_nonneg (sum_nonneg fun i _ => hf _) hL.le
  have h1 : ∑ c, p₀ c = 1 := by
    simp only [p₀]
    rw [← sum_div, sum_comm]
    simp only [sum_rot _ f, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    exact div_self hL.ne'
  have hrE : ∀ (j : ZMod n) (c c' : ZMod n → V), r (E j) c = r (E j) c' ↔ c j = c' j ∧ c (j + 1) = c' (j + 1) := by
    intro j c c'
    constructor
    · intro h
      exact ⟨congrFun h ⟨j, by simp [hEdef]⟩, congrFun h ⟨j + 1, by simp [hEdef]⟩⟩
    · rintro ⟨h2, h3⟩; ext ⟨k, hk⟩
      simp only [hEdef, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact h2
      · exact h3
  have hbound : ∀ j e, M p₀ (r (E j)) e ≤ 1 / L := by
    intro j e
    by_cases hV : ∃ c' : ZMod n → V, r (E j) c' = e
    swap
    · have : M p₀ (r (E j)) e = 0 := by
        by_contra h
        obtain ⟨c, h2, -⟩ := exists_of_M h
        exact hV ⟨c, h2⟩
      rw [this]; positivity
    obtain ⟨c', rfl⟩ := hV
    have h2 : M p₀ (r (E j)) (r (E j) c') =
        (∑ c, f c * ((univ.filter fun i => c i = c' j ∧ c (i + 1) = c' (j + 1)).card : ℝ)) / L := by
      rw [M_eq]
      simp only [hrE, p₀, mul_div_assoc']
      rw [← sum_div]
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      have h3 : ∀ i : ZMod n, ∑ c : ZMod n → V, (if c j = c' j ∧ c (j + 1) = c' (j + 1) then (1 : ℝ) else 0) *
          f (fun k => c (k + i)) = ∑ c : ZMod n → V,
            (if c (j - i) = c' j ∧ c (j - i + 1) = c' (j + 1) then (1 : ℝ) else 0) * f c := by
        intro i
        rw [← sum_rot i (fun c => (if c (j - i) = c' j ∧ c (j - i + 1) = c' (j + 1) then (1 : ℝ) else 0) * f c)]
        refine sum_congr rfl fun c _ => ?_
        have e1 : j - i + i = j := by abel
        have e2 : j - i + 1 + i = j + 1 := by abel
        simp only [e1, e2]
      simp only [h3]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_mul, mul_comm]
      congr 1
      rw [card_filter]; push_cast
      exact Equiv.sum_comp (Equiv.subLeft j) (fun i => if c i = c' j ∧ c (i + 1) = c' (j + 1) then (1 : ℝ) else 0)
    rw [h2]
    exact div_le_div_of_nonneg_right (hcap _ _) hL.le
  obtain ⟨p, hp, hp1, hpE, hle⟩ := exists_max I J (fun j => {j, j + s}) E (Equiv.addRight u)
    (Equiv.addRight v) hU hD hUρ hE hc p₀ h0 h1
  have hwalk : ∀ c, p c ≠ 0 → IsClosedWalk G c := by
    intro c hc0 i
    have h2 : M p₀ (r (E i)) (r (E i) c) ≠ 0 := by
      rw [← hpE]
      exact (((hp c).lt_of_ne' hc0).trans_le (le_M hp _ c)).ne'
    obtain ⟨c', h3, h4⟩ := exists_of_M h2
    obtain ⟨m, -, h5⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul (by simpa [p₀, div_eq_mul_inv] using h4) : ∑ i : ZMod n, f (fun k => c' (k + i)) ≠ 0)
    have h6 := hW _ h5 (i - m)
    have e1 : i - m + m = i := by abel
    have e2 : i - m + 1 + m = i + 1 := by abel
    simp only [e1, e2] at h6
    rw [hrE] at h3
    rwa [h3.1, h3.2] at h6
  have hlow : ∀ j, log L ≤ H p (r (E j)) := fun j =>
    log_le_H hp hp1 _ hL fun e => by rw [hpE]; exact hbound j e
  have hup : ∀ j : ZMod n, H p (r ({j, j + s} : Finset (ZMod n))) ≤ log N.card := by
    intro j
    let φ : V × V → (({j, j + s} : Finset (ZMod n)) → V) := fun q k => if (k : ZMod n) = j then q.1 else q.2
    have h2 : H p (r ({j, j + s} : Finset (ZMod n))) ≤ log (N.image φ).card := by
      refine H_le_log hp hp1 _ _ fun c hc0 => mem_image.2 ⟨_, hN c (hwalk c hc0) j, ?_⟩
      ext ⟨k, hk⟩
      simp only [mem_insert, mem_singleton] at hk
      by_cases h : k = j
      · simp [φ, r, h]
      · have h7 := hk.resolve_left h
        subst h7
        simp [φ, r, h]
    refine h2.trans (log_le_log ?_ (by exact_mod_cast card_image_le))
    obtain ⟨c, -, hc0⟩ := exists_ne_zero_of_sum_ne_zero (hp1.trans_ne one_ne_zero)
    exact_mod_cast (card_pos.2 ⟨φ (c j, c (j + s)), mem_image_of_mem _ (hN c (hwalk c hc0) j)⟩)
  have h2 : ∑ _j : ZMod n, log L ≤ ∑ _j : ZMod n, log N.card :=
    (sum_le_sum fun j _ => hlow j).trans (hle.trans (sum_le_sum fun j _ => hup j))
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h2
  have h3 := le_of_mul_le_mul_left h2 hn
  have hNpos : (0 : ℝ) < N.card := by
    obtain ⟨c, -, hc0⟩ := exists_ne_zero_of_sum_ne_zero hF.ne'
    exact_mod_cast card_pos.2 ⟨_, hN c (hW c hc0) 0⟩
  exact (log_le_log_iff hL hNpos).1 h3


/-- There is a directed walk of length `k` from `u` to `v`. -/
def HasWalk (G : Digraph V) (k : ℕ) (u v : V) : Prop :=
  ∃ w : ℕ → V, w 0 = u ∧ w k = v ∧ ∀ i < k, G.Adj (w i) (w (i + 1))

lemma HasWalk.trans {G : Digraph V} {k l : ℕ} {u v z : V} (h : HasWalk G k u v) (h' : HasWalk G l v z) :
    HasWalk G (k + l) u z := by
  obtain ⟨w, a0, a1, a2⟩ := h
  obtain ⟨w', b0, b1, b2⟩ := h'
  refine ⟨fun i => if i < k then w i else w' (i - k), ?_, ?_, ?_⟩
  · by_cases h : 0 < k
    · simp [h, a0]
    · obtain rfl : k = 0 := by omega
      simp [b0, ← a1, a0]
  · simp [b1]
  · intro i hi
    by_cases h : i + 1 < k
    · simp only [h, show i < k by omega, if_true]; exact a2 i (by omega)
    · by_cases h2 : i < k
      · obtain rfl : k = i + 1 := by omega
        simp only [lt_irrefl, h2, if_true, if_false, Nat.sub_self, b0, ← a1]
        exact a2 i (by omega)
      · simp only [h, h2, if_false]
        rw [show i + 1 - k = i - k + 1 by omega]
        exact b2 _ (by omega)

lemma IsFree.no_walk {G : Digraph V} {m : ℕ} (hG : IsFree G m) :
    ∀ k, 1 ≤ k → k ≤ m → ∀ u, ¬ HasWalk G k u u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro h1 hm u ⟨w, a0, a1, a2⟩
    haveI : NeZero k := ⟨by omega⟩
    by_cases hinj : ∃ i j, i < j ∧ j < k ∧ w i = w j
    · obtain ⟨i, j, hij, hj, he⟩ := hinj
      refine ih (j - i) (by omega) (by omega) (by omega) (w i) ⟨fun t => w (i + t), rfl, ?_, ?_⟩
      · simp only [show i + (j - i) = j by omega, he]
      · intro t ht; exact a2 (i + t) (by omega)
    · push_neg at hinj
      refine hG k h1 hm ⟨fun i => w i.val, ?_, ?_⟩
      · intro i j hij
        apply ZMod.val_injective
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact absurd hij (hinj _ _ h (ZMod.val_lt j))
        · exact h
        · exact absurd hij.symm (hinj _ _ h (ZMod.val_lt i))
      · intro i
        have h2 := a2 i.val (ZMod.val_lt i)
        have h3 : w (i + 1).val = w (i.val + 1) := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
          rcases Nat.lt_or_ge (i.val + 1) k with h | h
          · rw [Nat.mod_eq_of_lt h]
          · have := ZMod.val_lt i
            obtain h4 : i.val + 1 = k := by omega
            rw [h4, Nat.mod_self, a0, a1]
        change G.Adj (w i.val) (w (i + 1).val)
        rw [h3]; exact h2

lemma IsClosedWalk.hasWalk {G : Digraph V} {c : ZMod n → V} (hc : IsClosedWalk G c) (j : ZMod n) (k : ℕ) :
    HasWalk G k (c j) (c (j + k)) := by
  refine ⟨fun t => c (j + t), by simp, rfl, fun i _ => ?_⟩
  have := hc (j + i)
  simpa [add_assoc] using this

open scoped Classical in
lemma card_nonAdj (G : Digraph V) :
    (univ.filter fun q : V × V => (nonAdjGraph G).Adj q.1 q.2).card = 2 * nonAdjCount G := by
  rw [nonAdjCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges, card_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext; simp

lemma val_add_one (hn : 2 ≤ n) (x : ZMod n) : (x + 1).val = if x.val = n - 1 then 0 else x.val + 1 := by
  have := ZMod.val_lt x
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  split_ifs with h
  · rw [h, show n - 1 + 1 = n by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

open scoped Classical in
/-- The ordered pairs joined by a walk of length `d` one way and by one of length `n - d` back. -/
def pairsAt (G : Digraph V) (n d : ℕ) : Finset (V × V) :=
  univ.filter fun q => HasWalk G d q.1 q.2 ∧ HasWalk G (n - d) q.2 q.1

open scoped Classical in
/-- For each distance `d`, a packing of closed walks of length `n` is bounded by the pairs at that
distance. -/
theorem packing_at (G : Digraph V) (d : ℕ) (hd : 2 ≤ d) (hdn : d + 2 ≤ n)
    (f : (ZMod n → V) → ℝ) (hf : ∀ c, 0 ≤ f c) (hW : ∀ c, f c ≠ 0 → IsClosedWalk G c)
    (hcap : ∀ a b, ∑ c, f c * ((univ.filter fun i => c i = a ∧ c (i + 1) = b).card : ℝ) ≤ 1) :
    n * ∑ c, f c ≤ (pairsAt G n d).card := by
  have hdv : ((d : ZMod n)).val = d := ZMod.val_cast_of_lt (by omega)
  have hrel : ∀ (j k : ZMod n), k = j + d ↔ (k - j).val = d := by
    intro j k
    rw [← sub_eq_iff_eq_add']
    constructor
    · rintro h; rw [h, hdv]
    · intro h; apply ZMod.val_injective; rw [h, hdv]
  refine packing G (d : ZMod n) (fun j => univ.filter fun k => (k - j).val ≤ d)
    (fun j => univ.filter fun k => (k - j).val = 0 ∨ d ≤ (k - j).val) (-1) (d - 1) ?_ ?_ ?_ ?_ ?_
    (pairsAt G n d) ?_ f hf hW hcap
  · intro j k; simp only [mem_filter, mem_univ, true_and]; omega
  · intro j k
    simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and, hrel]
    rw [← sub_eq_zero (a := k), ← ZMod.val_eq_zero]; omega
  · intro j k
    simp only [mem_filter, mem_univ, true_and, show k - (j + -1) = k - j + 1 by ring]
    rw [val_add_one (by omega)]
    have := ZMod.val_lt (k - j)
    split_ifs <;> omega
  · intro j k
    simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and, show k - (j + -1) = k - j + 1 by ring]
    have e1 : k = j + (d - 1) ↔ (k - j + 1).val = d := by
      rw [show k - j + 1 = k + 1 - j by ring, ← hrel]
      constructor
      · rintro rfl; ring
      · intro h; linear_combination h
    have e2 : k = j + (d - 1) + 1 ↔ (k - j).val = d := by
      rw [← hrel, show j + ((d : ZMod n) - 1) + 1 = j + d by ring]
    rw [e1, e2]
    have h1 := val_add_one (by omega) (k - j)
    have h2 := ZMod.val_lt (k - j)
    split_ifs at h1 with h3
    · rw [h1]; omega
    · rw [h1]; omega
  · intro j i
    have h1 := val_add_one (by omega) (i - j)
    have h2 := ZMod.val_lt (i - j)
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and,
      show i + 1 - j = i - j + 1 by ring, h1]
    split_ifs <;> omega
  · intro c hc j
    simp only [pairsAt, mem_filter, mem_univ, true_and]
    refine ⟨hc.hasWalk j d, ?_⟩
    have := hc.hasWalk (j + d) (n - d)
    rwa [add_assoc, ← Nat.cast_add, show d + (n - d) = n by omega, ZMod.natCast_self, add_zero] at this

open scoped Classical in
/-- Let `G` be an `m`-free digraph and let `f` be a fractional packing of closed walks of length
`m + 1`: nonnegative weights such that, for every pair `(a, b)`, the walks that use the arc from `a` to
`b`, counted with weight and multiplicity, add up to at most `1`. Then
`(m + 1) (m - 2) ∑ f ≤ 2 γ(G)`. The value `2 γ(G) / ((m + 1) (m - 2))` is the one that Sullivan
conjectures for the least number of arcs that meet all directed cycles. In an `m`-free digraph the
closed walks of length `m + 1` are the directed cycles of that length, with a starting point. -/
theorem fractional_packing_le {V : Type u} [Fintype V] (G : Digraph V) (m : ℕ) (hG : IsFree G m)
    (f : (ZMod (m + 1) → V) → ℝ) (hf : ∀ c, 0 ≤ f c) (hW : ∀ c, f c ≠ 0 → IsClosedWalk G c)
    (hcap : ∀ a b, ∑ c, f c * ((univ.filter fun i => c i = a ∧ c (i + 1) = b).card : ℝ) ≤ 1) :
    ((m : ℝ) + 1) * ((m : ℝ) - 2) * ∑ c, f c ≤ 2 * nonAdjCount G := by
  have hS : 0 ≤ ∑ c, f c := sum_nonneg fun c _ => hf c
  have hdisj : ∀ d ∈ Icc 2 (m - 1), ∀ d' ∈ Icc 2 (m - 1), d ≠ d' →
      Disjoint (pairsAt G (m + 1) d) (pairsAt G (m + 1) d') := by
    have key : ∀ d ∈ Icc 2 (m - 1), ∀ d' ∈ Icc 2 (m - 1), d < d' → ∀ q : V × V,
        q ∈ pairsAt G (m + 1) d → q ∈ pairsAt G (m + 1) d' → False := by
      intro d hd d' hd' hlt q h1 h2
      simp only [mem_Icc] at hd hd'
      simp only [pairsAt, mem_filter, mem_univ, true_and] at h1 h2
      exact hG.no_walk (d + (m + 1 - d')) (by omega) (by omega) _ (h1.1.trans h2.2)
    intro d hd d' hd' hne
    refine disjoint_left.2 fun q h1 h2 => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact key d hd d' hd' h q h1 h2
    · exact key d' hd' d hd h q h2 h1
  have hsub : (Icc 2 (m - 1)).biUnion (pairsAt G (m + 1)) ⊆
      univ.filter fun q : V × V => (nonAdjGraph G).Adj q.1 q.2 := by
    intro q hq
    obtain ⟨d, hd, h⟩ := mem_biUnion.1 hq
    simp only [mem_Icc] at hd
    simp only [pairsAt, mem_filter, mem_univ, true_and] at h ⊢
    have one : ∀ {u v}, G.Adj u v → HasWalk G 1 u v := fun {u v} h =>
      ⟨fun i => if i = 0 then u else v, by simp, by simp, fun i hi => by
        obtain rfl : i = 0 := by omega
        simpa using h⟩
    refine ⟨fun he => ?_, fun ha => ?_, fun ha => ?_⟩
    · have := h.1; rw [he] at this
      exact hG.no_walk d (by omega) (by omega) _ this
    · exact hG.no_walk (1 + (m + 1 - d)) (by omega) (by omega) _ ((one ha).trans h.2)
    · exact hG.no_walk (d + 1) (by omega) (by omega) _ (h.1.trans (one ha))
  have hle := card_le_card hsub
  rw [card_biUnion hdisj, card_nonAdj] at hle
  have hsum : ∑ _d ∈ Icc 2 (m - 1), ((m + 1 : ℕ) : ℝ) * ∑ c, f c ≤
      ∑ d ∈ Icc 2 (m - 1), ((pairsAt G (m + 1) d).card : ℝ) := by
    refine sum_le_sum fun d hd => ?_
    simp only [mem_Icc] at hd
    exact packing_at G d hd.1 (by omega) f hf hW hcap
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show m - 1 + 1 - 2 = m - 2 by omega] at hsum
  have h3 : (∑ d ∈ Icc 2 (m - 1), ((pairsAt G (m + 1) d).card : ℝ)) ≤ 2 * nonAdjCount G := by exact_mod_cast hle
  have hγ : (0 : ℝ) ≤ nonAdjCount G := Nat.cast_nonneg _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h4 : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
    have h5 : ((m : ℝ) + 1) * ((m : ℝ) - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have := mul_nonpos_of_nonpos_of_nonneg h5 hS
    linarith
  · push_cast [Nat.cast_sub hm] at hsum
    nlinarith

open scoped Classical in
/-- The weight `1` on a family of closed walks without common arcs is a fractional packing. -/
lemma cap_of_disjoint (S : Finset (ZMod n → V))
    (hS : ∀ c ∈ S, ∀ c' ∈ S, ∀ i j, c i = c' j → c (i + 1) = c' (j + 1) → c = c' ∧ i = j) (a b : V) :
    ∑ c, (if c ∈ S then (1 : ℝ) else 0) * ((univ.filter fun i => c i = a ∧ c (i + 1) = b).card : ℝ) ≤ 1 := by
  have h1 : ∑ c, (if c ∈ S then (1 : ℝ) else 0) * ((univ.filter fun i => c i = a ∧ c (i + 1) = b).card : ℝ) =
      ((S.sigma fun c => univ.filter fun i => c i = a ∧ c (i + 1) = b).card : ℝ) := by
    rw [card_sigma]; push_cast; simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]; simp
  rw [h1]
  have h2 : (S.sigma fun c => univ.filter fun i => c i = a ∧ c (i + 1) = b).card ≤ 1 := by
    refine card_le_one.2 ?_
    rintro ⟨c, i⟩ h ⟨c', j⟩ h'
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at h h'
    obtain ⟨rfl, rfl⟩ := hS c h.1 c' h'.1 i j (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)
    rfl
  exact_mod_cast h2

/-- In an `m`-free digraph, a set `S` of directed cycles of length `m + 1` that pairwise have no common
arc satisfies `(m + 1) (m - 2) |S| ≤ 2 γ(G)`. For `m ≤ 2` the subtraction gives `0` and the statement
is empty. -/
theorem card_packing_le {V : Type u} [Fintype V] (G : Digraph V) (m : ℕ) (hG : IsFree G m)
    (S : Finset (ZMod (m + 1) → V)) (hW : ∀ c ∈ S, IsClosedWalk G c)
    (hS : ∀ c ∈ S, ∀ c' ∈ S, ∀ i j, c i = c' j → c (i + 1) = c' (j + 1) → c = c' ∧ i = j) :
    (m + 1) * (m - 2) * S.card ≤ 2 * nonAdjCount G := by
  classical
  have h := fractional_packing_le G m hG (fun c => if c ∈ S then 1 else 0) (fun c => by split_ifs <;> simp)
    (fun c hc => hW c (by by_contra h; simp [h] at hc))
    (fun a b => by convert cap_of_disjoint S hS a b)
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one] at h
  rcases Nat.lt_or_ge m 2 with hm | hm
  · simp [show m - 2 = 0 by omega]
  · have h2 : (((m + 1) * (m - 2) * S.card : ℕ) : ℝ) ≤ ((2 * nonAdjCount G : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hm]; exact h
    exact_mod_cast h2

end Walks

/-- The constant is the best possible for every `m ≥ 3`: some `m`-free digraph, the directed cycle of
length `m + 1`, attains equality with one cycle. -/
theorem card_packing_sharp (m : ℕ) (hm : 3 ≤ m) :
    ∃ (G : Digraph (ZMod (m + 1))) (c : ZMod (m + 1) → ZMod (m + 1)), IsFree G m ∧
      IsClosedWalk G c ∧ Function.Injective c ∧ (m + 1) * (m - 2) = 2 * nonAdjCount G := by
  classical
  haveI : Fact (1 < m + 1) := ⟨by omega⟩
  have h2 : (2 : ZMod (m + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (m + 1)) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega
  let G : Digraph (ZMod (m + 1)) := ⟨fun i j => j = i + 1⟩
  refine ⟨G, id, ?_, fun i => rfl, Function.injective_id, ?_⟩
  · rintro k h1 hk ⟨c, -, hc⟩
    have key : ∀ t : ℕ, c (t : ZMod k) = c 0 + (t : ZMod (m + 1)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h : c ((t : ZMod k) + 1) = c t + 1 := hc t
        push_cast
        rw [h, ih, add_assoc]
    have h := key k
    rw [ZMod.natCast_self] at h
    have h' : ((k : ℕ) : ZMod (m + 1)) = 0 := by simpa using h.symm
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega
  · have hcard := card_nonAdj G
    rw [card_filter, ← univ_product_univ, sum_product] at hcard
    rw [← hcard]
    have hrow : ∀ i : ZMod (m + 1),
        (∑ j : ZMod (m + 1), if (nonAdjGraph G).Adj i j then 1 else 0) = m - 2 := by
      intro i
      rw [← card_filter]
      have e : (univ.filter fun j => (nonAdjGraph G).Adj i j) = ({i, i + 1, i - 1} : Finset _)ᶜ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_compl, mem_insert, mem_singleton, not_or]
        change (i ≠ j ∧ ¬ j = i + 1 ∧ ¬ i = j + 1) ↔ _
        rw [eq_sub_iff_add_eq, eq_comm (a := i) (b := j + 1), ne_eq, eq_comm (a := i) (b := j)]
      have h3 : ({i, i + 1, i - 1} : Finset (ZMod (m + 1))).card = 3 := by
        rw [card_eq_three]
        refine ⟨i, i + 1, i - 1, by simp, ?_, ?_, rfl⟩
        · intro h; apply one_ne_zero (α := ZMod (m + 1)); linear_combination h
        · intro h; apply h2; linear_combination h
      rw [e, card_compl, h3, ZMod.card]
      omega
    simp only [hrow, sum_const, card_univ, ZMod.card, smul_eq_mul]

end ShortCyclePacking

end
