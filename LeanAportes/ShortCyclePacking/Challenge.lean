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

/-! Definitions and statements for this entry, written from the text of the conjectures of Chudnovsky,
Seymour and Sullivan (arXiv:math/0702147, Conjecture 1.2) and of Sullivan (Conjecture 1.3 of
arXiv:1204.4516). -/

open Finset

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
  sorry

/-- In an `m`-free digraph, a set `S` of directed cycles of length `m + 1` that pairwise have no common
arc satisfies `(m + 1) (m - 2) |S| ≤ 2 γ(G)`. For `m ≤ 2` the subtraction gives `0` and the statement
is empty. -/
theorem card_packing_le {V : Type u} [Fintype V] (G : Digraph V) (m : ℕ) (hG : IsFree G m)
    (S : Finset (ZMod (m + 1) → V)) (hW : ∀ c ∈ S, IsClosedWalk G c)
    (hS : ∀ c ∈ S, ∀ c' ∈ S, ∀ i j, c i = c' j → c (i + 1) = c' (j + 1) → c = c' ∧ i = j) :
    (m + 1) * (m - 2) * S.card ≤ 2 * nonAdjCount G := by
  sorry

/-- The constant is the best possible for every `m ≥ 3`: some `m`-free digraph, the directed cycle of
length `m + 1`, attains equality with one cycle. -/
theorem card_packing_sharp (m : ℕ) (hm : 3 ≤ m) :
    ∃ (G : Digraph (ZMod (m + 1))) (c : ZMod (m + 1) → ZMod (m + 1)), IsFree G m ∧
      IsClosedWalk G c ∧ Function.Injective c ∧ (m + 1) * (m - 2) = 2 * nonAdjCount G := by
  sorry

end ShortCyclePacking

end
