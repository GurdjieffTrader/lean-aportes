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

/-! The definitions `IsFree`, `IsAcyclic`, `nonEdgeCount` and `deleteArcs` and the statement
`chudnovsky_seymour_sullivan.variants.liang_xu` are copied verbatim from
google-deepmind/formal-conjectures (commit c92e9b90b),
FormalConjectures/Other/ChudnovskySeymourSullivan.lean, without the `@[category]` attribute. The theorems
`two_sevenths`, `three_thirteenths` and `four_twentyfifths` are written here: a search of the literature on
2026-12-23, which was not exhaustive, found no earlier statement of their bounds.

* [LX13] H. Liang and J.-M. Xu, *Minimum feedback arc set of m-free digraphs*, Inform. Process. Lett. 113
  (2013), pp. 260--264, arXiv:1204.4516. -/

namespace ChudnovskySeymourSullivan

variable {V : Type*}

/-- `G` is $m$-free: there is no closed directed walk $p_0 \to \dots \to p_n \to p_0$ of length
$n + 1 \le m$. -/
def IsFree (G : Digraph V) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin (n + 1) → V), n < m → (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) →
    ¬ G.Adj (p (Fin.last n)) (p 0)

/-- `G` has no directed cycle. -/
def IsAcyclic (G : Digraph V) : Prop := ∀ v, ¬ Relation.TransGen G.Adj v v

/-- $\gamma(G)$: the number of unordered pairs of distinct vertices joined by no arc of `G`. -/
noncomputable def nonEdgeCount (G : Digraph V) : ℕ :=
  (G.toSimpleGraphInclusiveᶜ).edgeSet.ncard

/-- `G` with the arcs in `F` deleted. -/
def deleteArcs (G : Digraph V) (F : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ F

end ChudnovskySeymourSullivan

/-!
# Feedback arc sets in digraphs without short directed cycles

Let `G` be a finite digraph without directed cycles of length at most `m` and let `γ` be the number of pairs
of distinct vertices joined by no arc. Deleting at most `c γ` arcs makes `G` acyclic, where `c` is `2/7` for
`m = 4`, `3/13` for `m = 5`, `4/25` for `m = 6` and `1/(m - 2)` for every `m ≥ 4`.

* **Induction** (`exists_rank`). For a vertex `v`, the in-neighbours of `v` go to one part and the
  out-neighbours to the other, and each vertex not adjacent to `v` is given to one of the two. It is enough
  to find a cut (`HasCut`) in which the arcs from the second part to the first are at most `c` times the
  nonadjacent pairs that it separates. An acyclic digraph is recorded by a rank function.
* **Schemes** (`Scheme`, `hasCut_of_scheme`), for the constants `2/7`, `3/13` and `4/25`. A vertex `u` has
  a label seen from `v` that says if there is an arc or a walk of length two or three between them. A scheme
  is a finite list of cuts in which the side of `u` depends only on its label, with weights, and a
  list of nonnegative quadratic forms in the numbers of vertices with each label. The weighted sum of the
  gains over the cuts and over `v`, minus the quadratic forms, is a sum over triples of vertices. The six
  orders of a triple add up to a nonnegative number for all the labels that a digraph without cycles of
  length at most `m` allows (`Scheme.Checked`), and this is a finite check with integers. So some cut around
  some vertex has a nonnegative gain.
* **Distances** (`hasCut_liang_xu`), for the constant `1/(m - 2)`. This is the proof of Liang and Xu: the
  second part contains the vertices at distance at most `k + 2` from `v`, and the cuts are averaged over `v`
  and `k`, in `G` or in the digraph with all arcs reversed.
-/

namespace LocalCuts

open Finset

variable {V : Type*}

/-! ### From weights to a set -/

theorem round [DecidableEq V] (f : (V → ℝ) → ℝ)
    (hf : ∀ x u t, f (Function.update x u t) =
      (1 - t) * f (Function.update x u 0) + t * f (Function.update x u 1))
    (x : V → ℝ) (hx : ∀ u, 0 ≤ x u ∧ x u ≤ 1) (C : Finset V) :
    ∃ y : V → ℝ, f x ≤ f y ∧ (∀ u ∈ C, y u = 0 ∨ y u = 1) ∧ ∀ u ∉ C, y u = x u := by
  induction C using Finset.induction_on with
  | empty => exact ⟨x, le_rfl, by simp, fun _ _ => rfl⟩
  | insert u C hu ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    have h4 := hf y u (y u)
    rw [Function.update_eq_self, h3 u hu] at h4
    obtain ⟨t, ht, h5⟩ : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ f y ≤ f (Function.update y u t) := by
      rcases le_total (f (Function.update y u 0)) (f (Function.update y u 1)) with h | h
      · exact ⟨1, Or.inr rfl, by nlinarith [hx u]⟩
      · exact ⟨0, Or.inl rfl, by nlinarith [hx u]⟩
    refine ⟨Function.update y u t, h1.trans h5, fun w hw => ?_, fun w hw => ?_⟩
    · by_cases hwu : w = u
      · subst hwu; simpa using ht
      · rw [Function.update_of_ne hwu]
        exact h2 w ((mem_insert.1 hw).resolve_left hwu)
    · rw [mem_insert, not_or] at hw
      rw [Function.update_of_ne hw.1, h3 w hw.2]

theorem affine_sum [DecidableEq V] (S : Finset V) (c : ℝ) (α β γ δ : V → ℝ) (M : V → V → ℝ)
    (hM : ∀ a, M a a = 0) (x : V → ℝ) (u : V) (t : ℝ) :
    c + ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u t a) *
        (γ b + δ b * (1 - Function.update x u t b)) * M a b =
      (1 - t) * (c + ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u 0 a) *
        (γ b + δ b * (1 - Function.update x u 0 b)) * M a b) +
      t * (c + ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u 1 a) *
        (γ b + δ b * (1 - Function.update x u 1 b)) * M a b) := by
  have h : ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u t a) *
        (γ b + δ b * (1 - Function.update x u t b)) * M a b =
      (1 - t) * ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u 0 a) *
        (γ b + δ b * (1 - Function.update x u 0 b)) * M a b +
      t * ∑ a ∈ S, ∑ b ∈ S, (α a + β a * Function.update x u 1 a) *
        (γ b + δ b * (1 - Function.update x u 1 b)) * M a b := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases ha : a = u
    · by_cases hb : b = u
      · rw [ha, hb, hM]; ring
      · subst ha; simp only [Function.update_self, Function.update_of_ne hb]; ring
    · by_cases hb : b = u
      · subst hb; simp only [Function.update_self, Function.update_of_ne ha]; ring
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb]; ring
  rw [h]; ring

/-! ### Walks and labels -/

/-- There is a walk of length `n` from `a` to `b`. -/
def Walk (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, R a c ∧ Walk R n c b

theorem Walk.append {R : V → V → Prop} {n k : ℕ} {a b c : V} (h : Walk R n a b) (h' : Walk R k b c) :
    Walk R (n + k) a c := by
  induction n generalizing a with
  | zero => rw [Nat.zero_add]; exact (show a = b from h) ▸ h'
  | succ n ih =>
    obtain ⟨d, h1, h2⟩ := h
    rw [Nat.add_right_comm]
    exact ⟨d, h1, ih h2⟩

theorem walk_one {R : V → V → Prop} {a b : V} : Walk R 1 a b ↔ R a b :=
  ⟨fun ⟨_, h, h'⟩ => (show _ = _ from h') ▸ h, fun h => ⟨b, h, rfl⟩⟩

/-- The labels of a vertex `u` seen from a vertex `v`: `u = v`, an arc from `v` to `u`, an arc from
`u` to `v`, and for the other vertices, a walk of length two from `v` to `u`, one from `u` to `v`, a walk
of length three from `v` to `u`, one from `u` to `v`, or none of these. -/
abbrev Label := Fin 8

/-- The length of the shortest walk from `v` to `u`, or `99` if the label does not give it. -/
def len : Label → ℕ := ![0, 1, 99, 2, 99, 3, 99, 99]

/-- The label of `v` seen from `u`. -/
def inv : Label → Label := ![0, 2, 1, 4, 3, 6, 5, 7]

open Classical in
/-- The label of `u` seen from `v`, with walks of length at most `t`. -/
noncomputable def label (R : V → V → Prop) (t : ℕ) (v u : V) : Label :=
  if v = u then 0 else if R v u then 1 else if R u v then 2 else if Walk R 2 v u then 3
  else if Walk R 2 u v then 4 else if t = 3 ∧ Walk R 3 v u then 5 else if t = 3 ∧ Walk R 3 u v then 6 else 7

/-- The conditions on the labels `p` of `(v, a)`, `s` of `(a, b)` and `r` of `(v, b)`: there is no
closed walk of length at most `m`, and a walk of length at most `t` through `a` bounds the length from
`v` to `b`. -/
def Fits (m t : ℕ) (p s r : Label) : Prop :=
  (len p + len s + len (inv r) ≤ m → len p + len s + len (inv r) = 0) ∧
    (len p + len s ≤ t → len r ≤ len p + len s)

instance (m t : ℕ) (p s r : Label) : Decidable (Fits m t p s r) := by unfold Fits; infer_instance

section label

variable {R : V → V → Prop} {m t : ℕ}

theorem label_walk {v u : V} (h : len (label R t v u) ≤ 3) : Walk R (len (label R t v u)) v u := by
  unfold label at h ⊢
  split_ifs at h ⊢ with h0 h1 h2 h3 h4 h5 h6
  · exact h0
  · exact walk_one.2 h1
  · simp [len] at h
  · exact h3
  · simp [len] at h
  · exact h5.2
  · simp [len] at h
  · simp [len] at h

/-- There are no closed walks of length between `1` and `m`. -/
def NoClosed (R : V → V → Prop) (m : ℕ) : Prop := ∀ n v, 0 < n → n ≤ m → ¬ Walk R n v v

theorem NoClosed.absurd (h : NoClosed R m) {n k : ℕ} {a b : V} (h1 : Walk R n a b) (h2 : Walk R k b a)
    (h0 : 0 < n + k) (hm : n + k ≤ m) : False := h _ _ h0 hm (h1.append h2)

theorem label_inv (hR : NoClosed R m) (hm : 4 ≤ m) (ht : t = 3 → 6 ≤ m) (v u : V) :
    label R t u v = inv (label R t v u) := by
  have hc := @NoClosed.absurd V R m hR
  by_cases h0 : v = u
  · simp [label, h0, inv]
  have h0' : u ≠ v := fun h => h0 h.symm
  by_cases h1 : R v u
  · have : ¬ R u v := fun h => hc (walk_one.2 h1) (walk_one.2 h) (by omega) (by omega)
    simp [label, h0, h0', h1, this, inv]
  by_cases h2 : R u v
  · simp [label, h0, h0', h1, h2, inv]
  by_cases h3 : Walk R 2 v u
  · have : ¬ Walk R 2 u v := fun h => hc h3 h (by omega) (by omega)
    simp [label, h0, h0', h1, h2, h3, this, inv]
  by_cases h4 : Walk R 2 u v
  · simp [label, h0, h0', h1, h2, h3, h4, inv]
  by_cases h5 : t = 3 ∧ Walk R 3 v u
  · have : ¬ Walk R 3 u v := fun h => hc h5.2 h (by omega) (by have := ht h5.1; omega)
    simp [label, h0, h0', h1, h2, h3, h4, h5, this, inv]
  by_cases h6 : t = 3 ∧ Walk R 3 u v
  · have h5' : ¬ Walk R 3 v u := fun h => h5 ⟨h6.1, h⟩
    simp [label, h0, h0', h1, h2, h3, h4, h5', h6, inv]
  · have h5' : ¬ (t = 3 ∧ Walk R 3 v u) := h5
    unfold label
    simp only [h0, h0', h1, h2, h3, h4, h5', h6, ite_false]
    rfl

theorem label_le {n : ℕ} {v u : V} (hR : NoClosed R m) (hm : 4 ≤ m) (ht : t = 2 ∨ t = 3 ∧ 6 ≤ m)
    (hn : n ≤ t) (h : Walk R n v u) : len (label R t v u) ≤ n := by
  have hc := @NoClosed.absurd V R m hR
  by_cases h0 : v = u
  · simp [label, h0, len]
  have hn0 : n ≠ 0 := by rintro rfl; exact h0 h
  by_cases h1 : R v u
  · simp only [label, h0, h1, ite_true, ite_false]
    exact Nat.one_le_iff_ne_zero.2 hn0
  have hn1 : n ≠ 1 := by rintro rfl; exact h1 (walk_one.1 h)
  have h2 : ¬ R u v := fun h2 => hc h (walk_one.2 h2) (by omega) (by omega)
  by_cases h3 : Walk R 2 v u
  · simp only [label, h0, h1, h2, h3, ite_true, ite_false]
    change 2 ≤ n
    omega
  have hn2 : n ≠ 2 := by rintro rfl; exact h3 h
  obtain ⟨rfl, rfl, h6⟩ : n = 3 ∧ t = 3 ∧ 6 ≤ m := by omega
  have h4 : ¬ Walk R 2 u v := fun h4 => hc h h4 (by omega) (by omega)
  simp only [label, h0, h1, h2, h3, h4, h, and_self, ite_true, ite_false]
  exact le_rfl

theorem fits (hR : NoClosed R m) (hm : 4 ≤ m) (ht : t = 2 ∨ t = 3 ∧ 6 ≤ m) (hm' : m ≤ 6) (v a b : V) :
    Fits m t (label R t v a) (label R t a b) (label R t v b) := by
  have hle : ∀ p, len p ≤ 3 ∨ len p = 99 := by decide
  constructor
  · intro h
    rw [← label_inv hR hm (by omega)] at h ⊢
    by_contra h0
    have h1 := hle (label R t v a)
    have h2 := hle (label R t a b)
    have h3 := hle (label R t b v)
    exact hR _ v (Nat.pos_of_ne_zero h0) h (((label_walk (by omega)).append (label_walk (by omega))).append
      (label_walk (by omega)))
  · intro h
    have h1 := hle (label R t v a)
    have h2 := hle (label R t a b)
    exact label_le hR hm ht h ((label_walk (by omega)).append (label_walk (by omega)))

end label

/-! ### Counting pairs -/

open Classical in
/-- The indicator of `P a b`. -/
noncomputable def ind (P : V → V → Prop) (a b : V) : ℝ := if P a b then 1 else 0

theorem ind_nonneg (P : V → V → Prop) (a b : V) : 0 ≤ ind P a b := by
  unfold ind; split_ifs <;> norm_num

theorem ind_pos {P : V → V → Prop} {a b : V} (h : P a b) : ind P a b = 1 := by simp [ind, h]

theorem ind_neg {P : V → V → Prop} {a b : V} (h : ¬ P a b) : ind P a b = 0 := by simp [ind, h]

/-- `a` and `b` are distinct and joined by no arc. -/
def Nad (R : V → V → Prop) (a b : V) : Prop := a ≠ b ∧ ¬ R a b ∧ ¬ R b a

theorem Nad.symm {R : V → V → Prop} {a b : V} (h : Nad R a b) : Nad R b a := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem ind_nad_comm (R : V → V → Prop) (a b : V) : ind (Nad R) a b = ind (Nad R) b a := by
  by_cases h : Nad R a b
  · rw [ind_pos h, ind_pos h.symm]
  · rw [ind_neg h, ind_neg fun h' => h h'.symm]

/-- The number of pairs in `X × Y` with the property `P`. -/
noncomputable def e (P : V → V → Prop) (X Y : Finset V) : ℝ := ∑ a ∈ X, ∑ b ∈ Y, ind P a b

theorem e_mono {P Q : V → V → Prop} {X Y : Finset V} (h : ∀ a ∈ X, ∀ b ∈ Y, P a b → Q a b) :
    e P X Y ≤ e Q X Y := by
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  by_cases hp : P a b
  · rw [ind_pos hp, ind_pos (h a ha b hb hp)]
  · rw [ind_neg hp]; exact ind_nonneg _ _ _

theorem e_nonneg (P : V → V → Prop) (X Y : Finset V) : 0 ≤ e P X Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _ _ _

theorem e_eq_zero {P : V → V → Prop} {X Y : Finset V} (h : ∀ a ∈ X, ∀ b ∈ Y, ¬ P a b) :
    e P X Y = 0 :=
  sum_eq_zero fun a ha => sum_eq_zero fun b hb => ind_neg (h a ha b hb)

theorem e_union [DecidableEq V] (P : V → V → Prop) {X Y : Finset V} (h : Disjoint X Y) :
    e P (X ∪ Y) (X ∪ Y) = e P X X + e P Y Y + e P X Y + e P Y X := by
  simp only [e, sum_union h, sum_add_distrib]; ring

theorem e_nad_comm (R : V → V → Prop) (X Y : Finset V) : e (Nad R) X Y = e (Nad R) Y X := by
  unfold e
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => ind_nad_comm R b a

/-! ### A cut around a vertex -/

/-- The number of nonadjacent pairs minus `q` times the number of arcs that go from the part
`{a | v → a} ∪ {a | y a = 1}` to the part `{b | b → v} ∪ {b | y b = 0}`, plus the number of
vertices that are not adjacent to `v`. -/
noncomputable def gain (R : V → V → Prop) (q : ℝ) (S : Finset V) (v : V) (y : V → ℝ) : ℝ :=
  ∑ u ∈ S, ind (Nad R) v u + ∑ a ∈ S, ∑ b ∈ S, (ind R v a + ind (Nad R) v a * y a) *
    (ind R b v + ind (Nad R) v b * (1 - y b)) * (ind (Nad R) a b - q * ind R a b)

/-- Some vertex and some choice of a side for each vertex not adjacent to it give a good cut. -/
def HasCut (R : V → V → Prop) (q : ℝ) (S : Finset V) : Prop :=
  ∃ v ∈ S, ∃ y : V → ℝ, (∀ u ∈ S, y u = 0 ∨ y u = 1) ∧ 0 ≤ gain R q S v y

/-! ### Induction -/

/-- The number of arcs inside `S` that the rank `r` does not increase. -/
noncomputable def bad (R : V → V → Prop) (r : V → ℕ) (S : Finset V) : ℝ :=
  e (fun a b => R a b ∧ r b ≤ r a) S S

/-- Ranks of two disjoint sets are joined at the cost of the arcs from the first to the second. -/
theorem bad_join [DecidableEq V] (R : V → V → Prop) {X Y : Finset V} (hd : Disjoint X Y)
    (r s : V → ℕ) : ∃ q : V → ℕ, bad R q (X ∪ Y) ≤ bad R r X + bad R s Y + e R X Y := by
  have hn : ∀ b ∈ Y, b ∉ X := fun b hb hx => disjoint_left.1 hd hx hb
  obtain ⟨q, hqX, hqY⟩ : ∃ q : V → ℕ, (∀ a ∈ X, q a = r a + (Y.sup s + 1)) ∧ ∀ a ∈ Y, q a = s a :=
    ⟨fun a => if a ∈ X then r a + (Y.sup s + 1) else s a, fun a ha => by simp [ha],
      fun a ha => by simp [hn a ha]⟩
  refine ⟨q, ?_⟩
  unfold bad
  rw [e_union _ hd]
  have h1 : e (fun a b => R a b ∧ q b ≤ q a) X X ≤ e (fun a b => R a b ∧ r b ≤ r a) X X :=
    e_mono fun a ha b hb h => ⟨h.1, by have := h.2; rw [hqX a ha, hqX b hb] at this; omega⟩
  have h2 : e (fun a b => R a b ∧ q b ≤ q a) Y Y ≤ e (fun a b => R a b ∧ s b ≤ s a) Y Y :=
    e_mono fun a ha b hb h => ⟨h.1, by have := h.2; rwa [hqY a ha, hqY b hb] at this⟩
  have h3 : e (fun a b => R a b ∧ q b ≤ q a) X Y ≤ e R X Y := e_mono fun a _ b _ h => h.1
  have h4 : e (fun a b => R a b ∧ q b ≤ q a) Y X = 0 := by
    refine e_eq_zero fun a ha b hb h => ?_
    have h5 := h.2
    rw [hqY a ha, hqX b hb] at h5
    have := le_sup (f := s) ha
    omega
  linarith

/-- If every nonempty set has a good cut, then some rank is increased by all but at most `γ(S) / q` arcs
inside `S`; the number of ordered pairs of nonadjacent vertices is `2γ(S)`. -/
theorem exists_rank {R : V → V → Prop} {q : ℝ} (hq0 : 0 ≤ q) (h1 : ∀ v, ¬ R v v)
    (h2 : ∀ u v, R u v → ¬ R v u) (hcut : ∀ S : Finset V, S.Nonempty → HasCut R q S) (S : Finset V) :
    ∃ r : V → ℕ, 2 * q * bad R r S ≤ e (Nad R) S S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => 0, by simp [e, bad]⟩
  obtain ⟨v, hv, y, hy, hgain⟩ := hcut S hS
  set X := S.filter fun a => R v a ∨ Nad R v a ∧ y a = 1 with hX
  set Y := S.filter fun b => R b v ∨ Nad R v b ∧ y b = 0 with hY
  have hvX : v ∉ X := fun h => (mem_filter.1 h).2.elim (h1 v) fun h => h.1.1 rfl
  have hvY : v ∉ Y := fun h => (mem_filter.1 h).2.elim (h1 v) fun h => h.1.1 rfl
  have hXY : Disjoint X Y := by
    refine disjoint_left.2 fun a ha hb => ?_
    rcases (mem_filter.1 ha).2 with h | h <;> rcases (mem_filter.1 hb).2 with h' | h'
    · exact h2 _ _ h h'
    · exact h'.1.2.1 h
    · exact h.1.2.2 h'
    · linarith [h.2, h'.2]
  have hd1 : Disjoint {v} Y := disjoint_singleton_left.2 hvY
  have hd2 : Disjoint X ({v} ∪ Y) := disjoint_union_right.2 ⟨disjoint_singleton_right.2 hvX, hXY⟩
  have hU : X ∪ ({v} ∪ Y) = S := by
    ext a
    simp only [mem_union, mem_singleton, hX, hY, mem_filter]
    constructor
    · rintro (h | rfl | h)
      exacts [h.1, hv, h.1]
    · intro ha
      by_cases hav : a = v
      · exact Or.inr (Or.inl hav)
      by_cases h : R v a
      · exact Or.inl ⟨ha, Or.inl h⟩
      by_cases h' : R a v
      · exact Or.inr (Or.inr ⟨ha, Or.inl h'⟩)
      have hn : Nad R v a := ⟨fun h => hav h.symm, h, h'⟩
      rcases hy a ha with h0 | h0
      · exact Or.inr (Or.inr ⟨ha, Or.inr ⟨hn, h0⟩⟩)
      · exact Or.inl ⟨ha, Or.inr ⟨hn, h0⟩⟩
  have hXS : X ⊂ S := (filter_subset _ _).ssubset_of_mem_notMem hv hvX
  have hYS : Y ⊂ S := (filter_subset _ _).ssubset_of_mem_notMem hv hvY
  obtain ⟨r, hr⟩ := ih X hXS
  obtain ⟨s, hs⟩ := ih Y hYS
  obtain ⟨p, hp⟩ := bad_join R hd1 (fun _ => 0) s
  obtain ⟨t, ht⟩ := bad_join R hd2 r p
  rw [hU] at ht
  refine ⟨t, ?_⟩
  -- no arcs from `v` to `Y`, from `X` to `v`, nor from `v` to `v`
  have hb0 : bad R (fun _ => 0) {v} = 0 := e_eq_zero fun a ha b hb h => by
    rw [mem_singleton.1 ha, mem_singleton.1 hb] at h; exact h1 v h.1
  have hvY0 : e R {v} Y = 0 := e_eq_zero fun a ha b hb h => by
    rw [mem_singleton.1 ha] at h
    rcases (mem_filter.1 hb).2 with h' | h'
    exacts [h2 _ _ h h', h'.1.2.1 h]
  have hXv : e R X {v} = 0 := e_eq_zero fun a ha b hb h => by
    rw [mem_singleton.1 hb] at h
    rcases (mem_filter.1 ha).2 with h' | h'
    exacts [h2 _ _ h h', h'.1.2.2 h]
  have hs1 : ∀ P : V → V → Prop, e P X ({v} ∪ Y) = e P X {v} + e P X Y := fun P => by
    simp only [e, sum_union hd1, sum_add_distrib]
  -- the gain in terms of the parts
  have hiX : ∀ a ∈ S, ind R v a + ind (Nad R) v a * y a = if a ∈ X then 1 else 0 := by
    intro a ha
    by_cases h : R v a
    · rw [ite_eq_left (mem_filter.2 ⟨ha, Or.inl h⟩), ind_pos h, ind_neg fun h' => h'.2.1 h]; ring
    · by_cases h' : Nad R v a
      · rw [ind_neg h, ind_pos h']
        rcases hy a ha with h0 | h0
        · rw [ite_eq_right fun hm => ?_, h0]; · ring
          rcases (mem_filter.1 hm).2 with h5 | h5
          exacts [h h5, by linarith [h5.2]]
        · rw [ite_eq_left (mem_filter.2 ⟨ha, Or.inr ⟨h', h0⟩⟩), h0]; ring
      · rw [ite_eq_right fun hm => (mem_filter.1 hm).2.elim h fun h5 => h' h5.1, ind_neg h, ind_neg h']
        ring
  have hiY : ∀ b ∈ S, ind R b v + ind (Nad R) v b * (1 - y b) = if b ∈ Y then 1 else 0 := by
    intro b hb
    by_cases h : R b v
    · rw [ite_eq_left (mem_filter.2 ⟨hb, Or.inl h⟩), ind_pos h, ind_neg fun h' => h'.2.2 h]; ring
    · by_cases h' : Nad R v b
      · rw [ind_neg h, ind_pos h']
        rcases hy b hb with h0 | h0
        · rw [ite_eq_left (mem_filter.2 ⟨hb, Or.inr ⟨h', h0⟩⟩), h0]; ring
        · rw [ite_eq_right fun hm => ?_, h0]; · ring
          rcases (mem_filter.1 hm).2 with h5 | h5
          exacts [h h5, by linarith [h5.2]]
      · rw [ite_eq_right fun hm => (mem_filter.1 hm).2.elim h fun h5 => h' h5.1, ind_neg h, ind_neg h']
        ring
  have hsub : ∀ (Z : Finset V) (f : V → ℝ), Z ⊆ S →
      ∑ a ∈ S, (if a ∈ Z then (1 : ℝ) else 0) * f a = ∑ a ∈ Z, f a := by
    intro Z f hZ
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, inter_eq_right.2 hZ]
  have hg : gain R q S v y = e (Nad R) {v} S + (e (Nad R) X Y - q * e R X Y) := by
    have h5 : ∑ a ∈ S, ∑ b ∈ S, (ind R v a + ind (Nad R) v a * y a) *
        (ind R b v + ind (Nad R) v b * (1 - y b)) * (ind (Nad R) a b - q * ind R a b) =
        ∑ a ∈ X, ∑ b ∈ Y, (ind (Nad R) a b - q * ind R a b) := by
      rw [← hsub X _ hXS.subset]
      refine sum_congr rfl fun a ha => ?_
      rw [hiX a ha, ← hsub Y _ hYS.subset, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [hiY b hb]; ring
    rw [gain, h5]
    simp only [e, sum_singleton, sum_sub_distrib, mul_sum]
  have h6 : e (Nad R) S S = e (Nad R) X X + e (Nad R) Y Y + 2 * e (Nad R) X Y +
      2 * e (Nad R) {v} S := by
    have h7 : e (Nad R) {v} S = e (Nad R) {v} X + e (Nad R) {v} Y := by
      conv_lhs => rw [← hU]
      simp only [e, sum_singleton]
      rw [sum_union hd2, sum_union hd1, sum_singleton, ind_neg fun h : Nad R v v => h.1 rfl]
      ring
    have h8 : e (Nad R) {v} {v} = 0 := by simp [e, ind_neg fun h : Nad R v v => h.1 rfl]
    rw [h7]
    conv_lhs => rw [← hU]
    rw [e_union _ hd2, e_union _ hd1, e_nad_comm R ({v} ∪ Y) X, hs1, h8, e_nad_comm R Y {v},
      e_nad_comm R X {v}]
    ring
  rw [hg] at hgain
  rw [hs1, hXv] at ht
  rw [hb0, hvY0] at hp
  have h9 : bad R t S ≤ bad R r X + bad R s Y + e R X Y := by linarith
  have h10 := mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ 2 * q)
  linarith

/-! ### Schemes of cuts -/

/-- `1` for an arc from the first vertex to the second. -/
def outn : Label → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]

/-- `1` for an arc from the second vertex to the first. -/
def inn : Label → ℤ := ![0, 0, 1, 0, 0, 0, 0, 0]

/-- `1` for distinct vertices joined by no arc. -/
def non : Label → ℤ := ![0, 0, 0, 1, 1, 1, 1, 1]

/-- A finite number of cuts around a vertex `v`, with positive weights `w j`, together with quadratic
forms. In the cut `j` a vertex not adjacent to `v` with label `p` goes to the side of the out-neighbours
of `v` with weight `x j p / 2`. The form `i` is `θ i` times the square of the sum of `σ i`. -/
structure Scheme where
  cuts : ℕ
  forms : ℕ
  w : Fin cuts → ℤ
  x : Fin cuts → Label → ℤ
  θ : Fin forms → ℤ
  σ : Fin forms → Label → ℤ
  P : ℤ
  Q : ℤ

namespace Scheme

variable (D : Scheme)

/-- Twice the weight of the side of the out-neighbours. -/
def B (j : Fin D.cuts) (p : Label) : ℤ := 2 * outn p + non p * D.x j p

/-- Twice the weight of the side of the in-neighbours. -/
def A (j : Fin D.cuts) (p : Label) : ℤ := 2 * inn p + non p * (2 - D.x j p)

/-- `Q` for a nonadjacent pair and `-P` for an arc. -/
def val (s : Label) : ℤ := D.Q * non s - D.P * outn s

/-- The contribution of `(v, a, b)`, where `p`, `r` and `s` are the labels of `(v, a)`, `(v, b)` and
`(a, b)`. -/
def term (p r s : Label) : ℤ :=
  2 * ∑ j, D.w j * (D.B j p * D.A j r * D.val s) - ∑ i, D.θ i * (D.σ i p * D.σ i r) +
    if s = 0 then 8 * D.Q * (∑ j, D.w j) * non p else 0

/-- The six contributions of three vertices add up to a nonnegative number. -/
def Checked (m t : ℕ) : Prop :=
  ∀ p s r : Label, Fits m t p s r → Fits m t r (inv s) p → Fits m t (inv p) r s →
    Fits m t s (inv r) (inv p) → Fits m t (inv r) p (inv s) → Fits m t (inv s) (inv p) (inv r) →
    0 ≤ D.term p r s + D.term r p (inv s) + D.term (inv p) s r + D.term s (inv p) (inv r) +
      D.term (inv r) (inv s) p + D.term (inv s) (inv r) (inv p)

instance (m t : ℕ) : Decidable (D.Checked m t) := by unfold Checked; infer_instance

/-- The signs that are needed. -/
def Signs : Prop :=
  0 < D.cuts ∧ 0 < D.P ∧ 0 < D.Q ∧ (∀ j, 0 < D.w j) ∧ (∀ i, 0 ≤ D.θ i) ∧
    ∀ j p, 0 ≤ D.x j p ∧ D.x j p ≤ 2

instance : Decidable D.Signs := by unfold Signs; infer_instance

end Scheme

theorem sum_sym (S : Finset V) (f : V → V → V → ℤ)
    (h : ∀ v a b, 0 ≤ f v a b + f v b a + f a v b + f a b v + f b v a + f b a v) :
    0 ≤ ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f v a b := by
  have h' : 0 ≤ ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S,
      (f v a b + f v b a + f a v b + f a b v + f b v a + f b a v) :=
    sum_nonneg fun v _ => sum_nonneg fun a _ => sum_nonneg fun b _ => h v a b
  simp only [sum_add_distrib] at h'
  have e1 : ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f v b a = ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f v a b :=
    sum_congr rfl fun v _ => sum_comm
  have e2 : ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f a v b = ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f v a b := sum_comm
  have e3 : ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f a b v = ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f v a b :=
    sum_comm.trans (sum_congr rfl fun a _ => sum_comm)
  have e4 : ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f b v a = ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f v a b :=
    (sum_congr rfl fun v _ => sum_comm).trans sum_comm
  have e5 : ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f b a v = ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f v a b :=
    ((sum_congr rfl fun v _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun b _ => sum_comm)
  linarith

theorem sum_rot {ι : Type*} [Fintype ι] (S : Finset V) (f : V → V → ι → ℤ) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ i, f a b i = ∑ i, ∑ a ∈ S, ∑ b ∈ S, f a b i := by
  calc _ = ∑ a ∈ S, ∑ i, ∑ b ∈ S, f a b i := sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

/-- The sum of the contributions with first vertex `v`. -/
theorem sum_term (D : Scheme) (S : Finset V) (l : V → V → Label) (hl : ∀ a b, l a b = 0 ↔ a = b) (v : V) :
    ∑ a ∈ S, ∑ b ∈ S, D.term (l v a) (l v b) (l a b) =
      2 * ∑ j, D.w j * (4 * D.Q * ∑ a ∈ S, non (l v a) +
        ∑ a ∈ S, ∑ b ∈ S, D.B j (l v a) * D.A j (l v b) * D.val (l a b)) -
      ∑ i, D.θ i * (∑ a ∈ S, D.σ i (l v a)) ^ 2 := by
  classical
  have h1 : ∑ a ∈ S, ∑ b ∈ S, ∑ j, D.w j * (D.B j (l v a) * D.A j (l v b) * D.val (l a b)) =
      ∑ j, D.w j * ∑ a ∈ S, ∑ b ∈ S, D.B j (l v a) * D.A j (l v b) * D.val (l a b) := by
    rw [sum_rot]
    simp only [mul_sum]
  have h2 : ∑ a ∈ S, ∑ b ∈ S, ∑ i, D.θ i * (D.σ i (l v a) * D.σ i (l v b)) =
      ∑ i, D.θ i * (∑ a ∈ S, D.σ i (l v a)) ^ 2 := by
    rw [sum_rot]
    refine sum_congr rfl fun i _ => ?_
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
  have h3 : ∑ a ∈ S, ∑ b ∈ S, (if l a b = 0 then 8 * D.Q * (∑ j, D.w j) * non (l v a) else 0) =
      8 * D.Q * (∑ j, D.w j) * ∑ a ∈ S, non (l v a) := by
    refine (sum_congr rfl fun a ha => ?_).trans (mul_sum S (fun a => non (l v a)) _).symm
    simp only [hl]
    rw [sum_ite_eq, ite_eq_left ha]
  simp only [Scheme.term, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [h2, h3, h1]
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul]
  ring

/-! ### From a checked scheme to a cut -/

theorem label_eq_zero {R : V → V → Prop} {t : ℕ} {a b : V} : label R t a b = 0 ↔ a = b := by
  unfold label
  split_ifs with h <;> simp [h]

theorem ind_out {R : V → V → Prop} (h1 : ∀ v, ¬ R v v) (t : ℕ) (a b : V) :
    ind R a b = outn (label R t a b) := by
  by_cases h0 : a = b
  · subst h0; simp [label, outn, ind_neg (h1 a)]
  by_cases h : R a b
  · simp [label, outn, ind_pos h, h0, h]
  · rw [ind_neg h]
    unfold label
    simp only [h0, h, ite_false]
    split_ifs <;> simp [outn]

theorem ind_in {R : V → V → Prop} (h1 : ∀ v, ¬ R v v) (h2 : ∀ u v, R u v → ¬ R v u) (t : ℕ) (a b : V) :
    ind R b a = inn (label R t a b) := by
  by_cases h0 : a = b
  · subst h0; simp [label, inn, ind_neg (h1 a)]
  by_cases h : R a b
  · simp [label, inn, ind_neg (h2 _ _ h), h0, h]
  by_cases h' : R b a
  · simp [label, inn, ind_pos h', h0, h, h']
  · rw [ind_neg h']
    unfold label
    simp only [h0, h, h', ite_false]
    split_ifs <;> simp [inn]

theorem ind_non {R : V → V → Prop} (t : ℕ) (a b : V) :
    ind (Nad R) a b = non (label R t a b) := by
  by_cases h0 : a = b
  · rw [ind_neg fun h : Nad R a b => h.1 h0]; simp [label, non, h0]
  by_cases h : R a b
  · rw [ind_neg fun h' : Nad R a b => h'.2.1 h]; simp [label, non, h0, h]
  by_cases h' : R b a
  · rw [ind_neg fun h2 : Nad R a b => h2.2.2 h']; simp [label, non, h0, h, h']
  · rw [ind_pos (show Nad R a b from ⟨h0, h, h'⟩)]
    unfold label
    simp only [h0, h, h', ite_false]
    split_ifs <;> simp [non]

theorem hasCut_of_scheme {R : V → V → Prop} {m t : ℕ} (D : Scheme) (hD : D.Signs) (hc : D.Checked m t)
    (hR : NoClosed R m) (hm : 4 ≤ m) (hm' : m ≤ 6) (ht : t = 2 ∨ t = 3 ∧ 6 ≤ m) {S : Finset V}
    (hS : S.Nonempty) : HasCut R (D.P / D.Q) S := by
  classical
  obtain ⟨hJ, hP, hQ, hw, hθ, hx⟩ := hD
  have h1 : ∀ v, ¬ R v v := fun v h => hR 1 v (by omega) (by omega) (walk_one.2 h)
  have h2 : ∀ u v, R u v → ¬ R v u := fun u v h h' =>
    hR.absurd (walk_one.2 h) (walk_one.2 h') (by omega) (by omega)
  set l := label R t with hl
  have hinv : ∀ a b, l b a = inv (l a b) := label_inv hR hm (by omega)
  have hfit : ∀ v a b, Fits m t (l v a) (l a b) (l v b) := fits hR hm ht hm'
  have h3 := sum_sym S (fun v a b => D.term (l v a) (l v b) (l a b)) fun v a b => by
    have h4 := hfit v b a
    have h5 := hfit a v b
    have h6 := hfit a b v
    have h7 := hfit b v a
    have h8 := hfit b a v
    simp only [hinv a b, hinv v a, hinv v b] at h4 h5 h6 h7 h8 ⊢
    exact hc _ _ _ (hfit v a b) h4 h5 h6 h7 h8
  simp only [sum_term D S l (fun a b => label_eq_zero)] at h3
  set h : V → Fin D.cuts → ℤ := fun v j => 4 * D.Q * ∑ a ∈ S, non (l v a) +
    ∑ a ∈ S, ∑ b ∈ S, D.B j (l v a) * D.A j (l v b) * D.val (l a b) with hh
  obtain ⟨v, hv, j, hj⟩ : ∃ v ∈ S, ∃ j, 0 ≤ h v j := by
    by_contra hcon
    push Not at hcon
    have h4 : ∑ v ∈ S, (2 * ∑ j, D.w j * h v j - ∑ i, D.θ i * (∑ a ∈ S, D.σ i (l v a)) ^ 2) < 0 := by
      refine sum_neg (fun v hv => ?_) hS
      have h5 : ∑ j, D.w j * h v j < 0 :=
        sum_neg (fun j _ => mul_neg_of_pos_of_neg (hw j) (hcon v hv j)) ⟨⟨0, hJ⟩, mem_univ _⟩
      have h6 : 0 ≤ ∑ i, D.θ i * (∑ a ∈ S, D.σ i (l v a)) ^ 2 :=
        sum_nonneg fun i _ => mul_nonneg (hθ i) (sq_nonneg _)
      linarith
    exact absurd h3 (not_le.2 h4)
  have hQ' : (0 : ℝ) < D.Q := by exact_mod_cast hQ
  set x : V → ℝ := fun u => (D.x j (l v u) : ℝ) / 2 with hxd
  have hgain : 0 ≤ gain R (D.P / D.Q) S v x := by
    have e1 : ∀ a, ind R v a + ind (Nad R) v a * x a = (D.B j (l v a) : ℝ) / 2 := fun a => by
      rw [ind_out h1 t, ind_non t, Scheme.B]; push_cast; ring
    have e2 : ∀ b, ind R b v + ind (Nad R) v b * (1 - x b) = (D.A j (l v b) : ℝ) / 2 := fun b => by
      rw [ind_in h1 h2 t, ind_non t, Scheme.A]; push_cast; ring
    have e3 : ∀ a b, ind (Nad R) a b - D.P / D.Q * ind R a b = (D.val (l a b) : ℝ) / D.Q := fun a b => by
      rw [ind_out h1 t, ind_non t, ← hl, Scheme.val]; push_cast; field_simp
    have e4 : gain R (D.P / D.Q) S v x = (h v j : ℝ) / (4 * D.Q) := by
      unfold gain
      simp only [e1, e2, e3]
      rw [hh]
      push_cast
      rw [add_div, mul_div_cancel_left₀ _ (by positivity), sum_div]
      congr 1
      · exact sum_congr rfl fun u _ => ind_non t v u
      · refine sum_congr rfl fun a _ => ?_
        rw [sum_div]
        refine sum_congr rfl fun b _ => ?_
        field_simp
        ring
    rw [e4]
    exact div_nonneg (by exact_mod_cast hj) (by positivity)
  have hx01 : ∀ u, 0 ≤ x u ∧ x u ≤ 1 := fun u => by
    have h5 : (0 : ℝ) ≤ D.x j (l v u) := by exact_mod_cast (hx j (l v u)).1
    have h6 : (D.x j (l v u) : ℝ) ≤ 2 := by exact_mod_cast (hx j (l v u)).2
    constructor <;> simp only [hxd] <;> linarith
  obtain ⟨y, hy, hy1, -⟩ := round (gain R (D.P / D.Q) S v) (fun z u t => affine_sum S _ (fun a => ind R v a)
    (fun a => ind (Nad R) v a) (fun b => ind R b v) (fun b => ind (Nad R) v b)
    (fun a b => ind (Nad R) a b - D.P / D.Q * ind R a b)
    (fun a => by simp only [ind_neg (h1 a), ind_neg fun h : Nad R a a => h.1 rfl]; ring) z u t) x hx01 S
  exact ⟨v, hv, y, hy1, hgain.trans hy⟩

/-! ### Three schemes -/

/-- Cuts for digraphs without cycles of length at most four. -/
def four : Scheme where
  cuts := 3
  forms := 1
  w := ![6, 4, 25]
  x := ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1, 1], ![0, 0, 0, 2, 0, 1, 1, 1]]
  θ := ![248]
  σ := ![![0, 0, 0, 1, -1, 0, 0, 0]]
  P := 7
  Q := 2

/-- Cuts for digraphs without cycles of length at most five. -/
def five : Scheme where
  cuts := 4
  forms := 1
  w := ![2, 9, 23, 5]
  x := ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 1, 1, 1],
    ![0, 0, 0, 2, 1, 2, 2, 2]]
  θ := ![34]
  σ := ![![0, 0, 0, 3, 1, -2, -2, -2]]
  P := 13
  Q := 3

/-- Cuts for digraphs without cycles of length at most six. -/
def six : Scheme where
  cuts := 6
  forms := 3
  w := ![4, 9, 13, 17, 3, 8]
  x := ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 1, 0, 0],
    ![0, 0, 0, 2, 0, 2, 1, 2], ![0, 0, 0, 2, 0, 2, 2, 0], ![0, 0, 0, 2, 1, 2, 2, 2]]
  θ := ![71, 132, 16]
  σ := ![![0, 0, 0, 1, -1, -2, 2, 0], ![0, 0, 0, 2, -2, -1, 1, 0], ![0, 0, 0, 2, 2, -1, -1, 0]]
  P := 25
  Q := 4

theorem four_checked : four.Signs ∧ four.Checked 4 2 := by decide +kernel

theorem five_checked : five.Signs ∧ five.Checked 5 2 := by decide +kernel

theorem six_checked : six.Signs ∧ six.Checked 6 3 := by decide +kernel

/-! ### The cuts of Liang and Xu -/

/-- The distance from `a` to `b` is `n`. -/
def Di (R : V → V → Prop) (n : ℕ) (a b : V) : Prop := Walk R n a b ∧ ∀ k < n, ¬ Walk R k a b

/-- There is a walk of length at most `n` from `a` to `b`. -/
def Near (R : V → V → Prop) (n : ℕ) (a b : V) : Prop := ∃ j ≤ n, Walk R j a b

theorem Di.unique {R : V → V → Prop} {n k : ℕ} {a b : V} (h : Di R n a b) (h' : Di R k a b) : n = k := by
  rcases lt_trichotomy n k with h1 | h1 | h1
  · exact (h'.2 n h1 h.1).elim
  · exact h1
  · exact (h.2 k h1 h'.1).elim

theorem Di.not_adj {R : V → V → Prop} {n : ℕ} {a b : V} (h : Di R (n + 2) a b) : ¬ R a b :=
  fun h' => h.2 1 (by omega) (walk_one.2 h')

theorem Di.ne {R : V → V → Prop} {n : ℕ} {a b : V} (h : Di R (n + 1) a b) : a ≠ b :=
  fun h' => h.2 0 (by omega) h'

theorem ind_le_one (P : V → V → Prop) (a b : V) : ind P a b ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- The contribution of one pair to the gain of the cut given by the vertices at distance at most `k + 2`
from `v`. -/
theorem cut_pair {R : V → V → Prop} {m k : ℕ} (hR : NoClosed R m) (hk : k + 4 ≤ m) {q : ℝ} (hq : 0 ≤ q)
    (v a b : V) :
    ∑ i ∈ Ico k (m - 3), ind R v a * ind (Di R (i + 2)) a b * ind (Di R (i + 3)) v b +
      ∑ i ∈ range (k + 1), ind R b v * ind (Di R (i + 2)) v a * ind (Di R (i + 3)) b a -
      q * (ind (Di R (k + 2)) v a * ind R a b * ind (Di R (k + 3)) v b) ≤
    (ind R v a + ind (Nad R) v a * ind (Near R (k + 2)) v a) *
      (ind R b v + ind (Nad R) v b * (1 - ind (Near R (k + 2)) v b)) *
      (ind (Nad R) a b - q * ind R a b) := by
  have hc := @NoClosed.absurd V R m hR
  by_cases H1 : ∃ i ∈ Ico k (m - 3), R v a ∧ Di R (i + 2) a b ∧ Di R (i + 3) v b
  · obtain ⟨i, hi, h1, h2, h3⟩ := H1
    have hi' := mem_Ico.1 hi
    have hab : ¬ R a b := h2.not_adj
    have hvb : ¬ R v b := Di.not_adj (n := i + 1) h3
    have hN : Nad R a b := ⟨Di.ne (n := i + 1) h2, hab, fun h => hc h2.1 (walk_one.2 h) (by omega) (by omega)⟩
    have hX : ind R v a + ind (Nad R) v a * ind (Near R (k + 2)) v a = 1 := by
      rw [ind_pos h1, ind_neg fun h : Nad R v a => h.2.1 h1]; ring
    have hY : ind R b v + ind (Nad R) v b * (1 - ind (Near R (k + 2)) v b) = 1 := by
      by_cases hbv : R b v
      · rw [ind_pos hbv, ind_neg fun h : Nad R v b => h.2.2 hbv]; ring
      · rw [ind_neg hbv, ind_pos (show Nad R v b from ⟨Di.ne (n := i + 2) h3, hvb, hbv⟩),
          ind_neg fun h : Near R (k + 2) v b => by
            obtain ⟨j, hj, hj'⟩ := h
            exact h3.2 j (by omega) hj']
        ring
    have s1 : ∑ i ∈ Ico k (m - 3), ind R v a * ind (Di R (i + 2)) a b * ind (Di R (i + 3)) v b = 1 := by
      rw [sum_eq_single_of_mem i hi fun j _ hj => ?_, ind_pos h1, ind_pos h2, ind_pos h3]
      · norm_num
      · rw [ind_neg fun h : Di R (j + 3) v b => hj (by have := h.unique h3; omega), mul_zero]
    have s2 : ∑ i ∈ range (k + 1), ind R b v * ind (Di R (i + 2)) v a * ind (Di R (i + 3)) b a = 0 :=
      sum_eq_zero fun j _ => by
        rw [ind_neg fun h : Di R (j + 2) v a => h.not_adj h1]; ring
    rw [s1, s2, hX, hY, ind_pos hN, ind_neg hab]
    norm_num
  by_cases H2 : ∃ i ∈ range (k + 1), R b v ∧ Di R (i + 2) v a ∧ Di R (i + 3) b a
  · obtain ⟨i, hi, h1, h2, h3⟩ := H2
    have hi' := mem_range.1 hi
    have hva : ¬ R v a := h2.not_adj
    have hab : ¬ R a b := fun h =>
      hc h2.1 ((walk_one.2 h).append (walk_one.2 h1)) (by omega) (by omega)
    have hN : Nad R a b := ⟨(Di.ne (n := i + 2) h3).symm, hab, Di.not_adj (n := i + 1) h3⟩
    have hNv : Nad R v a := ⟨Di.ne (n := i + 1) h2, hva, fun h => hc h2.1 (walk_one.2 h) (by omega) (by omega)⟩
    have hX : ind R v a + ind (Nad R) v a * ind (Near R (k + 2)) v a = 1 := by
      rw [ind_neg hva, ind_pos hNv, ind_pos (show Near R (k + 2) v a from ⟨i + 2, by omega, h2.1⟩)]; ring
    have hY : ind R b v + ind (Nad R) v b * (1 - ind (Near R (k + 2)) v b) = 1 := by
      rw [ind_pos h1, ind_neg fun h : Nad R v b => h.2.2 h1]; ring
    have s1 : ∑ i ∈ Ico k (m - 3), ind R v a * ind (Di R (i + 2)) a b * ind (Di R (i + 3)) v b = 0 :=
      sum_eq_zero fun j _ => by rw [ind_neg hva]; ring
    have s2 : ∑ i ∈ range (k + 1), ind R b v * ind (Di R (i + 2)) v a * ind (Di R (i + 3)) b a = 1 := by
      rw [sum_eq_single_of_mem i hi fun j _ hj => ?_, ind_pos h1, ind_pos h2, ind_pos h3]
      · norm_num
      · rw [ind_neg fun h : Di R (j + 3) b a => hj (by have := h.unique h3; omega), mul_zero]
    rw [s1, s2, hX, hY, ind_pos hN, ind_neg hab]
    norm_num
  have s1 : ∑ i ∈ Ico k (m - 3), ind R v a * ind (Di R (i + 2)) a b * ind (Di R (i + 3)) v b = 0 := by
    refine sum_eq_zero fun j hj => ?_
    by_cases h1 : R v a
    · by_cases h2 : Di R (j + 2) a b
      · rw [ind_neg fun h3 : Di R (j + 3) v b => H1 ⟨j, hj, h1, h2, h3⟩, mul_zero]
      · rw [ind_neg h2]; ring
    · rw [ind_neg h1]; ring
  have s2 : ∑ i ∈ range (k + 1), ind R b v * ind (Di R (i + 2)) v a * ind (Di R (i + 3)) b a = 0 := by
    refine sum_eq_zero fun j hj => ?_
    by_cases h1 : R b v
    · by_cases h2 : Di R (j + 2) v a
      · rw [ind_neg fun h3 : Di R (j + 3) b a => H2 ⟨j, hj, h1, h2, h3⟩, mul_zero]
      · rw [ind_neg h2]; ring
    · rw [ind_neg h1]; ring
  rw [s1, s2]
  -- the two sides have weights `0` or `1`
  have hX : (ind R v a + ind (Nad R) v a * ind (Near R (k + 2)) v a = 1 ∧ Near R (k + 2) v a) ∨
      ind R v a + ind (Nad R) v a * ind (Near R (k + 2)) v a = 0 := by
    by_cases h1 : R v a
    · exact Or.inl ⟨by rw [ind_pos h1, ind_neg fun h : Nad R v a => h.2.1 h1]; ring,
        1, by omega, walk_one.2 h1⟩
    · by_cases h2 : Nad R v a
      · by_cases h3 : Near R (k + 2) v a
        · exact Or.inl ⟨by rw [ind_neg h1, ind_pos h2, ind_pos h3]; ring, h3⟩
        · exact Or.inr (by rw [ind_neg h1, ind_neg h3]; ring)
      · exact Or.inr (by rw [ind_neg h1, ind_neg h2]; ring)
  have hY : (ind R b v + ind (Nad R) v b * (1 - ind (Near R (k + 2)) v b) = 1 ∧
        (R b v ∨ ¬ Near R (k + 2) v b)) ∨
      ind R b v + ind (Nad R) v b * (1 - ind (Near R (k + 2)) v b) = 0 := by
    by_cases h1 : R b v
    · exact Or.inl ⟨by rw [ind_pos h1, ind_neg fun h : Nad R v b => h.2.2 h1]; ring, Or.inl h1⟩
    · by_cases h2 : Nad R v b
      · by_cases h3 : Near R (k + 2) v b
        · exact Or.inr (by rw [ind_neg h1, ind_pos h3]; ring)
        · exact Or.inl ⟨by rw [ind_neg h1, ind_pos h2, ind_neg h3]; ring, Or.inr h3⟩
      · exact Or.inr (by rw [ind_neg h1, ind_neg h2]; ring)
  have hZ : 0 ≤ q * (ind (Di R (k + 2)) v a * ind R a b * ind (Di R (k + 3)) v b) :=
    mul_nonneg hq (mul_nonneg (mul_nonneg (ind_nonneg _ _ _) (ind_nonneg _ _ _)) (ind_nonneg _ _ _))
  rcases hX with ⟨hX, j, hj, hj'⟩ | hX
  · rcases hY with ⟨hY, h5⟩ | hY
    · rw [hX, hY]
      by_cases hab : R a b
      · have hw : Walk R (j + 1) v b := hj'.append (walk_one.2 hab)
        have hn : ¬ Near R (k + 2) v b := h5.elim
          (fun h => (hc hw (walk_one.2 h) (by omega) (by omega)).elim) id
        have hjk : j = k + 2 := by
          by_contra h
          exact hn ⟨j + 1, by omega, hw⟩
        subst hjk
        have h1 : Di R (k + 2) v a :=
          ⟨hj', fun i hi h => hn ⟨i + 1, by omega, h.append (walk_one.2 hab)⟩⟩
        have h2 : Di R (k + 3) v b := ⟨hw, fun i hi h => hn ⟨i, by omega, h⟩⟩
        rw [ind_pos h1, ind_pos h2, ind_pos hab]
        linarith [ind_nonneg (Nad R) a b]
      · rw [ind_neg hab]
        linarith [ind_nonneg (Nad R) a b]
    · rw [hY]; linarith
  · rw [hX]; linarith

/-- The number of arcs `y → z` for which the distances from `x` are `i + 2` and `i + 3`. -/
noncomputable def far (R : V → V → Prop) (S : Finset V) (i : ℕ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ind (Di R (i + 2)) x y * ind R y z * ind (Di R (i + 3)) x z

/-- The number of arcs `x → y` for which the distances to `z` are `i + 3` and `i + 2`. -/
noncomputable def far' (R : V → V → Prop) (S : Finset V) (i : ℕ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ind R x y * ind (Di R (i + 2)) y z * ind (Di R (i + 3)) x z

theorem sum_gain_ge {R : V → V → Prop} {m k : ℕ} (hR : NoClosed R m) (hk : k + 4 ≤ m) {q : ℝ} (hq : 0 ≤ q)
    (S : Finset V) :
    ∑ i ∈ Ico k (m - 3), far' R S i + ∑ i ∈ range (k + 1), far' R S i - q * far R S k ≤
      ∑ v ∈ S, gain R q S v (ind (Near R (k + 2)) v) := by
  have h1 : ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S,
      (∑ i ∈ Ico k (m - 3), ind R v a * ind (Di R (i + 2)) a b * ind (Di R (i + 3)) v b +
      ∑ i ∈ range (k + 1), ind R b v * ind (Di R (i + 2)) v a * ind (Di R (i + 3)) b a -
      q * (ind (Di R (k + 2)) v a * ind R a b * ind (Di R (k + 3)) v b)) ≤
      ∑ v ∈ S, gain R q S v (ind (Near R (k + 2)) v) := by
    refine sum_le_sum fun v _ => ?_
    have h2 := sum_le_sum fun a (_ : a ∈ S) => sum_le_sum fun b (_ : b ∈ S) => cut_pair hR hk hq v a b
    refine h2.trans ?_
    unfold gain
    linarith [sum_nonneg fun u (_ : u ∈ S) => ind_nonneg (Nad R) v u]
  refine le_of_eq_of_le ?_ h1
  have h3 : ∀ (I : Finset ℕ) (f : ℕ → V → V → V → ℝ), ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, ∑ i ∈ I, f i v a b =
      ∑ i ∈ I, ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, f i v a b := by
    intro I f
    calc _ = ∑ v ∈ S, ∑ a ∈ S, ∑ i ∈ I, ∑ b ∈ S, f i v a b :=
          sum_congr rfl fun v _ => sum_congr rfl fun a _ => sum_comm
      _ = ∑ v ∈ S, ∑ i ∈ I, ∑ a ∈ S, ∑ b ∈ S, f i v a b := sum_congr rfl fun v _ => sum_comm
      _ = _ := sum_comm
  simp only [sum_add_distrib, sum_sub_distrib, h3, ← mul_sum]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  -- the vertices are renamed: `x = b`, `y = v`, `z = a`
  unfold far'
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]

theorem hasCut_of_far {R : V → V → Prop} {m : ℕ} (hR : NoClosed R m) (hm : 4 ≤ m) {S : Finset V}
    (hS : S.Nonempty) (h : ∑ i ∈ range (m - 3), far R S i ≤ ∑ i ∈ range (m - 3), far' R S i) :
    HasCut R (m - 2 : ℕ) S := by
  have hq : (0 : ℝ) ≤ (m - 2 : ℕ) := Nat.cast_nonneg _
  have h1 : ∑ k ∈ range (m - 3), (∑ i ∈ Ico k (m - 3), far' R S i + ∑ i ∈ range (k + 1), far' R S i -
      (m - 2 : ℕ) * far R S k) ≤
      ∑ k ∈ range (m - 3), ∑ v ∈ S, gain R (m - 2 : ℕ) S v (ind (Near R (k + 2)) v) :=
    sum_le_sum fun k hk => sum_gain_ge hR (by have := mem_range.1 hk; omega) hq S
  have h2 : ∑ k ∈ range (m - 3), (∑ i ∈ Ico k (m - 3), far' R S i + ∑ i ∈ range (k + 1), far' R S i -
      (m - 2 : ℕ) * far R S k) =
      (m - 2 : ℕ) * (∑ i ∈ range (m - 3), far' R S i - ∑ i ∈ range (m - 3), far R S i) := by
    have h3 : ∀ k ∈ range (m - 3), ∑ i ∈ Ico k (m - 3), far' R S i + ∑ i ∈ range (k + 1), far' R S i -
        (m - 2 : ℕ) * far R S k =
        ∑ i ∈ range (m - 3), far' R S i + far' R S k - (m - 2 : ℕ) * far R S k := by
      intro k hk
      rw [← sum_range_add_sum_Ico _ (mem_range.1 hk).le, sum_range_succ]
      ring
    rw [sum_congr rfl h3, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e1 : 4 + n - 3 = n + 1 := by omega
    have e2 : 4 + n - 2 = n + 2 := by omega
    rw [e1, e2]
    push_cast
    ring
  have h4 : ∑ k ∈ range (m - 3), (0 : ℝ) ≤
      ∑ k ∈ range (m - 3), ∑ v ∈ S, gain R (m - 2 : ℕ) S v (ind (Near R (k + 2)) v) := by
    rw [sum_const_zero]
    refine le_trans ?_ h1
    rw [h2]
    exact mul_nonneg hq (sub_nonneg.2 h)
  obtain ⟨k, -, h5⟩ := exists_le_of_sum_le (nonempty_range_iff.2 (by omega)) h4
  rw [← sum_const_zero (s := S)] at h5
  obtain ⟨v, hv, h6⟩ := exists_le_of_sum_le hS h5
  refine ⟨v, hv, _, fun u _ => ?_, h6⟩
  unfold ind; split_ifs <;> simp

/-! ### Reversing the arcs -/

theorem walk_rev {R : V → V → Prop} {n : ℕ} {a b : V} : Walk (fun a b => R b a) n a b ↔ Walk R n b a := by
  have h : ∀ (R : V → V → Prop) (n : ℕ) (a b : V), Walk (fun a b => R b a) n a b → Walk R n b a := by
    intro R n
    induction n with
    | zero => exact fun a b h => (show a = b from h).symm
    | succ n ih =>
      rintro a b ⟨c, h1, h2⟩
      exact (ih c b h2).append (walk_one.2 h1)
  exact ⟨h R n a b, h (fun a b => R b a) n b a⟩

theorem di_rev {R : V → V → Prop} {n : ℕ} {a b : V} : Di (fun a b => R b a) n a b ↔ Di R n b a := by
  unfold Di; simp only [walk_rev]

theorem ind_congr {P Q : V → V → Prop} {a b c d : V} (h : P a b ↔ Q c d) : ind P a b = ind Q c d := by
  by_cases h' : P a b
  · rw [ind_pos h', ind_pos (h.1 h')]
  · rw [ind_neg h', ind_neg fun h2 => h' (h.2 h2)]

theorem far_rev (R : V → V → Prop) (S : Finset V) (i : ℕ) : far (fun a b => R b a) S i = far' R S i := by
  have hD : ∀ n a b, ind (Di (fun a b => R b a) n) a b = ind (Di R n) b a := fun n a b => ind_congr di_rev
  have hI : ∀ a b, ind (fun a b => R b a) a b = ind R b a := fun a b => ind_congr Iff.rfl
  unfold far far'
  calc _ = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ind R z y * ind (Di R (i + 2)) y x * ind (Di R (i + 3)) z x :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
          rw [hD, hD, hI]; ring
    _ = ∑ x ∈ S, ∑ z ∈ S, ∑ y ∈ S, ind R z y * ind (Di R (i + 2)) y x * ind (Di R (i + 3)) z x :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ z ∈ S, ∑ x ∈ S, ∑ y ∈ S, ind R z y * ind (Di R (i + 2)) y x * ind (Di R (i + 3)) z x := sum_comm
    _ = _ := sum_congr rfl fun z _ => sum_comm

theorem hasCut_rev {R : V → V → Prop} {q : ℝ} {S : Finset V} (h : HasCut (fun a b => R b a) q S) :
    HasCut R q S := by
  obtain ⟨v, hv, y, hy, hg⟩ := h
  refine ⟨v, hv, fun u => 1 - y u, fun u hu => ?_, ?_⟩
  · rcases hy u hu with h | h <;> simp [h]
  refine le_of_le_of_eq hg ?_
  have hN : ∀ a b, ind (Nad fun a b => R b a) a b = ind (Nad R) a b := fun a b =>
    ind_congr ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  have hI : ∀ a b, ind (fun a b => R b a) a b = ind R b a := fun a b => ind_congr Iff.rfl
  unfold gain
  simp only [hN, hI]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [ind_nad_comm R b a]
  ring

theorem hasCut_liang_xu {R : V → V → Prop} {m : ℕ} (hR : NoClosed R m) (hm : 4 ≤ m) {S : Finset V}
    (hS : S.Nonempty) : HasCut R (m - 2 : ℕ) S := by
  rcases le_total (∑ i ∈ range (m - 3), far R S i) (∑ i ∈ range (m - 3), far' R S i) with h | h
  · exact hasCut_of_far hR hm hS h
  · refine hasCut_rev (hasCut_of_far (fun n v h1 h2 h3 => hR n v h1 h2 (walk_rev.1 h3)) hm hS ?_)
    have e1 : ∀ i, far (fun a b => R b a) S i = far' R S i := far_rev R S
    have e2 : ∀ i, far' (fun a b => R b a) S i = far R S i := fun i => (far_rev (fun a b => R b a) S i).symm
    simp only [e1, e2]
    exact h

/-! ### Digraphs -/

open ChudnovskySeymourSullivan

/-- Twice the number of nonadjacent unordered pairs is the number of nonadjacent ordered pairs. -/
theorem two_mul_nonEdgeCount [Fintype V] (G : Digraph V) :
    e (Nad G.Adj) univ univ = 2 * nonEdgeCount G := by
  classical
  have h := (G.toSimpleGraphInclusiveᶜ).sum_degrees_eq_twice_card_edges
  have h' : (∑ a, ((G.toSimpleGraphInclusiveᶜ).degree a : ℝ)) = 2 * nonEdgeCount G := by
    rw [nonEdgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact_mod_cast h
  rw [← h']
  refine sum_congr rfl fun a _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_sum_ones,
    SimpleGraph.neighborFinset_eq_filter, sum_filter, Nat.cast_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold ind
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  simp only [Nad, SimpleGraph.compl_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  tauto

/-- The arcs that do not increase a rank are a feedback arc set. -/
theorem exists_feedback [Fintype V] (G : Digraph V) (r : V → ℕ) :
    ∃ F : Finset (V × V), (F.card : ℝ) = bad G.Adj r univ ∧ IsAcyclic (deleteArcs G F) := by
  classical
  refine ⟨univ.filter fun p => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1, ?_, ?_⟩
  · rw [bad, e, card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product, Nat.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Nat.cast_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases hp : G.Adj a b ∧ r b ≤ r a
    · rw [ite_eq_left hp, Nat.cast_one]
      exact (ind_pos (P := fun a b => G.Adj a b ∧ r b ≤ r a) hp).symm
    · rw [ite_eq_right hp, Nat.cast_zero]
      exact (ind_neg (P := fun a b => G.Adj a b ∧ r b ≤ r a) hp).symm
  · intro v hv
    have h : ∀ a b, Relation.TransGen (deleteArcs G (univ.filter fun p : V × V =>
        G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)).Adj a b → r a < r b := by
      have hs : ∀ a b, (deleteArcs G (univ.filter fun p : V × V =>
          G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)).Adj a b → r a < r b := by
        intro a b hab
        by_contra hlt
        exact hab.2 (mem_filter.2 ⟨mem_univ _, hab.1, not_lt.1 hlt⟩)
      intro a b hab
      induction hab with
      | single h => exact hs _ _ h
      | tail _ h ih => exact ih.trans (hs _ _ h)
    exact lt_irrefl _ (h v v hv)

theorem Walk.exists_fin {R : V → V → Prop} {n : ℕ} {a b : V} (h : Walk R n a b) :
    ∃ p : Fin (n + 1) → V, p 0 = a ∧ p (Fin.last n) = b ∧ ∀ i : Fin n, R (p i.castSucc) (p i.succ) := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => a, rfl, h, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := h
    obtain ⟨p, h3, h4, h5⟩ := ih h2
    refine ⟨Fin.cons a p, rfl, ?_, fun i => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, h4]
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h3]
        exact h1
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact h5 i

theorem noClosed {G : Digraph V} {m : ℕ} (hG : IsFree G m) : NoClosed G.Adj m := by
  intro n v h0 hn h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨p, h3, h4, h5⟩ := h2.exists_fin
  exact hG n p hn h5 (by rw [h3, h4]; exact h1)

/-- Good cuts for every set of vertices give a small feedback arc set. -/
theorem feedback [Fintype V] {G : Digraph V} {m : ℕ} {q : ℝ} (hm : 2 ≤ m) (hG : IsFree G m) (hq : 0 ≤ q)
    (hcut : ∀ S : Finset V, S.Nonempty → HasCut G.Adj q S) :
    ∃ F : Finset (V × V), q * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  have hR := noClosed hG
  obtain ⟨r, hr⟩ := exists_rank hq (fun v h => hR 1 v (by omega) (by omega) (walk_one.2 h))
    (fun u v h h' => hR.absurd (walk_one.2 h) (walk_one.2 h') (by omega) (by omega)) hcut univ
  obtain ⟨F, hF, hA⟩ := exists_feedback G r
  refine ⟨F, ?_, hA⟩
  rw [← hF, two_mul_nonEdgeCount] at hr
  linarith

theorem feedback_of_scheme {V : Type*} [Fintype V] {G : Digraph V} {m t : ℕ} (D : Scheme) (hD : D.Signs)
    (hc : D.Checked m t) (hG : IsFree G m) (hm : 4 ≤ m) (hm' : m ≤ 6) (ht : t = 2 ∨ t = 3 ∧ 6 ≤ m) :
    ∃ F : Finset (V × V), D.P * F.card ≤ D.Q * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  have hP : (0 : ℝ) < D.P := by exact_mod_cast hD.2.1
  have hQ : (0 : ℝ) < D.Q := by exact_mod_cast hD.2.2.1
  obtain ⟨F, hF, hA⟩ := feedback (by omega) hG (div_nonneg hP.le hQ.le)
    fun S hS => hasCut_of_scheme D hD hc (noClosed hG) hm hm' ht hS
  refine ⟨F, ?_, hA⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hQ] at hF
  have h : (D.P * F.card : ℝ) ≤ D.Q * nonEdgeCount G := by linarith
  exact_mod_cast h

end LocalCuts

namespace ChudnovskySeymourSullivan

/-- If $G$ is $4$-free, then $\beta(G) \le \frac{2}{7}\gamma(G)$: some set of at most
$\frac{2}{7}\gamma(G)$ arcs meets every directed cycle of `G`. -/
theorem two_sevenths.{u} {V : Type u} [Fintype V] (G : Digraph V) (hG : IsFree G 4) :
    ∃ F : Finset (V × V), 7 * F.card ≤ 2 * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  obtain ⟨F, hF, hA⟩ := LocalCuts.feedback_of_scheme LocalCuts.four LocalCuts.four_checked.1
    LocalCuts.four_checked.2 hG le_rfl (by norm_num) (Or.inl rfl)
  have h : (7 : ℤ) * F.card ≤ 2 * nonEdgeCount G := hF
  exact ⟨F, by exact_mod_cast h, hA⟩

/-- If $G$ is $5$-free, then $\beta(G) \le \frac{3}{13}\gamma(G)$. -/
theorem three_thirteenths.{u} {V : Type u} [Fintype V] (G : Digraph V) (hG : IsFree G 5) :
    ∃ F : Finset (V × V), 13 * F.card ≤ 3 * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  obtain ⟨F, hF, hA⟩ := LocalCuts.feedback_of_scheme LocalCuts.five LocalCuts.five_checked.1
    LocalCuts.five_checked.2 hG (by norm_num) (by norm_num) (Or.inl rfl)
  have h : (13 : ℤ) * F.card ≤ 3 * nonEdgeCount G := hF
  exact ⟨F, by exact_mod_cast h, hA⟩

/-- If $G$ is $6$-free, then $\beta(G) \le \frac{4}{25}\gamma(G)$. -/
theorem four_twentyfifths.{u} {V : Type u} [Fintype V] (G : Digraph V) (hG : IsFree G 6) :
    ∃ F : Finset (V × V), 25 * F.card ≤ 4 * nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  obtain ⟨F, hF, hA⟩ := LocalCuts.feedback_of_scheme LocalCuts.six LocalCuts.six_checked.1
    LocalCuts.six_checked.2 hG (by norm_num) le_rfl (Or.inr ⟨rfl, le_rfl⟩)
  have h : (25 : ℤ) * F.card ≤ 4 * nonEdgeCount G := hF
  exact ⟨F, by exact_mod_cast h, hA⟩

/-- If $G$ is $m$-free with $m \ge 4$, then $\beta(G) \le \gamma(G)/(m-2)$ [LX13, Theorem 1.4].
Here $m = k + 4$. -/
theorem chudnovsky_seymour_sullivan.variants.liang_xu {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (hG : IsFree G (k + 4)) :
    ∃ F : Finset (V × V), (k + 2) * F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  obtain ⟨F, hF, hA⟩ := LocalCuts.feedback (by omega) hG (Nat.cast_nonneg (k + 2))
    fun S hS => LocalCuts.hasCut_liang_xu (LocalCuts.noClosed hG) (by omega) hS
  exact ⟨F, by exact_mod_cast hF, hA⟩

end ChudnovskySeymourSullivan

end
