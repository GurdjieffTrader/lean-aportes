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

/-! The definitions `WoodallConjecture.IsDicutShore`, `WoodallConjecture.outArcs` and
`WoodallConjecture.IsDijoin` and the statements `woodall_conjecture.variants.div_six` and
`woodall_conjecture.variants.three_dijoins` are copied verbatim from google-deepmind/formal-conjectures
(commit e688457d9), FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [CLR25] G. Cornuéjols, S. Liu and R. Ravi, *Approximately packing dijoins via nowhere-zero flows*,
  Combinatorica 45 (2025), article 32, arXiv:2311.04337. -/

open Function

namespace WoodallConjecture

variable {V : Type*}

/-- `X` is the shore of a directed cut of `G`: a nonempty proper vertex set that no arc enters.
The dicut itself is `outArcs G X`. -/
def IsDicutShore (G : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ u v, G.Adj u v → v ∈ X → u ∈ X

/-- The arcs of `G` leaving `X`. -/
def outArcs (G : Digraph V) (X : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ X ∧ e.2 ∉ X}

/-- A dijoin of `G`: a set of arcs of `G` meeting every directed cut. -/
def IsDijoin (G : Digraph V) (J : Set (V × V)) : Prop :=
  (∀ e ∈ J, G.Adj e.1 e.2) ∧ ∀ X, IsDicutShore G X → (J ∩ outArcs G X).Nonempty

end WoodallConjecture

/-!
# Approximately packing dijoins

Cornuéjols, Liu and Ravi (Combinatorica 45, 2025): if every directed cut of a finite digraph has at
least `k` arcs, then there are `⌊k / 6⌋` pairwise disjoint dijoins.

The proof has three parts.

* `gale`: a feasibility theorem for unit capacities, by uncrossing.
* `six_flow`: Seymour's theorem that a connected bridgeless multigraph has a nowhere-zero flow with
  values in `{±1, …, ±5}`. A set of vertices grows through minimal sets with few outgoing edges; `gale`
  gives the even subgraphs and lifts flows modulo 2 and modulo 3 to the integers.
* `pack`: Lovász's proof of Edmonds' theorem on disjoint arborescences, for the shores that contain a
  fixed root.

The sign of the flow splits the arcs into two classes, and every directed cut has at least a sixth of
its arcs in each of them. One class is packed for the shores that contain the root, the other one for
the shores that avoid it.
-/

namespace DijoinPacking

open Finset

/- ### Boundaries and cuts -/

section Basic

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {A : Type*} [CommRing A]

/-- The boundary of `f`: inflow minus outflow at every vertex. -/
def bd (s t : E → V) : (E → A) →ₗ[A] (V → A) where
  toFun f v := ∑ e, f e * ((if t e = v then 1 else 0) - (if s e = v then 1 else 0))
  map_add' f g := by
    funext v; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a f := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply, mul_assoc]

/-- The unit demand from `x` to `y`. -/
def lk (x y : V) : V → A := fun v => (if y = v then 1 else 0) - (if x = v then 1 else 0)

omit [Fintype V] [DecidableEq E] in
theorem bd_apply (s t : E → V) (f : E → A) (v : V) :
    bd s t f v = ∑ e, f e * ((if t e = v then 1 else 0) - (if s e = v then 1 else 0)) := rfl

theorem bd_single (s t : E → V) (e : E) (a : A) :
    bd s t (Pi.single e a) = a • lk (s e) (t e) := by
  funext v
  rw [bd_apply, sum_eq_single e]
  · simp [lk]
  · intro b _ hb; simp [hb]
  · simp

omit [DecidableEq E] in
theorem bd_pair (s t : E → V) (f : E → A) (p : V → A) :
    ∑ v, p v * bd s t f v = ∑ e, f e * (p (t e) - p (s e)) := by
  simp only [bd_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have : ∀ v, p v * (f e * ((if t e = v then (1 : A) else 0) - (if s e = v then 1 else 0))) =
      f e * ((if t e = v then p v else 0) - (if s e = v then p v else 0)) := by
    intro v; split_ifs <;> ring
  simp only [this, ← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]

theorem bd_set (s t : E → V) (f : E → A) (U : Finset V) :
    ∑ v ∈ U, bd s t f v = ∑ e, f e * ((if t e ∈ U then 1 else 0) - (if s e ∈ U then 1 else 0)) := by
  have := bd_pair s t f (fun v => if v ∈ U then 1 else 0)
  rw [← this]
  simp [ite_mul, sum_ite_mem]

/-- The number of arcs of `J` that leave `U`. -/
def cr (s t : E → V) (J : Finset E) (U : Finset V) : ℕ :=
  ∑ e ∈ J, if s e ∈ U ∧ t e ∉ U then 1 else 0

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem cr_submod (s t : E → V) (J : Finset E) (U W : Finset V) :
    cr s t J (U ∪ W) + cr s t J (U ∩ W) ≤ cr s t J U + cr s t J W := by
  simp only [cr, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : s e ∈ U <;> by_cases h2 : t e ∈ U <;> by_cases h3 : s e ∈ W <;>
    by_cases h4 : t e ∈ W <;> simp [h1, h2, h3, h4]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem cr_pos {s t : E → V} {J : Finset E} {U : Finset V} (h : 0 < cr s t J U) :
    ∃ e ∈ J, s e ∈ U ∧ t e ∉ U := by
  by_contra hc
  push Not at hc
  refine h.ne' (sum_eq_zero fun e he => ?_)
  rw [ite_eq_right]
  exact fun hh => hh.2 (hc e he hh.1)

/- ### Feasibility with unit capacities -/

/-- If every set of vertices can receive its demand, some set of arcs meets the demand exactly. -/
theorem gale (s t : E → V) (J : Finset E) : ∀ b : V → ℤ, ∑ v, b v = 0 →
    (∀ U : Finset V, ∑ v ∈ U, b v ≤ cr t s J U) →
    ∃ T ⊆ J, bd s t (fun e => if e ∈ T then (1 : ℤ) else 0) = b := by
  induction J using Finset.induction_on with
  | empty =>
    intro b h0 h
    refine ⟨∅, Subset.rfl, ?_⟩
    have h1 : ∀ v ∈ (univ : Finset V), b v ≤ 0 := fun v _ => by simpa [cr] using h {v}
    have h2 := (sum_eq_zero_iff_of_nonpos h1).1 h0
    funext v
    simp [bd_apply, h2 v (mem_univ v)]
  | insert a J ha ih =>
    intro b h0 h
    have hins : ∀ U, cr t s (insert a J) U = (if t a ∈ U ∧ s a ∉ U then 1 else 0) + cr t s J U :=
      fun U => sum_insert ha
    by_cases c0 : ∀ U : Finset V, ∑ v ∈ U, b v ≤ cr t s J U
    · obtain ⟨T, hT, e⟩ := ih b h0 c0
      exact ⟨T, hT.trans (subset_insert _ _), e⟩
    let b' : V → ℤ := b - lk (s a) (t a)
    have hb' : ∀ U : Finset V, ∑ v ∈ U, b' v =
        ∑ v ∈ U, b v - ((if t a ∈ U then 1 else 0) - (if s a ∈ U then 1 else 0)) := by
      intro U
      simp [b', lk, sum_sub_distrib]
    by_cases c1 : ∀ U : Finset V, ∑ v ∈ U, b' v ≤ cr t s J U
    · obtain ⟨T, hT, e⟩ := ih b' (by rw [hb']; simp [h0]) c1
      refine ⟨insert a T, insert_subset_insert _ hT, ?_⟩
      have haT : a ∉ T := fun h => ha (hT h)
      have : (fun e => if e ∈ insert a T then (1 : ℤ) else 0) =
          (fun e => if e ∈ T then (1 : ℤ) else 0) + Pi.single a 1 := by
        funext e
        by_cases hea : e = a
        · subst hea; simp [haT]
        · simp [hea]
      rw [this, map_add, e, bd_single, one_smul]
      simp [b']
    exfalso
    push Not at c0 c1
    obtain ⟨U, hU⟩ := c0
    obtain ⟨W, hW⟩ := c1
    rw [hb'] at hW
    have e1 := h U
    have e2 := h W
    have e3 := h (U ∪ W)
    have e4 := h (U ∩ W)
    rw [hins] at e1 e2 e3 e4
    have e5 := cr_submod t s J U W
    have e6 : ∑ v ∈ U ∪ W, b v + ∑ v ∈ U ∩ W, b v = ∑ v ∈ U, b v + ∑ v ∈ W, b v :=
      sum_union_inter
    by_cases h1 : s a ∈ U <;> by_cases h2 : t a ∈ U <;> by_cases h3 : s a ∈ W <;>
      by_cases h4 : t a ∈ W <;> simp [h1, h2, h3, h4] at hU hW e1 e2 e3 e4 <;> omega

/-- A flow modulo `k` lifts to an integer flow with values of absolute value less than `k`. -/
theorem lift_flow (s t : E → V) (k : ℕ) [NeZero k] (f : E → ZMod k) (hf : bd s t f = 0) :
    ∃ F : E → ℤ, bd s t F = 0 ∧ ∀ e, |F e| < k ∧ ((F e : ℤ) : ZMod k) = f e := by
  have hk : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  let g : E → ℤ := fun e => ((f e).val : ℤ)
  have g0 : ∀ e, 0 ≤ g e := fun e => by positivity
  have gk : ∀ e, g e < k := fun e => Int.ofNat_lt.2 (ZMod.val_lt (f e))
  have gc : ∀ e, ((g e : ℤ) : ZMod k) = f e := fun e => by simp [g]
  have hd : ∀ v, ∃ c : ℤ, bd s t g v = k * c := by
    intro v
    have : ((bd s t g v : ℤ) : ZMod k) = 0 := by
      have h := congrFun hf v
      rw [bd_apply] at h ⊢
      push_cast
      simp only [gc]
      simpa using h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  choose b hb using hd
  let J : Finset E := univ.filter fun e => g e ≠ 0
  obtain ⟨T, hT, e⟩ := gale s t J b (by
    have : (k : ℤ) * ∑ v, b v = 0 := by
      rw [mul_sum, ← sum_congr rfl fun v _ => hb v, bd_set]; simp
    exact (mul_eq_zero.1 this).resolve_left hk.ne') (by
    intro U
    have h1 : (k : ℤ) * ∑ v ∈ U, b v ≤ k * cr t s J U := by
      rw [mul_sum, ← sum_congr rfl fun v _ => hb v, bd_set, cr, sum_filter]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      have := g0 e
      have := gk e
      by_cases h1 : t e ∈ U <;> by_cases h2 : s e ∈ U <;> by_cases h3 : g e = 0 <;>
        simp [h1, h2, h3] <;> omega
    exact le_of_mul_le_mul_left h1 hk)
  refine ⟨g - (k : ℤ) • fun e => if e ∈ T then (1 : ℤ) else 0, ?_, fun e' => ⟨?_, ?_⟩⟩
  · rw [map_sub, map_smul, e]
    funext v
    simp [hb v]
  · have h0 := g0 e'
    have h1 := gk e'
    by_cases h : e' ∈ T
    · have h2 : g e' ≠ 0 := (mem_filter.1 (hT h)).2
      simp only [Pi.sub_apply, Pi.smul_apply, h, ite_true, smul_eq_mul, mul_one]
      rw [abs_lt]; constructor <;> omega
    · simp only [Pi.sub_apply, Pi.smul_apply, h, ite_false, smul_eq_mul, mul_zero, sub_zero]
      rw [abs_lt]; constructor <;> omega
  · simp [gc e']

/-- The edges with exactly one end in `U`. -/
def cut (s t : E → V) (U : Finset V) : Finset E :=
  univ.filter fun e => (s e ∈ U ∧ t e ∉ U) ∨ (s e ∉ U ∧ t e ∈ U)

/-- A flow supported on `C` can be cut down to a set of vertices that `C` does not leave. -/
theorem bd_restrict (s t : E → V) (K : Finset V) (f : E → A)
    (hK : ∀ e, f e ≠ 0 → (s e ∈ K ↔ t e ∈ K)) (v : V) :
    bd s t (fun e => if s e ∈ K then f e else 0) v = if v ∈ K then bd s t f v else 0 := by
  rw [bd_apply, bd_apply]
  by_cases hv : v ∈ K
  · rw [ite_eq_left hv]
    refine sum_congr rfl fun e _ => ?_
    by_cases hs : s e ∈ K
    · simp [hs]
    · rw [ite_eq_right hs]
      by_cases hf : f e = 0
      · simp [hf]
      · have ht : t e ∉ K := fun h => hs ((hK e hf).2 h)
        have h1 : t e ≠ v := fun h => ht (h ▸ hv)
        have h2 : s e ≠ v := fun h => hs (h ▸ hv)
        simp [h1, h2]
  · rw [ite_eq_right hv]
    refine sum_eq_zero fun e _ => ?_
    by_cases hs : s e ∈ K
    · by_cases hf : f e = 0
      · simp [hf]
      · have ht : t e ∈ K := (hK e hf).1 hs
        have h1 : t e ≠ v := fun h => hv (h ▸ ht)
        have h2 : s e ≠ v := fun h => hv (h ▸ hs)
        simp [h1, h2]
    · simp [hs]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem lk_add (x y z : V) : (lk x y + lk y z : V → A) = lk x z := by
  funext v; simp [lk]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem lk_neg (x y : V) : (-lk x y : V → A) = lk y x := by
  funext v; simp [lk]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem lk_self (x : V) : (lk x x : V → A) = 0 := by
  funext v; simp [lk]

/-- An edge carries a nonzero multiple of the demand between its ends, in either direction. -/
theorem edge_flow [Nontrivial A] (s t : E → V) (e : E) (x y : V)
    (h : (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)) :
    ∃ a : A, a ≠ 0 ∧ bd s t (Pi.single e a) = lk x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, one_ne_zero, by rw [bd_single, one_smul]⟩
  · exact ⟨-1, neg_ne_zero.2 one_ne_zero, by rw [bd_single, neg_smul, one_smul, lk_neg]⟩

end Basic

/- ### Seymour's theorem for 3-edge-connected multigraphs -/

section Seymour

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The state of the construction: `X` connects `S`, `C` is an even subset of `X`, and flows modulo 3 on
`X` can avoid one prescribed value on every edge of `X` outside `C`. -/
structure Grown (s t : E → V) (S : Finset V) (C X : Finset E) : Prop where
  nonempty : S.Nonempty
  sub : C ⊆ X
  inside : ∀ e ∈ X, s e ∈ S ∧ t e ∈ S
  even : bd s t (fun e => if e ∈ C then (1 : ZMod 2) else 0) = 0
  conn : ∀ u ∈ S, ∀ w ∈ S, ∃ q : E → ZMod 3, (∀ e ∉ X, q e = 0) ∧ bd s t q = lk u w
  avoid : ∀ h : E → ZMod 3, ∃ f : E → ZMod 3, (∀ e ∉ X, f e = 0) ∧ bd s t f = 0 ∧
    ∀ e ∈ X, e ∉ C → f e ≠ h e

theorem three_aux : ∀ a b x y : ZMod 3, a ≠ 0 → b ≠ 0 → ∃ c : ZMod 3, c * a ≠ x ∧ c * b ≠ y := by
  decide

/-- Outside `S` there is a set `K` carrying an even subgraph that joins two different edges to `S`. -/
theorem exists_piece (s t : E → V) (h3 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 3 ≤ (cut s t U).card)
    (S : Finset V) (hS : S.Nonempty) (hSu : S ≠ univ) :
    ∃ (K : Finset V) (C : Finset E) (e₁ e₂ : E) (v₁ v₂ s₁ s₂ : V), Disjoint S K ∧ e₁ ≠ e₂ ∧
      v₁ ∈ K ∧ v₂ ∈ K ∧ s₁ ∈ S ∧ s₂ ∈ S ∧
      ((s e₁ = s₁ ∧ t e₁ = v₁) ∨ (s e₁ = v₁ ∧ t e₁ = s₁)) ∧
      ((s e₂ = v₂ ∧ t e₂ = s₂) ∨ (s e₂ = s₂ ∧ t e₂ = v₂)) ∧
      (∀ e ∈ C, s e ∈ K ∧ t e ∈ K) ∧ bd s t (fun e => if e ∈ C then (1 : ZMod 2) else 0) = 0 ∧
      ∀ z ∈ K, ∃ q : E → ZMod 3, (∀ e ∉ C, q e = 0) ∧ bd s t q = lk v₁ z := by
  classical
  -- `r U`: edges that leave `U` and avoid `S`
  let r : Finset V → ℕ := fun U => ∑ e : E,
    if s e ∉ S ∧ t e ∉ S ∧ ((s e ∈ U ∧ t e ∉ U) ∨ (s e ∉ U ∧ t e ∈ U)) then 1 else 0
  let F : Finset (Finset V) := univ.filter fun U => U.Nonempty ∧ Disjoint S U ∧ r U ≤ 1
  have hF : F.Nonempty := by
    refine ⟨Sᶜ, mem_filter.2 ⟨mem_univ _, ?_, disjoint_compl_right, ?_⟩⟩
    · rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hSu
    · refine (sum_eq_zero fun e _ => ?_).le.trans zero_le_one
      rw [ite_eq_right]
      simp only [mem_compl]
      tauto
  obtain ⟨B, hBF, hBmin⟩ := exists_min_image F card hF
  obtain ⟨-, hB0, hBS, hBr⟩ := mem_filter.1 hBF
  have hBS' : ∀ v ∈ B, v ∉ S := fun v hv hvS => disjoint_left.1 hBS hvS hv
  have hBu : B ≠ univ := by
    rintro rfl
    obtain ⟨x, hx⟩ := hS
    exact hBS' x (mem_univ x) hx
  -- inside `B` every cut has two edges
  have hin : ∀ U ⊆ B, U.Nonempty → U ≠ B →
      2 ≤ ∑ e : E, if (s e ∈ U ∧ t e ∈ B \ U) ∨ (s e ∈ B \ U ∧ t e ∈ U) then 1 else 0 := by
    intro U hUB hU0 hUne
    have hss : U ⊂ B := hUB.ssubset_of_ne hUne
    have big : ∀ W ⊆ B, W.Nonempty → W ≠ B → 2 ≤ r W := by
      intro W hWB hW0 hWne
      by_contra hc
      have : W ∈ F := mem_filter.2 ⟨mem_univ _, hW0, hBS.mono_right hWB, by omega⟩
      exact absurd (hBmin W this) (not_le.2 (card_lt_card (hWB.ssubset_of_ne hWne)))
    have h1 := big U hUB hU0 hUne
    have h2 := big (B \ U) sdiff_subset (sdiff_nonempty.2 hss.2) (by
      intro h
      obtain ⟨x, hx⟩ := hU0
      exact (mem_sdiff.1 (h.symm ▸ hUB hx : x ∈ B \ U)).2 hx)
    have h3 : r U + r (B \ U) ≤
        2 * (∑ e : E, if (s e ∈ U ∧ t e ∈ B \ U) ∨ (s e ∈ B \ U ∧ t e ∈ U) then 1 else 0) + r B := by
      simp only [r, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      have a1 := @hUB (s e)
      have a2 := @hUB (t e)
      simp only [mem_sdiff]
      by_cases b1 : s e ∈ U <;> by_cases b2 : t e ∈ U <;> by_cases b3 : s e ∈ B <;>
        by_cases b4 : t e ∈ B <;> by_cases b5 : s e ∈ S <;> by_cases b6 : t e ∈ S <;>
        simp_all
    omega
  -- two edges between `B` and `S`
  have htwo : 2 ≤ (univ.filter fun e : E => (s e ∈ S ∧ t e ∈ B) ∨ (s e ∈ B ∧ t e ∈ S)).card := by
    have h1 := h3 B hB0 hBu
    have h2 : (cut s t B).card ≤
        (univ.filter fun e : E => (s e ∈ S ∧ t e ∈ B) ∨ (s e ∈ B ∧ t e ∈ S)).card + r B := by
      simp only [cut, r, card_filter, ← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      by_cases b3 : s e ∈ B <;> by_cases b4 : t e ∈ B <;> by_cases b5 : s e ∈ S <;>
        by_cases b6 : t e ∈ S <;> simp_all
    omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.1 (show 1 < _ from htwo)
  have ends : ∀ e ∈ univ.filter (fun e : E => (s e ∈ S ∧ t e ∈ B) ∨ (s e ∈ B ∧ t e ∈ S)),
      ∃ v ∈ B, ∃ x ∈ S, (s e = x ∧ t e = v) ∨ (s e = v ∧ t e = x) := by
    intro e he
    rcases (mem_filter.1 he).2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨_, b, _, a, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, a, _, b, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨v₁, hv₁, s₁, hs₁, j₁⟩ := ends e₁ he₁
  obtain ⟨v₂, hv₂, s₂, hs₂, j₂⟩ := ends e₂ he₂
  -- two units from `v₁` to `v₂` inside `B`
  let s' : E × Bool → V := fun p => if p.2 then t p.1 else s p.1
  let t' : E × Bool → V := fun p => if p.2 then s p.1 else t p.1
  let J : Finset (E × Bool) := univ.filter fun p => s p.1 ∈ B ∧ t p.1 ∈ B
  obtain ⟨T, hT, hbT⟩ := gale s' t' J ((2 : ℤ) • lk v₁ v₂) (by simp [lk, ← mul_sum]) (by
    intro U
    have e0 : ∑ v ∈ U, ((2 : ℤ) • lk v₁ v₂ : V → ℤ) v =
        2 * ((if v₂ ∈ U then 1 else 0) - (if v₁ ∈ U then 1 else 0)) := by
      simp [lk, ← mul_sum]
    rw [e0]
    by_cases b1 : v₁ ∈ U
    · refine le_trans ?_ (Int.natCast_nonneg _)
      by_cases b2 : v₂ ∈ U <;> simp [b1, b2]
    by_cases b2 : v₂ ∈ U
    · have h1 := hin (U ∩ B) inter_subset_right ⟨v₂, mem_inter.2 ⟨b2, hv₂⟩⟩ (by
        intro h; exact b1 (mem_inter.1 (h.symm ▸ hv₁ : v₁ ∈ U ∩ B)).1)
      have h2 : (∑ e : E, if (s e ∈ U ∩ B ∧ t e ∈ B \ (U ∩ B)) ∨
          (s e ∈ B \ (U ∩ B) ∧ t e ∈ U ∩ B) then 1 else 0) ≤ cr t' s' J U := by
        rw [cr, sum_filter, Fintype.sum_prod_type]
        refine sum_le_sum fun e _ => ?_
        simp only [Fintype.sum_bool, s', t', mem_inter, mem_sdiff]
        by_cases c1 : s e ∈ U <;> by_cases c2 : t e ∈ U <;> by_cases c3 : s e ∈ B <;>
          by_cases c4 : t e ∈ B <;> simp [c1, c2, c3, c4]
      simp only [b1, b2, ite_true, ite_false]
      have : (2 : ℤ) ≤ cr t' s' J U := by exact_mod_cast h1.trans h2
      simpa using this
    · simp [b1, b2])
  let φ : E → ℤ := fun e => (if (e, false) ∈ T then 1 else 0) - (if (e, true) ∈ T then 1 else 0)
  have hφ : bd s t φ = (2 : ℤ) • lk v₁ v₂ := by
    rw [← hbT]
    funext v
    rw [bd_apply, bd_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    simp only [Fintype.sum_bool, s', t', φ]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  have hφB : ∀ e, φ e ≠ 0 → s e ∈ B ∧ t e ∈ B := by
    intro e he
    by_cases h1 : (e, false) ∈ T
    · exact (mem_filter.1 (hT h1)).2
    by_cases h2 : (e, true) ∈ T
    · exact (mem_filter.1 (hT h2)).2
    simp [φ, h1, h2] at he
  -- the part reached from `v₁`
  let K : Finset V := univ.filter fun z =>
    ∃ q : E → ZMod 3, (∀ e, φ e = 0 → q e = 0) ∧ bd s t q = lk v₁ z
  have hKB : K ⊆ B := by
    intro z hz
    obtain ⟨q, q0, hq⟩ := (mem_filter.1 hz).2
    by_contra hzB
    have h1 : bd s t q z = 0 := by
      rw [bd_apply]
      refine sum_eq_zero fun e _ => ?_
      by_cases he : φ e = 0
      · simp [q0 e he]
      · obtain ⟨a, b⟩ := hφB e he
        have h1 : t e ≠ z := fun h => hzB (h ▸ b)
        have h2 : s e ≠ z := fun h => hzB (h ▸ a)
        simp [h1, h2]
    have h2 : v₁ ≠ z := fun h => hzB (h ▸ hv₁)
    rw [hq] at h1
    simp [lk, h2] at h1
  have hKe : ∀ e, φ e ≠ 0 → (s e ∈ K ↔ t e ∈ K) := by
    intro e he
    have key : ∀ x y, ((s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)) → x ∈ K → y ∈ K := by
      intro x y hxy hx
      obtain ⟨q, q0, hq⟩ := (mem_filter.1 hx).2
      obtain ⟨a, -, ha⟩ := edge_flow (A := ZMod 3) s t e x y hxy
      refine mem_filter.2 ⟨mem_univ _, q + Pi.single e a, fun e' he' => ?_, ?_⟩
      · have : e' ≠ e := fun h => he (h ▸ he')
        simp [q0 e' he', this]
      · rw [map_add, hq, ha, lk_add]
    exact ⟨key _ _ (Or.inl ⟨rfl, rfl⟩), key _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  have hK1 : v₁ ∈ K := mem_filter.2 ⟨mem_univ _, 0, by simp, by rw [map_zero, lk_self]⟩
  have hK2 : v₂ ∈ K := by
    refine mem_filter.2 ⟨mem_univ _, fun e => -((φ e : ℤ) : ZMod 3), fun e he => by simp [he], ?_⟩
    funext v
    have h := congrArg (fun z : ℤ => ((z : ℤ) : ZMod 3)) (congrFun hφ v)
    simp only [bd_apply] at h ⊢
    push_cast at h
    simp only [neg_mul, sum_neg_distrib]
    rw [h]
    simp only [Pi.smul_apply, lk, smul_eq_mul]
    push_cast
    generalize (if v₂ = v then (1 : ZMod 3) else 0) - (if v₁ = v then 1 else 0) = x
    revert x; decide
  let C : Finset E := univ.filter fun e => φ e ≠ 0 ∧ s e ∈ K
  refine ⟨K, C, e₁, e₂, v₁, v₂, s₁, s₂, hBS.mono_right hKB, hne, hK1, hK2, hs₁, hs₂, j₁, j₂.symm,
    ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨-, a, b⟩ := mem_filter.1 he
    exact ⟨b, (hKe e a).1 b⟩
  · have h1 : (fun e => if e ∈ C then (1 : ZMod 2) else 0) =
        fun e => if s e ∈ K then ((φ e : ℤ) : ZMod 2) else 0 := by
      funext e
      by_cases b : s e ∈ K
      · by_cases c1 : (e, false) ∈ T <;> by_cases c2 : (e, true) ∈ T <;>
          simp [C, b, φ, c1, c2]
      · simp [C, b]
    rw [h1]
    funext v
    rw [bd_restrict s t K (fun e => ((φ e : ℤ) : ZMod 2))
      (fun e he => hKe e (fun h => he (by simp [h]))) v]
    have h := congrArg (fun z : ℤ => ((z : ℤ) : ZMod 2)) (congrFun hφ v)
    simp only [bd_apply] at h ⊢
    push_cast at h
    rw [h]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · intro z hz
    obtain ⟨q, q0, hq⟩ := (mem_filter.1 hz).2
    refine ⟨fun e => if s e ∈ K then q e else 0, fun e he => ?_, ?_⟩
    · by_cases b : s e ∈ K
      · have : φ e = 0 := by
          by_contra h
          exact he (mem_filter.2 ⟨mem_univ _, h, b⟩)
        simp [q0 e this]
      · simp [b]
    · funext v
      rw [bd_restrict s t K q (fun e he => hKe e fun h => he (q0 e h)) v, hq]
      by_cases hv : v ∈ K
      · simp [hv]
      · have a1 : z ≠ v := fun h => hv (h ▸ hz)
        have a2 : v₁ ≠ v := fun h => hv (h ▸ hK1)
        simp [hv, lk, a1, a2]

theorem grow (s t : E → V) (h3 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 3 ≤ (cut s t U).card)
    {S : Finset V} {C X : Finset E} (g : Grown s t S C X) (hSu : S ≠ univ) :
    ∃ S' C' X', Grown s t S' C' X' ∧ S.card < S'.card := by
  classical
  obtain ⟨K, D, e₁, e₂, v₁, v₂, s₁, s₂, hSK, hne, hv₁, hv₂, hs₁, hs₂, j₁, j₂, hD, hDe, hDc⟩ :=
    exists_piece s t h3 S g.nonempty hSu
  have hSK' : ∀ v ∈ S, v ∉ K := fun v a b => disjoint_left.1 hSK a b
  have hXD : ∀ e ∈ X, e ∉ D := fun e a b => hSK' _ (g.inside e a).1 (hD e b).1
  have n1X : e₁ ∉ X := by
    intro h; obtain ⟨a, b⟩ := g.inside _ h
    rcases j₁ with ⟨-, h⟩ | ⟨h, -⟩
    · exact hSK' _ b (h ▸ hv₁)
    · exact hSK' _ a (h ▸ hv₁)
  have n2X : e₂ ∉ X := by
    intro h; obtain ⟨a, b⟩ := g.inside _ h
    rcases j₂ with ⟨h, -⟩ | ⟨-, h⟩
    · exact hSK' _ a (h ▸ hv₂)
    · exact hSK' _ b (h ▸ hv₂)
  have n1D : e₁ ∉ D := by
    intro h; obtain ⟨a, b⟩ := hD _ h
    rcases j₁ with ⟨h, -⟩ | ⟨-, h⟩
    · exact hSK' _ hs₁ (h ▸ a)
    · exact hSK' _ hs₁ (h ▸ b)
  have n2D : e₂ ∉ D := by
    intro h; obtain ⟨a, b⟩ := hD _ h
    rcases j₂ with ⟨-, h⟩ | ⟨h, -⟩
    · exact hSK' _ hs₂ (h ▸ b)
    · exact hSK' _ hs₂ (h ▸ a)
  obtain ⟨a₁, ha₁, hb₁⟩ := edge_flow (A := ZMod 3) s t e₁ s₁ v₁ j₁
  obtain ⟨a₂, ha₂, hb₂⟩ := edge_flow (A := ZMod 3) s t e₂ v₂ s₂ j₂
  let X' : Finset E := X ∪ D ∪ {e₁, e₂}
  have hX' : ∀ e, e ∉ X' → e ∉ X ∧ e ∉ D ∧ e ≠ e₁ ∧ e ≠ e₂ := by
    intro e he
    simp only [X', mem_union, mem_insert, mem_singleton, not_or] at he
    tauto
  -- everything is joined to `s₁`
  have base : ∀ w ∈ S ∪ K, ∃ q : E → ZMod 3, (∀ e ∉ X', q e = 0) ∧ bd s t q = lk s₁ w := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨q, q0, hq⟩ := g.conn s₁ hs₁ w hw
      exact ⟨q, fun e he => q0 e (hX' e he).1, hq⟩
    · obtain ⟨q, q0, hq⟩ := hDc w hw
      refine ⟨Pi.single e₁ a₁ + q, fun e he => ?_, by rw [map_add, hb₁, hq, lk_add]⟩
      obtain ⟨-, a, b, -⟩ := hX' e he
      simp [q0 e a, b]
  refine ⟨S ∪ K, C ∪ D, X', ⟨g.nonempty.mono subset_union_left, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (union_subset_union g.sub Subset.rfl).trans subset_union_left
  · intro e he
    simp only [X', mem_union, mem_insert, mem_singleton] at he
    simp only [mem_union]
    rcases he with (he | he) | rfl | rfl
    · exact ⟨Or.inl (g.inside e he).1, Or.inl (g.inside e he).2⟩
    · exact ⟨Or.inr (hD e he).1, Or.inr (hD e he).2⟩
    · rcases j₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp [hs₁, hv₁]
    · rcases j₂ with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp [hs₂, hv₂]
  · have : (fun e => if e ∈ C ∪ D then (1 : ZMod 2) else 0) =
        (fun e => if e ∈ C then (1 : ZMod 2) else 0) + fun e => if e ∈ D then (1 : ZMod 2) else 0 := by
      funext e
      by_cases a : e ∈ C
      · simp [a, hXD e (g.sub a)]
      · simp [a]
    rw [this, map_add, g.even, hDe, add_zero]
  · intro u hu w hw
    obtain ⟨q, q0, hq⟩ := base u hu
    obtain ⟨q', q0', hq'⟩ := base w hw
    refine ⟨-q + q', fun e he => by simp [q0 e he, q0' e he], ?_⟩
    rw [map_add, map_neg, hq, hq', lk_neg, lk_add]
  · intro h
    obtain ⟨q, q0, hq⟩ := hDc v₂ hv₂
    obtain ⟨p, p0, hp⟩ := g.conn s₂ hs₂ s₁ hs₁
    let W : E → ZMod 3 := Pi.single e₁ a₁ + q + Pi.single e₂ a₂ + p
    have hW : bd s t W = 0 := by
      simp only [W, map_add, hb₁, hq, hb₂, hp, lk_add, lk_self]
    have W1 : W e₁ = a₁ := by simp [W, q0 e₁ n1D, p0 e₁ n1X, hne]
    have W2 : W e₂ = a₂ := by simp [W, q0 e₂ n2D, p0 e₂ n2X, hne.symm]
    obtain ⟨c, c1, c2⟩ := three_aux a₁ a₂ (h e₁) (h e₂) ha₁ ha₂
    obtain ⟨f, f0, hf, hfa⟩ := g.avoid (h - c • W)
    refine ⟨f + c • W, fun e he => ?_, by rw [map_add, map_smul, hf, hW]; simp, fun e he heC => ?_⟩
    · obtain ⟨a, b, d1, d2⟩ := hX' e he
      simp [W, f0 e a, q0 e b, p0 e a, d1, d2]
    · simp only [X', mem_union, mem_insert, mem_singleton] at he
      simp only [mem_union, not_or] at heC
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases he with (he | he) | rfl | rfl
      · have := hfa e he heC.1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
        exact fun hh => this (eq_sub_of_add_eq hh)
      · exact absurd he heC.2
      · rw [f0 _ n1X, W1, zero_add]; exact c1
      · rw [f0 _ n2X, W2, zero_add]; exact c2
  · rw [card_union_of_disjoint hSK]
    have : 0 < K.card := card_pos.2 ⟨v₁, hv₁⟩
    omega

theorem six_flow_of_three [Nonempty V] (s t : E → V)
    (h3 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 3 ≤ (cut s t U).card) :
    ∃ φ : E → ℤ, bd s t φ = 0 ∧ ∀ e, φ e ≠ 0 ∧ |φ e| ≤ 5 := by
  classical
  have all : ∀ n, ∀ S C X, Grown s t S C X → Fintype.card V - S.card ≤ n →
      ∃ C X, Grown s t univ C X := by
    intro n
    induction n with
    | zero =>
      intro S C X g h
      have : S = univ := (card_eq_iff_eq_univ S).1 (le_antisymm (card_le_univ S) (by omega))
      exact ⟨C, X, this ▸ g⟩
    | succ n ih =>
      intro S C X g h
      by_cases hS : S = univ
      · exact ⟨C, X, hS ▸ g⟩
      obtain ⟨S', C', X', g', hlt⟩ := grow s t h3 g hS
      exact ih S' C' X' g' (by omega)
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨C, X, g⟩ := all _ {x} ∅ ∅ ⟨singleton_nonempty x, Subset.rfl, by simp, by
      funext v; simp [bd_apply], by
      intro u hu w hw
      rw [mem_singleton.1 hu, mem_singleton.1 hw]
      exact ⟨0, by simp, by rw [map_zero, lk_self]⟩,
    fun h => ⟨0, by simp, by simp, by simp⟩⟩ le_rfl
  -- one unit on every edge outside `X`
  choose q q0 hq using fun e => g.conn (t e) (mem_univ _) (s e) (mem_univ _)
  let f₁ : E → ZMod 3 := ∑ e ∈ univ.filter (· ∉ X), (Pi.single e 1 + q e)
  have hf₁ : bd s t f₁ = 0 := by
    simp only [f₁, map_sum, map_add]
    refine sum_eq_zero fun e _ => ?_
    rw [bd_single, one_smul, hq, lk_add, lk_self]
  have hf₁X : ∀ e ∉ X, f₁ e = 1 := by
    intro e he
    simp only [f₁, Finset.sum_apply, Pi.add_apply]
    rw [sum_eq_single e]
    · simp [q0 e e he]
    · intro b _ hb
      simp [q0 b e he, hb.symm]
    · intro h; simp [he] at h
  obtain ⟨f₀, f00, hf₀, hfa⟩ := g.avoid (-f₁)
  have hnz : ∀ e ∉ C, (f₀ + f₁) e ≠ 0 := by
    intro e he
    by_cases hX : e ∈ X
    · exact fun h => hfa e hX he (eq_neg_of_add_eq_zero_left h)
    · simp [f00 e hX, hf₁X e hX]
  obtain ⟨F₂, hF₂, b₂⟩ := lift_flow s t 2 _ g.even
  obtain ⟨F₃, hF₃, b₃⟩ := lift_flow s t 3 (f₀ + f₁) (by rw [map_add, hf₀, hf₁, add_zero])
  refine ⟨(3 : ℤ) • F₂ + F₃, by rw [map_add, map_smul, hF₂, hF₃]; simp, fun e => ?_⟩
  obtain ⟨c1, c2⟩ := b₂ e
  obtain ⟨d1, d2⟩ := b₃ e
  rw [abs_lt] at c1 d1
  push_cast at c1 d1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases he : e ∈ C
  · have : F₂ e ≠ 0 := by
      intro h; rw [h] at c2; simp [he] at c2
    rw [abs_le]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have h1 : F₃ e ≠ 0 := by
      intro h; rw [h] at d2
      exact hnz e he (by rw [← d2]; simp)
    have h2 : F₂ e = 0 := by
      rw [ite_eq_right he] at c2
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 c2
      omega
    rw [abs_le]
    refine ⟨?_, ?_, ?_⟩ <;> omega

end Seymour

/- ### Seymour's theorem -/

/-- **Seymour's 6-flow theorem** for connected bridgeless multigraphs: if every cut has at least two
edges, there is a nowhere-zero integer flow with values of absolute value at most 5. -/
theorem six_flow {E : Type*} [Fintype E] [DecidableEq E] : ∀ (n : ℕ) {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (s t : E → V), Fintype.card V = n →
    (∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ (cut s t U).card) →
    ∃ φ : E → ℤ, bd s t φ = 0 ∧ ∀ e, φ e ≠ 0 ∧ |φ e| ≤ 5 := by
  classical
  intro n
  induction n with
  | zero =>
    intro V _ _ _ s t h
    exact absurd h Fintype.card_ne_zero
  | succ n ih =>
    intro V _ _ _ s t hn h2
    by_cases h3 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 3 ≤ (cut s t U).card
    · exact six_flow_of_three s t h3
    push Not at h3
    obtain ⟨U, hU0, hUu, hU3⟩ := h3
    have hU2 : (cut s t U).card = 2 := le_antisymm (by omega) (h2 U hU0 hUu)
    obtain ⟨e, f, hef, hcut⟩ := card_eq_two.1 hU2
    have hcr : ∀ x, x ∈ cut s t U ↔ (x = e ∨ x = f) := fun x => by rw [hcut]; simp
    have heU : (s e ∈ U ∧ t e ∉ U) ∨ (s e ∉ U ∧ t e ∈ U) :=
      (mem_filter.1 ((hcr e).2 (Or.inl rfl))).2
    have hfU : (s f ∈ U ∧ t f ∉ U) ∨ (s f ∉ U ∧ t f ∈ U) :=
      (mem_filter.1 ((hcr f).2 (Or.inr rfl))).2
    have hst : s e ≠ t e := by
      intro h; rw [h] at heU; tauto
    -- contract `e`
    let W := {v : V // v ≠ t e}
    let c : V → W := fun v => if h : v = t e then ⟨s e, hst⟩ else ⟨v, h⟩
    have hc1 : ∀ w : W, c w.1 = w := fun w => by simp [c, w.2]
    have hc2 : c (t e) = ⟨s e, hst⟩ := by simp [c]
    have : Nonempty W := ⟨⟨s e, hst⟩⟩
    have hcard : Fintype.card W = n := by
      have : Fintype.card W = Fintype.card V - 1 := by
        simpa [W] using Fintype.card_subtype_compl (fun v : V => v = t e)
      omega
    obtain ⟨φ, hφ, hφ5⟩ := ih (c ∘ s) (c ∘ t) hcard (by
      intro U' hU0' hUu'
      have := h2 (univ.filter fun v => c v ∈ U') (by
        obtain ⟨w, hw⟩ := hU0'
        exact ⟨w.1, mem_filter.2 ⟨mem_univ _, by rwa [hc1]⟩⟩) (by
        intro h
        refine hUu' (eq_univ_iff_forall.2 fun w => ?_)
        have := eq_univ_iff_forall.1 h w.1
        simpa [hc1] using this)
      simpa [cut] using this)
    -- the boundary lives on the two ends of `e`
    have pull : ∀ p : W → ℤ, ∑ v, p (c v) * bd s t φ v = 0 := by
      intro p
      rw [bd_pair s t φ (fun v => p (c v))]
      have := bd_pair (c ∘ s) (c ∘ t) φ p
      rw [hφ] at this
      simpa using this.symm
    have hoff : ∀ v, v ≠ s e → v ≠ t e → bd s t φ v = 0 := by
      intro v h1 h2
      have := pull (fun w => if w = ⟨v, h2⟩ then 1 else 0)
      rw [sum_eq_single v] at this
      · simpa [c, h2] using this
      · intro b _ hb
        rw [ite_eq_right, zero_mul]
        intro h
        by_cases hbt : b = t e
        · rw [hbt, hc2] at h
          exact h1 (congrArg Subtype.val h).symm
        · simp only [c, hbt, dite_eq_right, not_false_eq_true] at h
          exact hb (congrArg Subtype.val h)
      · simp
    have htot : bd s t φ (s e) + bd s t φ (t e) = 0 := by
      have := pull (fun _ => 1)
      simp only [one_mul] at this
      rw [← sum_pair hst]
      rw [← this]
      refine sum_subset (subset_univ _) fun v _ hv => ?_
      simp only [mem_insert, mem_singleton, not_or] at hv
      exact hoff v hv.1 hv.2
    let ψ : E → ℤ := φ + Pi.single e (-bd s t φ (t e))
    have hψ : bd s t ψ = 0 := by
      funext v
      simp only [ψ, map_add, bd_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lk, Pi.zero_apply]
      by_cases h1 : v = s e
      · subst h1
        simp only [ite_eq_right hst.symm, ite_true]
        linarith
      by_cases h2 : v = t e
      · subst h2
        simp [hst]
      · simp [hoff v h1 h2, Ne.symm h1, Ne.symm h2]
    have hψo : ∀ x, x ≠ e → ψ x = φ x := fun x hx => by simp [ψ, hx]
    have hψe : |ψ e| = |ψ f| := by
      have h := bd_set s t ψ U
      rw [hψ] at h
      simp only [Pi.zero_apply, sum_const_zero] at h
      rw [← sum_subset (subset_univ ({e, f} : Finset E)) (by
        intro x _ hx
        have : x ∉ cut s t U := hcut ▸ hx
        simp only [cut, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at this
        by_cases h1 : s x ∈ U
        · simp [h1, this.1 h1]
        · have : t x ∉ U := this.2 h1
          simp [h1, this]), sum_pair hef] at h
      rcases heU with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hfU with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        simp only [a, b, a', b', ite_true, ite_false] at h
      · rw [show ψ e = -ψ f by linarith, abs_neg]
      · rw [show ψ e = ψ f by linarith]
      · rw [show ψ e = ψ f by linarith]
      · rw [show ψ e = -ψ f by linarith, abs_neg]
    refine ⟨ψ, hψ, fun x => ?_⟩
    by_cases hx : x = e
    · subst hx
      have := hφ5 f
      rw [← hψo f hef.symm] at this
      exact ⟨fun h => this.1 (by rw [h, abs_zero] at hψe; exact abs_eq_zero.1 hψe.symm),
        hψe ▸ this.2⟩
    · rw [hψo x hx]; exact hφ5 x

/- ### Packing covers of the shores that contain a root -/

section Pack

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- The proper sets of vertices that contain `r` and are closed under `R`-predecessors. -/
def Shore (R : V → V → Prop) (r : V) (U : Finset V) : Prop :=
  r ∈ U ∧ U ≠ univ ∧ ∀ u v, R u v → v ∈ U → u ∈ U

omit [Fintype V] in
theorem cr_mono_sdiff_eq {s t : E → V} {J J' : Finset E} {U : Finset V}
    (hJ : ∀ e ∈ J', ¬ (s e ∈ U ∧ t e ∉ U)) : cr s t (J \ J') U = cr s t J U := by
  refine sum_subset sdiff_subset fun e he hn => ?_
  have : e ∈ J' := by
    by_contra h; exact hn (mem_sdiff.2 ⟨he, h⟩)
  rw [ite_eq_right (hJ e this)]

/-- One cover can be removed so that every shore keeps all but one of its arcs (Lovász). -/
theorem pack_one (s t : E → V) (R : V → V → Prop) (r : V) (J : Finset E) (m : ℕ)
    (hJ : ∀ U, Shore R r U → m + 1 ≤ cr s t J U) :
    ∃ J' ⊆ J, (∀ U, Shore R r U → ∃ e ∈ J', s e ∈ U ∧ t e ∉ U) ∧
      ∀ U, Shore R r U → m ≤ cr s t (J \ J') U := by
  classical
  -- everything that reaches `y`
  let cl : V → Finset V := fun y => univ.filter fun v => Relation.ReflTransGen R v y
  have clsub : ∀ y (U : Finset V), (∀ u v, R u v → v ∈ U → u ∈ U) → y ∈ U → cl y ⊆ U := by
    intro y U hU hy v hv
    have := (mem_filter.1 hv).2
    induction this using Relation.ReflTransGen.head_induction_on with
    | refl => exact hy
    | head h _ ih => exact hU _ _ h (ih (mem_filter.2 ⟨mem_univ _, ‹_›⟩))
  have clpred : ∀ y u v, R u v → v ∈ cl y → u ∈ cl y := fun y u v h hv =>
    mem_filter.2 ⟨mem_univ _, .head h (mem_filter.1 hv).2⟩
  have clself : ∀ y, y ∈ cl y := fun y => mem_filter.2 ⟨mem_univ _, .refl⟩
  have main : ∀ n, ∀ (T : Finset V) (J' : Finset E), Fintype.card V - T.card ≤ n → r ∈ T →
      (∀ u v, R u v → v ∈ T → u ∈ T) → J' ⊆ J → (∀ e ∈ J', s e ∈ T ∧ t e ∈ T) →
      (∀ U, Shore R r U → m ≤ cr s t (J \ J') U) →
      (∀ U, Shore R r U → ¬ T ⊆ U → ∃ e ∈ J', s e ∈ U ∧ t e ∉ U) →
      ∃ J' ⊆ J, (∀ U, Shore R r U → ∃ e ∈ J', s e ∈ U ∧ t e ∉ U) ∧
        ∀ U, Shore R r U → m ≤ cr s t (J \ J') U := by
    intro n
    induction n with
    | zero =>
      intro T J' hT _ _ hsub _ hm hc
      have : T = univ := (card_eq_iff_eq_univ T).1 (le_antisymm (card_le_univ T) (by omega))
      refine ⟨J', hsub, fun U hU => hc U hU fun h => hU.2.1 ?_, hm⟩
      exact univ_subset_iff.1 (this ▸ h)
    | succ n ih =>
      intro T J' hT hr hTR hsub hins hm hc
      by_cases hTu : T = univ
      · exact ⟨J', hsub, fun U hU => hc U hU fun h => hU.2.1 (univ_subset_iff.1 (hTu ▸ h)), hm⟩
      -- an arc leaving `T` that no tight shore loses
      obtain ⟨e, heJ, hes, het, hgood⟩ : ∃ e ∈ J \ J', s e ∈ T ∧ t e ∉ T ∧
          ∀ W, Shore R r W → cr s t (J \ J') W = m → ¬ (s e ∈ W ∧ t e ∉ W) := by
        let tight : Finset (Finset V) := univ.filter fun U =>
          Shore R r U ∧ cr s t (J \ J') U = m ∧ T ∪ U ≠ univ
        have out : ∀ U, T ⊆ U → Shore R r U → m + 1 ≤ cr s t (J \ J') U := by
          intro U hTU hU
          rw [cr_mono_sdiff_eq fun e he h => h.2 (hTU (hins e he).2)]
          exact hJ U hU
        by_cases htight : tight.Nonempty
        · obtain ⟨U, hU, hmax⟩ := exists_max_image tight card htight
          obtain ⟨-, hUs, hUm, hUT⟩ := mem_filter.1 hU
          have hTUs : Shore R r (T ∪ U) := ⟨mem_union_left _ hr, hUT, fun u v huv hv => by
            rcases mem_union.1 hv with h | h
            · exact mem_union_left _ (hTR u v huv h)
            · exact mem_union_right _ (hUs.2.2 u v huv h)⟩
          obtain ⟨e, he, h1, h2⟩ : ∃ e ∈ J \ J', (s e ∈ T ∪ U ∧ t e ∉ T ∪ U) ∧
              ¬ (s e ∈ U ∧ t e ∉ U) := by
            by_contra hcon
            push Not at hcon
            have : cr s t (J \ J') (T ∪ U) ≤ cr s t (J \ J') U := by
              refine sum_le_sum fun e he => ?_
              by_cases h : s e ∈ T ∪ U ∧ t e ∉ T ∪ U
              · have h' := hcon e he h
                simp [h', h]
              · simp only [ite_eq_right h]; exact Nat.zero_le _
            have := out _ subset_union_left hTUs
            omega
          have htU : t e ∉ U := fun h => h1.2 (mem_union_right _ h)
          have hsU : s e ∉ U := fun h => h2 ⟨h, htU⟩
          refine ⟨e, he, (mem_union.1 h1.1).resolve_right hsU,
            fun h => h1.2 (mem_union_left _ h), ?_⟩
          rintro W hW hWm ⟨hsW, htW⟩
          have i1 : Shore R r (U ∩ W) := ⟨mem_inter.2 ⟨hUs.1, hW.1⟩, fun h => by
              have : t e ∈ U ∩ W := h ▸ mem_univ _
              exact htU (mem_inter.1 this).1,
            fun u v huv hv => mem_inter.2 ⟨hUs.2.2 u v huv (mem_inter.1 hv).1,
              hW.2.2 u v huv (mem_inter.1 hv).2⟩⟩
          have i2 : Shore R r (U ∪ W) := ⟨mem_union_left _ hUs.1, fun h => by
              have : t e ∈ U ∪ W := h ▸ mem_univ _
              exact (mem_union.1 this).elim htU htW,
            fun u v huv hv => by
              rcases mem_union.1 hv with h | h
              · exact mem_union_left _ (hUs.2.2 u v huv h)
              · exact mem_union_right _ (hW.2.2 u v huv h)⟩
          have a1 := hm _ i1
          have a2 := hm _ i2
          have a3 := cr_submod s t (J \ J') U W
          have hmem : U ∪ W ∈ tight := mem_filter.2 ⟨mem_univ _, i2, by omega, fun h => by
            have : t e ∈ T ∪ (U ∪ W) := h ▸ mem_univ _
            simp only [mem_union] at this h1
            tauto⟩
          have hle := hmax _ hmem
          have heq : U = U ∪ W := eq_of_subset_of_card_le subset_union_left hle
          exact hsU (heq ▸ mem_union_right _ hsW)
        · have hTs : Shore R r T := ⟨hr, hTu, hTR⟩
          obtain ⟨e, he, h1, h2⟩ := cr_pos (lt_of_lt_of_le (Nat.succ_pos m) (out T Subset.rfl hTs))
          refine ⟨e, he, h1, h2, fun W hW hWm h => htight ⟨W, mem_filter.2 ⟨mem_univ _, hW, hWm, ?_⟩⟩⟩
          intro h'
          have : t e ∈ T ∪ W := h' ▸ mem_univ _
          exact (mem_union.1 this).elim h2 h.2
      obtain ⟨heJ1, heJ2⟩ := mem_sdiff.1 heJ
      have hlt : T.card < (T ∪ cl (t e)).card :=
        card_lt_card ⟨subset_union_left, fun h => het (h (mem_union_right _ (clself _)))⟩
      refine ih (T ∪ cl (t e)) (insert e J') (by omega) (mem_union_left _ hr) ?_
        (insert_subset heJ1 hsub) ?_ ?_ ?_
      · intro u v huv hv
        rcases mem_union.1 hv with h | h
        · exact mem_union_left _ (hTR u v huv h)
        · exact mem_union_right _ (clpred _ u v huv h)
      · intro e' he'
        rcases mem_insert.1 he' with rfl | h
        · exact ⟨mem_union_left _ hes, mem_union_right _ (clself _)⟩
        · exact ⟨mem_union_left _ (hins e' h).1, mem_union_left _ (hins e' h).2⟩
      · intro U hU
        have h1 := hm U hU
        have h2 := hgood U hU
        have h3 : cr s t (J \ J') U =
            (if s e ∈ U ∧ t e ∉ U then 1 else 0) + cr s t (J \ insert e J') U := by
          have : J \ J' = insert e (J \ insert e J') := by
            ext x
            simp only [mem_sdiff, mem_insert, not_or]
            constructor
            · rintro ⟨a, b⟩
              by_cases hx : x = e
              · exact Or.inl hx
              · exact Or.inr ⟨a, hx, b⟩
            · rintro (rfl | ⟨a, -, b⟩)
              · exact ⟨heJ1, heJ2⟩
              · exact ⟨a, b⟩
          rw [cr, this, sum_insert (by simp)]
          rfl
        by_cases h : s e ∈ U ∧ t e ∉ U
        · have : cr s t (J \ J') U ≠ m := fun hh => h2 hh h
          rw [ite_eq_left h] at h3
          omega
        · rw [ite_eq_right h] at h3
          omega
      · intro U hU hnot
        by_cases h : T ⊆ U
        · refine ⟨e, mem_insert_self _ _, h hes, fun ht => hnot ?_⟩
          exact union_subset h (clsub _ U hU.2.2 ht)
        · obtain ⟨e', he', h'⟩ := hc U hU h
          exact ⟨e', mem_insert_of_mem he', h'⟩
  refine main _ (cl r) ∅ le_rfl (clself r) (clpred r) (empty_subset _) (by simp) ?_ ?_
  · intro U hU
    rw [sdiff_empty]
    exact (Nat.le_succ m).trans (hJ U hU)
  · intro U hU h
    exact absurd (clsub r U hU.2.2 hU.1) h

/-- If every shore has at least `m` arcs of `J`, then `J` contains `m` disjoint covers. -/
theorem pack (s t : E → V) (R : V → V → Prop) (r : V) : ∀ (m : ℕ) (J : Finset E),
    (∀ U, Shore R r U → m ≤ cr s t J U) →
    ∃ P : Fin m → Finset E, (∀ i, P i ⊆ J) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      ∀ i U, Shore R r U → ∃ e ∈ P i, s e ∈ U ∧ t e ∉ U := by
  intro m
  induction m with
  | zero => exact fun J _ => ⟨fun _ => ∅, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro J hJ
    obtain ⟨J', hsub, hcov, hm⟩ := pack_one s t R r J m hJ
    obtain ⟨P, h1, h2, h3⟩ := ih (J \ J') hm
    have hd : ∀ i, Disjoint J' (P i) := fun i => disjoint_of_subset_right (h1 i) disjoint_sdiff
    refine ⟨Fin.cons J' P, fun i => ?_, fun i j => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hsub
      · simpa using (h1 i).trans sdiff_subset
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa using hd j
      · intro _; simpa using (hd i).symm
      · intro h; simpa using h2 i j fun hh => h (hh ▸ rfl)
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hcov
      · simpa using h3 i

end Pack

/- ### The theorem -/

/-- If every directed cut has at least `k` arcs, there are `⌊k / 6⌋` pairwise disjoint sets of arcs, each
of which meets every directed cut. Shores are proper nonempty sets that no arc enters. -/
theorem dijoins {V : Type*} [Fintype V] [DecidableEq V] (G : V → V → Prop) (k : ℕ)
    (h : ∀ U : Finset V, U.Nonempty → U ≠ univ → (∀ u v, G u v → v ∈ U → u ∈ U) →
      k ≤ Set.ncard {e : V × V | G e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U}) :
    ∃ P : Fin (k / 6) → Finset (V × V), (∀ i, ∀ e ∈ P i, G e.1 e.2) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      ∀ i, ∀ U : Finset V, U.Nonempty → U ≠ univ → (∀ u v, G u v → v ∈ U → u ∈ U) →
        ∃ e ∈ P i, e.1 ∈ U ∧ e.2 ∉ U := by
  classical
  rcases Nat.lt_or_ge k 6 with hk | hk
  · have h0 : k / 6 = 0 := Nat.div_eq_of_lt hk
    rw [h0]
    exact ⟨fun _ => ∅, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨fun _ => ∅, by simp, by simp, fun i U hU => ?_⟩
    obtain ⟨x, -⟩ := hU
    exact hV.elim x
  let E := {e : V × V // G e.1 e.2}
  let s : E → V := fun e => e.1.1
  let t : E → V := fun e => e.1.2
  have adj : ∀ e : E, G (s e) (t e) := fun e => e.2
  -- the size of a directed cut
  have size : ∀ U : Finset V, U.Nonempty → U ≠ univ → (∀ u v, G u v → v ∈ U → u ∈ U) →
      k ≤ cr s t univ U := by
    intro U h0 hu hc
    refine (h U h0 hu hc).trans (le_of_eq ?_)
    have : {e : V × V | G e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U} =
        Subtype.val '' ((univ.filter fun e : E => s e ∈ U ∧ t e ∉ U : Finset E) : Set E) := by
      ext e
      simp only [Set.mem_image, coe_filter, mem_univ, true_and, Subtype.exists, s, t]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨e, a, ⟨b, c⟩, rfl⟩
      · rintro ⟨e', a, ⟨b, c⟩, rfl⟩; exact ⟨a, b, c⟩
    rw [this, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      card_filter, cr]
  have compl_shore : ∀ U : Finset V, (∀ u v, G u v → u ∈ U → v ∈ U) →
      ∀ u v, G u v → v ∈ Uᶜ → u ∈ Uᶜ := fun U hU u v huv hv =>
    mem_compl.2 fun hu => mem_compl.1 hv (hU u v huv hu)
  obtain ⟨φ, hφ, hφ5⟩ := six_flow _ s t rfl (by
    intro U h0 hu
    have out : ∀ U : Finset V, U.Nonempty → U ≠ univ → (∀ u v, G u v → v ∈ U → u ∈ U) →
        2 ≤ (cut s t U).card := by
      intro U h0 hu hc
      have h1 := size U h0 hu hc
      have h2 : cr s t univ U ≤ (cut s t U).card := by
        rw [cr, ← card_filter]
        refine card_le_card fun e he => ?_
        simp only [cut, mem_filter, mem_univ, true_and] at he ⊢
        exact Or.inl he
      omega
    by_cases c1 : ∀ u v, G u v → v ∈ U → u ∈ U
    · exact out U h0 hu c1
    by_cases c2 : ∀ u v, G u v → u ∈ U → v ∈ U
    · have := out Uᶜ (by rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hu)
        (fun hh => h0.ne_empty (by simpa using hh)) (compl_shore U c2)
      have e : cut s t Uᶜ = cut s t U := by
        ext e; simp only [cut, mem_filter, mem_univ, true_and, mem_compl]; tauto
      rwa [e] at this
    push Not at c1 c2
    obtain ⟨a, b, hab, hb, ha⟩ := c1
    obtain ⟨a', b', hab', ha', hb'⟩ := c2
    refine one_lt_card.2 ⟨⟨(a, b), hab⟩, ?_, ⟨(a', b'), hab'⟩, ?_, ?_⟩
    · simp [cut, s, t, ha, hb]
    · simp [cut, s, t, ha', hb']
    · intro hh
      have : a = a' := congrArg (fun e : E => e.1.1) hh
      exact ha (this ▸ ha'))
  let J₁ : Finset E := univ.filter fun e => 0 < φ e
  let J₂ : Finset E := univ.filter fun e => φ e < 0
  -- each class has a sixth of every directed cut
  have sixth : ∀ U : Finset V, U.Nonempty → U ≠ univ → (∀ u v, G u v → v ∈ U → u ∈ U) →
      k / 6 ≤ cr s t J₁ U ∧ k / 6 ≤ cr s t J₂ U := by
    intro U h0 hu hc
    have h1 := size U h0 hu hc
    have h2 := bd_set s t φ U
    rw [hφ] at h2
    simp only [Pi.zero_apply, sum_const_zero] at h2
    have h3 : cr s t univ U = cr s t J₁ U + cr s t J₂ U := by
      simp only [cr, J₁, J₂, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      have := (hφ5 e).1
      rcases lt_or_gt_of_ne this with h | h
      · simp [h, h.le]
      · simp [h, h.le]
    have h4 : (cr s t J₁ U : ℤ) ≤ 5 * cr s t J₂ U ∧ (cr s t J₂ U : ℤ) ≤ 5 * cr s t J₁ U := by
      have term : ∀ e : E, φ e * ((if t e ∈ U then 1 else 0) - (if s e ∈ U then 1 else 0)) =
          -(if s e ∈ U ∧ t e ∉ U then φ e else 0) := by
        intro e
        by_cases a : s e ∈ U <;> by_cases b : t e ∈ U
        · simp [a, b]
        · simp [a, b]
        · exact absurd (hc _ _ (adj e) b) a
        · simp [a, b]
      simp only [term, sum_neg_distrib] at h2
      have h5 : ∑ e, (if s e ∈ U ∧ t e ∉ U then φ e else 0) = 0 := by linarith
      simp only [cr, J₁, J₂, sum_filter]
      push_cast
      constructor
      · have : ∑ e, ((if 0 < φ e then if s e ∈ U ∧ t e ∉ U then (1 : ℤ) else 0 else 0) -
            5 * (if φ e < 0 then if s e ∈ U ∧ t e ∉ U then (1 : ℤ) else 0 else 0)) ≤
            ∑ e, (if s e ∈ U ∧ t e ∉ U then φ e else 0) := by
          refine sum_le_sum fun e _ => ?_
          have a := hφ5 e
          rw [abs_le] at a
          split_ifs <;> omega
        rw [h5, sum_sub_distrib, ← mul_sum] at this
        linarith
      · have : ∑ e, (if s e ∈ U ∧ t e ∉ U then φ e else 0) ≤
            ∑ e, (5 * (if 0 < φ e then if s e ∈ U ∧ t e ∉ U then (1 : ℤ) else 0 else 0) -
            (if φ e < 0 then if s e ∈ U ∧ t e ∉ U then (1 : ℤ) else 0 else 0)) := by
          refine sum_le_sum fun e _ => ?_
          have a := hφ5 e
          rw [abs_le] at a
          split_ifs <;> omega
        rw [h5, sum_sub_distrib, ← mul_sum] at this
        linarith
    omega
  obtain ⟨r⟩ := hV
  obtain ⟨P, p1, p2, p3⟩ := pack s t G r (k / 6) J₁ fun U hU =>
    (sixth U ⟨r, hU.1⟩ hU.2.1 hU.2.2).1
  -- the shores that avoid the root, seen from the complement
  obtain ⟨Q, q1, q2, q3⟩ := pack t s (fun u v => G v u) r (k / 6) J₂ (by
    intro U hU
    have hc := sixth Uᶜ (by rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hU.2.1)
      (fun hh => by
        have : r ∈ Uᶜ := hh ▸ mem_univ _
        exact mem_compl.1 this hU.1)
      (compl_shore U fun u v huv hu => hU.2.2 v u huv hu)
    refine hc.2.trans (le_of_eq (sum_congr rfl fun e _ => ?_))
    simp only [mem_compl, not_not]
    exact if_congr and_comm rfl rfl)
  have inj : Function.Injective (Subtype.val : E → V × V) := Subtype.val_injective
  have d12 : Disjoint J₁ J₂ := disjoint_filter.2 fun e _ a b => by omega
  refine ⟨fun i => (P i ∪ Q i).image Subtype.val, ?_, ?_, ?_⟩
  · intro i e he
    obtain ⟨e', -, rfl⟩ := mem_image.1 he
    exact e'.2
  · intro i j hij
    rw [disjoint_image inj]
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨p2 i j hij, (d12.mono (p1 j) (q1 i)).symm⟩, d12.mono (p1 i) (q1 j), q2 i j hij⟩
  · intro i U h0 hu hc
    by_cases hr : r ∈ U
    · obtain ⟨e, he, h'⟩ := p3 i U ⟨hr, hu, hc⟩
      exact ⟨e.1, mem_image_of_mem _ (mem_union_left _ he), h'⟩
    · obtain ⟨e, he, h1, h2⟩ := q3 i Uᶜ ⟨mem_compl.2 hr, fun hh => h0.ne_empty (by simpa using hh),
        fun u v huv hv => mem_compl.2 fun hu => mem_compl.1 hv (hc v u huv hu)⟩
      exact ⟨e.1, mem_image_of_mem _ (mem_union_right _ he), by simpa using h2, mem_compl.1 h1⟩

end DijoinPacking

namespace DijoinPacking

open WoodallConjecture

/-- Cornuéjols, Liu and Ravi: `⌊k / 6⌋` pairwise disjoint dijoins. -/
theorem div_six {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J : Fin (k / 6) → Set (V × V), (∀ i, IsDijoin G (J i)) ∧
      Pairwise (Function.onFun Disjoint J) := by
  classical
  obtain ⟨P, h1, h2, h3⟩ := dijoins G.Adj k (by
    intro U h0 hu hc
    have := h (U : Set V) ⟨by simpa using h0, by
      rw [Set.nonempty_compl]; simpa using hu, by simpa using hc⟩
    simpa [outArcs] using this)
  refine ⟨fun i => (P i : Set (V × V)), fun i => ⟨fun e he => h1 i e (by simpa using he), ?_⟩, ?_⟩
  · intro X hX
    obtain ⟨e, he, h4, h5⟩ := h3 i X.toFinset (by simpa using hX.1) (by
      have := Set.nonempty_compl.1 hX.2.1
      intro hh; exact this (by simpa using hh)) (by simpa using hX.2.2)
    exact ⟨e, by simpa using he, h1 i e he, by simpa using h4, by simpa using h5⟩
  · intro i j hij
    exact Finset.disjoint_coe.2 (h2 i j hij)

/-- Three disjoint dijoins as soon as every directed cut has 18 arcs. -/
theorem three_dijoins : ∃ k : ℕ, ∀ {V : Type} [Fintype V] (G : Digraph V),
    (∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) →
    ∃ J : Fin 3 → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Function.onFun Disjoint J) :=
  ⟨18, fun G h => div_six G 18 h⟩

end DijoinPacking

namespace WoodallConjecture

/-- If every directed cut has at least $k$ arcs, there are $\lfloor k/6 \rfloor$ pairwise disjoint
dijoins [CLR25, Theorem 1]. -/
theorem woodall_conjecture.variants.div_six {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J : Fin (k / 6) → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  exact DijoinPacking.div_six G k h

/-- The weaker conjecture on the Open Problem Garden page: there is a $k$ such that every finite
digraph whose directed cuts all have at least $k$ arcs has three pairwise disjoint dijoins. By
[CLR25, Theorem 1] one can take $k = 18$. -/
theorem woodall_conjecture.variants.three_dijoins :
    ∃ k : ℕ, ∀ {V : Type} [Fintype V] (G : Digraph V),
      (∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) →
      ∃ J : Fin 3 → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  exact DijoinPacking.three_dijoins

end WoodallConjecture

end
