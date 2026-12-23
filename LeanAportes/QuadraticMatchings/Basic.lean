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

@[expose] public section

/-! Edge sets as families of 2-element finsets: degrees, linkage, the handshake lemma on closed
sets, and spanning cycles ("Hamiltonian edge sets") of a finite vertex set that contain a
prescribed edge set and whose other edges are edges of a graph `G`. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {V : Type*}

section

variable [DecidableEq V]

/-- Number of edges of `F` through `v`. -/
def deg (F : Finset (Finset V)) (v : V) : ℕ := #(F.filter (v ∈ ·))

end

/-- `x` and `y` lie on a common edge of `F`. -/
def Step (F : Finset (Finset V)) (x y : V) : Prop := ∃ e ∈ F, x ∈ e ∧ y ∈ e

/-- `x` and `y` are joined by a chain of edges of `F`. -/
def Linked (F : Finset (Finset V)) : V → V → Prop := Relation.ReflTransGen (Step F)

lemma Step.symm {F : Finset (Finset V)} {x y : V} (h : Step F x y) : Step F y x := by
  obtain ⟨e, he, hx, hy⟩ := h; exact ⟨e, he, hy, hx⟩

lemma Linked.refl (F : Finset (Finset V)) (x : V) : Linked F x x := Relation.ReflTransGen.refl

lemma Linked.trans {F : Finset (Finset V)} {x y z : V} (h₁ : Linked F x y) (h₂ : Linked F y z) :
    Linked F x z := Relation.ReflTransGen.trans h₁ h₂

lemma Linked.symm {F : Finset (Finset V)} {x y : V} (h : Linked F x y) : Linked F y x := by
  induction h with
  | refl => exact Linked.refl F _
  | tail _ hs ih => exact (Relation.ReflTransGen.single hs.symm).trans ih

lemma Linked.of_step {F : Finset (Finset V)} {x y : V} (h : Step F x y) : Linked F x y :=
  Relation.ReflTransGen.single h

lemma Linked.of_mem {F : Finset (Finset V)} {e : Finset V} (he : e ∈ F) {x y : V} (hx : x ∈ e)
    (hy : y ∈ e) : Linked F x y := Linked.of_step ⟨e, he, hx, hy⟩

lemma Linked.mono {F F' : Finset (Finset V)} (hFF : F ⊆ F') {x y : V} (h : Linked F x y) :
    Linked F' x y := by
  induction h with
  | refl => exact Linked.refl _ _
  | tail _ hs ih =>
    obtain ⟨e, he, h1, h2⟩ := hs
    exact ih.trans (Linked.of_mem (hFF he) h1 h2)

/-- A set `K` is closed for `F` if every edge of `F` meeting `K` lies in `K`. -/
def Closed (F : Finset (Finset V)) (K : Finset V) : Prop := ∀ e ∈ F, ∀ x ∈ e, x ∈ K → e ⊆ K

lemma Closed.mem_of_linked {F : Finset (Finset V)} {K : Finset V} (hK : Closed F K) {x y : V}
    (hx : x ∈ K) (h : Linked F x y) : y ∈ K := by
  induction h with
  | refl => exact hx
  | tail _ hs ih =>
    obtain ⟨e, he, h1, h2⟩ := hs
    exact hK e he _ h1 ih h2

variable [DecidableEq V]

/-- Every edge has two vertices. -/
def TwoSets (F : Finset (Finset V)) : Prop := ∀ e ∈ F, #e = 2

/-- Handshake lemma on a closed set. -/
lemma sum_deg_closed {F : Finset (Finset V)} (hF : TwoSets F) {K : Finset V} (hK : Closed F K) :
    ∑ v ∈ K, deg F v = 2 * #(F.filter (· ⊆ K)) := by
  have h1 : ∀ v ∈ K, deg F v = ∑ e ∈ F, if v ∈ e then 1 else 0 := by
    intro v _; rw [deg, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ e ∈ F, (∑ v ∈ K, if v ∈ e then 1 else 0) = if e ⊆ K then 2 else 0 := by
    intro e he
    rw [← Finset.card_filter]
    split_ifs with hs
    · rw [← hF e he]; congr 1; ext v; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hve; exact hs (hK e he v hve hv)
  rw [Finset.sum_congr rfl h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- The number of vertices of odd degree in a closed set is even. -/
lemma even_card_odd_deg {F : Finset (Finset V)} (hF : TwoSets F) {K : Finset V}
    (hK : Closed F K) : Even #(K.filter (fun v => Odd (deg F v))) := by
  have h := sum_deg_closed hF hK
  have h2 : (∑ v ∈ K, deg F v : ℕ) % 2 = #(K.filter (fun v => Odd (deg F v))) % 2 := by
    rw [Finset.card_filter, Finset.sum_nat_mod, Finset.sum_nat_mod (s := K)]
    congr 1; apply Finset.sum_congr rfl; intro v _
    rcases Nat.even_or_odd (deg F v) with he | ho
    · rw [Nat.even_iff.mp he, ite_eq_right (Nat.not_odd_iff_even.mpr he)]
    · rw [Nat.odd_iff.mp ho, ite_eq_left ho]
  rw [h, Nat.mul_mod_right] at h2
  exact Nat.even_iff.mpr h2.symm

/-- The component of `x` inside `W`. -/
def comp (F : Finset (Finset V)) (W : Finset V) (x : V) [DecidablePred (Linked F x)] :
    Finset V := W.filter (Linked F x)

omit [DecidableEq V] in
lemma closed_comp {F : Finset (Finset V)} {W : Finset V} (hFW : ∀ e ∈ F, e ⊆ W) (x : V)
    [DecidablePred (Linked F x)] : Closed F (comp F W x) := by
  intro e he y hy hyK z hz
  simp only [comp, mem_filter] at hyK ⊢
  exact ⟨hFW e he hz, hyK.2.trans (Linked.of_mem he hy hz)⟩

/-- A matching: pairwise disjoint 2-sets. -/
def IsMatching (M : Finset (Finset V)) : Prop :=
  TwoSets M ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

/-- The vertices covered by an edge set. -/
def verts (M : Finset (Finset V)) : Finset V := M.biUnion id

lemma mem_verts {M : Finset (Finset V)} {v : V} : v ∈ verts M ↔ ∃ e ∈ M, v ∈ e := by
  simp [verts]

lemma deg_matching {M : Finset (Finset V)} (hM : IsMatching M) (v : V) :
    deg M v = if v ∈ verts M then 1 else 0 := by
  split_ifs with hv
  · obtain ⟨e, he, hve⟩ := mem_verts.mp hv
    rw [deg, Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext f; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hf, hvf⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hM.2 f hf e he hne) hvf hve
    · rintro rfl; exact ⟨he, hve⟩
  · rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf hvf; exact hv (mem_verts.mpr ⟨f, hf, hvf⟩)

lemma deg_union {F₁ F₂ : Finset (Finset V)} (h : Disjoint F₁ F₂) (v : V) :
    deg (F₁ ∪ F₂) v = deg F₁ v + deg F₂ v := by
  rw [deg, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
  rfl

lemma deg_sdiff {F X : Finset (Finset V)} (h : X ⊆ F) (v : V) :
    deg (F \ X) v = deg F v - deg X v := by
  have := deg_union (F₁ := F \ X) (F₂ := X) Finset.sdiff_disjoint v
  rw [Finset.sdiff_union_of_subset h] at this
  omega

/-- A spanning cycle of `W` (as an edge set) containing `R` whose other edges are edges of `G`. -/
structure HamOn (G : SimpleGraph V) (W : Finset V) (R F : Finset (Finset V)) : Prop where
  two_sets : TwoSets F
  sub_W : ∀ e ∈ F, e ⊆ W
  sub : R ⊆ F
  short : ∀ e ∈ F, e ∉ R → ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y
  two : ∀ v ∈ W, deg F v = 2
  conn : ∀ x ∈ W, ∀ y ∈ W, Linked F x y

/-- `R` extends to a spanning cycle of `W` by edges of `G`. -/
def Ext (G : SimpleGraph V) (W : Finset V) (R : Finset (Finset V)) : Prop := ∃ F, HamOn G W R F

/-- The two endpoints of an edge are still linked after deleting it from a spanning cycle. -/
lemma HamOn.linked_erase {G : SimpleGraph V} {W : Finset V} {R F : Finset (Finset V)}
    (hF : HamOn G W R F) {e : Finset V} (he : e ∈ F) {a b : V} (ha : a ∈ e) (hb : b ∈ e) :
    Linked (F.erase e) a b := by
  classical
  by_contra hab
  have hTS : TwoSets (F.erase e) := fun f hf => hF.two_sets f (Finset.mem_of_mem_erase hf)
  have hsub : ∀ f ∈ F.erase e, f ⊆ W := fun f hf => hF.sub_W f (Finset.mem_of_mem_erase hf)
  set K := comp (F.erase e) W a with hKdef
  have hK := closed_comp hsub a
  have haW : a ∈ W := hF.sub_W e he ha
  have hbW : b ∈ W := hF.sub_W e he hb
  have hne : a ≠ b := by rintro rfl; exact hab (Linked.refl _ _)
  have he2 : e = {a, b} := by
    have hc := hF.two_sets e he
    have hsub2 : ({a, b} : Finset V) ⊆ e := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [hc, Finset.card_pair hne])).symm
  -- degrees in `F.erase e` on `K`: `a` has degree 1, the others 2.
  have hdeg : ∀ v ∈ K, deg (F.erase e) v = if v = a then 1 else 2 := by
    intro v hv
    have hvW : v ∈ W := (mem_filter.mp hv).1
    have hvb : v ≠ b := by
      rintro rfl; exact hab (mem_filter.mp hv).2
    have h1 : deg F v = deg (F.erase e) v + (if v ∈ e then 1 else 0) := by
      rw [deg, deg]
      by_cases hve : v ∈ e
      · rw [ite_eq_left hve, Finset.filter_erase, Finset.card_erase_of_mem (mem_filter.mpr ⟨he, hve⟩)]
        have : 0 < #(F.filter (v ∈ ·)) := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩⟩
        omega
      · rw [ite_eq_right hve, add_zero, Finset.filter_erase, Finset.erase_eq_of_notMem]
        simp [hve]
    rw [hF.two v hvW] at h1
    split_ifs with hva
    · subst hva; rw [ite_eq_left ha] at h1; omega
    · have hve : v ∉ e := by rw [he2]; simp [hva, hvb]
      rw [ite_eq_right hve] at h1; omega
  have hodd : K.filter (fun v => Odd (deg (F.erase e) v)) = {a} := by
    ext v
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, hodd⟩
      rw [hdeg v hv] at hodd
      by_contra hva; rw [ite_eq_right hva] at hodd; exact (Nat.not_odd_iff_even.mpr even_two) hodd
    · intro hva; rw [hva]
      have haK : a ∈ K := mem_filter.mpr ⟨haW, Linked.refl _ _⟩
      refine ⟨haK, ?_⟩; rw [hdeg a haK, ite_eq_left rfl]; exact odd_one
  have := even_card_odd_deg hTS hK
  rw [hodd, Finset.card_singleton] at this
  exact (Nat.not_even_one) this

end LeanAportes.QuadraticMatchings
