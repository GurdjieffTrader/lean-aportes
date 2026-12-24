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

/-! # Infrastructure: paths as lists, decompositions of edge sets -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- The edges of a list of vertices, in order. -/
def pedges : List V → List (Sym2 V)
  | a :: b :: l => s(a, b) :: pedges (b :: l)
  | _ => []

@[simp] lemma pedges_nil : pedges ([] : List V) = [] := rfl
@[simp] lemma pedges_single (a : V) : pedges [a] = [] := rfl
@[simp] lemma pedges_cons_cons (a b : V) (l : List V) :
    pedges (a :: b :: l) = s(a, b) :: pedges (b :: l) := rfl

lemma pedges_cons_of_ne_nil (a : V) {l : List V} (hl : l ≠ []) :
    pedges (a :: l) = s(a, l.head hl) :: pedges l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rfl

lemma mem_of_mem_pedges {p : List V} {e : Sym2 V} {v : V} (he : e ∈ pedges p) (hv : v ∈ e) :
    v ∈ p := by
  induction p with
  | nil => simp at he
  | cons a l ih =>
    cases l with
    | nil => simp at he
    | cons b l =>
      simp only [pedges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih he)

lemma pedges_append_cons (p : List V) (a b : V) (q : List V) :
    pedges (p ++ a :: b :: q) = pedges (p ++ [a]) ++ s(a, b) :: pedges (b :: q) := by
  induction p with
  | nil => simp
  | cons x p ih =>
    cases p with
    | nil => simp
    | cons y p => simpa using ih

/-- Glue two lists that share the junction vertex. -/
lemma pedges_join (p q : List V) (a : V) :
    pedges (p ++ a :: q) = pedges (p ++ [a]) ++ pedges (a :: q) := by
  cases q with
  | nil => simp
  | cons b q => rw [pedges_append_cons]; rfl

lemma pedges_reverse (p : List V) : pedges p.reverse = (pedges p).reverse := by
  induction p with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.reverse_cons, show (b :: l).reverse = l.reverse ++ [b] by simp, List.append_assoc,
        show [b] ++ [a] = [b, a] by rfl]
      rw [show l.reverse ++ [b, a] = l.reverse ++ b :: a :: [] by rfl, pedges_append_cons]
      simp only [pedges_cons_cons, pedges_single, List.reverse_cons, List.append_assoc]
      rw [← ih]
      simp [Sym2.eq_swap]

lemma length_pedges (p : List V) : (pedges p).length = p.length - 1 := by
  induction p with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp [ih]

/-- A path: distinct vertices, at least two. -/
def IsP (p : List V) : Prop := p.Nodup ∧ 2 ≤ p.length

lemma pedges_nodup {p : List V} (hp : p.Nodup) : (pedges p).Nodup := by
  induction p with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [pedges_cons_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih hp.of_cons⟩
      have : a ∈ b :: l := mem_of_mem_pedges h (Sym2.mem_mk_left a b)
      exact (List.nodup_cons.mp hp).1 this

lemma not_isDiag_of_mem_pedges {p : List V} (hp : p.Nodup) {e : Sym2 V} (he : e ∈ pedges p) :
    ¬ e.IsDiag := by
  induction p with
  | nil => simp at he
  | cons a l ih =>
    cases l with
    | nil => simp at he
    | cons b l =>
      simp only [pedges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simp only [Sym2.mk_isDiag_iff]
        rintro rfl
        exact (List.nodup_cons.mp hp).1 (List.mem_cons_self)
      · exact ih hp.of_cons he

/-- A decomposition of the edge set `F` into the paths of `D`. -/
def IsDec (F : Finset (Sym2 V)) (D : List (List V)) : Prop :=
  (∀ p ∈ D, IsP p) ∧ (D.flatMap pedges).Nodup ∧ ∀ e, e ∈ D.flatMap pedges ↔ e ∈ F

lemma IsDec.empty : IsDec (∅ : Finset (Sym2 V)) [] := by
  refine ⟨by simp, by simp, by simp⟩

lemma IsDec.append {F₁ F₂ : Finset (Sym2 V)} {D₁ D₂ : List (List V)} (h₁ : IsDec F₁ D₁)
    (h₂ : IsDec F₂ D₂) (hd : Disjoint F₁ F₂) : IsDec (F₁ ∪ F₂) (D₁ ++ D₂) := by
  refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    exacts [h₁.1 p hp, h₂.1 p hp]
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨h₁.2.1, h₂.2.1, fun a ha b hb hab => ?_⟩
    subst hab
    exact Finset.disjoint_left.mp hd ((h₁.2.2 a).mp ha) ((h₂.2.2 a).mp hb)
  · rw [List.flatMap_append, List.mem_append, h₁.2.2, h₂.2.2, Finset.mem_union]

lemma IsDec.single {p : List V} (hp : IsP p) : IsDec ((pedges p).toFinset) [p] := by
  refine ⟨by simpa using hp, by simpa using pedges_nodup hp.1, fun e => by simp⟩

lemma IsDec.mem {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {p : List V}
    (hp : p ∈ D) {e : Sym2 V} (he : e ∈ pedges p) : e ∈ F :=
  (h.2.2 e).mp (List.mem_flatMap.mpr ⟨p, hp, he⟩)

/-- Vertices touched by `F`. -/
def vs [Fintype V] (F : Finset (Sym2 V)) : Finset V := univ.filter fun v => ∃ e ∈ F, v ∈ e

/-- Degree of `v` in `F`. -/
def deg (F : Finset (Sym2 V)) (v : V) : ℕ := (F.filter fun e => v ∈ e).card

variable [Fintype V]

lemma mem_vs {F : Finset (Sym2 V)} {v : V} : v ∈ vs F ↔ ∃ e ∈ F, v ∈ e := by simp [vs]

lemma vs_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) : vs F₁ ⊆ vs F₂ := by
  intro v hv
  obtain ⟨e, he, hv⟩ := mem_vs.mp hv
  exact mem_vs.mpr ⟨e, h he, hv⟩

lemma vs_union (F₁ F₂ : Finset (Sym2 V)) : vs (F₁ ∪ F₂) = vs F₁ ∪ vs F₂ := by
  ext v; simp only [mem_vs, Finset.mem_union]
  constructor
  · rintro ⟨e, he, hv⟩
    rcases he with he | he
    exacts [Or.inl ⟨e, he, hv⟩, Or.inr ⟨e, he, hv⟩]
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    exacts [⟨e, Or.inl he, hv⟩, ⟨e, Or.inr he, hv⟩]

lemma deg_pos_iff {F : Finset (Sym2 V)} {v : V} : 0 < deg F v ↔ v ∈ vs F := by
  simp [deg, mem_vs, Finset.card_pos, Finset.filter_nonempty_iff]

lemma deg_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) (v : V) : deg F₁ v ≤ deg F₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma deg_eq_zero_iff {F : Finset (Sym2 V)} {v : V} : deg F v = 0 ↔ v ∉ vs F := by
  rw [← deg_pos_iff]; omega

/-- In a decomposition, a vertex of degree 1 is an end of a path. -/
lemma IsDec.exists_end {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {w : V}
    (hw : deg F w = 1) : ∃ p ∈ D, p.head? = some w ∨ p.getLast? = some w := by
  obtain ⟨e, he⟩ : ∃ e, F.filter (fun e => w ∈ e) = {e} := Finset.card_eq_one.mp hw
  have heF : e ∈ F ∧ w ∈ e := by
    have := he ▸ Finset.mem_singleton_self e
    simpa using this
  obtain ⟨p, hpD, hep⟩ := List.mem_flatMap.mp ((h.2.2 e).mpr heF.1)
  have hwp : w ∈ p := mem_of_mem_pedges hep heF.2
  have huniq : ∀ f ∈ F, w ∈ f → f = e := by
    intro f hf hwf
    have : f ∈ F.filter (fun e => w ∈ e) := by simp [hf, hwf]
    simpa [he] using this
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hwp
  have hnd := (h.1 _ hpD).1
  refine ⟨_, hpD, ?_⟩
  cases l₂ with
  | nil => right; simp
  | cons b l₂ =>
    cases l₁ using List.reverseRecOn with
    | nil => left; simp
    | append_singleton l₁ a _ =>
      exfalso
      have h1 : s(a, w) ∈ pedges (l₁ ++ [a] ++ w :: b :: l₂) := by
        rw [List.append_assoc, show [a] ++ w :: b :: l₂ = a :: w :: b :: l₂ by rfl,
          pedges_append_cons]; simp
      have h2 : s(w, b) ∈ pedges (l₁ ++ [a] ++ w :: b :: l₂) := by
        rw [pedges_append_cons]; simp
      have e1 := huniq _ (h.mem hpD h1) (Sym2.mem_mk_right a w)
      have e2 := huniq _ (h.mem hpD h2) (Sym2.mem_mk_left w b)
      have : s(a, w) = s(w, b) := e1.trans e2.symm
      rcases Sym2.eq_iff.mp this with ⟨_, hwb⟩ | ⟨haw, _⟩
      · subst hwb
        simp [List.nodup_append] at hnd
      · subst haw
        simp [List.nodup_append] at hnd

end LeanAportes.GallaiTwoDegenerate

end
