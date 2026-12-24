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

public import LeanAportes.GallaiTwoDegenerate.Paths

@[expose] public section

/-! # Permuting, reversing and extending paths of a decomposition; reachability -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma IsDec.perm {F : Finset (Sym2 V)} {D D' : List (List V)} (h : IsDec F D) (hp : D.Perm D') :
    IsDec F D' := by
  refine ⟨fun p hp' => h.1 p (hp.mem_iff.mpr hp'), ?_, fun e => ?_⟩
  · exact (hp.flatMap_right pedges).nodup_iff.mp h.2.1
  · rw [← (hp.flatMap_right pedges).mem_iff]; exact h.2.2 e

lemma IsP.reverse {p : List V} (hp : IsP p) : IsP p.reverse :=
  ⟨List.nodup_reverse.mpr hp.1, by simpa using hp.2⟩

lemma IsDec.reverse_head {F : Finset (Sym2 V)} {p : List V} {D : List (List V)}
    (h : IsDec F (p :: D)) : IsDec F (p.reverse :: D) := by
  have hperm : (pedges p.reverse ++ D.flatMap pedges).Perm (pedges p ++ D.flatMap pedges) := by
    rw [pedges_reverse]; exact (List.reverse_perm _).append_right _
  refine ⟨fun q hq => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact (h.1 p List.mem_cons_self).reverse
    · exact h.1 q (List.mem_cons_of_mem _ hq)
  · simp only [List.flatMap_cons] at h ⊢
    exact hperm.nodup_iff.mpr h.2.1
  · simp only [List.flatMap_cons] at h ⊢
    rw [hperm.mem_iff]; exact h.2.2 e

/-- The graph of a set of edges. -/
abbrev gr (F : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

lemma gr_adj {F : Finset (Sym2 V)} {a b : V} : (gr F).Adj a b ↔ s(a, b) ∈ F ∧ a ≠ b := by
  simp [gr, SimpleGraph.fromEdgeSet_adj]

lemma gr_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) : gr F₁ ≤ gr F₂ := by
  intro a b hab
  rw [gr_adj] at hab ⊢
  exact ⟨h hab.1, hab.2⟩

/-- Two vertices of a path whose edges are in `F` are reachable in `F`. -/
lemma reachable_of_mem {F : Finset (Sym2 V)} {p : List V} (hnd : p.Nodup)
    (hsub : ∀ e ∈ pedges p, e ∈ F) {x y : V} (hx : x ∈ p) (hy : y ∈ p) : (gr F).Reachable x y := by
  induction p generalizing x y with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      simp at hx hy; subst hx; subst hy; rfl
    | cons b l =>
      have hab : (gr F).Adj a b := by
        rw [gr_adj]
        refine ⟨hsub _ (by simp), fun h => ?_⟩
        subst h; exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
      have ih' : ∀ {x y : V}, x ∈ b :: l → y ∈ b :: l → (gr F).Reachable x y :=
        fun hx hy => ih hnd.of_cons (fun e he => hsub e (by simp [he])) hx hy
      have hb : ∀ z ∈ a :: b :: l, (gr F).Reachable z b := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hab.reachable
        · exact ih' hz List.mem_cons_self
      exact (hb x hx).trans (hb y hy).symm

lemma IsDec.reachable {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {p : List V}
    (hp : p ∈ D) {x y : V} (hx : x ∈ p) (hy : y ∈ p) : (gr F).Reachable x y :=
  reachable_of_mem (h.1 p hp).1 (fun _ he => h.mem hp he) hx hy

lemma mem_vs_of_reachable {F : Finset (Sym2 V)} {x y : V} (hxy : (gr F).Reachable x y)
    (hne : x ≠ y) : y ∈ vs F := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => exact absurd rfl hne
  | @cons a b c hadj w ih =>
    by_cases hbc : b = c
    · subst hbc
      rw [gr_adj] at hadj
      exact mem_vs.mpr ⟨_, hadj.1, Sym2.mem_mk_right _ _⟩
    · exact ih hbc

lemma IsDec.extend_last {F : Finset (Sym2 V)} {p₀ : List V} {D : List (List V)} {w : V}
    (h : IsDec F ((p₀ ++ [w]) :: D)) (q : List V) (hq : (w :: q).Nodup)
    (hsep : ∀ y ∈ q, ¬ (gr F).Reachable w y) (hdisj : ∀ e ∈ pedges (w :: q), e ∉ F) :
    IsDec (F ∪ (pedges (w :: q)).toFinset) ((p₀ ++ w :: q) :: D) := by
  have hp := h.1 _ List.mem_cons_self
  have hj : pedges (p₀ ++ w :: q) = pedges (p₀ ++ [w]) ++ pedges (w :: q) := pedges_join _ _ _
  have hold : ∀ e, e ∈ pedges (p₀ ++ [w]) ++ D.flatMap pedges ↔ e ∈ F := by
    intro e; have := h.2.2 e; simpa [List.flatMap_cons] using this
  refine ⟨fun r hr => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨?_, by have := hp.2; simp at this ⊢; omega⟩
      rw [List.nodup_append]
      refine ⟨(List.nodup_append.mp hp.1).1, hq, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (List.nodup_append.mp hp.1).2.2 a ha a (List.mem_singleton_self a) rfl
      · exact hsep a hb (h.reachable List.mem_cons_self (by simp) (by simp [ha]))
    · exact h.1 r (List.mem_cons_of_mem _ hr)
  · simp only [List.flatMap_cons, hj, List.append_assoc]
    have h0 : (pedges (p₀ ++ [w]) ++ D.flatMap pedges).Nodup := by
      simpa [List.flatMap_cons] using h.2.1
    rw [List.nodup_append] at h0 ⊢
    refine ⟨h0.1, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨pedges_nodup hq, h0.2.1, fun a ha b hb hab => ?_⟩
      subst hab
      exact hdisj a ha ((hold a).mp (List.mem_append_right _ hb))
    · intro a ha b hb hab
      subst hab
      rcases List.mem_append.mp hb with hb | hb
      · exact hdisj a hb ((hold a).mp (List.mem_append_left _ ha))
      · exact h0.2.2 a ha a hb rfl
  · simp only [List.flatMap_cons, hj, List.mem_append, Finset.mem_union, List.mem_toFinset]
    have := hold e
    simp only [List.mem_append] at this
    tauto

/-- Extend a path of the decomposition that ends at a vertex of degree 1. -/
lemma IsDec.extend {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {w : V}
    (hw : deg F w = 1) (q : List V) (hq : (w :: q).Nodup)
    (hsep : ∀ y ∈ q, ¬ (gr F).Reachable w y) (hdisj : ∀ e ∈ pedges (w :: q), e ∉ F) :
    ∃ D', IsDec (F ∪ (pedges (w :: q)).toFinset) D' ∧ D'.length = D.length := by
  obtain ⟨p, hpD, hend⟩ := h.exists_end hw
  have h1 : IsDec F (p :: D.erase p) := h.perm (List.perm_cons_erase hpD)
  have hlen : (p :: D.erase p).length = D.length := by
    rw [List.length_cons, List.length_erase_of_mem hpD]
    have := List.length_pos_of_mem hpD; omega
  obtain ⟨p', h2, hlast⟩ : ∃ p', IsDec F (p' :: D.erase p) ∧ p'.getLast? = some w := by
    rcases hend with hh | hl
    · refine ⟨p.reverse, h1.reverse_head, ?_⟩
      rw [List.getLast?_reverse]; exact hh
    · exact ⟨p, h1, hl⟩
  obtain ⟨p₀, rfl⟩ : ∃ p₀, p' = p₀ ++ [w] := by
    have hne : p' ≠ [] := by rintro rfl; simp at hlast
    refine ⟨p'.dropLast, ?_⟩
    have := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_some_getLast hne] at hlast
    simp at hlast
    rw [← hlast]; exact this.symm
  exact ⟨_, h2.extend_last q hq hsep hdisj, by rw [List.length_cons, ← hlen, List.length_cons]⟩

end LeanAportes.GallaiTwoDegenerate

end
