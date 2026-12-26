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

public import LeanAportes.GallaiMaxDegreeSix.KFiveTouch

@[expose] public section

/-! # Replacing one path with several, and absorbing a K₅ -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma perm_of_isDec {L : List (Sym2 V)} (hL : L.Nodup) {D : List (List V)} (h : IsDec L.toFinset D) :
    (D.flatMap pedges).Perm L :=
  (List.perm_ext_iff_of_nodup h.2.1 hL).mpr fun e => by simpa using h.2.2 e

/-- Replace the path `p` of a decomposition with the paths `Qs`, which decompose `p` and the new edges `N`. -/
theorem IsDec.replaceN {F : Finset (Sym2 V)} {p : List V} {D : List (List V)} (h : IsDec F (p :: D))
    {Qs : List (List V)} (hQ : ∀ q ∈ Qs, IsP q) {N : List (Sym2 V)}
    (hperm : (Qs.flatMap pedges).Perm (pedges p ++ N)) (hN : N.Nodup) (hNF : ∀ e ∈ N, e ∉ F) :
    IsDec (F ∪ N.toFinset) (Qs ++ D) := by
  have hold := h.2.1
  simp only [List.flatMap_cons] at hold
  have hmem : ∀ e, e ∈ pedges p ++ D.flatMap pedges ↔ e ∈ F := fun e => by
    have := h.2.2 e; simpa using this
  refine ⟨fun q hq => ?_, ?_, fun e => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hQ q hq
    · exact h.1 q (List.mem_cons_of_mem _ hq)
  · rw [List.flatMap_append]
    refine (hperm.append_right _).nodup_iff.mpr ?_
    rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp hold).1, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hN, (List.nodup_append.mp hold).2.1, fun a ha b hb hab => ?_⟩
      subst hab; exact hNF a ha ((hmem a).mp (List.mem_append_right _ hb))
    · intro a ha b hb hab; subst hab
      rcases List.mem_append.mp hb with hb | hb
      · exact hNF a hb ((hmem a).mp (List.mem_append_left _ ha))
      · exact (List.nodup_append.mp hold).2.2 a ha a hb rfl
  · rw [List.flatMap_append, List.mem_append, hperm.mem_iff, Finset.mem_union, List.mem_toFinset, ← hmem]
    simp only [List.mem_append]; tauto

/-- Absorb new edges `N` with the path that goes through `t`, if for every path through `t` there are `k + 1` paths
that decompose its edges and those of `N`. -/
theorem absorb_into [Fintype V] {H : Finset (Sym2 V)} {D : List (List V)} (h : IsDec H D) {t : V} (ht : t ∈ vs H)
    {N : List (Sym2 V)} (hN : N.Nodup) (hNH : ∀ e ∈ N, e ∉ H) (k : ℕ)
    (hloc : ∀ p : List V, IsP p → t ∈ p → (∀ e ∈ pedges p, e ∉ N) →
      ∃ Qs : List (List V), Qs.length = k + 1 ∧ (∀ q ∈ Qs, IsP q) ∧ (Qs.flatMap pedges).Perm (pedges p ++ N)) :
    ∃ D', IsDec (H ∪ N.toFinset) D' ∧ D'.length = D.length + k := by
  obtain ⟨p, hpD, htp⟩ := h.exists_mem ht
  have h1 : IsDec H (p :: D.erase p) := h.perm (List.perm_cons_erase hpD)
  have hpP := h1.1 p List.mem_cons_self
  obtain ⟨Qs, hlen, hQ, hperm⟩ := hloc p hpP htp fun e he hN' => hNH e hN' (h1.mem List.mem_cons_self he)
  refine ⟨Qs ++ D.erase p, h1.replaceN hQ hperm hN hNH, ?_⟩
  have := List.length_erase_of_mem hpD
  have := List.length_pos_of_mem hpD
  simp only [List.length_append]; omega

/-- K₅. -/
def k5 (a b c d e : V) : Finset (Sym2 V) :=
  {s(a, b), s(a, c), s(a, d), s(a, e), s(b, c), s(b, d), s(b, e), s(c, d), s(c, e), s(d, e)}

def IsK5 (C : Finset (Sym2 V)) : Prop := ∃ a b c d e, D5 a b c d e ∧ C = k5 a b c d e

lemma D5.nodup {a b c d e : V} (h : D5 a b c d e) : [a, b, c, d, e].Nodup := by
  have := h.uv; have := h.ux; have := h.uy; have := h.uz; have := h.vx; have := h.vy; have := h.vz
  have := h.xy; have := h.xz; have := h.yz; simp [*]

lemma D5.nodup2 {a b c d e : V} (h : D5 a b c d e) : [a, c, e, b, d].Nodup := by
  have := h.uv; have := h.ux; have := h.uy; have := h.uz; have := h.vx; have := h.vy; have := h.vz
  have := h.xy; have := h.xz; have := h.yz; simp [*, Ne.symm]

lemma k5_split {a b c d e : V} (h : D5 a b c d e) :
    (cyc [a, c, e, b, d] ++ cyc [a, b, c, d, e]).Nodup ∧
    (cyc [a, c, e, b, d] ++ cyc [a, b, c, d, e]).toFinset = k5 a b c d e := by
  have h1 := h.uv; have h2 := h.ux; have h3 := h.uy; have h4 := h.uz; have h5 := h.vx
  have h6 := h.vy; have h7 := h.vz; have h8 := h.xy; have h9 := h.xz; have h10 := h.yz
  constructor
  · simp only [cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single, List.append_nil]
    simp [Sym2.eq_iff, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
      Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10]
  · ext f
    simp only [cyc_cons, List.cons_append, List.nil_append, pedges_cons_cons, pedges_single, List.append_nil,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, k5, Finset.mem_insert, Finset.mem_singleton]
    rw [show s(d, a) = s(a, d) from Sym2.eq_swap, show s(e, a) = s(a, e) from Sym2.eq_swap,
      show s(e, b) = s(b, e) from Sym2.eq_swap]
    tauto

lemma k5_pairs {a b c d e : V} {x y : V} (hx : x ∈ [a, b, c, d, e]) (hy : y ∈ [a, b, c, d, e]) (hxy : x ≠ y) :
    s(x, y) ∈ k5 a b c d e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | simp [k5, Sym2.eq_swap]

lemma mem_k5_cyc {a b c d e : V} (h : D5 a b c d e) {f : Sym2 V} :
    f ∈ k5 a b c d e ↔ f ∈ cyc [a, c, e, b, d] ∨ f ∈ cyc [a, b, c, d, e] := by
  rw [← (k5_split h).2, List.mem_toFinset, List.mem_append]

end LeanAportes.GallaiTwoDegenerate
