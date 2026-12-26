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

public import LeanAportes.GallaiMaxDegreeSix.ConfigLiftPaths

@[expose] public section

/-! # Elements of the form `A ++ P ++ C` -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma mem_pedges_APC {P : List V} {u v : V} (hd : P.head? = some u) (hl : P.getLast? = some v) (A C : List V)
    {e : Sym2 V} : e ∈ pedges (A ++ (P ++ C)) ↔ e ∈ pedges (A ++ [u]) ∨ e ∈ pedges P ∨ e ∈ pedges (v :: C) := by
  obtain ⟨P', rfl⟩ : ∃ P', P = u :: P' := by
    rcases P with _ | ⟨a, P'⟩
    · simp at hd
    · simp at hd; subst hd; exact ⟨P', rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0, u :: P' = P0 ++ [v] := by
    have hne : u :: P' ≠ [] := by simp
    refine ⟨(u :: P').dropLast, ?_⟩
    have := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_some_getLast hne] at hl
    simp only [Option.some.injEq] at hl
    rw [← hl]; exact this.symm
  have e1 : pedges (A ++ (u :: P' ++ C)) = pedges (A ++ [u]) ++ pedges (u :: (P' ++ C)) := by
    rw [show A ++ (u :: P' ++ C) = A ++ u :: (P' ++ C) by simp]; exact pedges_join A (P' ++ C) u
  have e2 : pedges (u :: (P' ++ C)) = pedges (P0 ++ [v]) ++ pedges (v :: C) := by
    rw [show u :: (P' ++ C) = P0 ++ v :: C by rw [← List.cons_append, hP0]; simp]; exact pedges_join P0 C v
  rw [e1, e2, ← hP0]; simp only [List.mem_append]

lemma isP_APC {P : List V} (hP : IsP P) {A C : List V} (hA : A.Nodup) (hC : C.Nodup) (hAP : ∀ x ∈ A, x ∉ P)
    (hCP : ∀ x ∈ C, x ∉ P) (hAC : ∀ x ∈ A, x ∉ C) : IsP (A ++ (P ++ C)) := by
  refine ⟨?_, by simp; have := hP.2; omega⟩
  rw [List.nodup_append, List.nodup_append]
  refine ⟨hA, ⟨hP.1, hC, fun x hx y hy e => hCP y hy (e ▸ hx)⟩, fun x hx y hy e => ?_⟩
  subst e
  rcases List.mem_append.mp hy with h' | h'
  exacts [hAP x hx h', hAC x hx h']

lemma ne_of_left {a b c d : V} (h1 : a ≠ c) (h2 : a ≠ d) : s(a, b) ≠ s(c, d) := fun e => by
  rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩; exacts [h1 h, h2 h]

lemma ne_of_right {a b c d : V} (h1 : b ≠ c) (h2 : b ≠ d) : s(a, b) ≠ s(c, d) := fun e => by
  rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨-, h⟩; exacts [h2 h, h1 h]

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma not_pedges_of (c : Cfg F u v P Su Tv) {a b : V} (ha : a ∉ P) : s(a, b) ∉ pedges P := fun h' =>
  ha (mem_of_mem_pedges h' (Sym2.mem_mk_left _ _))

lemma not_pedges_of' (c : Cfg F u v P Su Tv) {a b : V} (hb : b ∉ P) : s(a, b) ∉ pedges P := fun h' =>
  hb (mem_of_mem_pedges h' (Sym2.mem_mk_right _ _))

lemma su_of_edge (c : Cfg F u v P Su Tv) {z : V} (hz : z ∉ P) (h : s(u, z) ∈ F) : z ∈ Su := by
  rcases (c.eu z).mp h with h' | h'
  exacts [absurd h' (c.not_pedges_of' hz), h']

lemma tv_of_edge (c : Cfg F u v P Su Tv) {z : V} (hz : z ∉ P) (h : s(v, z) ∈ F) : z ∈ Tv := by
  rcases (c.ev z).mp h with h' | h'
  exacts [absurd h' (c.not_pedges_of' hz), h']

/-- Degree after removing the edges at `u` and those of `P ++ B`, for a neighbor of `u` that is not a neighbor of
`v` and is not in `B`. -/
lemma deg_E0 (c : Cfg F u v P Su Tv) {B : List V} {a : V} (haP : a ∉ P) (haT : a ∉ Tv) (haB : a ∉ B) :
    deg (F \ (F.filter (u ∈ ·) ∪ (pedges (P ++ B)).toFinset)) a = deg (G1 F u v P) a := by
  have hav : a ≠ v := fun e => haP (e ▸ c.v_mem)
  unfold deg
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, mem_G1]
  constructor
  · rintro ⟨⟨hfF, hfE⟩, haf⟩
    have hfu : u ∉ f := fun h' => hfE (Or.inl ⟨hfF, h'⟩)
    have hfP : f ∉ pedges P := fun h' => hfE (Or.inr ((mem_pedges_APC c.hd c.hl [] B).mpr (Or.inr (Or.inl h'))))
    refine ⟨⟨hfF, hfP, hfu, fun hv => ?_⟩, haf⟩
    obtain ⟨y, rfl⟩ := eq_mk_of_mem hv
    have : y = a := by rcases Sym2.mem_iff.mp haf with h' | h'; exacts [absurd h' hav, h'.symm]
    subst this
    exact haT (c.tv_of_edge haP hfF)
  · rintro ⟨⟨hfF, hfP, hfu, hfv⟩, haf⟩
    refine ⟨⟨hfF, fun h' => ?_⟩, haf⟩
    rcases h' with ⟨-, h'⟩ | h'
    · exact hfu h'
    · rcases (mem_pedges_APC c.hd c.hl [] B).mp h' with h'' | h'' | h''
      · simp [pedges] at h''
      · exact hfP h''
      · rcases List.mem_cons.mp (mem_of_mem_pedges h'' haf) with e | e
        exacts [hav e, haB e]

end Cfg

end LeanAportes.GallaiTwoDegenerate
