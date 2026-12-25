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

public import LeanAportes.GallaiTwoDegenerate.Tools

@[expose] public section

/-! # Ends of the paths of a decomposition; images under injective maps -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- Number of path ends at `v`: each path counts once for its first vertex and once for its last. -/
def ends (D : List (List V)) (v : V) : ℕ :=
  D.countP (fun p => p.head? = some v) + D.countP (fun p => p.getLast? = some v)

@[simp] lemma ends_nil (v : V) : ends ([] : List (List V)) v = 0 := by simp [ends]

lemma ends_cons (p : List V) (D : List (List V)) (v : V) :
    ends (p :: D) v = ((if p.head? = some v then 1 else 0) + (if p.getLast? = some v then 1 else 0))
      + ends D v := by
  simp only [ends, List.countP_cons]
  split_ifs <;> simp_all <;> omega

lemma ends_append (D₁ D₂ : List (List V)) (v : V) : ends (D₁ ++ D₂) v = ends D₁ v + ends D₂ v := by
  simp only [ends, List.countP_append]; omega

lemma ends_perm {D D' : List (List V)} (h : D.Perm D') (v : V) : ends D v = ends D' v := by
  simp only [ends, h.countP_eq]

lemma ends_reverse_cons (p : List V) (D : List (List V)) (v : V) :
    ends (p.reverse :: D) v = ends (p :: D) v := by
  rw [ends_cons, ends_cons, List.head?_reverse, List.getLast?_reverse]; omega

lemma ends_singleton (p : List V) (v : V) :
    ends [p] v = (if p.head? = some v then 1 else 0) + (if p.getLast? = some v then 1 else 0) := by
  rw [ends_cons]; simp

lemma ends_pos {D : List (List V)} {v : V} (h : 0 < ends D v) :
    ∃ p ∈ D, p.head? = some v ∨ p.getLast? = some v := by
  unfold ends at h
  rcases Nat.eq_zero_or_pos (D.countP fun p => p.head? = some v) with h1 | h1
  · rw [h1, zero_add] at h
    obtain ⟨p, hp, hpv⟩ := List.countP_pos_iff.mp h
    exact ⟨p, hp, Or.inr (by simpa using hpv)⟩
  · obtain ⟨p, hp, hpv⟩ := List.countP_pos_iff.mp h1
    exact ⟨p, hp, Or.inl (by simpa using hpv)⟩

/-! ## Images under an injective map -/

section map

variable {W : Type*} [DecidableEq W] (f : W → V)

lemma pedges_map (l : List W) : pedges (l.map f) = (pedges l).map (Sym2.map f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp only [List.map_cons, pedges_cons_cons] at ih ⊢; rw [ih]; rfl

variable {f}

lemma IsP.map (hf : Function.Injective f) {p : List W} (hp : IsP p) : IsP (p.map f) :=
  ⟨hp.1.map hf, by simpa using hp.2⟩

lemma IsDec.map [Fintype V] [Fintype W] (hf : Function.Injective f) {F : Finset (Sym2 W)}
    {D : List (List W)} (h : IsDec F D) :
    IsDec (F.map ⟨Sym2.map f, Sym2.map.injective hf⟩) (D.map (List.map f)) := by
  refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (h.1 q hq).map hf
  · have : (D.map (List.map f)).flatMap pedges = (D.flatMap pedges).map (Sym2.map f) := by
      simp [List.flatMap_map, pedges_map, List.map_flatMap]
    rw [this]
    exact h.2.1.map (Sym2.map.injective hf)
  · have : (D.map (List.map f)).flatMap pedges = (D.flatMap pedges).map (Sym2.map f) := by
      simp [List.flatMap_map, pedges_map, List.map_flatMap]
    rw [this, List.mem_map, Finset.mem_map]
    simp only [Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, (h.2.2 a).mp ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, (h.2.2 a).mpr ha, rfl⟩

lemma ends_map (hf : Function.Injective f) (D : List (List W)) (u : W) :
    ends (D.map (List.map f)) (f u) = ends D u := by
  induction D with
  | nil => simp
  | cons p D ih =>
    rw [List.map_cons, ends_cons, ends_cons, ih, List.head?_map, List.getLast?_map]
    congr 2
    · cases p.head? <;> simp [hf.eq_iff]
    · cases p.getLast? <;> simp [hf.eq_iff]

lemma ends_map_of_not_mem (D : List (List W)) {v : V} (hv : ∀ u, f u ≠ v) :
    ends (D.map (List.map f)) v = 0 := by
  induction D with
  | nil => simp
  | cons p D ih =>
    rw [List.map_cons, ends_cons, ih, List.head?_map, List.getLast?_map]
    cases p.head? <;> cases p.getLast? <;> simp [hv]

end map

end LeanAportes.GallaiTwoDegenerate

end
