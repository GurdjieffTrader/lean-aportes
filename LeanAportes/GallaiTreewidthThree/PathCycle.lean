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

/-! # A path plus a cycle: Claim 1 of Lemma 2.3 of Botler, Sambinelli, Coelho and Lee

The cycle is given as a path `Q = z₀ :: M ++ [y]` plus the closing edge `s(y, z₀)`. The path `P` touches the cycle
for the first time at `z₀`. If `y` is not in `P`, or if the vertex preceding `y` in `P` is not on the cycle, the
set decomposes into two paths and the first uses a single edge of the cycle, `s(z₀, y)`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- A list of paths whose edges, together, are a permutation of a list without repetitions `L` decomposes
`L.toFinset`. -/
lemma IsDec.of_perm {D : List (List V)} (hP : ∀ p ∈ D, IsP p) {L : List (Sym2 V)}
    (hperm : (D.flatMap pedges).Perm L) (hnd : L.Nodup) : IsDec L.toFinset D :=
  ⟨hP, hperm.nodup_iff.mpr hnd, fun e => by rw [List.mem_toFinset]; exact hperm.mem_iff⟩

lemma pedges_append_single (A : List V) (a : V) (B : List V) :
    pedges (A ++ a :: B) = pedges (A ++ [a]) ++ pedges (a :: B) := pedges_join A B a

/-- Claim 1, first case: the neighbour `y` of `z₀` on the cycle is not in `P`. -/
theorem claim1_out {A B M : List V} {z₀ y : V}
    (hP : (A ++ z₀ :: B).Nodup) (hQ : (z₀ :: M ++ [y]).Nodup)
    (hA : ∀ v ∈ A, v ∉ z₀ :: M ++ [y]) (hy : y ∉ B)
    (hE : (pedges (A ++ z₀ :: B) ++ s(y, z₀) :: pedges (z₀ :: M ++ [y])).Nodup) :
    IsDec (pedges (A ++ z₀ :: B) ++ s(y, z₀) :: pedges (z₀ :: M ++ [y])).toFinset
      [y :: z₀ :: B, A ++ (z₀ :: M ++ [y])] := by
  have hyz : y ≠ z₀ := by
    intro h; subst h; simp at hQ
  have hyA : y ∉ A := fun h => hA y h (by simp)
  refine IsDec.of_perm (fun p hp => ?_) ?_ hE
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, by simp⟩
      have h1 : (z₀ :: B).Nodup := (List.nodup_append.mp hP).2.1
      refine List.nodup_cons.mpr ⟨?_, h1⟩
      simp only [List.mem_cons, not_or]; exact ⟨hyz, hy⟩
    · refine ⟨?_, by simp; omega⟩
      rw [List.nodup_append]
      refine ⟨(List.nodup_append.mp hP).1, hQ, fun a ha b hb hab => ?_⟩
      subst hab; exact hA a ha hb
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pedges_cons_cons]
    rw [pedges_append_single A z₀ B, show A ++ (z₀ :: M ++ [y]) = A ++ z₀ :: (M ++ [y]) by simp,
      pedges_append_single A z₀ (M ++ [y])]
    simp only [List.cons_append]
    exact List.perm_iff_count.mpr fun x => by simp only [List.count_append, List.count_cons]; omega

lemma pedges_snoc2 (l : List V) (a b : V) : pedges (l ++ [a, b]) = pedges (l ++ [a]) ++ [s(a, b)] := by
  rw [show l ++ [a, b] = l ++ a :: b :: [] by rfl, pedges_append_cons]; simp

/-- Claim 1, second case: `y` is in `P` and is preceded by `z'`, which is not on the cycle. -/
theorem claim1_in {A B₁ B₂ M : List V} {z₀ z' y : V}
    (hP : (A ++ z₀ :: (B₁ ++ z' :: y :: B₂)).Nodup) (hQ : (z₀ :: M ++ [y]).Nodup)
    (hA : ∀ v ∈ A, v ∉ z₀ :: M ++ [y]) (hz' : z' ∉ z₀ :: M ++ [y])
    (hE : (pedges (A ++ z₀ :: (B₁ ++ z' :: y :: B₂)) ++ s(y, z₀) :: pedges (z₀ :: M ++ [y])).Nodup) :
    IsDec (pedges (A ++ z₀ :: (B₁ ++ z' :: y :: B₂)) ++ s(y, z₀) :: pedges (z₀ :: M ++ [y])).toFinset
      [(z₀ :: B₁ ++ [z']).reverse ++ y :: B₂, A ++ z₀ :: M ++ [y, z']] := by
  have hz'A : z' ∉ A := by
    intro h
    have := (List.nodup_append.mp hP).2.2 z' h z' (by simp) rfl
    exact this
  refine IsDec.of_perm (fun p hp => ?_) ?_ hE
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, by simp; omega⟩
      have h1 : (z₀ :: (B₁ ++ z' :: y :: B₂)).Nodup := (List.nodup_append.mp hP).2.1
      have h2 : ((z₀ :: B₁ ++ [z']) ++ (y :: B₂)).Nodup := by simpa using h1
      rw [List.nodup_append] at h2 ⊢
      refine ⟨List.nodup_reverse.mpr h2.1, h2.2.1, fun a ha b hb => h2.2.2 a (List.mem_reverse.mp ha) b hb⟩
    · refine ⟨?_, by simp; omega⟩
      have hQ' : (z₀ :: M ++ [y, z']).Nodup := by
        rw [show z₀ :: M ++ [y, z'] = (z₀ :: M ++ [y]) ++ [z'] by simp, List.nodup_append]
        exact ⟨hQ, by simp, fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hz' ha⟩
      rw [show A ++ z₀ :: M ++ [y, z'] = A ++ (z₀ :: M ++ [y, z']) by simp, List.nodup_append]
      refine ⟨(List.nodup_append.mp hP).1, hQ', fun a ha b hb hab => ?_⟩
      subst hab
      rw [show z₀ :: M ++ [y, z'] = (z₀ :: M ++ [y]) ++ [z'] by simp, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hA a ha hb
      · simp at hb; subst hb; exact hz'A ha
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show (z₀ :: B₁ ++ [z']).reverse ++ y :: B₂ = (z' :: B₁.reverse) ++ z₀ :: y :: B₂ by simp,
      pedges_append_cons, show z' :: B₁.reverse ++ [z₀] = (z₀ :: B₁ ++ [z']).reverse by simp,
      pedges_reverse,
      show A ++ z₀ :: M ++ [y, z'] = (A ++ z₀ :: M) ++ [y, z'] by simp, pedges_snoc2,
      show A ++ z₀ :: M ++ [y] = A ++ z₀ :: (M ++ [y]) by simp, pedges_append_single A z₀ (M ++ [y]),
      pedges_append_single A z₀ (B₁ ++ z' :: y :: B₂),
      show z₀ :: (B₁ ++ z' :: y :: B₂) = (z₀ :: B₁) ++ z' :: y :: B₂ by simp, pedges_append_cons]
    simp only [List.cons_append, List.singleton_append]
    rw [show s(z₀, y) = s(y, z₀) from Sym2.eq_swap, show s(y, z') = s(z', y) from Sym2.eq_swap]
    exact List.perm_iff_count.mpr fun x => by
      simp only [List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega

end LeanAportes.GallaiTwoDegenerate
