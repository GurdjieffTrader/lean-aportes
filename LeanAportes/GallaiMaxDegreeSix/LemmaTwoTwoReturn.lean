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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoTwoDegrees

@[expose] public section

/-! # Lemma 2.2 of Chu, Fan and Liu, part 2: returning from the split vertex

A vertex `u` of degree two is split: its two edges end up at `some u` and at a new vertex `none`. Two paths that
cover the split graph give two paths of the original one, because `some u` and `none`, of degree one, end up in
distinct paths. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

local notation "fs" => Sym2.map (some : V → Option V)

lemma dg_map_none (L : List (Sym2 V)) : dg (L.map fs) none = 0 :=
  dg_zero fun e he h => by
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
    exact none_not_mem_map_some e' h

lemma dg_map_some (L : List (Sym2 V)) (v : V) : dg (L.map fs) (some v) = dg L v := by
  unfold dg; rw [List.countP_map]
  congr 1; funext e
  simp only [Function.comp, Sym2.mem_map]
  simp

lemma perm_of_map_perm {L M : List (Sym2 V)} (h : (L.map fs).Perm (M.map fs)) : L.Perm M :=
  List.perm_iff_count.mpr fun e => by
    rw [← List.count_map_of_injective L _ sym2_map_some_inj e,
      ← List.count_map_of_injective M _ sym2_map_some_inj e]
    exact (List.perm_iff_count.mp h) _

/-- The final step: `P₁` ends at `none` and does not go through `some u`; `P₂` does not go through `none`. -/
theorem finish_lift {u rk : V} {L : List (Sym2 V)} {P₁ P₂ : List (Option V)} (h1 : IsP P₁) (h2 : IsP P₂)
    (hperm : (pedges P₁ ++ pedges P₂).Perm (L.map fs ++ [s(some rk, none)]))
    (hlast : P₁.getLast? = some none) (hu1 : some u ∉ P₁) (hn2 : none ∉ P₂) :
    ∃ Q₁ Q₂ : List V, IsP Q₁ ∧ IsP Q₂ ∧ (pedges Q₁ ++ pedges Q₂).Perm (L ++ [s(rk, u)]) := by
  obtain ⟨X, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  obtain ⟨X', t, hX⟩ : ∃ X' t, X = X' ++ [t] := by
    rcases X.eq_nil_or_concat with h | ⟨L', b, h⟩
    · subst h; simp [IsP] at h1
    · exact ⟨L', b, by simpa using h⟩
  subst hX
  have hp1 : pedges (X' ++ [t] ++ [none]) = pedges (X' ++ [t]) ++ [s(t, none)] := by
    rw [List.append_assoc]; exact pedges_snoc2 X' t none
  rw [hp1] at hperm
  -- the edge at `none` is the only one
  have ht : t = some rk := by
    have hm : s(t, none) ∈ L.map fs ++ [s(some rk, none)] := hperm.subset (by simp)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨e', -, he⟩ := List.mem_map.mp hm
      exact absurd (he ▸ Sym2.mem_mk_right t none) (none_not_mem_map_some e')
    · simp only [List.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hm
      rcases hm with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h (by simp)
  subst ht
  have hcancel : (pedges (X' ++ [some rk]) ++ pedges P₂).Perm (L.map fs) := by
    have : (pedges (X' ++ [some rk]) ++ pedges P₂ ++ [s(some rk, none)]).Perm
        (L.map fs ++ [s(some rk, none)]) := by
      refine List.Perm.trans ?_ hperm
      rw [List.perm_iff_count]; intro e; simp only [List.count_append]; omega
    exact (List.perm_append_right_iff _).mp this
  have hnX : none ∉ X' ++ [some rk] := by
    intro h
    have := h1.1
    rw [List.nodup_append] at this
    exact this.2.2 none h none (by simp) rfl
  set Q₁' : List (Option V) := X' ++ [some rk, some u] with hQ1'
  have hQn : none ∉ Q₁' := by
    rw [hQ1']; intro h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at h hnX
    tauto
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : List V, Q₁' = Q₁.map some := ⟨_, eq_map_some_of_not_mem hQn⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : List V, P₂ = Q₂.map some := ⟨_, eq_map_some_of_not_mem hn2⟩
  have hQ1nd : Q₁'.Nodup := by
    rw [hQ1', show X' ++ [some rk, some u] = (X' ++ [some rk]) ++ [some u] by simp]
    refine List.nodup_append.mpr ⟨?_, by simp, ?_⟩
    · exact (List.nodup_append.mp h1.1).1
    · intro a ha b hb hab
      simp at hb; subst hb; subst hab
      exact hu1 (List.mem_append_left _ ha)
  refine ⟨Q₁, Q₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact List.Nodup.of_map some (hQ₁ ▸ hQ1nd)
  · have := congrArg List.length hQ₁; simp [hQ1'] at this; omega
  · exact List.Nodup.of_map some (hQ₂ ▸ h2.1)
  · have := congrArg List.length hQ₂; have := h2.2; simp_all
  · apply perm_of_map_perm
    rw [List.map_append, List.map_append, ← pedges_map_some, ← pedges_map_some, ← hQ₁, ← hQ₂]
    have e1 : pedges Q₁' = pedges (X' ++ [some rk]) ++ [s(some rk, some u)] := by
      rw [hQ1']; exact pedges_snoc2 X' (some rk) (some u)
    rw [e1]
    have : (pedges (X' ++ [some rk]) ++ [s(some rk, some u)] ++ pedges P₂).Perm
        (pedges (X' ++ [some rk]) ++ pedges P₂ ++ [s(some rk, some u)]) := by
      rw [List.perm_iff_count]; intro e; simp only [List.count_append]; omega
    refine this.trans ?_
    simp only [List.map_cons, List.map_nil, Sym2.map_mk]
    exact List.Perm.append_right _ hcancel

end LeanAportes.GallaiTwoDegenerate
