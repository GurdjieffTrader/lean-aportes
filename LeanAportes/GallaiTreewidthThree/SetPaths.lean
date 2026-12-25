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

public import LeanAportes.GallaiTreewidthThree.LemmaTwoTen

@[expose] public section

/-! # Paths between sets and reducing paths

Tools used by Claims 5 to 8: a path that leaves two vertices isolated contradicts Claim 1; from a walk between two
sets one cuts out a path that touches the first only at its start and the second only at its end. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma pedges_sub_of_chain {R : Finset (Sym2 V)} : ∀ {l : List V}, List.IsChain (gr R).Adj l →
    ∀ e ∈ pedges l, e ∈ R
  | [], _, e, he => by simp [pedges] at he
  | [_], _, e, he => by simp [pedges] at he
  | a :: b :: l, h, e, he => by
    rw [List.isChain_cons_cons] at h
    simp only [pedges, List.mem_cons] at he
    rcases he with rfl | he
    · exact (gr_adj.mp h.1).1
    · exact pedges_sub_of_chain h.2 e he

lemma chain_of_pedges {R : Finset (Sym2 V)} : ∀ {l : List V}, l.Nodup → (∀ e ∈ pedges l, e ∈ R) →
    List.IsChain (gr R).Adj l
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton a
  | a :: b :: l, hnd, h => by
    rw [List.isChain_cons_cons]
    have hab : a ≠ b := fun h' => (List.nodup_cons.mp hnd).1 (h' ▸ List.mem_cons_self)
    exact ⟨gr_adj.mpr ⟨h _ (by simp [pedges]), hab⟩,
      chain_of_pedges (List.nodup_cons.mp hnd).2 fun e he => h e (by simp [pedges, he])⟩

/-- The last occurrence in `L` of a vertex of `S`. -/
lemma last_split {S : V → Prop} [DecidablePred S] : ∀ {L : List V}, (∃ v ∈ L, S v) →
    ∃ A z B, L = A ++ z :: B ∧ S z ∧ ∀ v ∈ B, ¬ S v
  | [], h => by simp at h
  | a :: L, h => by
    by_cases hL : ∃ v ∈ L, S v
    · obtain ⟨A, z, B, rfl, hz, hB⟩ := last_split hL
      exact ⟨a :: A, z, B, rfl, hz, hB⟩
    · push Not at hL
      obtain ⟨v, hv, hSv⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨[], v, L, rfl, hSv, hL⟩
      · exact absurd hSv (hL v hv)

/-- A path from `S` to `T`: it starts in `S`, ends in `T` and touches neither `S` nor `T` at any other vertex. -/
structure STPath (R : Finset (Sym2 V)) (S T : Finset V) (p : List V) (s t : V) : Prop where
  ne : p ≠ []
  nodup : p.Nodup
  edges : ∀ e ∈ pedges p, e ∈ R
  head : p.head? = some s
  last : p.getLast? = some t
  hs : s ∈ S
  ht : t ∈ T
  onlyS : ∀ w ∈ p, w ∈ S → w = s
  onlyT : ∀ w ∈ p, w ∈ T → w = t

lemma st_path {R : Finset (Sym2 V)} {S T : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ T)
    (hr : (gr R).Reachable a b) : ∃ p s t, STPath R S T p s t := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  obtain ⟨l, hnd, hch, hlast⟩ := exists_nodup_chain hr
  obtain ⟨A, w, B, hL, hwS, hB⟩ := last_split (S := fun v => v ∈ S) ⟨a, List.mem_cons_self, ha⟩
  have hbL : b ∈ w :: B := by
    have h1 : (a :: l).getLast? = some b := by
      rw [← hlast]; exact List.getLast?_eq_some_getLast (List.cons_ne_nil a l)
    rw [hL, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h1
    exact List.mem_of_getLast? h1
  obtain ⟨A', z, B', hwB, hzT, hA'⟩ := wfirst_split (S := fun v => v ∈ T) ⟨b, hbL, hb⟩
  have hsub : (A' ++ [z]).Sublist (a :: l) := by
    rw [hL, hwB]
    exact (List.sublist_append_left _ _).trans ((List.sublist_append_right A _).trans
      (by rw [List.append_assoc]; exact List.Sublist.refl _))
  have hinf : (A' ++ [z]) <:+: (a :: l) := by
    rw [hL, hwB]
    exact ⟨A, B', by simp⟩
  have hnd' : (A' ++ [z]).Nodup := hnd.sublist hsub
  have hmem : ∀ x ∈ A' ++ [z], x ∈ w :: B := by
    intro x hx; rw [hwB]; rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · simp at hx; subst hx; simp
  have hhead : (A' ++ [z]).head? = some w := by
    cases A' with
    | nil => simp at hwB ⊢; exact hwB.1.symm
    | cons c A'' => simp at hwB ⊢; exact hwB.1.symm
  refine ⟨A' ++ [z], w, z, ⟨by simp, hnd', pedges_sub_of_chain (hch.infix hinf), hhead, by simp, hwS, hzT,
    ?_, ?_⟩⟩
  · intro x hx hxS
    have hx' := hmem x hx
    rcases List.mem_cons.mp hx' with rfl | hxB
    · rfl
    · exact absurd hxS (hB x hxB)
  · intro x hx hxT
    rcases List.mem_append.mp hx with hxA | hx
    · exact absurd hxT (hA' x hxA)
    · simpa using hx

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- A path containing all the edges at two distinct vertices contradicts Claim 1. -/
theorem red_path (h : MinCE F) {P : List V} (hP : IsP P) (hPF : ∀ e ∈ pedges P, e ∈ F) {u v : V} (huv : u ≠ v)
    (hu : u ∈ vs F) (hv : v ∈ vs F) (hall : ∀ f ∈ F, u ∈ f ∨ v ∈ f → f ∈ pedges P) : False := by
  have hHF : (pedges P).toFinset ⊆ F := fun f hf => hPF f (List.mem_toFinset.mp hf)
  have hb := iso_bound (H := (pedges P).toFinset) (X := {u, v}) (by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hv) (by
    intro f hf w hwf hwX
    obtain ⟨hfF, hfP⟩ := Finset.mem_sdiff.mp hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwX
    rcases hwX with rfl | rfl
    · exact hfP (List.mem_toFinset.mpr (hall f hfF (Or.inl hwf)))
    · exact hfP (List.mem_toFinset.mpr (hall f hfF (Or.inr hwf))))
  rw [Finset.card_pair huv] at hb
  exact h.no_red hHF (IsDec.single hP) (by simp) (by simp; omega)

end MinCE

end LeanAportes.GallaiTwoDegenerate
