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

public import LeanAportes.GallaiMaxDegreeSix.KFiveAbsorb

@[expose] public section

/-! # K₅: relabeling the vertices -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma D5.of_nodup {a b c d e : V} (h : [a, b, c, d, e].Nodup) : D5 a b c d e := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10.1⟩

lemma mem_k5_iff {a b c d e : V} (h5 : D5 a b c d e) {f : Sym2 V} :
    f ∈ k5 a b c d e ↔ ∃ x ∈ [a, b, c, d, e], ∃ y ∈ [a, b, c, d, e], x ≠ y ∧ f = s(x, y) := by
  constructor
  · intro hf
    have := h5.uv; have := h5.ux; have := h5.uy; have := h5.uz; have := h5.vx; have := h5.vy; have := h5.vz
    have := h5.xy; have := h5.xz; have := h5.yz
    simp only [k5, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, by simp, _, by simp, by assumption, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩; exact k5_pairs hx hy hxy

lemma k5_perm {a b c d e a' b' c' d' e' : V} (h5 : D5 a b c d e)
    (hp : [a, b, c, d, e].Perm [a', b', c', d', e']) : D5 a' b' c' d' e' ∧ k5 a b c d e = k5 a' b' c' d' e' := by
  have h5' : D5 a' b' c' d' e' := D5.of_nodup (hp.nodup_iff.mp h5.nodup)
  refine ⟨h5', ?_⟩
  ext f; rw [mem_k5_iff h5, mem_k5_iff h5']
  simp only [hp.mem_iff]

lemma perm_three {l : List V} (h : l.length = 3) : ∃ c d e, l = [c, d, e] := by
  match l, h with
  | [c, d, e], _ => exact ⟨c, d, e, rfl⟩

lemma canon {a b c d e x y : V} (h5 : D5 a b c d e) (hx : x ∈ [a, b, c, d, e]) (hy : y ∈ [a, b, c, d, e])
    (hxy : x ≠ y) : ∃ c' d' e', [a, b, c, d, e].Perm [x, y, c', d', e'] := by
  set l := [a, b, c, d, e]
  have h1 := List.perm_cons_erase hx
  have hy' : y ∈ l.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
  have h2 := List.perm_cons_erase hy'
  have hlen : ((l.erase x).erase y).length = 3 := by
    rw [List.length_erase_of_mem hy', List.length_erase_of_mem hx]; simp [l]
  obtain ⟨c', d', e', he⟩ := perm_three hlen
  exact ⟨c', d', e', h1.trans (List.Perm.cons _ (he ▸ h2))⟩

lemma canon3 {c d e q : V} (hq : q ∈ [c, d, e]) : ∃ r t, [c, d, e].Perm [q, r, t] := by
  have h1 := List.perm_cons_erase hq
  have hlen : ([c, d, e].erase q).length = 2 := by rw [List.length_erase_of_mem hq]; simp
  match h : [c, d, e].erase q, hlen with
  | [r, t], _ => exact ⟨r, t, h ▸ h1⟩

lemma canon3' {c d e p q : V} (hp : p ∈ [c, d, e]) (hq : q ∈ [c, d, e]) (hpq : p ≠ q) :
    ∃ r, [c, d, e].Perm [p, q, r] := by
  obtain ⟨r, t, h⟩ := canon3 hp
  have hq' : q ∈ [r, t] := by
    have := h.mem_iff.mp hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    rcases this with h | h | h
    · exact absurd h.symm hpq
    · exact Or.inl h
    · exact Or.inr h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  · exact ⟨t, h⟩
  · exact ⟨r, h.trans (List.Perm.cons _ (List.Perm.swap _ _ _))⟩

end LeanAportes.GallaiTwoDegenerate
