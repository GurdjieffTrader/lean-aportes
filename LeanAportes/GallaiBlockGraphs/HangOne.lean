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

public import LeanAportes.GallaiBlockGraphs.Glue

@[expose] public section

/-! # Hanging one rooted piece on a vertex `w`

`D` decomposes the current edges `G`, with `e ≤ 2` path ends at `w`; `D'` decomposes the edges of a
piece on `n'` vertices meeting the rest only in `w`. The new decomposition costs at most `bnd`
more than `D`, counted as `2·(paths) − (new vertices)`. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

/-- The cost bound of hanging a piece with `n'` vertices, `d'` paths and `e'` ends at the root on a
vertex with `e` ends. -/
def bnd (e n' d' e' : ℕ) : ℤ :=
  if n' = 1 then 0 else if 2 * d' = n' ∧ 1 ≤ e' then (if e = 0 then 1 else -1)
  else (if e = 2 then -2 else 0)

/-- The three states of a rooted piece: `2d < n`; `2d ≤ n` with the root an end; `2d ≤ n + 1` with
the root an end twice. -/
def st (n d e : ℕ) : Prop := 2 * d + 1 ≤ n ∨ (2 * d ≤ n ∧ 1 ≤ e) ∨ (2 * d ≤ n + 1 ∧ 2 ≤ e)

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma ends_eq_zero_of_not_mem_vs {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) {v : V}
    (hv : v ∉ vs F) : ends D v = 0 := by
  by_contra h0
  obtain ⟨p, hp, hpv⟩ := ends_pos (Nat.pos_of_ne_zero h0)
  apply hv
  rcases hpv with hh | hl
  · exact h.vmem hp (List.mem_of_mem_head? hh)
  · exact h.vmem hp (List.mem_of_getLast? hl)

theorem glue_one {G E : Finset (Sym2 V)} {D D' : List (List V)} {w : V} (hD : IsDec G D)
    (hD' : IsDec E D') (hsep : ∀ v, v ∈ vs G → v ∈ vs E → v = w) (hwG : w ∈ vs G)
    (he : ends D w ≤ 2) {n' : ℕ} (hst : st n' D'.length (ends D' w))
    (htriv : n' = 1 → D' = []) (hnt : 2 ≤ n' → w ∈ vs E) (hn' : 1 ≤ n') :
    ∃ D'', IsDec (G ∪ E) D'' ∧
      (2 * D''.length : ℤ) - (n' - 1) ≤ 2 * D.length + bnd (ends D w) n' D'.length (ends D' w) ∧
      ∀ v, v ≠ w → ends D'' v = ends D v + ends D' v := by
  -- merging `m` pairs, with no cuts
  have go : ∀ m, m ≤ ends D w → m ≤ ends D' w → ∃ D'', IsDec (G ∪ E) D'' ∧
      D''.length + m = D.length + D'.length ∧ ∀ v, v ≠ w → ends D'' v = ends D v + ends D' v :=
    fun m h1 h2 => by
      obtain ⟨D'', h, hl, -, hv⟩ := glue m hD hD' hsep h1 h2
      exact ⟨D'', h, hl, hv⟩
  unfold bnd
  set e := ends D w with he_def
  set e' := ends D' w with he'_def
  set d' := D'.length
  unfold st at hst
  by_cases h1 : n' = 1
  · obtain ⟨D'', h, hl, hv⟩ := go 0 (Nat.zero_le _) (Nat.zero_le _)
    have : D'.length = 0 := by rw [htriv h1]; rfl
    refine ⟨D'', h, ?_, hv⟩
    rw [if_pos h1]; push_cast; omega
  rw [if_neg h1]
  by_cases hB : 2 * d' = n' ∧ 1 ≤ e'
  · rw [if_pos hB]
    by_cases he0 : e = 0
    · obtain ⟨D'', h, hl, hv⟩ := go 0 (Nat.zero_le _) (Nat.zero_le _)
      refine ⟨D'', h, ?_, hv⟩
      rw [if_pos he0]; push_cast; omega
    · obtain ⟨D'', h, hl, hv⟩ := go 1 (by omega) hB.2
      refine ⟨D'', h, ?_, hv⟩
      rw [if_neg he0]; push_cast; omega
  rw [if_neg hB]
  -- here the piece is `2d' < n'`, or `2d' ≤ n' + 1` with two ends at `w`
  have hAG : 2 * d' + 1 ≤ n' ∨ (2 * d' ≤ n' + 1 ∧ 2 ≤ e') := by omega
  by_cases he2 : e = 2
  · rw [if_pos he2]
    rcases (show 2 ≤ e' ∨ e' = 1 ∨ e' = 0 by omega) with hc | hc | hc
    · obtain ⟨D'', h, hl, hv⟩ := go 2 (by omega) hc
      exact ⟨D'', h, by push_cast; omega, hv⟩
    · obtain ⟨D'', h, hl, hv⟩ := go 1 (by omega) (by omega)
      exact ⟨D'', h, by push_cast; omega, hv⟩
    · -- cut the piece at its root first
      obtain ⟨D₂, h₂, hl₂, he₂, hv₂⟩ := split_at hD' (hnt (by omega)) hc
      obtain ⟨D'', h, hl, -, hv⟩ := glue 2 hD h₂ hsep (by omega) (by omega)
      refine ⟨D'', h, by push_cast; omega, fun v hv' => ?_⟩
      rw [hv v hv', hv₂ v hv']
  rw [if_neg he2]
  rcases hAG with hA | hG
  · obtain ⟨D'', h, hl, hv⟩ := go 0 (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨D'', h, by push_cast; omega, hv⟩
  · by_cases he0 : e = 0
    · -- cut the current decomposition at `w`
      obtain ⟨D₂, h₂, hl₂, he₂, hv₂⟩ := split_at hD hwG he0
      obtain ⟨D'', h, hl, -, hv⟩ := glue 2 h₂ hD' hsep (by omega) hG.2
      refine ⟨D'', h, by push_cast; omega, fun v hv' => ?_⟩
      rw [hv v hv', hv₂ v hv']
    · obtain ⟨D'', h, hl, hv⟩ := go 1 (by omega) (by omega)
      exact ⟨D'', h, by push_cast; omega, hv⟩

end LeanAportes.GallaiTwoDegenerate

end
