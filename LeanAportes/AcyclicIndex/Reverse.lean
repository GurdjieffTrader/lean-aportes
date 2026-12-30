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

public import LeanAportes.AcyclicIndex.Record

@[expose] public section

/-! A step can be undone: the record and the new colouring determine the old colouring and the input.
Also the records are short and the number of uncoloured edges grows at most as the records allow. -/

namespace AcyclicIndex

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma mem_drop_two {α : Type*} {l : List α} {x : α} (h : x ∈ l.drop 2) :
    ∃ j, ∃ hj : j < l.length, 2 ≤ j ∧ l[j] = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  rw [List.getElem_drop]
  exact ⟨2 + i, by simp at hi; omega, by omega, rfl⟩

lemma not_mem_drop_two {α : Type*} {l : List α} (hl : l.Nodup) {k : ℕ} (hk : k < 2)
    (hkl : k < l.length) : l[k] ∉ l.drop 2 := by
  intro h
  obtain ⟨j, hj, h2, hjk⟩ := mem_drop_two h
  have := (hl.getElem_inj_iff).1 hjk
  omega

omit [DecidableRel G.Adj] in
/-- If both colourings agree after colouring `e`, the inputs and the colourings agree. -/
lemma recover {K R : ℕ} {Φ Ψ : PCol K V} {e : Sym2 V} {u v : V} {f f' : Fin R} {c c' : Fin K}
    (hev : s(u, v) = e) (h1 : Φ e = none) (h2 : Ψ e = none)
    (hpc : pickCol (allowed Φ u v) f = some c) (hpc' : pickCol (allowed Ψ u v) f' = some c')
    (h : Function.update Φ s(u, v) (some c) = Function.update Ψ s(u, v) (some c')) :
    Φ = Ψ ∧ f = f' := by
  have hΦΨ : Φ = Ψ := by
    funext e'
    by_cases he : e' = s(u, v)
    · rw [he, hev, h1, h2]
    · have := congrFun h e'
      rwa [Function.update_of_ne he, Function.update_of_ne he] at this
  have hcc : c = c' := by
    have := congrFun h s(u, v)
    simpa using this
  subst hΦΨ hcc
  exact ⟨rfl, pickCol_inj _ f f' c hpc hpc'⟩

lemma walk_eq_of_record {u v : V} (q q' : G.Walk v u) (hq : q.length ≠ 0) (hq' : q'.length ≠ 0)
    (h : encL G v q.support.tail.dropLast = encL G v q'.support.tail.dropLast) : q = q' := by
  have := congrArg (decL G v) h
  rw [decL_encL G v _ (chain_tail q hq), decL_encL G v _ (chain_tail q' hq')] at this
  apply Walk.ext_support
  rw [support_split q hq, support_split q' hq', this]

/-- The step can be undone. -/
theorem step_inj {K R : ℕ} {Φ Ψ : PCol K V} (hΦ : Good G Φ) (hΨ : Good G Ψ) (hK : 0 < K)
    (hR : R + 2 * (G.maxDegree - 1) ≤ K) (hX : unc G Φ = unc G Ψ) (hne : unc G Φ ≠ ∅)
    {f f' : Fin R} (h : step G Φ f = step G Ψ f') : Φ = Ψ ∧ f = f' := by
  classical
  obtain ⟨e, hp⟩ : ∃ e, pick (unc G Φ) = some e :=
    Option.ne_none_iff_exists'.1 (fun h' => hne (pick_eq_none.1 h'))
  have hp' : pick (unc G Ψ) = some e := hX ▸ hp
  obtain ⟨huv, hev, hn1, c, hc, hcol, hpc⟩ := step_setup hΦ hK hR hp f
  obtain ⟨-, -, hn2, c', hc', hcol', hpc'⟩ := step_setup hΨ hK hR hp' f'
  rw [step_some hp, step_some hp', stepAt, stepAt] at h
  by_cases hq : ∃ q : G.Walk (ends e).2 (ends e).1, Conflict G (coloured Φ e f) (ends e).1 (ends e).2 q
  · by_cases hq' : ∃ q : G.Walk (ends e).2 (ends e).1,
        Conflict G (coloured Ψ e f') (ends e).1 (ends e).2 q
    · rw [dif_pos hq, dif_pos hq'] at h
      have hqc := hq.choose_spec
      have hqc' := hq'.choose_spec
      obtain ⟨q, hqd⟩ : ∃ q, hq.choose = q := ⟨_, rfl⟩
      obtain ⟨q', hqd'⟩ : ∃ q, hq'.choose = q := ⟨_, rfl⟩
      rw [hqd] at hqc h
      rw [hqd'] at hqc' h
      rw [hcol] at hqc
      rw [hcol'] at hqc'
      have F := conflict_facts hΦ huv (by rw [hev]; exact hn1) hc _ hqc
      have F' := conflict_facts hΨ huv (by rw [hev]; exact hn2) hc' _ hqc'
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hqq := walk_eq_of_record q q' (by have := F.five_le; omega)
        (by have := F'.five_le; omega) h2
      subst hqq
      rw [hcol, hcol'] at h1
      set A := Function.update Φ s((ends e).1, (ends e).2) (some c)
      set B := Function.update Ψ s((ends e).1, (ends e).2) (some c')
      have hnd : q.edges.Nodup := hqc.1.isTrail.edges_nodup
      have hlen : 5 ≤ q.edges.length := by simpa using F.five_le
      have off : ∀ x, x ∉ e :: q.edges.drop 2 → A x = B x := by
        intro x hx
        have := congrFun h1 x
        simpa [uncolour, hx] using this
      have hx0 : q.edges[0] ∉ e :: q.edges.drop 2 := by
        rw [List.mem_cons, not_or]
        refine ⟨?_, not_mem_drop_two hnd (by omega) _⟩
        intro h'; apply hqc.2.1; rw [hev]
        have hm := List.getElem_mem (l := q.edges) (show 0 < q.edges.length by omega)
        rw [h'] at hm; exact hm
      have hx1 : q.edges[1] ∉ e :: q.edges.drop 2 := by
        rw [List.mem_cons, not_or]
        refine ⟨?_, not_mem_drop_two hnd (by omega) _⟩
        intro h'; apply hqc.2.1; rw [hev]
        have hm := List.getElem_mem (l := q.edges) (show 1 < q.edges.length by omega)
        rw [h'] at hm; exact hm
      have hAB : A = B := by
        funext x
        by_cases hx : x ∈ e :: q.edges.drop 2
        · rcases List.mem_cons.1 hx with hxe | hx
          · rw [hxe]
            have e1 := off _ hx1
            rw [F.colour, F'.colour] at e1
            have eA : A e = some c := by
              show Function.update Φ s((ends e).1, (ends e).2) (some c) e = some c
              rw [hev, Function.update_self]
            have eB : B e = some c' := by
              show Function.update Ψ s((ends e).1, (ends e).2) (some c') e = some c'
              rw [hev, Function.update_self]
            rw [eA, eB]; exact e1
          · obtain ⟨j, hj, -, rfl⟩ := mem_drop_two hx
            rw [F.alt j hj, F'.alt j hj, off _ hx0, off _ hx1]
        · exact off x hx
      exact recover hev hn1 hn2 hpc hpc' hAB
    · rw [dif_pos hq, dif_neg hq'] at h
      exact absurd (congrArg Prod.snd h) (by simp)
  · by_cases hq' : ∃ q : G.Walk (ends e).2 (ends e).1,
        Conflict G (coloured Ψ e f') (ends e).1 (ends e).2 q
    · rw [dif_neg hq, dif_pos hq'] at h
      exact absurd (congrArg Prod.snd h) (by simp)
    · rw [dif_neg hq, dif_neg hq'] at h
      simp only [Prod.mk.injEq, and_true] at h
      rw [hcol, hcol'] at h
      exact recover hev hn1 hn2 hpc hpc' h

end AcyclicIndex
