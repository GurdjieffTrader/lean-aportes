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

public import LeanAportes.AcyclicIndex.Bounds

@[expose] public section

/-! The algorithm run for `t` steps from the empty colouring, its invariants, and the fact that the
records and the final colouring determine the input when no full colouring is ever reached. -/

namespace AcyclicIndex

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The colouring and the records after `t` steps. -/
noncomputable def run (K : ℕ) {R : ℕ} : (t : ℕ) → (Fin t → Fin R) → PCol K V × (Fin t → Option (List ℕ))
  | 0, _ => (fun _ => none, fun i => i.elim0)
  | t + 1, F =>
    ((step G (run K t (Fin.init F)).1 (F (Fin.last t))).1,
      Fin.snoc (α := fun _ => Option (List ℕ)) (run K t (Fin.init F)).2
        (step G (run K t (Fin.init F)).1 (F (Fin.last t))).2)

/-- The uncoloured edges, computed from the records. -/
noncomputable def Xrun : (t : ℕ) → (Fin t → Option (List ℕ)) → Finset (Sym2 V)
  | 0, _ => G.edgeFinset
  | t + 1, r => nextX G (Xrun t (Fin.init r)) (r (Fin.last t))

/-- A valid record. -/
def Valid (l : List ℕ) : Prop :=
  Even l.length ∧ 4 ≤ l.length ∧ l.length ≤ Fintype.card V ∧ ∀ i ∈ l, i < G.maxDegree

variable {G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma good_empty {K : ℕ} : Good G (fun _ => none : PCol K V) := by
  refine ⟨fun e h => absurd rfl h, fun x y z γ _ h => absurd h (by simp), fun a b => ?_⟩
  have : biGraph G (fun _ => none : PCol K V) a b = ⊥ := by
    ext x y; simp [biGraph]
  rw [this]; exact isAcyclic_bot

lemma unc_empty {K : ℕ} : unc G (fun _ => none : PCol K V) = G.edgeFinset := by
  simp [unc]

/-- The invariants of the run. -/
theorem run_spec {K R : ℕ} (hK : 0 < K) (hR : R + 2 * (G.maxDegree - 1) ≤ K) :
    ∀ (t : ℕ) (F : Fin t → Fin R),
      Good G (run G K t F).1 ∧ unc G (run G K t F).1 = Xrun G t (run G K t F).2 ∧
      (∑ i, rlen ((run G K t F).2 i)) + G.edgeFinset.card ≤ (unc G (run G K t F).1).card + t ∧
      ∀ i l, (run G K t F).2 i = some l → Valid G l
  | 0, F => by
    refine ⟨good_empty, ?_, ?_, fun i => i.elim0⟩
    · simp only [run, Xrun]; exact unc_empty
    · simp only [run, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
      rw [unc_empty]
  | t + 1, F => by
    obtain ⟨hg, hu, hs, hv⟩ := run_spec hK hR t (Fin.init F)
    set p := run G K t (Fin.init F) with hpdef
    have e1 : (run G K (t + 1) F).1 = (step G p.1 (F (Fin.last t))).1 := by simp only [run, p]
    have e2 : (run G K (t + 1) F).2 =
        Fin.snoc (α := fun _ => Option (List ℕ)) p.2 (step G p.1 (F (Fin.last t))).2 := by
      simp only [run, p]
    rw [e1, e2]
    refine ⟨good_step hg hK hR _, ?_, ?_, ?_⟩
    · rw [unc_step hg hK hR, hu]
      simp only [Xrun, Fin.init_snoc, Fin.snoc_last]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have := card_step hg hK hR (F (Fin.last t))
      omega
    · intro i l hl
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hl
        exact record_ok hg hK hR _ hl
      | cast j =>
        rw [Fin.snoc_castSucc] at hl
        exact hv j l hl

/-- If no full colouring satisfies the invariant, the run is injective. -/
theorem run_inj {K R : ℕ} (hK : 0 < K) (hR : R + 2 * (G.maxDegree - 1) ≤ K)
    (Hfull : ∀ Φ : PCol K V, Good G Φ → unc G Φ ≠ ∅) :
    ∀ t, Function.Injective (run G K (R := R) t)
  | 0 => fun F F' _ => funext fun i => i.elim0
  | t + 1 => by
    intro F F' h
    have IH := run_inj hK hR Hfull t
    obtain ⟨hg, hu, -, -⟩ := run_spec hK hR t (Fin.init F)
    obtain ⟨hg', hu', -, -⟩ := run_spec hK hR t (Fin.init F')
    have h1 := congrArg Prod.fst h
    simp only [run] at h1
    have h2 := congrArg Prod.snd h
    simp only [run] at h2
    have h3 := congrArg Fin.init h2
    have h4 := congrFun h2 (Fin.last t)
    rw [Fin.init_snoc, Fin.init_snoc] at h3
    rw [Fin.snoc_last, Fin.snoc_last] at h4
    have hX : unc G (run G K t (Fin.init F)).1 = unc G (run G K t (Fin.init F')).1 := by
      rw [hu, hu', h3]
    obtain ⟨hΦ, hf⟩ := step_inj hg hg' hK hR hX (Hfull _ hg) (Prod.ext h1 h4)
    have hinit : Fin.init F = Fin.init F' := IH (Prod.ext hΦ h3)
    rw [← Fin.snoc_init_self F, ← Fin.snoc_init_self F', hinit, hf]

end AcyclicIndex
