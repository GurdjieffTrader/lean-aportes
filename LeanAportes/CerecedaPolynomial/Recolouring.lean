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

public import Mathlib

@[expose] public section

/-! Recolouring sequences of list colourings of a vertex set `U`, with the other vertices frozen
(Remark 1 of Bousquet and Heinrich), and recolouring a set of vertices one at a time. -/

open Finset

namespace LeanAportes.CerecedaPolynomial

variable {V : Type*}

/-- `α` is a proper list colouring of the vertex set `U`. -/
def Valid (G : SimpleGraph V) (U : Finset V) (L : V → Finset ℕ) (α : V → ℕ) : Prop :=
  (∀ v ∈ U, α v ∈ L v) ∧ ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → α u ≠ α v

/-- `α` and `β` differ at most at one vertex, which lies in `U`. -/
def OneStep (U : Finset V) (α β : V → ℕ) : Prop := ∃ v ∈ U, ∀ w, w ≠ v → α w = β w

/-- `α` reaches `β` by at most `m` recolourings of single vertices of `U`, through proper list
colourings of `U`. -/
inductive Reach (G : SimpleGraph V) (U : Finset V) (L : V → Finset ℕ) :
    ℕ → (V → ℕ) → (V → ℕ) → Prop
  | refl (m : ℕ) (α : V → ℕ) : Valid G U L α → Reach G U L m α α
  | step (m : ℕ) (α β γ : V → ℕ) : Valid G U L α → OneStep U α β → Reach G U L m β γ →
      Reach G U L (m + 1) α γ

variable {G : SimpleGraph V} {U : Finset V} {L : V → Finset ℕ}

theorem OneStep.symm {α β : V → ℕ} (h : OneStep U α β) : OneStep U β α := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, fun w hw => (h w hw).symm⟩

namespace Reach

theorem valid_left {m : ℕ} {α β : V → ℕ} (h : Reach G U L m α β) : Valid G U L α := by
  cases h with
  | refl _ _ h => exact h
  | step _ _ _ _ h _ _ => exact h

theorem valid_right {m : ℕ} {α β : V → ℕ} (h : Reach G U L m α β) : Valid G U L β := by
  induction h with
  | refl _ _ h => exact h
  | step _ _ _ _ _ _ _ ih => exact ih

theorem agree {m : ℕ} {α β : V → ℕ} (h : Reach G U L m α β) : ∀ w ∉ U, α w = β w := by
  induction h with
  | refl => exact fun _ _ => rfl
  | step _ α β γ _ hs _ ih =>
    intro w hw
    obtain ⟨v, hv, hs⟩ := hs
    rw [hs w (fun h => hw (h ▸ hv)), ih w hw]

theorem mono {m m' : ℕ} {α β : V → ℕ} (h : Reach G U L m α β) (hm : m ≤ m') :
    Reach G U L m' α β := by
  induction h generalizing m' with
  | refl _ α h => exact refl _ _ h
  | step m α β γ hα hs _ ih =>
    obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    exact step _ _ _ _ hα hs (ih (by omega))

theorem trans {m₁ m₂ : ℕ} {α β γ : V → ℕ} (h₁ : Reach G U L m₁ α β) (h₂ : Reach G U L m₂ β γ) :
    Reach G U L (m₁ + m₂) α γ := by
  induction h₁ with
  | refl m α _ => exact h₂.mono (by omega)
  | step m α β δ hα hs _ ih =>
    have := step _ _ _ _ hα hs (ih h₂)
    rwa [show m + 1 + m₂ = m + m₂ + 1 by omega]

theorem single {α β : V → ℕ} (hα : Valid G U L α) (hβ : Valid G U L β) (hs : OneStep U α β) :
    Reach G U L 1 α β :=
  step _ _ _ _ hα hs (refl _ _ hβ)

theorem symm {m : ℕ} {α β : V → ℕ} (h : Reach G U L m α β) : Reach G U L m β α := by
  induction h with
  | refl m α h => exact refl _ _ h
  | step m α β γ hα hs hr ih =>
    have := ih.trans (single hr.valid_left hα hs.symm)
    exact this

end Reach

/-- A proper list colouring of a part `W ⊆ U`, with the rest of `U` frozen at `α₀`, is a proper
list colouring of `U` when the lists of `W` avoid the frozen colours. -/
theorem valid_of_sub {W : Finset V} {LW : V → Finset ℕ} {α₀ γ : V → ℕ}
    (hL : ∀ v ∈ W, LW v ⊆ L v) (hfr : ∀ v ∈ W, ∀ u ∈ U, u ∉ W → G.Adj v u → α₀ u ∉ LW v)
    (h0 : Valid G U L α₀) (hγ : Valid G W LW γ) (hag : ∀ w ∉ W, γ w = α₀ w) :
    Valid G U L γ := by
  refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · by_cases hvW : v ∈ W
    · exact hL v hvW (hγ.1 v hvW)
    · rw [hag v hvW]; exact h0.1 v hv
  · by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
    · exact hγ.2 u huW v hvW huv
    · rw [hag v hvW]
      intro he
      exact hfr u huW v hv hvW huv (he ▸ hγ.1 u huW)
    · rw [hag u huW]
      intro he
      exact hfr v hvW u hu huW huv.symm (he.symm ▸ hγ.1 v hvW)
    · rw [hag u huW, hag v hvW]; exact h0.2 u hu v hv huv

/-- **Remark 1** of Bousquet and Heinrich: a recolouring sequence of a part, with the rest frozen,
is a recolouring sequence of the whole. -/
theorem Reach.lift {W : Finset V} {LW : V → Finset ℕ} {α₀ : V → ℕ} (hWU : W ⊆ U)
    (hL : ∀ v ∈ W, LW v ⊆ L v) (hfr : ∀ v ∈ W, ∀ u ∈ U, u ∉ W → G.Adj v u → α₀ u ∉ LW v)
    (h0 : Valid G U L α₀) {m : ℕ} {α β : V → ℕ} (h : Reach G W LW m α β)
    (hag : ∀ w ∉ W, α w = α₀ w) : Reach G U L m α β := by
  induction h with
  | refl m α hα => exact Reach.refl _ _ (valid_of_sub hL hfr h0 hα hag)
  | step m α β γ hα hs _ ih =>
    refine Reach.step _ _ _ _ (valid_of_sub hL hfr h0 hα hag) ?_ (ih ?_)
    · obtain ⟨v, hv, hs'⟩ := hs
      exact ⟨v, hWU hv, hs'⟩
    · intro w hw
      obtain ⟨v, hv, hs'⟩ := hs
      rw [← hs' w (fun h => hw (h ▸ hv)), hag w hw]

/-- Recolouring the vertices of `X ⊆ U` one at a time, when every intermediate mixture is proper. -/
theorem Reach.batch [DecidableEq V] {X : Finset V} (hXU : X ⊆ U) {α τ : V → ℕ} (hag : ∀ w ∉ X, α w = τ w)
    (hmix : ∀ Y ⊆ X, Valid G U L (fun w => if w ∈ Y then τ w else α w)) :
    Reach G U L #X α τ := by
  induction X using Finset.induction_on generalizing α with
  | empty =>
    have : α = τ := funext fun w => hag w (by simp)
    subst this
    simpa using Reach.refl (G := G) (U := U) (L := L) 0 α (by simpa using hmix ∅ (by simp))
  | @insert x X hx ih =>
    let α₁ : V → ℕ := fun w => if w ∈ ({x} : Finset V) then τ w else α w
    have h1 : Reach G U L 1 α α₁ := by
      refine Reach.single (by simpa using hmix ∅ (by simp)) (hmix {x} (by simp)) ?_
      refine ⟨x, hXU (mem_insert_self x X), fun w hw => ?_⟩
      simp [α₁, hw]
    have h2 : Reach G U L #X α₁ τ := by
      refine ih ((subset_insert x X).trans hXU) (fun w hw => ?_) (fun Y hY => ?_)
      · by_cases hwx : w = x
        · subst hwx; simp [α₁]
        · simp only [α₁, mem_singleton, hwx, ite_false]
          exact hag w (by simp [hwx, hw])
      · have := hmix (insert x Y) (insert_subset_insert x hY)
        convert this using 2 with w
        by_cases hwx : w = x
        · subst hwx; simp [α₁]
        · simp [α₁, hwx]
    have := h1.trans h2
    rwa [card_insert_of_notMem hx, add_comm]

end LeanAportes.CerecedaPolynomial
