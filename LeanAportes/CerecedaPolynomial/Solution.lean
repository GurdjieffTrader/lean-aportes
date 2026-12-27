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

public import LeanAportes.CerecedaPolynomial.Recursion

@[expose] public section

/-! Bousquet and Heinrich: with `d + 2` colours, two proper colourings of a `d`-degenerate graph
on `n` vertices are joined by at most `16^d n^(d+1)` recolouring steps.

The definitions `SimpleGraph.neighborsWithin` and `SimpleGraph.IsDegenerate` are copied verbatim
from google-deepmind/formal-conjectures (commit b82b08faa),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degeneracy.lean, and `IsProper`,
`ReachableIn` and the statement `cereceda_conjecture.variants.polynomial` from commit a6808840b,
FormalConjectures/Wikipedia/CerecedaConjecture.lean, without the `@[category]` attribute.

* N. Bousquet and M. Heinrich, *A polynomial version of Cereceda's conjecture*,
  arXiv:1903.05619 (2019), Theorem 1 and Theorem 6. -/

open Finset

namespace SimpleGraph

open scoped Classical in
/-- The neighbours of `v` lying inside `s`. -/
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

/-- `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
every nonempty vertex set contains a vertex with at most `r` neighbours inside it. -/
def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

end SimpleGraph

namespace CerecedaConjecture

variable {V : Type*}

/-- `α` is a proper colouring of `G`. -/
def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

/-- The proper colourings `α` and `β` of `G` are joined by at most `m` recolouring steps: there
is a sequence of `m + 1` proper colourings from `α` to `β` in which consecutive colourings differ
at no more than one vertex. -/
def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

end CerecedaConjecture

namespace LeanAportes.CerecedaPolynomial

/-- A degeneracy ordering: each vertex has at most `d` neighbours after it. -/
theorem exists_order_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hG : G.IsDegenerate d) :
    ∀ m, ∀ S : Finset V, #S = m → ∃ σ : V → ℕ, Set.InjOn σ S ∧ ∀ v ∈ S, #(outN G σ S v) ≤ d := by
  intro m
  induction m with
  | zero =>
    intro S hS
    rw [card_eq_zero] at hS; subst hS
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ m ih =>
    intro S hS
    obtain ⟨w, hwS, hw⟩ := hG S (card_pos.1 (by omega))
    obtain ⟨σ', hinj, hσ'⟩ := ih (S.erase w) (by rw [card_erase_of_mem hwS]; omega)
    refine ⟨fun v => if v = w then 0 else σ' v + 1, ?_, ?_⟩
    · intro a ha b hb hab
      simp only at hab
      by_cases haw : a = w <;> by_cases hbw : b = w
      · rw [haw, hbw]
      · rw [ite_eq_left haw, ite_eq_right hbw] at hab; omega
      · rw [ite_eq_right haw, ite_eq_left hbw] at hab; omega
      · rw [ite_eq_right haw, ite_eq_right hbw] at hab
        exact hinj (mem_erase.2 ⟨haw, ha⟩) (mem_erase.2 ⟨hbw, hb⟩) (by omega)
    · intro v hv
      by_cases hvw : v = w
      · subst hvw
        refine (card_le_card fun u hu => ?_).trans hw
        obtain ⟨huS, hadj, -⟩ := mem_outN.1 hu
        simp only [SimpleGraph.neighborsWithin, mem_filter]
        exact ⟨huS, hadj⟩
      · refine (card_le_card fun u hu => ?_).trans (hσ' v (mem_erase.2 ⟨hvw, hv⟩))
        obtain ⟨huS, hadj, hlt⟩ := mem_outN.1 hu
        simp only [ite_eq_right hvw] at hlt
        have huw : u ≠ w := by rintro rfl; simp at hlt
        simp only [ite_eq_right huw] at hlt
        exact mem_outN.2 ⟨mem_erase.2 ⟨huw, huS⟩, hadj, by omega⟩

/-- A recolouring sequence of length at most `m` as an explicit sequence of `m + 1` colourings. -/
theorem Reach.toSeq {V : Type*} {G : SimpleGraph V} {U : Finset V} {L : V → Finset ℕ} {m : ℕ}
    {α β : V → ℕ} (h : Reach G U L m α β) :
    ∃ f : Fin (m + 1) → V → ℕ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, Valid G U L (f i)) ∧
      ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v := by
  induction h with
  | refl m α hα => exact ⟨fun _ => α, rfl, rfl, fun _ => hα, fun _ u _ hu => absurd rfl hu⟩
  | step m α β γ hα hs _ ih =>
    obtain ⟨f, hf0, hfl, hfv, hfd⟩ := ih
    obtain ⟨x, -, hx⟩ := hs
    refine ⟨(Fin.cons α f : Fin (m + 1 + 1) → V → ℕ), by simp, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hfl]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hα
      · simpa using hfv j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro u v hu hv
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one] at hu hv
        have h1 : ∀ w, α w ≠ (Fin.cons α f : Fin (m + 1 + 1) → V → ℕ) 1 w → w = x := by
          intro w hw
          by_contra hwx
          apply hw
          rw [← Fin.succ_zero_eq_one, Fin.cons_succ, hf0]
          exact hx w hwx
        rw [h1 u hu, h1 v hv]
      · intro u v hu hv
        simp only [← Fin.succ_castSucc, Fin.cons_succ] at hu hv
        exact hfd j u v hu hv

end LeanAportes.CerecedaPolynomial

namespace CerecedaConjecture

open LeanAportes.CerecedaPolynomial

/--
Bousquet and Heinrich [BH19] proved a polynomial bound: $O(n^{d+1})$ recolouring steps suffice.
-/
theorem cereceda_conjecture.variants.polynomial :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ (d + 1)) := by
  intro d
  refine ⟨16 ^ d, fun n G hG α β hα hβ => ?_⟩
  classical
  obtain ⟨σ, hinj, hdeg⟩ := exists_order_aux G hG n univ (card_fin n)
  have hσ : Function.Injective σ := fun a b h => hinj (by simp) (by simp) h
  let L : Fin n → Finset ℕ := fun _ => range (d + 2)
  have hF : Feas G σ univ L := fun v hv => by
    have := hdeg v hv
    simp only [L, card_range]; omega
  have hval : ∀ γ : Fin n → Fin (d + 2), IsProper G γ → Valid G univ L (fun v => (γ v : ℕ)) :=
    fun γ hγ => ⟨fun v _ => mem_range.2 (γ v).isLt,
      fun u _ v _ huv h => hγ u v huv (Fin.ext h)⟩
  have key := main hσ n (d + 2) univ L (range (d + 2)) (by simp) hF (fun _ _ => subset_rfl)
    (by simp) _ _ (hval α hα) (hval β hβ) (fun w hw => absurd (mem_univ w) hw)
  have hm : n * (16 * n) ^ (d + 2 - 2) = 16 ^ d * n ^ (d + 1) := by
    rw [Nat.add_sub_cancel, mul_pow, pow_succ]; ring
  rw [hm] at key
  obtain ⟨f, hf0, hfl, hfv, hfd⟩ := key.toSeq
  have hlt : ∀ i v, f i v < d + 2 := fun i v => mem_range.1 ((hfv i).1 v (mem_univ v))
  refine ⟨fun i v => ⟨f i v, hlt i v⟩, ?_, ?_, ?_, ?_⟩
  · funext v; exact Fin.ext (congrFun hf0 v)
  · funext v; exact Fin.ext (congrFun hfl v)
  · intro i u v huv h
    exact (hfv i).2 u (mem_univ u) v (mem_univ v) huv (congrArg Fin.val h)
  · intro i u v hu hv
    exact hfd i u v (fun h => hu (Fin.ext h)) (fun h => hv (Fin.ext h))

end CerecedaConjecture

