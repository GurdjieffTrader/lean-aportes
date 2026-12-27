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

public import LeanAportes.CerecedaManyColours.Blocks

@[expose] public section

/-! Bousquet and Heinrich: with `ℓ ≥ (3d + 3)/2` colours, two proper colourings of a
`d`-degenerate graph on `n` vertices are joined by at most `40 n^2` recolouring steps. With
`a = ℓ - d - 1` colours of slack there are at most `3a` colours unless `ℓ ≥ 3n`, so one level of
the recursion of Bousquet and Heinrich suffices; with `ℓ ≥ 3n` there are `n` colours that neither
colouring uses, and `2n` steps suffice.

The definitions `SimpleGraph.neighborsWithin` and `SimpleGraph.IsDegenerate` are copied verbatim
from google-deepmind/formal-conjectures (commit b82b08faa),
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degeneracy.lean, and `IsProper`,
`ReachableIn` and the statement `cereceda_conjecture.variants.many_colours` from commit a6808840b,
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

namespace LeanAportes.CerecedaManyColours

open LeanAportes.CerecedaPolynomial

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
theorem reach_toSeq {V : Type*} {G : SimpleGraph V} {U : Finset V} {L : V → Finset ℕ} {m : ℕ}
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


/-- With `#U` colours common to all lists and used by neither `α` nor `β`, two colourings are
joined in `2 #U` steps: first every vertex takes its own new colour, then its colour in `β`. -/
theorem reach_fresh {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {L : V → Finset ℕ} {F : Finset ℕ} (hFL : ∀ v ∈ U, F ⊆ L v) (hFU : #U ≤ #F) {α β : V → ℕ}
    (hα : Valid G U L α) (hβ : Valid G U L β) (hαF : ∀ v ∈ U, α v ∉ F) (hβF : ∀ v ∈ U, β v ∉ F)
    (hag : ∀ w ∉ U, α w = β w) : Reach G U L (2 * #U) α β := by
  have hinj : ∀ X : Finset V, #X ≤ #F → ∃ ρ : V → ℕ, (∀ v ∈ X, ρ v ∈ F) ∧ Set.InjOn ρ X := by
    intro X
    induction X using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, by simp, by simp⟩
    | @insert x X hx ih =>
      intro hX
      rw [card_insert_of_notMem hx] at hX
      obtain ⟨ρ, hρF, hρinj⟩ := ih (by omega)
      have : (F \ X.image ρ).Nonempty := by
        rw [← card_pos]
        have := le_card_sdiff (X.image ρ) F
        have := card_image_le (s := X) (f := ρ)
        omega
      obtain ⟨y, hy⟩ := this
      obtain ⟨hyF, hyX⟩ := mem_sdiff.1 hy
      refine ⟨Function.update ρ x y, fun v hv => ?_, fun u hu w hw huw => ?_⟩
      · rcases mem_insert.1 hv with rfl | hvX
        · simpa using hyF
        · rw [Function.update_of_ne (by rintro rfl; exact hx hvX)]; exact hρF v hvX
      · simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hu hw
        rcases hu with rfl | hu <;> rcases hw with rfl | hw
        · rfl
        · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hx hw)] at huw
          exact absurd (mem_image.2 ⟨w, hw, huw.symm⟩) hyX
        · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hx hu)] at huw
          exact absurd (mem_image.2 ⟨u, hu, huw⟩) hyX
        · rw [Function.update_of_ne (by rintro rfl; exact hx hu),
            Function.update_of_ne (by rintro rfl; exact hx hw)] at huw
          exact hρinj hu hw huw
  obtain ⟨ρ, hρF, hρinj⟩ := hinj U hFU
  let ρ' : V → ℕ := fun w => if w ∈ U then ρ w else α w
  have hρ'F : ∀ v ∈ U, ρ' v ∈ F := fun v hv => by simp only [ρ', hv, ite_true]; exact hρF v hv
  have hρ'inj : ∀ u ∈ U, ∀ w ∈ U, G.Adj u w → ρ' u ≠ ρ' w := by
    intro u hu w hw huw e
    simp only [ρ', hu, hw, ite_true] at e
    exact huw.ne (hρinj hu hw e)
  have mix : ∀ γ : V → ℕ, Valid G U L γ → (∀ v ∈ U, γ v ∉ F) → ∀ Y ⊆ U,
      Valid G U L (fun w => if w ∈ Y then ρ' w else γ w) ∧
      Valid G U L (fun w => if w ∈ Y then γ w else ρ' w) := by
    intro γ hγ hγF Y _
    have hl : ∀ v ∈ U, ρ' v ∈ L v := fun v hv => hFL v hv (hρ'F v hv)
    have hpr : ∀ u ∈ U, ∀ w ∈ U, ρ' u ≠ γ w := fun u hu w hw e => hγF w hw (e ▸ hρ'F u hu)
    refine ⟨⟨fun v hv => ?_, fun u hu w hw huw => ?_⟩, ⟨fun v hv => ?_, fun u hu w hw huw => ?_⟩⟩
    · show (if v ∈ Y then ρ' v else γ v) ∈ L v
      split_ifs; exacts [hl v hv, hγ.1 v hv]
    · show (if u ∈ Y then ρ' u else γ u) ≠ (if w ∈ Y then ρ' w else γ w)
      split_ifs
      exacts [hρ'inj u hu w hw huw, hpr u hu w hw, fun e => hpr w hw u hu e.symm,
        hγ.2 u hu w hw huw]
    · show (if v ∈ Y then γ v else ρ' v) ∈ L v
      split_ifs; exacts [hγ.1 v hv, hl v hv]
    · show (if u ∈ Y then γ u else ρ' u) ≠ (if w ∈ Y then γ w else ρ' w)
      split_ifs
      exacts [hγ.2 u hu w hw huw, fun e => hpr w hw u hu e.symm, hpr u hu w hw,
        hρ'inj u hu w hw huw]
  have h1 : Reach G U L #U α ρ' :=
    Reach.batch subset_rfl (fun w hw => by simp [ρ', hw]) fun Y hY => (mix α hα hαF Y hY).1
  have h2 : Reach G U L #U ρ' β :=
    Reach.batch subset_rfl (fun w hw => by simp only [ρ', hw, ite_false]; exact hag w hw)
      fun Y hY => (mix β hβ hβF Y hY).2
  have := h1.trans h2
  rwa [two_mul]

end LeanAportes.CerecedaManyColours

namespace CerecedaConjecture

open LeanAportes.CerecedaPolynomial LeanAportes.CerecedaManyColours

/--
Bousquet and Heinrich [BH19, Theorem 1] proved that $O(n^2)$ recolouring steps suffice when the
number $\ell$ of colours is at least $(3d+3)/2$. The constant is uniform: it depends on neither
$d$ nor $\ell$.
-/
theorem cereceda_conjecture.variants.many_colours :
    ∃ C : ℕ, ∀ d ℓ : ℕ, 3 * d + 3 ≤ 2 * ℓ → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsDegenerate d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) := by
  refine ⟨40, fun d ℓ hdℓ n G hG α β hα hβ => ?_⟩
  classical
  obtain ⟨σ, hinj, hdeg⟩ := exists_order_aux G hG n univ (card_fin n)
  have hσ : Function.Injective σ := fun a b h => hinj (by simp) (by simp) h
  let L : Fin n → Finset ℕ := fun _ => range ℓ
  have hval : ∀ γ : Fin n → Fin ℓ, IsProper G γ → Valid G univ L (fun v => (γ v : ℕ)) :=
    fun γ hγ => ⟨fun v _ => mem_range.2 (γ v).isLt,
      fun u _ v _ huv h => hγ u v huv (Fin.ext h)⟩
  have hag : ∀ w ∉ (univ : Finset (Fin n)), (α w : ℕ) = β w := fun w hw => absurd (mem_univ w) hw
  have key : Reach G univ L (40 * n ^ 2) (fun v => (α v : ℕ)) (fun v => (β v : ℕ)) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : (fun v : Fin 0 => (α v : ℕ)) = fun v => (β v : ℕ) := funext fun v => v.elim0
      rw [this]; exact Reach.refl _ _ (hval β hβ)
    by_cases hbig : 3 * n ≤ ℓ
    · let F := range ℓ \ (univ.image (fun v => (α v : ℕ)) ∪ univ.image (fun v => (β v : ℕ)))
      have hFcard : n ≤ #F := by
        show n ≤ #(range ℓ \ (univ.image (fun v => (α v : ℕ)) ∪ univ.image (fun v => (β v : ℕ))))
        have h1 := le_card_sdiff (univ.image (fun v => (α v : ℕ)) ∪
          univ.image (fun v => (β v : ℕ))) (range ℓ)
        have h2 := card_union_le (univ.image (fun v => (α v : ℕ)))
          (univ.image (fun v => (β v : ℕ)))
        have h3 := card_image_le (s := (univ : Finset (Fin n))) (f := fun v => (α v : ℕ))
        have h4 := card_image_le (s := (univ : Finset (Fin n))) (f := fun v => (β v : ℕ))
        simp only [card_range, card_univ, Fintype.card_fin] at h1 h3 h4
        omega
      have hR := reach_fresh (F := F) (fun v _ => sdiff_subset) (by simpa using hFcard)
        (hval α hα) (hval β hβ)
        (fun v _ h => (mem_sdiff.1 h).2 (mem_union_left _ (mem_image_of_mem _ (mem_univ v))))
        (fun v _ h => (mem_sdiff.1 h).2 (mem_union_right _ (mem_image_of_mem _ (mem_univ v))))
        hag
      refine hR.mono ?_
      simp only [card_univ, Fintype.card_fin]
      nlinarith
    · push Not at hbig
      set a := ℓ - d - 1 with ha
      have ha1 : 1 ≤ a := by omega
      have hF : FeasA G σ a univ L := fun v hv => by
        have := hdeg v hv
        simp only [L, card_range]; omega
      have hR := lemma10 hσ ha1 hF (K := range ℓ) (fun _ _ => subset_rfl) (by simp; omega)
        (hval α hα) (hval β hβ) hag
      refine hR.mono ?_
      simp only [card_univ, Fintype.card_fin]
      have e1 : n / a * a ≤ n := Nat.div_mul_le_self n a
      have e2 : n / a ≤ n := Nat.div_le_self n a
      have e3 : a ≤ 3 * n := by omega
      have e4 : n / a * ((4 * a + 2) * n) = 4 * (n / a * a) * n + 2 * (n / a) * n := by ring
      have e5 : 4 * (n / a * a) * n ≤ 4 * n * n := by
        have := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 e1); linarith
      have e6 : 2 * (n / a) * n ≤ 2 * n * n := by
        have := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 e2); linarith
      have e7 : a * n ≤ 3 * n * n := Nat.mul_le_mul_right n e3
      have e8 : n ≤ n * n := Nat.le_mul_of_pos_left n hn
      rw [e4]
      nlinarith
  obtain ⟨f, hf0, hfl, hfv, hfd⟩ := reach_toSeq key
  have hlt : ∀ i v, f i v < ℓ := fun i v => mem_range.1 ((hfv i).1 v (mem_univ v))
  refine ⟨fun i v => ⟨f i v, hlt i v⟩, ?_, ?_, ?_, ?_⟩
  · funext v; exact Fin.ext (congrFun hf0 v)
  · funext v; exact Fin.ext (congrFun hfl v)
  · intro i u v huv h
    exact (hfv i).2 u (mem_univ u) v (mem_univ v) huv (congrArg Fin.val h)
  · intro i u v hu hv
    exact hfd i u v (fun h => hu (Fin.ext h)) (fun h => hv (Fin.ext h))

end CerecedaConjecture
