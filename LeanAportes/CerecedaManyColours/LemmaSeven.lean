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

public import LeanAportes.CerecedaPolynomial.Greedy

@[expose] public section

/-! Lemma 7 of Bousquet and Heinrich: for an `a`-feasible list assignment with lists of at most `2a`
colours, any two list colourings are joined by a sequence that recolours each vertex at most `2a`
times. The first vertex looks ahead: it changes colour once per `d + 1` recolourings of its
neighbours.

* N. Bousquet and M. Heinrich, *A polynomial version of Cereceda's conjecture*,
  arXiv:1903.05619 (2019). -/

open Finset

namespace LeanAportes.CerecedaManyColours

open LeanAportes.CerecedaPolynomial

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → ℕ}

/-- `L` is `a`-feasible on `U`: every list has at least `a + 1` more colours than out-neighbours. -/
def FeasA (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) (a : ℕ) (U : Finset V)
    (L : V → Finset ℕ) : Prop :=
  ∀ v ∈ U, #(outN G σ U v) + a + 1 ≤ #(L v)

/-- The indicator of the vertex `v`. -/
def ind (v : V) : V → ℕ := fun w => if w = v then 1 else 0

theorem sum_ind (s : Finset V) (v : V) : ∑ u ∈ s, ind v u = if v ∈ s then 1 else 0 := by
  simp [ind]

/-- A recolouring sequence from `α` to `β` through proper list colourings of `U`, in which the
vertex `w` is recoloured `c w` times. -/
inductive Seq (G : SimpleGraph V) (U : Finset V) (L : V → Finset ℕ) :
    (V → ℕ) → (V → ℕ) → (V → ℕ) → Prop
  | refl (α : V → ℕ) : Valid G U L α → Seq G U L 0 α α
  | step (c : V → ℕ) (α β γ : V → ℕ) (v : V) : Valid G U L α → v ∈ U →
      (∀ w, w ≠ v → α w = β w) → Seq G U L c β γ → Seq G U L (c + ind v) α γ

variable {U : Finset V} {L : V → Finset ℕ}

namespace Seq

omit [DecidableRel G.Adj] in
theorem valid_left {c α β : V → ℕ} (h : Seq G U L c α β) : Valid G U L α := by
  cases h with
  | refl _ h => exact h
  | step _ _ _ _ _ h _ _ _ => exact h

omit [DecidableRel G.Adj] in
theorem valid_right {c α β : V → ℕ} (h : Seq G U L c α β) : Valid G U L β := by
  induction h with
  | refl _ h => exact h
  | step _ _ _ _ _ _ _ _ _ ih => exact ih

omit [DecidableRel G.Adj] in
theorem zero_out {c α β : V → ℕ} (h : Seq G U L c α β) : ∀ w ∉ U, c w = 0 := by
  induction h with
  | refl => intro _ _; rfl
  | step c α β γ v _ hv _ _ ih =>
    intro w hw
    have hwv : w ≠ v := fun h => hw (h ▸ hv)
    simp [ih w hw, ind, hwv]

omit [DecidableRel G.Adj] in
theorem trans {c₁ c₂ α β γ : V → ℕ} (h₁ : Seq G U L c₁ α β) (h₂ : Seq G U L c₂ β γ) :
    Seq G U L (c₁ + c₂) α γ := by
  induction h₁ with
  | refl α _ => simpa using h₂
  | step c α β δ v hα hv hab _ ih =>
    have := step _ _ _ _ v hα hv hab (ih h₂)
    rwa [show c + c₂ + ind v = c + ind v + c₂ by abel] at this

omit [DecidableRel G.Adj] in
/-- A sequence with counts `c` has `∑ c` steps. -/
theorem toReach {c α β : V → ℕ} (h : Seq G U L c α β) : Reach G U L (∑ w ∈ U, c w) α β := by
  induction h with
  | refl α hα => simpa using Reach.refl (G := G) (U := U) (L := L) 0 α hα
  | step c α β γ v hα hv hab _ ih =>
    have := Reach.step _ _ _ _ hα ⟨v, hv, hab⟩ ih
    simp only [Pi.add_apply]
    rwa [Finset.sum_add_distrib, sum_ind, ite_eq_left hv]

omit [DecidableRel G.Adj] in
/-- A sequence splits after any prescribed number `j` of recolourings of vertices of `N`. -/
theorem split (N : Finset V) {c α β : V → ℕ} (h : Seq G U L c α β) :
    ∀ j ≤ ∑ u ∈ N, c u, ∃ γ c₁ c₂, Seq G U L c₁ α γ ∧ Seq G U L c₂ γ β ∧ c₁ + c₂ = c ∧
      ∑ u ∈ N, c₁ u = j := by
  induction h with
  | refl α hα =>
    intro j hj
    simp only [Pi.zero_apply, sum_const_zero, nonpos_iff_eq_zero] at hj
    exact ⟨α, 0, 0, refl α hα, refl α hα, by simp, by simp [hj]⟩
  | step c α β γ v hα hv hab hr ih =>
    intro j hj
    by_cases hj0 : j = 0
    · exact ⟨α, 0, c + ind v, refl α hα, step c α β γ v hα hv hab hr, by simp, by simp [hj0]⟩
    have hi : ∑ u ∈ N, ind v u ≤ 1 := by rw [sum_ind]; split_ifs <;> omega
    simp only [Pi.add_apply] at hj
    rw [Finset.sum_add_distrib] at hj
    obtain ⟨δ, c₁, c₂, h₁, h₂, he, hs⟩ := ih (j - ∑ u ∈ N, ind v u) (by omega)
    refine ⟨δ, c₁ + ind v, c₂, step c₁ α β δ v hα hv hab h₁, h₂, ?_, ?_⟩
    · rw [← he]; abel
    · simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, hs]; omega

end Seq

/-- Changing the colour of the first vertex `v₁`: the result is proper when the new colour is in
its list and is not used by any of its neighbours, all of which come later. -/
theorem valid_upd (hσ : Function.Injective σ) {v₁ : V} (hmin : ∀ u ∈ U, σ v₁ ≤ σ u)
    {γ : V → ℕ} {y : ℕ} (hγ : Valid G (U.erase v₁) L γ) (hy : y ∈ L v₁)
    (hN : ∀ u ∈ outN G σ U v₁, γ u ≠ y) : Valid G U L (Function.update γ v₁ y) := by
  refine ⟨fun w hw => ?_, fun u hu w hw huw => ?_⟩
  · by_cases hwv : w = v₁
    · subst hwv; simpa using hy
    · rw [Function.update_of_ne hwv]; exact hγ.1 w (mem_erase.2 ⟨hwv, hw⟩)
  · by_cases huv : u = v₁ <;> by_cases hwv : w = v₁
    · subst huv; subst hwv; exact absurd huw G.irrefl
    · subst huv
      rw [Function.update_self, Function.update_of_ne hwv]
      exact fun e => hN w (mem_outN_of_min hσ hmin hw huw) e.symm
    · subst hwv
      rw [Function.update_self, Function.update_of_ne huv]
      exact hN u (mem_outN_of_min hσ hmin hu huw.symm)
    · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
      exact hγ.2 u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) huw

/-- A sequence on `U` minus the first vertex `v₁` lifts to `U` with `v₁` kept at any colour of
its list outside a set `T` of at most as many colours as there are recolourings of neighbours of
`v₁`, provided the colour is not used by the neighbours at the start. -/
theorem Seq.lift_fixed (hσ : Function.Injective σ) {v₁ : V} (hv : v₁ ∈ U)
    (hmin : ∀ u ∈ U, σ v₁ ≤ σ u) {c γ δ : V → ℕ} (h : Seq G (U.erase v₁) L c γ δ) :
    ∃ T : Finset ℕ, #T ≤ ∑ u ∈ outN G σ U v₁, c u ∧ ∀ y ∈ L v₁, y ∉ T →
      (∀ u ∈ outN G σ U v₁, γ u ≠ y) →
      Seq G U L c (Function.update γ v₁ y) (Function.update δ v₁ y) := by
  induction h with
  | refl γ hγ =>
    exact ⟨∅, by simp, fun y hy _ hN => Seq.refl _ (valid_upd hσ hmin hγ hy hN)⟩
  | step c α β γ v hα hvH hab _ ih =>
    obtain ⟨T, hT, hT'⟩ := ih
    refine ⟨if v ∈ outN G σ U v₁ then insert (β v) T else T, ?_, ?_⟩
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, sum_ind]
      split_ifs
      · exact (card_insert_le _ _).trans (by omega)
      · omega
    · intro y hy hyT hN
      have hN' : ∀ u ∈ outN G σ U v₁, β u ≠ y := by
        intro u hu
        by_cases huv : u = v
        · subst huv
          rw [ite_eq_left hu] at hyT
          exact fun e => hyT (e ▸ mem_insert_self _ _)
        · rw [← hab u huv]; exact hN u hu
      have hyT' : y ∉ T := by
        split_ifs at hyT
        · exact fun h => hyT (mem_insert_of_mem h)
        · exact hyT
      refine Seq.step c _ _ _ v (valid_upd hσ hmin hα hy hN) (mem_of_mem_erase hvH) ?_
        (hT' y hy hyT' hN')
      intro w hw
      by_cases hwv : w = v₁
      · subst hwv; simp
      · rw [Function.update_of_ne hwv, Function.update_of_ne hwv]; exact hab w hw

/-- The look-ahead of Lemma 7: the first vertex `v₁` changes colour at the start of each segment
of `d + 1` recolourings of its `d` neighbours, to a colour that none of them uses in the
segment. -/
theorem lift_all (hσ : Function.Injective σ) {v₁ : V} (hv : v₁ ∈ U)
    (hmin : ∀ u ∈ U, σ v₁ ≤ σ u) (hL : 2 * #(outN G σ U v₁) + 2 ≤ #(L v₁)) :
    ∀ M, ∀ c γ δ : V → ℕ, ∀ x, Seq G (U.erase v₁) L c γ δ → ∑ u ∈ outN G σ U v₁, c u ≤ M →
      x ∈ L v₁ → (∀ u ∈ outN G σ U v₁, γ u ≠ x) →
      ∃ z c', Seq G U L c' (Function.update γ v₁ x) (Function.update δ v₁ z) ∧
        (∀ w, w ≠ v₁ → c' w = c w) ∧
        c' v₁ ≤ (M + #(outN G σ U v₁)) / (#(outN G σ U v₁) + 1) := by
  set N := outN G σ U v₁ with hNdef
  set d := #N with hd
  have hv₁H : v₁ ∉ U.erase v₁ := notMem_erase v₁ U
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro c γ δ x h hs hx hxN
  by_cases hs0 : ∑ u ∈ N, c u = 0
  · obtain ⟨T, hT, hT'⟩ := h.lift_fixed hσ hv hmin
    rw [← hNdef] at hT
    have hT0 : T = ∅ := card_eq_zero.1 (by omega)
    exact ⟨x, c, hT' x hx (by simp [hT0]) hxN, fun _ _ => rfl,
      by rw [h.zero_out v₁ hv₁H]; exact Nat.zero_le _⟩
  set s := ∑ u ∈ N, c u with hsdef
  set j := min s (d + 1) with hjdef
  obtain ⟨γ₁, c₁, c₂, h₁, h₂, he, hj⟩ := h.split N j (min_le_left _ _)
  obtain ⟨T, hT, hT'⟩ := h₁.lift_fixed hσ hv hmin
  rw [← hNdef] at hT
  have hcardF : #(N.image γ ∪ T) < #(L v₁) := by
    have := card_union_le (N.image γ) T
    have := card_image_le (s := N) (f := γ)
    have : j ≤ d + 1 := min_le_right _ _
    omega
  obtain ⟨y, hyL, hyF⟩ : ∃ y ∈ L v₁, y ∉ N.image γ ∪ T := by
    by_contra hno
    push Not at hno
    exact absurd (card_le_card (fun y hy => hno y hy)) (not_le.2 hcardF)
  have hyN : ∀ u ∈ N, γ u ≠ y := fun u hu e =>
    hyF (mem_union_left _ (mem_image.2 ⟨u, hu, e⟩))
  have hyT : y ∉ T := fun h => hyF (mem_union_right _ h)
  have hS₁ := hT' y hyL hyT hyN
  have hγ₁y : ∀ u ∈ N, γ₁ u ≠ y := by
    intro u hu e
    have hval := hS₁.valid_right
    obtain ⟨huU, hadj, hlt⟩ := mem_outN.1 hu
    have huv : u ≠ v₁ := fun h => by subst h; omega
    have := hval.2 v₁ hv u huU hadj
    rw [Function.update_self, Function.update_of_ne huv] at this
    exact this e.symm
  have hs2 : ∑ u ∈ N, c₂ u = s - j := by
    have : ∑ u ∈ N, c u = ∑ u ∈ N, c₁ u + ∑ u ∈ N, c₂ u := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by rw [← he]; rfl
    omega
  have hj1 : 1 ≤ j := by simp only [hjdef]; omega
  obtain ⟨z, c'', hS₂, hc'', hc''v⟩ :=
    ihM (s - j) (by omega) c₂ γ₁ δ y h₂ hs2.le hyL hγ₁y
  have hstep := Seq.step (c₁ + c'') (Function.update γ v₁ x) (Function.update γ v₁ y) _ v₁
    (valid_upd hσ hmin h.valid_left hx hxN) hv
    (fun w hw => by rw [Function.update_of_ne hw, Function.update_of_ne hw]) (hS₁.trans hS₂)
  refine ⟨z, c₁ + c'' + ind v₁, hstep, fun w hw => ?_, ?_⟩
  · simp only [Pi.add_apply, ind, hw, ite_false, add_zero, hc'' w hw]
    rw [← he]; rfl
  · simp only [Pi.add_apply, ind, ite_true, h₁.zero_out v₁ hv₁H, zero_add]
    rcases le_or_gt (d + 1) s with hsd | hsd
    · have hjd : j = d + 1 := min_eq_right hsd
      calc c'' v₁ + 1 ≤ (s - j + d) / (d + 1) + 1 := by omega
        _ = (s - j + d + (d + 1)) / (d + 1) := (Nat.add_div_right _ (by omega)).symm
        _ ≤ (M + d) / (d + 1) := Nat.div_le_div_right (by omega)
    · have hjs : j = s := min_eq_left hsd.le
      have h0 : (s - j + d) / (d + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have : 1 ≤ (M + d) / (d + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      omega

/-- **Lemma 7** of Bousquet and Heinrich: for an `a`-feasible assignment with lists of at most
`2a` colours, any two list colourings are joined by a sequence in which every vertex is
recoloured at most `2a` times. -/
theorem lemma7 (hσ : Function.Injective σ) (a : ℕ) :
    ∀ U : Finset V, ∀ L : V → Finset ℕ, FeasA G σ a U L → (∀ v ∈ U, #(L v) ≤ 2 * a) →
      ∀ α β : V → ℕ, Valid G U L α → Valid G U L β → (∀ w ∉ U, α w = β w) →
      ∃ c, Seq G U L c α β ∧ ∀ v, c v ≤ 2 * a := by
  refine induction_min (σ := σ) ?_ ?_
  · intro L _ _ α β hα _ hag
    have : α = β := funext fun w => hag w (notMem_empty w)
    subst this
    exact ⟨0, Seq.refl α hα, fun _ => Nat.zero_le _⟩
  intro U v₁ hv hmin ih L hF hK α β hα hβ hag
  set N := outN G σ U v₁ with hNdef
  set d := #N with hd
  have hFH : FeasA G σ a (U.erase v₁) L := by
    intro u hu
    rw [outN_erase_min hv hmin hu]
    exact hF u (mem_of_mem_erase hu)
  let β' : V → ℕ := Function.update β v₁ (α v₁)
  have hαH : Valid G (U.erase v₁) L α := ⟨fun w hw => hα.1 w (mem_of_mem_erase hw),
    fun u hu w hw huw => hα.2 u (mem_of_mem_erase hu) w (mem_of_mem_erase hw) huw⟩
  have hβ'H : Valid G (U.erase v₁) L β' := by
    refine ⟨fun w hw => ?_, fun u hu w hw huw => ?_⟩
    · simp only [β', Function.update_of_ne (ne_of_mem_erase hw)]
      exact hβ.1 w (mem_of_mem_erase hw)
    · simp only [β', Function.update_of_ne (ne_of_mem_erase hu),
        Function.update_of_ne (ne_of_mem_erase hw)]
      exact hβ.2 u (mem_of_mem_erase hu) w (mem_of_mem_erase hw) huw
  have hagH : ∀ w ∉ U.erase v₁, α w = β' w := by
    intro w hw
    by_cases hwv : w = v₁
    · subst hwv; simp [β']
    · simp only [β', Function.update_of_ne hwv]
      exact hag w (fun h => hw (mem_erase.2 ⟨hwv, h⟩))
  obtain ⟨c, hseq, hc⟩ := ih L hFH (fun v hv' => hK v (mem_of_mem_erase hv')) α β' hαH hβ'H hagH
  have hFv := hF v₁ hv
  rw [← hNdef] at hFv
  have hKv := hK v₁ hv
  have hL : 2 * d + 2 ≤ #(L v₁) := by omega
  have hxN : ∀ u ∈ N, α u ≠ α v₁ := by
    intro u hu e
    obtain ⟨huU, hadj, _⟩ := mem_outN.1 hu
    exact hα.2 v₁ hv u huU hadj e.symm
  have hM : ∑ u ∈ N, c u ≤ d * (2 * a) := by
    have := Finset.sum_le_card_nsmul N c (2 * a) (fun u _ => hc u)
    simpa [hd] using this
  obtain ⟨z, c', hS, hc', hcv⟩ := lift_all hσ hv hmin hL _ c α β' (α v₁) hseq hM
    (hα.1 v₁ hv) hxN
  rw [Function.update_eq_self] at hS
  rw [← hNdef, ← hd] at hcv
  have hβz : Function.update β' v₁ z = Function.update β v₁ z := by simp [β']
  rw [hβz] at hS
  have hlast := Seq.step 0 (Function.update β v₁ z) β β v₁ hS.valid_right hv
    (fun w hw => Function.update_of_ne hw _ _) (Seq.refl β hβ)
  refine ⟨c' + (0 + ind v₁), hS.trans hlast, fun w => ?_⟩
  by_cases hwv : w = v₁
  · subst hwv
    simp only [Pi.add_apply, ind, ite_true, zero_add]
    have h1 : (d * (2 * a) + d) / (d + 1) < 2 * a :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
    omega
  · simp only [Pi.add_apply, Pi.zero_apply, ind, hwv, ite_false, add_zero, hc' w hwv]
    exact hc w

/-- Lemma 7 as a bound on the number of steps. -/
theorem lemma7_reach (hσ : Function.Injective σ) {a : ℕ} {U : Finset V} {L : V → Finset ℕ}
    (hF : FeasA G σ a U L) (hK : ∀ v ∈ U, #(L v) ≤ 2 * a) {α β : V → ℕ} (hα : Valid G U L α)
    (hβ : Valid G U L β) (hag : ∀ w ∉ U, α w = β w) : Reach G U L (2 * a * #U) α β := by
  obtain ⟨c, hs, hc⟩ := lemma7 hσ a U L hF hK α β hα hβ hag
  refine hs.toReach.mono ?_
  have := Finset.sum_le_card_nsmul U c (2 * a) (fun u _ => hc u)
  simp only [smul_eq_mul] at this
  linarith

end LeanAportes.CerecedaManyColours
