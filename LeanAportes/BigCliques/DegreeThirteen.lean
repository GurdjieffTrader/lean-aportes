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
public import LeanAportes.BigCliques.Moves

/-!
# Maximum degree 13

Corollary 10 of Cranston and Rabern: a graph with maximum degree at most 13 and no colouring with 12
colours contains `K₁₀`. Without a `K₁₀` every run could be extended, and a run has at most as many moves
as the graph has vertices.
-/

@[expose] public section

open Finset

namespace BigCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {L : Type*} [DecidableEq L] {part : L → Fin 4}

lemma two_parts (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) {p : V → Fin 4} {v : V}
    (hs : IsState G p v) {i k : Fin 4} (hik : i ≠ k) :
    #(nb G p v i) = 3 ∨ #(nb G p v k) = 3 := by
  have h0 := three_le hG hs 0
  have h1 := three_le hG hs 1
  have h2 := three_le hG hs 2
  have h3 := three_le hG hs 3
  have := sum_nb (G := G) p v
  have := hd v
  fin_cases i <;> fin_cases k <;> first
    | exact absurd rfl hik
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)

variable {n : ℕ} {l : ℕ → V → L} {X : ℕ → L} {u : ℕ → V}

/-- One more move at the end. -/
lemma Run.snoc (h : Run G part n l X u) {x : V} {Y : L} (hx : l n x = X n)
    (hxu : ∀ t < n, u t ≠ x) (hc : Conf G part (Function.update (l n) x Y) Y)
    (hne : part (X n) ≠ part Y) (htri : Clq G (l n) Y 3) (hunj : ¬ Joined G (l n) (X n) Y)
    (hrep : ∀ t₁ t₂, t₁ < t₂ → t₂ < n → X t₁ = X n → X t₂ = X n →
      X (t₁ + 1) = X (t₂ + 1) ∨ X (t₁ + 1) = Y ∨ X (t₂ + 1) = Y) :
    Run G part (n + 1) (Function.update l (n + 1) (Function.update (l n) x Y))
      (Function.update X (n + 1) Y) (Function.update u n x) := by
  have el : ∀ t, t ≤ n →
      Function.update l (n + 1) (Function.update (l n) x Y) t = l t := fun t ht =>
    Function.update_of_ne (by omega) _ _
  have eX : ∀ t, t ≤ n → Function.update X (n + 1) Y t = X t := fun t ht =>
    Function.update_of_ne (by omega) _ _
  have eu : ∀ t, t < n → Function.update u n x t = u t := fun t ht =>
    Function.update_of_ne (by omega) _ _
  have eln : Function.update l (n + 1) (Function.update (l n) x Y) (n + 1)
      = Function.update (l n) x Y := Function.update_self _ _ _
  have eXn : Function.update X (n + 1) Y (n + 1) = Y := Function.update_self _ _ _
  have eun : Function.update u n x n = x := Function.update_self _ _ _
  constructor
  · intro t ht
    rcases Nat.lt_or_ge n t with h1 | h1
    · obtain rfl : t = n + 1 := by omega
      rw [eln, eXn]; exact hc
    · rw [el t h1, eX t h1]; exact h.conf t h1
  · intro t ht
    rw [el t (by omega), eX t (by omega)]
    rcases Nat.lt_or_ge t n with h1 | h1
    · rw [eu t h1]; exact h.mem t h1
    · obtain rfl : t = n := by omega
      rw [eun]; exact hx
  · intro t ht
    rcases Nat.lt_or_ge t n with h1 | h1
    · rw [el t (by omega), el (t + 1) h1, eX (t + 1) h1, eu t h1]; exact h.step t h1
    · obtain rfl : t = n := by omega
      rw [eln, el t le_rfl, eXn, eun]
  · intro t ht
    rw [eX t (by omega)]
    rcases Nat.lt_or_ge t n with h1 | h1
    · rw [eX (t + 1) h1]; exact h.ne t h1
    · obtain rfl : t = n := by omega
      rw [eXn]; exact hne
  · intro t ht
    rw [el t (by omega)]
    rcases Nat.lt_or_ge t n with h1 | h1
    · rw [eX (t + 1) h1]; exact h.tri t h1
    · obtain rfl : t = n := by omega
      rw [eXn]; exact htri
  · intro t ht
    rw [el t (by omega), eX t (by omega)]
    rcases Nat.lt_or_ge t n with h1 | h1
    · rw [eX (t + 1) h1]; exact h.unj t h1
    · obtain rfl : t = n := by omega
      rw [eXn]; exact hunj
  · intro s t hs ht hst
    rcases Nat.lt_or_ge s n with h1 | h1 <;> rcases Nat.lt_or_ge t n with h2 | h2
    · rw [eu s h1, eu t h2] at hst; exact h.inj s t h1 h2 hst
    · obtain rfl : t = n := by omega
      rw [eu s h1, eun] at hst; exact absurd hst (hxu s h1)
    · obtain rfl : s = n := by omega
      rw [eu t h2, eun] at hst; exact absurd hst.symm (hxu t h2)
    · omega
  · intro t₁ t₂ t₃ h12 h23 h3 e1 e2
    rw [eX t₁ (by omega), eX t₂ (by omega)] at e1
    rw [eX t₂ (by omega), eX t₃ (by omega)] at e2
    rw [eX (t₁ + 1) (by omega), eX (t₂ + 1) (by omega)]
    rcases Nat.lt_or_ge t₃ n with h1 | h1
    · rw [eX (t₃ + 1) h1]; exact h.rep t₁ t₂ t₃ h12 h23 h1 e1 e2
    · obtain rfl : t₃ = n := by omega
      rw [eXn]; exact hrep t₁ t₂ h12 h23 (e1.trans e2) e2

/-- Without a clique of 10 vertices there is always another allowed move. -/
theorem Run.extend (hB : Brooks3 V) (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13)
    (hK : ¬ ∃ K : Finset V, #K = 10 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)
    (h : Run G part n l X u) : ∃ l' X' u', Run G part (n + 1) l' X' u' := by
  obtain ⟨x, hx, hxu⟩ := h.exists_unmoved hG hd
  have hc := h.conf n le_rfl
  have hs := (hc.good x hx).state
  by_cases hR : ∃ t₁ t₂, t₁ < t₂ ∧ t₂ < n ∧ X t₁ = X n ∧ X t₂ = X n ∧ X (t₁ + 1) ≠ X (t₂ + 1)
  · -- the active label has already sent vertices to two labels: one of them is used again
    obtain ⟨t₁, t₂, h12, h2n, e1, e2, hne⟩ := hR
    have hold : ∀ t < n, l t x = X n := fun t ht => by
      rw [← hx]
      exact (h.stay ht.le le_rfl fun r _ h2 => hxu r h2).symm
    have hparts : part (X (t₁ + 1)) ≠ part (X (t₂ + 1)) := by
      intro he
      apply hne
      have a1 : l n (u t₁) = X (t₁ + 1) := h.after (by omega) le_rfl
      have a2 : l n (u t₂) = X (t₂ + 1) := h.after h2n le_rfl
      have hadj : G.Adj (u t₁) (u t₂) := by
        refine (h.conf t₁ (by omega)).act.2 _ _ (h.mem t₁ (by omega)) ?_ fun e => ?_
        · rw [h.before h12.le h2n, e2, e1]
        · have := h.inj t₁ t₂ (by omega) h2n e; omega
      rw [← a1, ← a2]
      exact hc.adj _ _ hadj (by rw [a1, a2]; exact he)
    -- `x` can go to the target of move `t` if it has three neighbours there
    have go : ∀ t < n, X t = X n → #(nb G (part ∘ l n) x (part (X (t + 1)))) = 3 →
        Clq G (l n) (X (t + 1)) 3 ∧
          Conf G part (Function.update (l n) x (X (t + 1))) (X (t + 1)) ∧
          part (X n) ≠ part (X (t + 1)) ∧ ¬ Joined G (l n) (X n) (X (t + 1)) := by
      intro t ht e h3
      have hpn : part (X n) ≠ part (X (t + 1)) := by rw [← e]; exact h.ne t ht
      obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := hc.step hB hG hx hpn h3
      have hY : Y = X (t + 1) := by
        have a1 : l n (u t) = X (t + 1) := h.after ht le_rfl
        have hadj : G.Adj x (u t) := (h.conf t ht.le).act.2 _ _ ((hold t ht).trans e.symm)
          (h.mem t ht) (hxu t ht).symm
        have : u t ∈ fib (l n) Y := by
          rw [hY2]; exact mem_nb.2 ⟨hadj, by simp [a1]⟩
        rw [← a1]; exact (mem_fib.1 this).symm
      rw [hY] at hY3 hY4
      refine ⟨hY3, hY4, hpn, fun hj => h.unj t ht ?_⟩
      rw [e]
      exact h.joined_back hG hd ht.le le_rfl hpn (Or.inl e) (Or.inr (h.tri t ht)) hj
    have only : ∀ s, s < n → X s = X n → s = t₁ ∨ s = t₂ := by
      intro s hsn es
      by_contra hcon
      push Not at hcon
      exact h.no_three hG hd hcon.1 hcon.2 h12.ne hsn (by omega) h2n es e1 e2
    have hrep : ∀ Y, (Y = X (t₁ + 1) ∨ Y = X (t₂ + 1)) → ∀ s₁ s₂, s₁ < s₂ → s₂ < n →
        X s₁ = X n → X s₂ = X n →
        X (s₁ + 1) = X (s₂ + 1) ∨ X (s₁ + 1) = Y ∨ X (s₂ + 1) = Y := by
      intro Y hY s₁ s₂ h1 h2 f1 f2
      have g1 := only s₁ (by omega) f1
      have g2 := only s₂ h2 f2
      obtain ⟨rfl, rfl⟩ : s₁ = t₁ ∧ s₂ = t₂ := by omega
      rcases hY with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases two_parts hG hd hs hparts with h3 | h3
    · obtain ⟨g1, g2, g3, g4⟩ := go t₁ (by omega) e1 h3
      exact ⟨_, _, _, h.snoc hx hxu g2 g3 g1 g4 (hrep _ (Or.inl rfl))⟩
    · obtain ⟨g1, g2, g3, g4⟩ := go t₂ h2n e2 h3
      exact ⟨_, _, _, h.snoc hx hxu g2 g3 g1 g4 (hrep _ (Or.inr rfl))⟩
  · -- all earlier moves from here went to one label: any target that is not joined will do
    push Not at hR
    have hrep : ∀ Y : L, ∀ s₁ s₂, s₁ < s₂ → s₂ < n → X s₁ = X n → X s₂ = X n →
        X (s₁ + 1) = X (s₂ + 1) ∨ X (s₁ + 1) = Y ∨ X (s₂ + 1) = Y :=
      fun Y s₁ s₂ h1 h2 f1 f2 => Or.inl (hR s₁ s₂ h1 h2 f1 f2)
    -- two parts with three neighbours
    obtain ⟨i, k, hik, hi, hk, hi3, hk3⟩ : ∃ i k : Fin 4, i ≠ k ∧ part (X n) ≠ i ∧
        part (X n) ≠ k ∧ #(nb G (part ∘ l n) x i) = 3 ∧ #(nb G (part ∘ l n) x k) = 3 := by
      obtain ⟨i₁, i₂, i₃, h1, h2, h3, h12, h13, h23⟩ : ∃ i₁ i₂ i₃ : Fin 4, part (X n) ≠ i₁ ∧
          part (X n) ≠ i₂ ∧ part (X n) ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ :=
        (by decide : ∀ j : Fin 4, ∃ i₁ i₂ i₃ : Fin 4, j ≠ i₁ ∧ j ≠ i₂ ∧ j ≠ i₃ ∧ i₁ ≠ i₂ ∧
          i₁ ≠ i₃ ∧ i₂ ≠ i₃) (part (X n))
      rcases two_parts hG hd hs h12 with g | g
      · rcases two_parts hG hd hs h23 with g' | g'
        · exact ⟨i₁, i₂, h12, h1, h2, g, g'⟩
        · exact ⟨i₁, i₃, h13, h1, h3, g, g'⟩
      · rcases two_parts hG hd hs h13 with g' | g'
        · exact ⟨i₁, i₂, h12, h1, h2, g', g⟩
        · exact ⟨i₂, i₃, h23, h2, h3, g, g'⟩
    obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := hc.step hB hG hx hi hi3
    obtain ⟨Z, hZ1, hZ2, hZ3, hZ4⟩ := hc.step hB hG hx hk hk3
    by_cases jY : Joined G (l n) (X n) Y
    · by_cases jZ : Joined G (l n) (X n) Z
      · exfalso
        apply hK
        have hYZ := joined_trans hG hd (r := part Y) (s := part Z) (by rw [hY1]; exact hi.symm)
          (by rw [hZ1]; exact hk.symm) (by rw [hY1, hZ1]; exact hik) (hc.full hc.act)
          (hc.full hY3) (hc.full hZ3) (fun a ha => (hc.good a (mem_fib.1 ha)).state)
          (fun a ha b hb => jY a b (mem_fib.1 ha) (mem_fib.1 hb))
          (fun a ha b hb => jZ a b (mem_fib.1 ha) (mem_fib.1 hb))
        have nXY : X n ≠ Y := fun e => hi (by rw [e, hY1])
        have nXZ : X n ≠ Z := fun e => hk (by rw [e, hZ1])
        have nYZ : Y ≠ Z := fun e => hik (by rw [← hY1, ← hZ1, e])
        refine ⟨fib (l n) (X n) ∪ (fib (l n) Y ∪ fib (l n) Z), ?_, ?_⟩
        · rw [card_union_of_disjoint, card_union_of_disjoint, hc.act.1, hY3.1, hZ3.1]
          · rw [disjoint_left]; intro a ha hb
            exact nYZ ((mem_fib.1 ha).symm.trans (mem_fib.1 hb))
          · rw [disjoint_left]; intro a ha hb
            rcases mem_union.1 hb with hb | hb
            · exact nXY ((mem_fib.1 ha).symm.trans (mem_fib.1 hb))
            · exact nXZ ((mem_fib.1 ha).symm.trans (mem_fib.1 hb))
        · intro a ha b hb hab
          simp only [mem_union, mem_fib] at ha hb
          rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
          · exact hc.act.2 a b ha hb hab
          · exact jY a b ha hb
          · exact jZ a b ha hb
          · exact (jY b a hb ha).symm
          · exact hY3.2 a b ha hb hab
          · exact hYZ a (mem_fib.2 ha) b (mem_fib.2 hb)
          · exact (jZ b a hb ha).symm
          · exact (hYZ b (mem_fib.2 hb) a (mem_fib.2 ha)).symm
          · exact hZ3.2 a b ha hb hab
      · exact ⟨_, _, _, h.snoc hx hxu hZ4 (by rw [hZ1]; exact hk) hZ3 jZ (hrep Z)⟩
    · exact ⟨_, _, _, h.snoc hx hxu hY4 (by rw [hY1]; exact hi) hY3 jY (hrep Y)⟩

/-- Initial labels: the components of the parts. -/
lemma Good.exists_conf (hB : Brooks3 V) (hG : ¬ G.Colorable 12) {p : V → Fin 4} {v : V}
    (h : Good G p v) : ∃ (l : V → V) (X : V), Conf G p l X := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ p a = p b
      symm := ⟨fun a b hab => ⟨hab.1.symm, hab.2.symm⟩⟩
      loopless := ⟨fun a ha => ha.1.ne rfl⟩ }
  let l : V → V := fun a => (H.connectedComponentMk a).out
  have hmk : ∀ a, H.connectedComponentMk (l a) = H.connectedComponentMk a := fun a =>
    Quot.out_eq _
  have hreach : ∀ a b, l a = l b → H.Reachable a b := fun a b e =>
    SimpleGraph.ConnectedComponent.exact (by rw [← hmk a, ← hmk b, e])
  have hadj : ∀ a b, H.Adj a b → l a = l b := fun a b hab => by
    have : H.connectedComponentMk a = H.connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.sound hab.reachable
    simp only [l, this]
  have hpr : ∀ a b, H.Reachable a b → p a = p b := by
    rintro a b ⟨w⟩
    induction w with
    | nil => rfl
    | cons h' _ ih => exact h'.2.trans ih
  have hpl : p ∘ l = p := by
    ext a
    exact congrArg Fin.val (hpr (l a) a (SimpleGraph.ConnectedComponent.exact (hmk a)))
  have hconn : ∀ (S : Finset V) (Y : V), S.Nonempty → (∀ a ∈ S, l a = Y) →
      (∀ a ∈ S, ∀ b, l b = Y → G.Adj a b → b ∈ S) → ∀ b, l b = Y → b ∈ S := by
    intro S Y ⟨s, hs⟩ hSY hcl b hb
    obtain ⟨w⟩ := hreach s b ((hSY s hs).trans hb.symm)
    clear hb
    induction w with
    | nil => exact hs
    | @cons a c d h' _ ih =>
      exact ih (hcl a hs c ((hadj a c h').symm.trans (hSY a hs)) h'.1)
  obtain ⟨A, hvA, hA, hAg⟩ := h.active hB hG
  have hAX : ∀ a, l a = l v ↔ a ∈ A := by
    intro a
    constructor
    · intro ha
      refine hconn A (l v) ⟨v, hvA⟩ (fun b hb => ?_) (fun b hb c hc hbc => ?_) a ha
      · by_cases hbv : b = v
        · rw [hbv]
        · exact hadj b v ⟨hA.clique b hb v hvA hbv, hA.part b hb⟩
      · refine hA.closed b hb c ?_ hbc
        have h1 := congrFun hpl c
        have h2 := congrFun hpl v
        simp only [Function.comp_apply] at h1 h2
        rw [← h1, hc, h2]
    · intro ha
      by_cases hav : a = v
      · rw [hav]
      · exact hadj a v ⟨hA.clique a ha v hvA hav, hA.part a ha⟩
  refine ⟨l, l v, fun a ha => ?_, fun a b hab hp => ?_, hconn, ?_, fun a b ha hb hab => ?_⟩
  · rw [hpl]; exact hAg a ((hAX a).1 ha)
  · have h1 := congrFun hpl a
    have h2 := congrFun hpl b
    simp only [Function.comp_apply] at h1 h2
    exact hadj a b ⟨hab, by rw [← h1, ← h2, hp]⟩
  · have : fib l (l v) = A := by ext a; rw [mem_fib, hAX]
    rw [this, hA.card]
  · exact hA.clique a ((hAX a).1 ha) b ((hAX b).1 hb) hab

/-- The case `D = 13`, starting from a state. -/
theorem base_crit (hB : Brooks3 V) (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13)
    {p₀ : V → Fin 4} {v₀ : V} (h₀ : IsState G p₀ v₀) :
    ∃ K : Finset V, #K = 10 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := by
  by_contra hK
  obtain ⟨p, v, hg⟩ := exists_good hG hd h₀
  obtain ⟨l₀, X₀, hc⟩ := hg.exists_conf hB hG
  have all : ∀ n, ∃ l X u, Run G p n l X u := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => l₀, fun _ => X₀, fun _ => v, fun t _ => hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> omega
    | succ n ih =>
      obtain ⟨l, X, u, h⟩ := ih
      exact h.extend hB hG hd hK
  obtain ⟨l, X, u, h⟩ := all (Fintype.card V + 1)
  have hinj : Function.Injective fun t : Fin (Fintype.card V + 1) => u t := fun s t e =>
    Fin.ext (h.inj s t s.2 t.2 e)
  have := Fintype.card_le_of_injective _ hinj
  simp at this

/-- The case `D = 13` (Corollary 10 of Cranston and Rabern): a graph with all degrees at most 13 and no
colouring with 12 colours has a clique of 10 vertices. -/
theorem base (hB : Brooks3 V) (hG : ¬ G.Colorable 12) (hd : ∀ v, G.degree v ≤ 13) :
    ∃ K : Finset V, #K = 10 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := by
  classical
  -- a minimal set of vertices with no colouring
  let P : Finset V → Prop := fun S =>
    ∃ f : V → Fin 4 × Fin 3, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≠ f b
  have hall : ¬ P univ := by
    rintro ⟨f, hf⟩
    apply hG
    simpa using (SimpleGraph.Coloring.mk f
      (fun {a b} hab => hf a (mem_univ _) b (mem_univ _) hab)).colorable
  obtain ⟨S, hS, hmin⟩ := exists_min_image ((univ : Finset (Finset V)).filter fun S => ¬ P S)
    (fun S => #S) ⟨univ, by simpa using hall⟩
  simp only [mem_filter, mem_univ, true_and] at hS hmin
  obtain ⟨v, hv⟩ : S.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    exact hS ⟨fun _ => 0, by simp⟩
  have hSv : P (S.erase v) := by
    by_contra hcon
    have := hmin _ hcon
    have := card_erase_lt_of_mem hv
    omega
  let H : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S
      symm := ⟨fun a b hab => ⟨hab.1.symm, hab.2.2, hab.2.1⟩⟩
      loopless := ⟨fun a ha => ha.1.ne rfl⟩ }
  have hHG : H ≤ G := fun a b hab => hab.1
  have hHc : ¬ H.Colorable 12 := by
    intro hc
    apply hS
    have hc' : H.Colorable (Fintype.card (Fin 4 × Fin 3)) := by simpa using hc
    obtain ⟨f⟩ := hc'
    let e : Fin (Fintype.card (Fin 4 × Fin 3)) ≃ Fin 4 × Fin 3 := (Fintype.equivFin _).symm
    exact ⟨fun a => e (f a), fun a ha b hb hab he => f.valid ⟨hab, ha, hb⟩ (e.injective he)⟩
  have hHd : ∀ a, H.degree a ≤ 13 := fun a =>
    (SimpleGraph.degree_le_of_le hHG).trans (hd a)
  obtain ⟨f, hf⟩ := hSv
  have hst : IsState H (fun a => (f a).1) v := by
    intro i
    refine ⟨fun a => (f a).2, fun a b ha hb hav hbv hab he => ?_⟩
    exact hf a (mem_erase.2 ⟨hav, hab.2.1⟩) b (mem_erase.2 ⟨hbv, hab.2.2⟩) hab.1
      (Prod.ext (ha.trans hb.symm) he)
  obtain ⟨K, hK, hKc⟩ := base_crit hB hHc hHd hst
  exact ⟨K, hK, fun a ha b hb hab => (hKc a ha b hb hab).1⟩

end BigCliques

end
