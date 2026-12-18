/-
Copyright 2026 The Formal Conjectures Authors.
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

/-! The definitions and the statement are copied verbatim from google-deepmind/formal-conjectures
(commit 30829e0ab): `Finset.HasPropertyB` from
FormalConjecturesForMathlib/Combinatorics/SetFamily/PropertyB.lean, the rest from
FormalConjectures/Wikipedia/PropertyB.lean, without the `@[category]` attribute. -/

namespace Finset

/-- A family `F` of finite sets has **property B** (equivalently, chromatic number `2`) if there
is a `2`-colouring of the ground set under which no member of `F` is monochromatic. -/
def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

end Finset

namespace Aportes.PropertyB3

open Finset

/-- Una arista es monocromática para la coloración «está en `R`». -/
def Mala {n : ℕ} (e R : Finset (Fin n)) : Prop := e ⊆ R ∨ Disjoint e R

instance {n : ℕ} (e R : Finset (Fin n)) : Decidable (Mala e R) := by unfold Mala; infer_instance

/-- Si la suma de aristas malas sobre `P` es menor que `P.card`, alguna `R ∈ P` no tiene aristas malas. -/
lemma existe_buena {n : ℕ} (P F : Finset (Finset (Fin n)))
    (h : ∑ R ∈ P, (F.filter (fun e => Mala e R)).card < P.card) :
    ∃ R ∈ P, ∀ e ∈ F, ¬ Mala e R := by
  by_contra hno
  push Not at hno
  have : P.card ≤ ∑ R ∈ P, (F.filter (fun e => Mala e R)).card := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun R hR => ?_
    obtain ⟨e, he, hm⟩ := hno R hR
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hm⟩⟩
  omega

/-- La versión con una `R₀` que tiene dos aristas malas: basta `≤`. -/
lemma existe_buena' {n : ℕ} (P F : Finset (Finset (Fin n))) (R₀ : Finset (Fin n)) (hR₀ : R₀ ∈ P)
    (h₀ : 2 ≤ (F.filter (fun e => Mala e R₀)).card)
    (h : ∑ R ∈ P, (F.filter (fun e => Mala e R)).card ≤ P.card) :
    ∃ R ∈ P, ∀ e ∈ F, ¬ Mala e R := by
  by_contra hno
  push Not at hno
  have hpos : ∀ R ∈ P, 1 ≤ (F.filter (fun e => Mala e R)).card := fun R hR => by
    obtain ⟨e, he, hm⟩ := hno R hR
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hm⟩⟩
  have : (P.erase R₀).card ≤ ∑ R ∈ P.erase R₀, (F.filter (fun e => Mala e R)).card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun R hR => hpos R (mem_of_mem_erase hR)
  rw [← add_sum_erase P _ hR₀] at h
  rw [card_erase_of_mem hR₀] at this
  have := card_pos.mpr ⟨R₀, hR₀⟩
  omega

/-- Doble conteo: la suma de aristas malas es `F.card * c` si cada terna es mala en `c` partes. -/
lemma suma_malas {n k c : ℕ} (F : Finset (Finset (Fin n))) (h3 : ∀ e ∈ F, e.card = 3)
    (hc : ∀ e ∈ powersetCard 3 (univ : Finset (Fin n)),
      ((powersetCard k univ).filter (fun R => Mala e R)).card = c) :
    ∑ R ∈ powersetCard k (univ : Finset (Fin n)), (F.filter (fun e => Mala e R)).card = F.card * c := by
  simp only [card_filter]
  rw [sum_comm, card_eq_sum_ones, sum_mul, one_mul]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter]
  exact hc e (mem_powersetCard.mpr ⟨subset_univ _, h3 e he⟩)

/-- Suma de grados: `∑ₓ grado x = 3 · |F|`. -/
lemma suma_grados {n : ℕ} (F : Finset (Finset (Fin n))) (h3 : ∀ e ∈ F, e.card = 3) :
    ∑ x : Fin n, (F.filter (fun e => x ∈ e)).card = 3 * F.card := by
  simp only [card_filter]
  rw [sum_comm, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter, filter_mem_eq_inter, univ_inter, h3 e he]

/-- El caso de 9 vértices: con grados ≥ 2 y a lo más 6 aristas hay dos aristas disjuntas. -/
lemma dos_disjuntas (F : Finset (Finset (Fin 9))) (h3 : ∀ e ∈ F, e.card = 3) (h6 : F.card ≤ 6)
    (hgr : ∀ x : Fin 9, 2 ≤ (F.filter (fun e => x ∈ e)).card) :
    ∃ e ∈ F, ∃ f ∈ F, e ≠ f ∧ Disjoint e f := by
  have hs := suma_grados F h3
  -- todos los grados valen 2 y hay 6 aristas
  have hle : ∑ x : Fin 9, 2 ≤ ∑ x : Fin 9, (F.filter (fun e => x ∈ e)).card := sum_le_sum fun x _ => hgr x
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have h6' : F.card = 6 := by omega
  have hdos : ∀ x : Fin 9, (F.filter (fun e => x ∈ e)).card = 2 := by
    by_contra hx
    push Not at hx
    obtain ⟨x, hx⟩ := hx
    have hlt : ∑ y : Fin 9, 2 < ∑ y : Fin 9, (F.filter (fun e => y ∈ e)).card :=
      sum_lt_sum (fun y _ => hgr y) ⟨x, mem_univ _, lt_of_le_of_ne (hgr x) (Ne.symm hx)⟩
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  obtain ⟨e, he⟩ : F.Nonempty := card_pos.mp (by omega)
  -- las aristas que cortan a `e`, sin `e`, son a lo más 3
  have hcorta : ((F.erase e).filter (fun f => ¬ Disjoint e f)).card ≤ 3 := by
    have hsub : (F.erase e).filter (fun f => ¬ Disjoint e f) ⊆
        e.biUnion (fun x => (F.filter (fun f => x ∈ f)).erase e) := by
      intro f hf
      obtain ⟨hfe, hnd⟩ := mem_filter.mp hf
      obtain ⟨x, hxe, hxf⟩ := not_disjoint_iff.mp hnd
      exact mem_biUnion.mpr ⟨x, hxe, mem_erase.mpr ⟨ne_of_mem_erase hfe,
        mem_filter.mpr ⟨mem_of_mem_erase hfe, hxf⟩⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
    calc ∑ x ∈ e, ((F.filter (fun f => x ∈ f)).erase e).card
        = ∑ x ∈ e, 1 := sum_congr rfl fun x hx => by
          rw [card_erase_of_mem (mem_filter.mpr ⟨he, hx⟩), hdos x]
      _ = 3 := by rw [sum_const, h3 e he, smul_eq_mul, mul_one]
  have hresto : 0 < ((F.erase e).filter (fun f => Disjoint e f)).card := by
    have := card_filter_add_card_filter_not (s := F.erase e) (p := fun f => Disjoint e f)
    rw [card_erase_of_mem he, h6'] at this
    omega
  obtain ⟨f, hf⟩ := card_pos.mp hresto
  obtain ⟨hfe, hd⟩ := mem_filter.mp hf
  exact ⟨e, he, f, mem_of_mem_erase hfe, (ne_of_mem_erase hfe).symm, hd⟩

/-- Cada terna de `Fin 9` es mala en 21 de las 126 partes de 4 (1 que la contiene y 15 disjuntas,
contando con su complemento de 6: `C(6,1) + C(6,4)`). -/
lemma cuenta_nueve : ∀ e ∈ powersetCard 3 (univ : Finset (Fin 9)),
    ((powersetCard 4 univ).filter (fun R => Mala e R)).card = 21 := by
  decide +kernel

/-- Núcleo en `Fin n`: a lo más 6 ternas y todo vértice en dos aristas o más dan una `R` buena. -/
lemma nucleo (n : ℕ) (F : Finset (Finset (Fin n))) (h3 : ∀ e ∈ F, e.card = 3) (h6 : F.card ≤ 6)
    (hgr : ∀ x : Fin n, 2 ≤ (F.filter (fun e => x ∈ e)).card) :
    ∃ R : Finset (Fin n), ∀ e ∈ F, ¬ Mala e R := by
  have hs := suma_grados F h3
  have hle : ∑ x : Fin n, 2 ≤ ∑ x : Fin n, (F.filter (fun e => x ∈ e)).card := sum_le_sum fun x _ => hgr x
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hn : n ≤ 9 := by omega
  -- con menos de tres vértices no hay ternas
  by_cases hF : F = ∅
  · exact ⟨∅, by simp [hF]⟩
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hF
  have h3n : 3 ≤ n := by
    have := card_le_univ e₀
    rw [Fintype.card_fin, h3 e₀ he₀] at this
    exact this
  interval_cases n
  · obtain ⟨R, -, hR⟩ := existe_buena (powersetCard 1 univ) F (by
      rw [suma_malas (c := 0) F h3 (by decide), card_powersetCard, card_univ, Fintype.card_fin,
        show Nat.choose 3 1 = 3 from rfl]; omega)
    exact ⟨R, hR⟩
  · obtain ⟨R, -, hR⟩ := existe_buena (powersetCard 2 univ) F (by
      rw [suma_malas (c := 0) F h3 (by decide), card_powersetCard, card_univ, Fintype.card_fin,
        show Nat.choose 4 2 = 6 from rfl]; omega)
    exact ⟨R, hR⟩
  · obtain ⟨R, -, hR⟩ := existe_buena (powersetCard 2 univ) F (by
      rw [suma_malas (c := 1) F h3 (by decide), card_powersetCard, card_univ, Fintype.card_fin,
        show Nat.choose 5 2 = 10 from rfl]; omega)
    exact ⟨R, hR⟩
  · obtain ⟨R, -, hR⟩ := existe_buena (powersetCard 3 univ) F (by
      rw [suma_malas (c := 2) F h3 (by decide +kernel), card_powersetCard, card_univ, Fintype.card_fin,
        show Nat.choose 6 3 = 20 from rfl]; omega)
    exact ⟨R, hR⟩
  · obtain ⟨R, -, hR⟩ := existe_buena (powersetCard 3 univ) F (by
      rw [suma_malas (c := 5) F h3 (by decide +kernel), card_powersetCard, card_univ, Fintype.card_fin,
        show Nat.choose 7 3 = 35 from rfl]; omega)
    exact ⟨R, hR⟩
  · obtain ⟨R, -, hR⟩ := existe_buena (powersetCard 4 univ) F (by
      rw [suma_malas (c := 10) F h3 (by decide +kernel), card_powersetCard, card_univ, Fintype.card_fin,
        show Nat.choose 8 4 = 70 from rfl]; omega)
    exact ⟨R, hR⟩
  · obtain ⟨e, he, f, hf, hef, hd⟩ := dos_disjuntas F h3 h6 hgr
    -- un vértice fuera de `e ∪ f`
    obtain ⟨z, hz⟩ : ∃ z, z ∉ e ∪ f := by
      by_contra hno
      push Not at hno
      have : (univ : Finset (Fin 9)) ⊆ e ∪ f := fun z _ => hno z
      have := (card_le_card this).trans (card_union_le e f)
      rw [card_univ, Fintype.card_fin, h3 e he, h3 f hf] at this
      omega
    have hze : z ∉ e := fun h => hz (mem_union_left _ h)
    have hzf : z ∉ f := fun h => hz (mem_union_right _ h)
    have hR₀ : insert z e ∈ powersetCard 4 (univ : Finset (Fin 9)) :=
      mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem hze, h3 e he]⟩
    have h₀ : 2 ≤ (F.filter (fun g => Mala g (insert z e))).card := by
      have hsub : ({e, f} : Finset (Finset (Fin 9))) ⊆ F.filter (fun g => Mala g (insert z e)) := by
        intro g hg
        rcases mem_insert.mp hg with rfl | hg
        · exact mem_filter.mpr ⟨he, .inl (subset_insert _ _)⟩
        · rw [mem_singleton.mp hg]
          refine mem_filter.mpr ⟨hf, .inr ?_⟩
          rw [disjoint_insert_right]
          exact ⟨hzf, hd.symm⟩
      have := card_le_card hsub
      rwa [card_pair hef] at this
    obtain ⟨R, -, hR⟩ := existe_buena' (powersetCard 4 univ) F _ hR₀ h₀ (by
      rw [suma_malas (c := 21) F h3 cuenta_nueve, card_powersetCard, card_univ, Fintype.card_fin,
        show Nat.choose 9 4 = 126 from rfl]; omega)
    exact ⟨R, hR⟩

/-- Si todo vértice de una arista está en otra, la familia se reetiqueta a `Fin n` y vale `nucleo`. -/
lemma sin_hojas {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (h3 : ∀ e ∈ F, e.card = 3)
    (h6 : F.card ≤ 6) (hgr : ∀ e ∈ F, ∀ x ∈ e, ∃ e' ∈ F, x ∈ e' ∧ e' ≠ e) : F.HasPropertyB := by
  classical
  set U := F.biUnion id with hU
  have hsubU : ∀ e ∈ F, e ⊆ U := fun e he x hx => mem_biUnion.mpr ⟨e, he, hx⟩
  set q := U.equivFin
  let φ : Finset α → Finset (Fin U.card) := fun e => (U.attach.filter (fun x => x.1 ∈ e)).map q.toEmbedding
  have mem_φ : ∀ e (x : {x // x ∈ U}), q x ∈ φ e ↔ x.1 ∈ e := fun e x => by
    simp only [φ, mem_map_equiv, Equiv.symm_apply_apply, mem_filter, mem_attach, true_and]
  have mem_φ' : ∀ e (i : Fin U.card), i ∈ φ e ↔ (q.symm i).1 ∈ e := fun e i => by
    rw [← mem_φ, Equiv.apply_symm_apply]
  have φ_iny : ∀ e ∈ F, ∀ e' ∈ F, φ e = φ e' → e = e' := fun e he e' he' h => by
    ext x
    constructor
    · intro hx
      have := (mem_φ e ⟨x, hsubU e he hx⟩).mpr hx
      rw [h] at this
      exact (mem_φ e' _).mp this
    · intro hx
      have := (mem_φ e' ⟨x, hsubU e' he' hx⟩).mpr hx
      rw [← h] at this
      exact (mem_φ e _).mp this
  have card_φ : ∀ e ∈ F, (φ e).card = 3 := fun e he => by
    simp only [φ, card_map]
    rw [← h3 e he, ← card_map (Function.Embedding.subtype (· ∈ U))]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hsubU e he hx⟩, hx, rfl⟩
  set F' := F.image φ
  have h3' : ∀ e' ∈ F', e'.card = 3 := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    exact card_φ e he
  have h6' : F'.card ≤ 6 := card_image_le.trans h6
  have hgr' : ∀ i : Fin U.card, 2 ≤ (F'.filter (fun e' => i ∈ e')).card := fun i => by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp (q.symm i).2
    obtain ⟨e', he', hxe', hne⟩ := hgr e he _ hxe
    refine one_lt_card.mpr ⟨φ e, ?_, φ e', ?_, fun h => hne (φ_iny e' he' e he h.symm)⟩
    · exact mem_filter.mpr ⟨mem_image_of_mem _ he, (mem_φ' e i).mpr hxe⟩
    · exact mem_filter.mpr ⟨mem_image_of_mem _ he', (mem_φ' e' i).mpr hxe'⟩
  obtain ⟨R, hR⟩ := nucleo U.card F' h3' h6' hgr'
  refine ⟨fun x => if h : x ∈ U then (if q ⟨x, h⟩ ∈ R then 1 else 0) else 0, fun e he => ?_⟩
  have hb := hR (φ e) (mem_image_of_mem _ he)
  simp only [Mala, not_or, not_subset, not_disjoint_iff] at hb
  obtain ⟨⟨i, hiφ, hiR⟩, ⟨j, hjφ, hjR⟩⟩ := hb
  have hi := (mem_φ' e i).mp hiφ
  have hj := (mem_φ' e j).mp hjφ
  refine ⟨(q.symm j).1, hj, (q.symm i).1, hi, ?_⟩
  simp only [(q.symm j).2, (q.symm i).2, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply, hiR, hjR,
    ite_true, ite_false]
  decide

/-- Toda familia de a lo más 6 ternas tiene propiedad B. -/
theorem seis {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (F : Finset (Finset α)), F.card = k → (∀ e ∈ F, e.card = 3) → k ≤ 6 → F.HasPropertyB := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro F hk h3 h6
  by_cases hhoja : ∃ e ∈ F, ∃ x ∈ e, ∀ e' ∈ F, x ∈ e' → e' = e
  · obtain ⟨e, he, x, hx, hsolo⟩ := hhoja
    have hcard : (F.erase e).card < k := by rw [card_erase_of_mem he]; have := card_pos.mpr ⟨e, he⟩; omega
    obtain ⟨f, hf⟩ := ih _ hcard (F.erase e) rfl (fun e' he' => h3 e' (mem_of_mem_erase he'))
      (by rw [card_erase_of_mem he]; omega)
    obtain ⟨a, ha, hax⟩ := exists_mem_ne (by rw [h3 e he]; norm_num : 1 < e.card) x
    refine ⟨Function.update f x (if f a = 0 then 1 else 0), fun A hA => ?_⟩
    by_cases hAe : A = e
    · subst hAe
      refine ⟨x, hx, a, ha, ?_⟩
      rw [Function.update_self, Function.update_of_ne hax]
      split_ifs with h0 <;> [rw [h0]; skip] <;> [decide; omega]
    · obtain ⟨y, hy, z, hz, hyz⟩ := hf A (mem_erase.mpr ⟨hAe, hA⟩)
      have hxA : x ∉ A := fun h => hAe (hsolo A hA h)
      refine ⟨y, hy, z, hz, ?_⟩
      rw [Function.update_of_ne (fun h => hxA (by rw [← h]; exact hy)),
        Function.update_of_ne (fun h => hxA (by rw [← h]; exact hz))]
      exact hyz
  · push Not at hhoja
    exact sin_hojas F h3 (hk ▸ h6) fun e he x hx => by
      obtain ⟨e', he', hxe', hne⟩ := hhoja e he x hx
      exact ⟨e', he', hxe', hne⟩

/-- El plano de Fano. -/
def fano : Fin 7 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]

end Aportes.PropertyB3

open Filter Set

namespace PropertyBNumber

/-- An `n`-uniform finite set system that does not have Property B. -/
def IsCounterexample {m v : ℕ} (n : ℕ) (A : Fin m → Finset (Fin v)) : Prop :=
  (∀ i, (A i).card = n) ∧ ¬Finset.HasPropertyB (Finset.univ.image A)

/-- The possible edge counts of finite `n`-uniform hypergraphs without Property B. -/
def counterexampleSizes (n : ℕ) : Set ℕ :=
  {m | ∃ (v : ℕ) (A : Fin m → Finset (Fin v)), IsCounterexample n A}

/-- The Property B number `m(n)`: the minimum number of edges in an `n`-uniform hypergraph
without Property B. -/
noncomputable def propertyBNumber (n : ℕ) : ℕ :=
  sInf (counterexampleSizes n)

open Aportes.PropertyB3 in
/-- The third Property B number is `m(3) = 7`. -/
theorem propertyBNumber_three : propertyBNumber 3 = 7 := by
  have h7 : 7 ∈ PropertyBNumber.counterexampleSizes 3 :=
    ⟨7, fano, by decide, by unfold Finset.HasPropertyB; decide +kernel⟩
  unfold PropertyBNumber.propertyBNumber
  refine le_antisymm (Nat.sInf_le h7) (le_csInf ⟨7, h7⟩ fun m ⟨v, A, hc, hB⟩ => ?_)
  by_contra hm
  push Not at hm
  exact hB (seis _ (Finset.univ.image A) rfl (fun e he => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    exact hc i) (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]; omega)))

end PropertyBNumber

end
