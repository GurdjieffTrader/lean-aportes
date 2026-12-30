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

public import LeanAportes.AcyclicIndex.Run
public import LeanAportes.AcyclicIndex.Counting

@[expose] public section

/-! Every finite graph with maximum degree `Δ ≥ 1` has a full colouring with `4Δ` colours that is
proper and has no bichromatic cycle. If not, the run would be injective, while its image is too
small. -/

namespace AcyclicIndex

open Finset SimpleGraph

/-- A record as an element of `Entry`. -/
noncomputable def toEntry (D N : ℕ) : Option (List ℕ) → Entry D N
  | none => none
  | some l =>
    if h : Even l.length ∧ 4 ≤ l.length ∧ l.length ≤ 2 * N ∧ ∀ x ∈ l, x < D then
      some ⟨⟨l.length / 2, by
          rw [Finset.mem_Icc]; constructor <;> omega⟩,
        fun i => ⟨l[i.1]'(by
          have := i.2; obtain ⟨k, hk⟩ := h.1; simp only at this; omega),
          h.2.2.2 _ (List.getElem_mem _)⟩⟩
    else none

/-- Back from `Entry` to a record. -/
def fromEntry {D N : ℕ} : Entry D N → Option (List ℕ)
  | none => none
  | some x => some (List.ofFn fun i => (x.2 i).1)

lemma toEntry_spec {D N : ℕ} (r : Option (List ℕ))
    (hr : ∀ l, r = some l → Even l.length ∧ 4 ≤ l.length ∧ l.length ≤ 2 * N ∧ ∀ x ∈ l, x < D) :
    fromEntry (toEntry D N r) = r ∧ (toEntry D N r).len = rlen r := by
  rcases r with _ | l
  · exact ⟨rfl, rfl⟩
  · have h := hr l rfl
    obtain ⟨k, hk⟩ := h.1
    simp only [toEntry, dif_pos h, fromEntry, Entry.len, rlen]
    refine ⟨?_, by omega⟩
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn]; omega
    · intro i h1 h2
      simp

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Bernoulli: `C (2D)^t < (2D+1)^t` for `t = 2DC`. -/
lemma pow_gap (D C : ℕ) (hD : 0 < D) :
    (C : ℝ) * (2 * D : ℝ) ^ (2 * D * C) < (2 * D + 1 : ℝ) ^ (2 * D * C) := by
  have hD' : (0 : ℝ) < 2 * D := by positivity
  have key : (2 * D + 1 : ℝ) ^ (2 * D * C) = (2 * D) ^ (2 * D * C) * (1 + 1 / (2 * D)) ^ (2 * D * C) := by
    rw [← mul_pow]; congr 1; field_simp
  have bern := one_add_mul_le_pow (a := 1 / (2 * (D : ℝ))) (by
    have : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
    linarith) (2 * D * C)
  have e : ((2 * D * C : ℕ) : ℝ) * (1 / (2 * D)) = C := by
    push_cast; field_simp
  rw [e] at bern
  rw [key]
  have hp : (0 : ℝ) < (2 * D) ^ (2 * D * C) := by positivity
  nlinarith

/-- The colouring exists. -/
theorem exists_full (hD : 0 < G.maxDegree) :
    ∃ Φ : PCol (4 * G.maxDegree) V, Good G Φ ∧ unc G Φ = ∅ := by
  classical
  by_contra hcon0
  have hcon : ∀ Φ : PCol (4 * G.maxDegree) V, Good G Φ → unc G Φ ≠ ∅ :=
    fun Φ hΦ h => hcon0 ⟨Φ, hΦ, h⟩
  set D := G.maxDegree with hDdef
  set K := 4 * D
  set R := 2 * D + 1
  set N := Fintype.card V
  have hK : 0 < K := by omega
  have hR : R + 2 * (G.maxDegree - 1) ≤ K := by omega
  set C := Fintype.card (PCol K V)
  set t := 2 * D * C
  let M : (Fin t → Fin R) → (Fin t → Entry D N) × PCol K V :=
    fun F => (fun i => toEntry D N ((run G K t F).2 i), (run G K t F).1)
  have hval : ∀ F : Fin t → Fin R, ∀ i l, (run G K t F).2 i = some l →
      Even l.length ∧ 4 ≤ l.length ∧ l.length ≤ 2 * N ∧ ∀ x ∈ l, x < D := by
    intro F i l h
    obtain ⟨-, -, -, hv⟩ := run_spec hK hR t F
    obtain ⟨a, b, c, d⟩ := hv i l h
    exact ⟨a, b, by omega, d⟩
  have hinj : Function.Injective M := by
    intro F F' h
    apply run_inj hK hR hcon t
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [M] at h1 h2
    refine Prod.ext h2 (funext fun i => ?_)
    have := congrArg fromEntry (congrFun h1 i)
    rwa [(toEntry_spec _ (hval F i)).1, (toEntry_spec _ (hval F' i)).1] at this
  have hmaps : ∀ F, M F ∈ (univ.filter (fun r : Fin t → Entry D N => ∑ i, (r i).len ≤ t)) ×ˢ
      (univ : Finset (PCol K V)) := by
    intro F
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, M]
    obtain ⟨-, -, hs, -⟩ := run_spec hK hR t F
    have hle : (unc G (run G K t F).1).card ≤ G.edgeFinset.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have : ∑ i, (toEntry D N ((run G K t F).2 i)).len = ∑ i, rlen ((run G K t F).2 i) :=
      Finset.sum_congr rfl fun i _ => (toEntry_spec _ (hval F i)).2
    rw [this]; omega
  have hcard := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin t → Fin R))) M
    (fun F _ => hmaps F) (fun F _ F' _ h => hinj h)
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hcard
  have hrec := card_records_le D N t hD
  have hcardR : ((R ^ t : ℕ) : ℝ) ≤ (2 * D) ^ t * C := by
    calc ((R ^ t : ℕ) : ℝ) ≤ (((univ.filter (fun r : Fin t → Entry D N => ∑ i, (r i).len ≤ t)).card
          * C : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ (2 * D) ^ t * C := by
        push_cast
        exact mul_le_mul_of_nonneg_right hrec (by positivity)
  have gap := pow_gap D C hD
  push_cast [R] at hcardR
  linarith

end AcyclicIndex
