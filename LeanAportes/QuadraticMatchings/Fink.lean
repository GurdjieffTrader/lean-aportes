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

public import LeanAportes.QuadraticMatchings.Split

@[expose] public section

/-! Certificates for spanning cycles given by a cyclic list of vertices, perfect matchings of `Q₂`,
and Fink's theorem: every perfect matching of `K(Q_k)`, `k ≥ 2`, extends to a Hamilton cycle by
edges of `Q_k`. -/

open Finset

namespace LeanAportes.QuadraticMatchings

instance instDecAdj (k : ℕ) : DecidableRel (hypercube k).Adj := fun u v =>
  inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

section cert

variable {V : Type*} [DecidableEq V]

instance instDecStep (F : Finset (Finset V)) : DecidableRel (Step F) := fun x y =>
  inferInstanceAs (Decidable (∃ e ∈ F, x ∈ e ∧ y ∈ e))

/-- Consecutive elements share an edge. -/
def chainOK (F : Finset (Finset V)) : List V → Bool
  | a :: b :: t => decide (Step F a b) && chainOK F (b :: t)
  | _ => true

lemma linked_of_chainOK (F : Finset (Finset V)) :
    ∀ (a : V) (t : List V), chainOK F (a :: t) = true → ∀ x ∈ a :: t, Linked F a x
  | a, [], _, x, hx => by
    rw [List.mem_singleton] at hx; subst hx; exact Linked.refl _ _
  | a, b :: t, h, x, hx => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Linked.refl _ _
    · exact (Linked.of_step h.1).trans (linked_of_chainOK F b t h.2 x hx)

/-- The edges of the closed walk through the list. -/
def cyc (l : List V) : Finset (Finset V) :=
  ((l.zip (l.rotate 1)).map (fun p => ({p.1, p.2} : Finset V))).toFinset

/-- A checkable certificate that the cyclic list `l` is a spanning cycle through `R`. -/
def CertOK [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset (Finset V))
    (l : List V) : Prop :=
  (∀ e ∈ cyc l, #e = 2) ∧ R ⊆ cyc l ∧
    (∀ e ∈ cyc l, e ∉ R → ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y) ∧
    (∀ v, deg (cyc l) v = 2) ∧ (∀ v, v ∈ l) ∧ chainOK (cyc l) l = true

instance [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset (Finset V))
    (l : List V) : Decidable (CertOK G R l) := by
  unfold CertOK; infer_instance

lemma CertOK.ext [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {R : Finset (Finset V)}
    {l : List V} (h : CertOK G R l) : Ext G univ R := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨cyc l, h1, fun _ _ => subset_univ _, h2, h3, fun v _ => h4 v, ?_⟩
  intro x _ y _
  match l, h5, h6 with
  | [], h5, _ => exact absurd (h5 x) (List.not_mem_nil)
  | a :: t, h5, h6 =>
    exact (linked_of_chainOK _ a t h6 x (h5 x)).symm.trans (linked_of_chainOK _ a t h6 y (h5 y))

end cert

section matchings

variable {V : Type*} [DecidableEq V]

lemma IsMatching.split {M : Finset (Finset V)} (hM : IsMatching M) {x : V} (hx : x ∈ verts M) :
    ∃ y, y ≠ x ∧ {x, y} ∈ M ∧ IsMatching (M.erase {x, y}) ∧
      verts (M.erase {x, y}) = ((verts M).erase x).erase y := by
  obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hM.1 e he)
  have key : ∃ y, y ≠ x ∧ ({a, b} : Finset V) = {x, y} := by
    rcases mem_insert.mp hxe with rfl | h
    · exact ⟨b, hab.symm, rfl⟩
    · rw [mem_singleton] at h; subst h; exact ⟨a, hab, pair_comm _ _⟩
  obtain ⟨y, hyx, hey⟩ := key
  rw [hey] at he
  refine ⟨y, hyx, he, hM.subset (erase_subset _ _), ?_⟩
  ext z
  simp only [mem_verts, mem_erase]
  constructor
  · rintro ⟨f, ⟨hf1, hf2⟩, hzf⟩
    have hd := hM.2 f hf2 {x, y} he hf1
    refine ⟨?_, ?_, f, hf2, hzf⟩
    · rintro rfl; exact disjoint_left.mp hd hzf (by simp)
    · rintro rfl; exact disjoint_left.mp hd hzf (mem_insert_self _ _)
  · rintro ⟨hzy, hzx, f, hf, hzf⟩
    refine ⟨f, ⟨?_, hf⟩, hzf⟩
    rintro rfl
    simp only [mem_insert, mem_singleton] at hzf
    rcases hzf with rfl | rfl <;> contradiction

lemma IsMatching.eq_of_verts_pair {M : Finset (Finset V)} (hM : IsMatching M) {a b : V}
    (hab : a ≠ b) (hv : verts M = {a, b}) : M = {{a, b}} := by
  have hsub : ∀ e ∈ M, e = {a, b} := by
    intro e he
    apply eq_of_subset_of_card_le
    · rw [← hv]; exact subset_verts he
    · rw [hM.1 e he, card_pair hab]
  have hne : M.Nonempty := by
    obtain ⟨e, he, _⟩ := mem_verts.mp (show a ∈ verts M by rw [hv]; exact mem_insert_self _ _)
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hne
  ext f
  simp only [mem_singleton]
  constructor
  · intro hf; exact hsub f hf
  · rintro rfl; rw [← hsub e he]; exact he

lemma IsMatching.eq_insert_erase {M : Finset (Finset V)} {e : Finset V} (he : e ∈ M) :
    M = insert e (M.erase e) := (insert_erase he).symm

end matchings

section cube

variable {k : ℕ}

lemma not_sub_half {e : Finset (Fin (k + 1) → Bool)} {x y : Fin (k + 1) → Bool} (hx : x ∈ e)
    (hy : y ∈ e) (h : x 0 ≠ y 0) (b : Bool) : ¬ e ⊆ half b := by
  intro hs
  exact h ((mem_half.mp (hs hx)).trans (mem_half.mp (hs hy)).symm)

lemma tail_image_half (b : Bool) : (half (k := k) b).image Fin.tail = univ := by
  rw [← image_cs_univ, image_image]
  conv_rhs => rw [← image_id (s := univ)]
  apply image_congr
  intro x _
  exact tail_cs b x

lemma card_half (b : Bool) : #(half (k := k) b) = 2 ^ k := by
  rw [← image_cs_univ, card_image_of_injective _ (cs_injective b), card_univ]
  simp

lemma image_perm_univ (σ : Equiv.Perm (Fin k)) :
    (univ : Finset (Fin k → Bool)).image (fun v => v ∘ σ) = univ :=
  image_univ_of_surjective (fun x => ⟨x ∘ σ.symm, by funext i; simp⟩)

lemma exists_swap_cross {x y : Fin (k + 1) → Bool} (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm (Fin (k + 1)), (x ∘ σ) 0 ≠ (y ∘ σ) 0 := by
  obtain ⟨d, hd⟩ : ∃ d, x d ≠ y d := by
    by_contra h; push Not at h; exact hxy (funext h)
  exact ⟨Equiv.swap 0 d, by simpa using hd⟩

end cube

/-- The vertices of `Q₂`. -/
def v2 (a b : Bool) : Fin 2 → Bool := ![a, b]

lemma q2_cases (y : Fin 2 → Bool) : y = v2 false false ∨ y = v2 false true ∨ y = v2 true false ∨
    y = v2 true true := by
  revert y; decide

lemma fink_two (M : Finset (Finset (Fin 2 → Bool))) (hM : IsMatching M) (hv : verts M = univ) :
    Ext (hypercube 2) univ M := by
  have hx : v2 false false ∈ verts M := by rw [hv]; exact mem_univ _
  obtain ⟨y, hyx, hyM, hM', hv'⟩ := hM.split hx
  rw [IsMatching.eq_insert_erase hyM]
  rw [hv] at hv'
  rcases q2_cases y with rfl | rfl | rfl | rfl
  · exact absurd rfl hyx
  · rw [hM'.eq_of_verts_pair (a := v2 true false) (b := v2 true true) (by decide)
      (by rw [hv']; decide)]
    exact CertOK.ext (l := [v2 false false, v2 false true, v2 true true, v2 true false]) (by decide)
  · rw [hM'.eq_of_verts_pair (a := v2 false true) (b := v2 true true) (by decide)
      (by rw [hv']; decide)]
    exact CertOK.ext (l := [v2 false false, v2 true false, v2 true true, v2 false true]) (by decide)
  · rw [hM'.eq_of_verts_pair (a := v2 false true) (b := v2 true false) (by decide)
      (by rw [hv']; decide)]
    exact CertOK.ext (l := [v2 false false, v2 true true, v2 false true, v2 true false]) (by decide)

/-- Fink's theorem: perfect matchings of `K(Q_k)` extend. -/
theorem fink : ∀ k, 2 ≤ k → ∀ M : Finset (Finset (Fin k → Bool)), IsMatching M →
    verts M = univ → Ext (hypercube k) univ M := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fink_two
  | succ k hk ih =>
    intro M hM hMv
    obtain ⟨e, he, -⟩ := mem_verts.mp (show (fun _ => false) ∈ verts M by rw [hMv]; exact mem_univ _)
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (hM.1 e he)
    obtain ⟨σ, hσ⟩ := exists_swap_cross hxy
    apply ext_of_perm σ
    have hMσ := hM.map (perm_injective σ)
    have hMσv : verts (M.image (image (fun v => v ∘ σ))) = univ := by
      rw [verts_map, hMv, image_perm_univ]
    have hxσ : x ∘ σ ∈ image (fun v => v ∘ σ) {x, y} := mem_image_of_mem _ (mem_insert_self _ _)
    have hyσ : y ∘ σ ∈ image (fun v => v ∘ σ) {x, y} := mem_image_of_mem _ (by simp)
    apply ext_split hMσ ⟨_, mem_image_of_mem _ he, not_sub_half hxσ hyσ hσ false,
      not_sub_half hxσ hyσ hσ true⟩
    · rw [hMσv, univ_inter, card_half]
      exact (Nat.even_pow' (by omega)).mpr even_two
    · intro M' hM' hv
      rw [hMσv, univ_inter, tail_image_half] at hv
      exact ih M' hM' hv
    · intro M' hM' hv
      rw [hMσv, univ_inter, tail_image_half] at hv
      exact ih M' hM' hv

end LeanAportes.QuadraticMatchings
