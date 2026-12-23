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

public import LeanAportes.QuadraticMatchings.Fink

@[expose] public section

/-! Lemma 4.2 of Dvořák and Fink: every balanced matching of `K(Q₃)` extends; moreover, if the
two free vertices are diametrical, a given short edge at one of them can be added. -/

open Finset

namespace LeanAportes.QuadraticMatchings

section bal

variable {k : ℕ}

instance instDecBalanced (S : Finset (Fin k → Bool)) : Decidable (Balanced S) :=
  inferInstanceAs (Decidable (∑ v ∈ S, sgn v = 0))

lemma sgn_eq_one_or (v : Fin k → Bool) : sgn v = 1 ∨ sgn v = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (sgn_sq v)

lemma balanced_iff_card {S : Finset (Fin k → Bool)} :
    Balanced S ↔ #(S.filter (sgn · = 1)) = #(S.filter (fun v => ¬ sgn v = 1)) := by
  rw [Balanced, ← sum_filter_add_sum_filter_not S (sgn · = 1)]
  rw [sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl (fun v hv => ((sgn_eq_one_or v).resolve_left (mem_filter.mp hv).2)),
    sum_const, nsmul_eq_mul, mul_neg, mul_one]
  omega

lemma balanced_univ (hk : 0 < k) : Balanced (univ : Finset (Fin k → Bool)) := by
  unfold Balanced sgn
  rw [← Fintype.piFinset_univ,
    ← prod_univ_sum (t := fun _ => univ) (f := fun _ b => if b = true then (-1 : ℤ) else 1)]
  apply prod_eq_zero (mem_univ ⟨0, hk⟩)
  simp

lemma balanced_compl (hk : 0 < k) {S : Finset (Fin k → Bool)} (hS : Balanced S) :
    Balanced (univ \ S) := by
  have h := balanced_univ hk
  unfold Balanced at *
  rw [sum_sdiff_eq_sub (subset_univ S), h, hS, sub_zero]

lemma balanced_insert_adj {S : Finset (Fin k → Bool)} (hS : Balanced S) {x y : Fin k → Bool}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : (hypercube k).Adj x y) :
    Balanced (insert x (insert y S)) := by
  have hne : x ≠ y := (hypercube k).ne_of_adj hxy
  unfold Balanced at *
  rw [sum_insert (by simp [hne, hx]), sum_insert hy, hS, sgn_of_adj hxy]
  ring

/-- Adding a short edge between two free vertices. -/
lemma IsMatching.insert_free {M : Finset (Finset (Fin k → Bool))} (hM : IsMatching M)
    {x y : Fin k → Bool} (hx : x ∉ verts M) (hy : y ∉ verts M) (hxy : x ≠ y) :
    IsMatching (insert {x, y} M) := by
  have h1 : IsMatching ({{x, y}} : Finset (Finset (Fin k → Bool))) :=
    ⟨fun e he => by rw [mem_singleton.mp he, card_pair hxy],
      fun e he f hf hef => absurd ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm) hef⟩
  have := h1.union_of_disjoint hM (by
    rw [Finset.disjoint_left]
    intro z hz hzM
    obtain ⟨e, he, hze⟩ := mem_verts.mp hz
    rw [mem_singleton.mp he] at hze
    simp only [mem_insert, mem_singleton] at hze
    rcases hze with rfl | rfl
    · exact hx hzM
    · exact hy hzM)
  rwa [singleton_union] at this

lemma verts_insert (M : Finset (Finset (Fin k → Bool))) (e : Finset (Fin k → Bool)) :
    verts (insert e M) = e ∪ verts M := by
  rw [← singleton_union, verts_union]; simp [verts]

lemma ext_of_insert_short {M : Finset (Finset (Fin k → Bool))} {x y : Fin k → Bool}
    (hxy : (hypercube k).Adj x y) (h : Ext (hypercube k) univ (insert {x, y} M)) :
    Ext (hypercube k) univ M := by
  apply h.drop (subset_insert _ _)
  intro e he heM a ha b hb hab
  have hex : e = {x, y} := by
    rcases mem_insert.mp he with h | h
    · exact h
    · exact absurd h heM
  subst hex
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact hxy
  · exact hxy.symm
  · exact absurd rfl hab

end bal

/-- Complement of a vertex. -/
def cmp {k : ℕ} (u : Fin k → Bool) : Fin k → Bool := fun i => !u i

/-- The vertices of `Q₃`. -/
def v3 (a b c : Bool) : Fin 3 → Bool := ![a, b, c]

lemma q3_free {S : Finset (Fin 3 → Bool)} (hS : Balanced S)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ (hypercube 3).Adj x y) :
    S = ∅ ∨ ∃ u, S = {u, cmp u} := by
  have F1 : ∀ a b c : Fin 3 → Bool, sgn a = 1 → sgn b = 1 → a ≠ b → ¬ sgn c = 1 →
      (hypercube 3).Adj a c ∨ (hypercube 3).Adj b c := by decide
  have F2 : ∀ a b c : Fin 3 → Bool, ¬ sgn a = 1 → ¬ sgn b = 1 → a ≠ b → sgn c = 1 →
      (hypercube 3).Adj a c ∨ (hypercube 3).Adj b c := by decide
  have F3 : ∀ a c : Fin 3 → Bool, sgn a = 1 → ¬ sgn c = 1 → ¬ (hypercube 3).Adj a c →
      c = cmp a := by decide
  rcases S.eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  right
  have hc := balanced_iff_card.mp hS
  set P := S.filter (sgn · = 1) with hP
  set Q := S.filter (fun v => ¬ sgn v = 1) with hQ
  have hPQ : #P + #Q = #S := card_filter_add_card_filter_not _
  have hSpos : 0 < #S := card_pos.mpr hne
  obtain ⟨c, hcQ⟩ : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, haP⟩ : P.Nonempty := card_pos.mp (by omega)
  have hP1 : #P ≤ 1 := by
    by_contra h
    obtain ⟨a', ha', b', hb', hab⟩ := one_lt_card.mp (by omega : 1 < #P)
    rcases F1 a' b' c (mem_filter.mp ha').2 (mem_filter.mp hb').2 hab (mem_filter.mp hcQ).2 with
      h | h
    · exact hind a' (mem_filter.mp ha').1 c (mem_filter.mp hcQ).1 h
    · exact hind b' (mem_filter.mp hb').1 c (mem_filter.mp hcQ).1 h
  have hPa : P = {a} := (card_eq_one.mp (show #P = 1 by have := card_pos.mpr ⟨a, haP⟩; omega)).elim
    (fun z hz => by rw [hz] at haP ⊢; rw [mem_singleton.mp haP])
  have hQc : Q = {c} := (card_eq_one.mp (show #Q = 1 by have := card_pos.mpr ⟨c, hcQ⟩; omega)).elim
    (fun z hz => by rw [hz] at hcQ ⊢; rw [mem_singleton.mp hcQ])
  have hcmp : c = cmp a := F3 a c (mem_filter.mp haP).2 (mem_filter.mp hcQ).2
    (hind a (mem_filter.mp haP).1 c (mem_filter.mp hcQ).1)
  refine ⟨a, ?_⟩
  rw [← filter_union_filter_not_eq (p := (sgn · = 1)) S, ← hP, ← hQ, hPa, hQc, hcmp]
  rfl

/-- The six vertices of `Q₃` other than `000` and `111`. -/
def mid3 : Finset (Fin 3 → Bool) :=
  {v3 true false false, v3 false true false, v3 false false true, v3 true true false,
    v3 true false true, v3 false true true}

set_option maxRecDepth 100000 in
theorem q3_diam0 (M : Finset (Finset (Fin 3 → Bool))) (hM : IsMatching M) (hv : verts M = mid3)
    (w : Fin 3 → Bool) (hw : (hypercube 3).Adj (v3 false false false) w) :
    Ext (hypercube 3) univ (insert {v3 false false false, w} M) := by
  obtain ⟨y, hyx, hyM, hM1, hv1⟩ := hM.split (x := v3 true false false) (by rw [hv]; decide)
  have hy : y ∈ verts M := mem_verts.mpr ⟨_, hyM, by simp⟩
  rw [hv] at hy hv1
  rcases (show ∀ y : Fin 3 → Bool, y ∈ mid3 → y ≠ v3 true false false → y = v3 false true false ∨ y = v3 false false true ∨ y = v3 true true false ∨ y = v3 true false true ∨ y = v3 false true true by decide) y hy hyx with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨y1, hyx1, hyM1, hM2, hv2⟩ := hM1.split (x := v3 false false true) (by rw [hv1]; decide)
    have hy1 : y1 ∈ verts (M.erase _) := mem_verts.mpr ⟨_, hyM1, by simp⟩
    rw [hv1] at hy1 hv2
    rcases (show ∀ y1 : Fin 3 → Bool, y1 ∈ (mid3.erase (v3 true false false)).erase (v3 false true false) → y1 ≠ v3 false false true → y1 = v3 true true false ∨ y1 = v3 true false true ∨ y1 = v3 false true true by decide) y1 hy1 hyx1 with rfl | rfl | rfl
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true false true) (b := v3 false true true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 true true true, v3 true false true, v3 false true true, v3 false true false, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 true true true, v3 false true true, v3 true false true, v3 true false false, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 true true true, v3 false true true, v3 true false true, v3 true false false, v3 false true false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true true false) (b := v3 false true true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true true true, v3 false true true, v3 true true false, v3 false true false, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true true true, v3 false true true, v3 true true false, v3 true false false, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true true true, v3 false true true, v3 true true false, v3 false true false, v3 true false false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true true false) (b := v3 true false true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 true true true, v3 true false true, v3 true true false, v3 false true false, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 true true true, v3 true false true, v3 true true false, v3 true false false, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 true true true, v3 true false true, v3 true true false, v3 false true false, v3 true false false]) (by decide)
  · obtain ⟨y1, hyx1, hyM1, hM2, hv2⟩ := hM1.split (x := v3 false true false) (by rw [hv1]; decide)
    have hy1 : y1 ∈ verts (M.erase _) := mem_verts.mpr ⟨_, hyM1, by simp⟩
    rw [hv1] at hy1 hv2
    rcases (show ∀ y1 : Fin 3 → Bool, y1 ∈ (mid3.erase (v3 true false false)).erase (v3 false false true) → y1 ≠ v3 false true false → y1 = v3 true true false ∨ y1 = v3 true false true ∨ y1 = v3 false true true by decide) y1 hy1 hyx1 with rfl | rfl | rfl
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true false true) (b := v3 false true true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false true false, v3 true true false, v3 true true true, v3 false true true, v3 true false true, v3 false false true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false false, v3 true false true, v3 false true true, v3 true true true, v3 true true false, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false false, v3 true false true, v3 false true true, v3 true true true, v3 true true false, v3 false true false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true true false) (b := v3 false true true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false true false, v3 true false true, v3 true true true, v3 true true false, v3 false true true, v3 false false true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false false, v3 true true false, v3 false true true, v3 true true true, v3 true false true, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false false, v3 true true false, v3 false true true, v3 true true true, v3 true false true, v3 false true false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true true false) (b := v3 true false true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false true false, v3 false true true, v3 true true true, v3 true true false, v3 true false true, v3 false false true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false false, v3 true false true, v3 true true false, v3 true true true, v3 false true true, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false false, v3 true false true, v3 true true false, v3 true true true, v3 false true true, v3 false true false]) (by decide)
  · obtain ⟨y1, hyx1, hyM1, hM2, hv2⟩ := hM1.split (x := v3 false true false) (by rw [hv1]; decide)
    have hy1 : y1 ∈ verts (M.erase _) := mem_verts.mpr ⟨_, hyM1, by simp⟩
    rw [hv1] at hy1 hv2
    rcases (show ∀ y1 : Fin 3 → Bool, y1 ∈ (mid3.erase (v3 true false false)).erase (v3 true true false) → y1 ≠ v3 false true false → y1 = v3 false false true ∨ y1 = v3 true false true ∨ y1 = v3 false true true by decide) y1 hy1 hyx1 with rfl | rfl | rfl
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true false true) (b := v3 false true true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true false, v3 false true true, v3 true false true, v3 true true true, v3 true true false, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false true false, v3 false false true, v3 false true true, v3 true false true, v3 true true true, v3 true true false, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true false, v3 false true true, v3 true false true, v3 true true true, v3 true true false, v3 true false false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 false false true) (b := v3 false true true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 false true false, v3 true false true, v3 true true true, v3 true true false, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 true true true, v3 true true false, v3 true false false, v3 true false true, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 false true false, v3 true false true, v3 true true true, v3 true true false, v3 true false false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 false false true) (b := v3 true false true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true true true, v3 false true true, v3 false true false, v3 true true false, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true false false, v3 true true false, v3 true true true, v3 false true true, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true false false, v3 true true false, v3 true true true, v3 false true true, v3 false true false]) (by decide)
  · obtain ⟨y1, hyx1, hyM1, hM2, hv2⟩ := hM1.split (x := v3 false true false) (by rw [hv1]; decide)
    have hy1 : y1 ∈ verts (M.erase _) := mem_verts.mpr ⟨_, hyM1, by simp⟩
    rw [hv1] at hy1 hv2
    rcases (show ∀ y1 : Fin 3 → Bool, y1 ∈ (mid3.erase (v3 true false false)).erase (v3 true false true) → y1 ≠ v3 false true false → y1 = v3 false false true ∨ y1 = v3 true true false ∨ y1 = v3 false true true by decide) y1 hy1 hyx1 with rfl | rfl | rfl
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true true false) (b := v3 false true true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true false, v3 false true true, v3 true true false, v3 true true true, v3 true false true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false true false, v3 false false true, v3 false true true, v3 true true false, v3 true true true, v3 true false true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true false, v3 false true true, v3 true true false, v3 true true true, v3 true false true, v3 true false false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 false false true) (b := v3 false true true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 false true false, v3 true true false, v3 true true true, v3 true false true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 true true true, v3 true false true, v3 true false false, v3 true true false, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true true, v3 false true false, v3 true true false, v3 true true true, v3 true false true, v3 true false false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 false false true) (b := v3 true true false) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 false true false, v3 false true true, v3 true true true, v3 true false true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 true false false, v3 true false true, v3 true true true, v3 false true true, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 false true false, v3 false true true, v3 true true true, v3 true false true, v3 true false false]) (by decide)
  · obtain ⟨y1, hyx1, hyM1, hM2, hv2⟩ := hM1.split (x := v3 false true false) (by rw [hv1]; decide)
    have hy1 : y1 ∈ verts (M.erase _) := mem_verts.mpr ⟨_, hyM1, by simp⟩
    rw [hv1] at hy1 hv2
    rcases (show ∀ y1 : Fin 3 → Bool, y1 ∈ (mid3.erase (v3 true false false)).erase (v3 false true true) → y1 ≠ v3 false true false → y1 = v3 false false true ∨ y1 = v3 true true false ∨ y1 = v3 true false true by decide) y1 hy1 hyx1 with rfl | rfl | rfl
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 true true false) (b := v3 true false true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true false, v3 true true false, v3 true false true, v3 true true true, v3 false true true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false true false, v3 false false true, v3 true false true, v3 true true false, v3 true true true, v3 false true true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 false true false, v3 true true false, v3 true false true, v3 true true true, v3 false true true, v3 true false false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 false false true) (b := v3 true false true) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true true true, v3 true true false, v3 false true false, v3 false true true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true false false, v3 false true true, v3 true true true, v3 true true false, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true false true, v3 true false false, v3 false true true, v3 true true true, v3 true true false, v3 false true false]) (by decide)
    · rw [IsMatching.eq_insert_erase hyM, IsMatching.eq_insert_erase hyM1, hM2.eq_of_verts_pair (a := v3 false false true) (b := v3 true true false) (by decide) (by rw [hv2]; decide)]
      rcases (show ∀ w : Fin 3 → Bool, (hypercube 3).Adj (v3 false false false) w → w = v3 true false false ∨ w = v3 false true false ∨ w = v3 false false true by decide) w hw with rfl | rfl | rfl
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 false true false, v3 true false true, v3 true true true, v3 false true true, v3 true false false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 true false false, v3 false true true, v3 true true true, v3 true false true, v3 false true false]) (by decide)
      · exact CertOK.ext (l := [v3 false false false, v3 false false true, v3 true true false, v3 false true false, v3 true false true, v3 true true true, v3 false true true, v3 true false false]) (by decide)


lemma tr_self {k : ℕ} (u : Fin k → Bool) : tr u u = fun _ => false := by funext i; simp [tr]

lemma tr_cmp {k : ℕ} (u : Fin k → Bool) : tr u (cmp u) = fun _ => true := by
  funext i; simp [tr, cmp]

lemma image_univ_erase {k : ℕ} (f : (Fin k → Bool) → (Fin k → Bool)) (hf : Function.Injective f)
    (a b : Fin k → Bool) :
    ((univ.erase a).erase b).image f = (univ.erase (f a)).erase (f b) := by
  rw [image_erase hf, image_erase hf, image_univ_of_surjective (Finite.surjective_of_injective hf)]

theorem q3_diam (u : Fin 3 → Bool) (M : Finset (Finset (Fin 3 → Bool))) (hM : IsMatching M)
    (hv : verts M = (univ.erase u).erase (cmp u)) (w : Fin 3 → Bool)
    (hw : (hypercube 3).Adj u w) : Ext (hypercube 3) univ (insert {u, w} M) := by
  apply ext_of_tr u
  rw [image_insert, image_insert, image_singleton, tr_self]
  have h0 : (fun _ => false : Fin 3 → Bool) = v3 false false false := by decide
  rw [h0]
  apply q3_diam0 _ (hM.map (tr_injective u))
  · rw [verts_map, hv, image_univ_erase _ (tr_injective u), tr_self, tr_cmp]; decide
  · rw [← h0, ← tr_self u]; exact (adj_tr_iff u u w).mpr hw

lemma balanced_pair_cmp (a : Fin 3 → Bool) : Balanced ({a, cmp a} : Finset (Fin 3 → Bool)) := by
  revert a; decide

/-- Lemma 4.2 of Dvořák and Fink. -/
theorem q3_ext : ∀ M : Finset (Finset (Fin 3 → Bool)), IsMatching M → Balanced (verts M) →
    Ext (hypercube 3) univ M := by
  suffices h : ∀ m, ∀ M : Finset (Finset (Fin 3 → Bool)), #(univ \ verts M) = m → IsMatching M →
      Balanced (verts M) → Ext (hypercube 3) univ M from fun M hM hb => h _ M rfl hM hb
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro M hm hM hb
  by_cases hadj : ∃ x ∈ univ \ verts M, ∃ y ∈ univ \ verts M, (hypercube 3).Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hadj
    have hx' : x ∉ verts M := (mem_sdiff.mp hx).2
    have hy' : y ∉ verts M := (mem_sdiff.mp hy).2
    have hne : x ≠ y := (hypercube 3).ne_of_adj hxy
    have hM' := hM.insert_free hx' hy' hne
    have hnot : ({x, y} : Finset _) ∉ M := fun h => hx' (mem_verts.mpr ⟨_, h, mem_insert_self _ _⟩)
    apply ext_of_insert_short hxy
    refine ih _ ?_ _ rfl hM' ?_
    · rw [← hm, card_univ_sdiff, card_univ_sdiff, card_verts hM', card_verts hM,
        card_insert_of_notMem hnot]
      have := card_le_univ (verts M)
      have h2 := card_verts hM
      have : #(verts M) < Fintype.card (Fin 3 → Bool) :=
        card_lt_univ_of_notMem hx'
      omega
    · rw [verts_insert]
      have := balanced_insert_adj hb hx' hy' hxy
      convert this using 2
      ext z; simp
  · push Not at hadj
    rcases q3_free (balanced_compl (by norm_num) hb) (fun x hx y hy => hadj x hx y hy) with
      h | ⟨u, hu⟩
    · apply fink 3 (by norm_num) M hM
      rw [sdiff_eq_empty_iff_subset] at h
      exact eq_univ_of_forall (fun v => h (mem_univ v))
    · have hv : verts M = (univ.erase u).erase (cmp u) := by
        rw [← Finset.sdiff_sdiff_eq_self (subset_univ (verts M)), hu]
        ext v; simp [and_comm]
      obtain ⟨w, hw⟩ : ∃ w, (hypercube 3).Adj u w :=
        (show ∀ u : Fin 3 → Bool, ∃ w, (hypercube 3).Adj u w by decide) u
      exact ext_of_insert_short hw (q3_diam u M hM hv w hw)

end LeanAportes.QuadraticMatchings
