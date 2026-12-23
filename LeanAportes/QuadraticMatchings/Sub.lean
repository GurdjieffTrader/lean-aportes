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

public import LeanAportes.QuadraticMatchings.Glue

@[expose] public section

/-! Five-dimensional subcubes of `Q_{m+5}` (the last five coordinates vary), boxes along the first
`m` coordinates, and the gluing theorem over all subcubes (Theorem 5.3 of Dvořák and Fink, in the
form needed here). -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {m : ℕ}

/-- The vertex with outer part `q` and inner part `w`. -/
def ap (q : Fin m → Bool) (w : Fin 5 → Bool) : Fin (m + 5) → Bool := Fin.append q w

/-- The outer part of a vertex. -/
def lft (v : Fin (m + 5) → Bool) : Fin m → Bool := fun k => v (Fin.castAdd 5 k)

/-- The inner part of a vertex. -/
def rgt (v : Fin (m + 5) → Bool) : Fin 5 → Bool := fun a => v (Fin.natAdd m a)

@[simp] lemma ap_lft_rgt (v : Fin (m + 5) → Bool) : ap (lft v) (rgt v) = v :=
  Fin.append_castAdd_natAdd

@[simp] lemma lft_ap (q : Fin m → Bool) (w : Fin 5 → Bool) : lft (ap q w) = q := by
  funext k; simp [lft, ap]

@[simp] lemma rgt_ap (q : Fin m → Bool) (w : Fin 5 → Bool) : rgt (ap q w) = w := by
  funext a; simp [rgt, ap]

lemma ap_injective (q : Fin m → Bool) : Function.Injective (ap q) := by
  intro w w' h; rw [← rgt_ap q w, h, rgt_ap]

lemma ap_eq_iff {q q' : Fin m → Bool} {w w' : Fin 5 → Bool} : ap q w = ap q' w' ↔ q = q' ∧ w = w' := by
  constructor
  · intro h; exact ⟨by rw [← lft_ap q w, h, lft_ap], by rw [← rgt_ap q w, h, rgt_ap]⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma card_diff_ap (q q' : Fin m → Bool) (w w' : Fin 5 → Bool) :
    #{i | ap q w i ≠ ap q' w' i} = #{k | q k ≠ q' k} + #{a | w a ≠ w' a} := by
  rw [card_filter, card_filter, card_filter, Fin.sum_univ_add]
  simp [ap]

lemma adj_ap_right (q : Fin m → Bool) (w w' : Fin 5 → Bool) :
    (hypercube (m + 5)).Adj (ap q w) (ap q w') ↔ (hypercube 5).Adj w w' := by
  change #{i | _} = 1 ↔ #{a | _} = 1
  rw [card_diff_ap]; simp

lemma adj_ap_left (q q' : Fin m → Bool) (w : Fin 5 → Bool) :
    (hypercube (m + 5)).Adj (ap q w) (ap q' w) ↔ (hypercube m).Adj q q' := by
  change #{i | _} = 1 ↔ #{k | _} = 1
  rw [card_diff_ap]; simp

lemma sgn_ap (q : Fin m → Bool) (w : Fin 5 → Bool) : sgn (ap q w) = sgn q * sgn w := by
  simp only [sgn]
  rw [Fin.prod_univ_add]
  simp [ap]

/-- The subcube with outer part `q`. -/
def sub (q : Fin m → Bool) : Finset (Fin (m + 5) → Bool) := univ.filter (fun v => lft v = q)

lemma mem_sub {q : Fin m → Bool} {v : Fin (m + 5) → Bool} : v ∈ sub q ↔ lft v = q := by
  simp [sub]

lemma ap_mem_sub (q : Fin m → Bool) (w : Fin 5 → Bool) : ap q w ∈ sub q := by
  rw [mem_sub, lft_ap]

lemma image_ap_univ (q : Fin m → Bool) : univ.image (ap q) = sub q := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_sub]
  constructor
  · rintro ⟨w, rfl⟩; exact lft_ap q w
  · rintro rfl; exact ⟨rgt v, ap_lft_rgt v⟩

lemma rgt_injOn (q : Fin m → Bool) : Set.InjOn rgt (↑(sub q) : Set (Fin (m + 5) → Bool)) := by
  intro x hx y hy hxy
  have hx' : lft x = q := mem_sub.mp hx
  have hy' : lft y = q := mem_sub.mp hy
  rw [← ap_lft_rgt x, ← ap_lft_rgt y, hx', hy', hxy]

/-- Proposition 4.5 inside a subcube. -/
theorem p45_sub (q : Fin m → Bool) (R : Finset (Finset (Fin (m + 5) → Bool))) (hR : IsMatching R)
    (hRq : verts R ⊆ sub q) (hb : Balanced (verts R)) (hc : #R ≤ 8) :
    Ext (hypercube (m + 5)) (sub q) R := by
  set R' := R.image (image rgt) with hR'
  have hR'm : IsMatching R' := hR.map_injOn ((rgt_injOn q).mono (by exact_mod_cast hRq))
  have hinv : ∀ v ∈ verts R, ap q (rgt v) = v := by
    intro v hv; rw [← mem_sub.mp (hRq hv)]; exact ap_lft_rgt v
  have hvR : (verts R').image (ap q) = verts R := by
    rw [hR', verts_map, image_image]
    conv_rhs => rw [← image_id (s := verts R)]
    exact image_congr (fun v hv => hinv v hv)
  have hb' : Balanced (verts R') := by
    rw [← hvR] at hb
    exact (balanced_image_iff (ap_injective q) (sgn q) (sgn_sq q) (fun w => sgn_ap q w)).mp hb
  have h := (p45 5 (by norm_num) R' hR'm hb' (card_image_le.trans hc)).map (ap q) (ap_injective q)
    (fun x y hxy => (adj_ap_right q x y).mpr hxy)
  rwa [image_ap_univ, image_image_leftInv _ _ hinv] at h

/-- The box where the first `j` outer coordinates agree with `p`. -/
def box (j : ℕ) (p : Fin m → Bool) : Finset (Fin (m + 5) → Bool) :=
  univ.filter (fun v => ∀ k : Fin m, k.val < j → v (Fin.castAdd 5 k) = p k)

lemma mem_box {j : ℕ} {p : Fin m → Bool} {v : Fin (m + 5) → Bool} :
    v ∈ box j p ↔ ∀ k : Fin m, k.val < j → v (Fin.castAdd 5 k) = p k := by
  simp [box]

lemma box_m (p : Fin m → Bool) : box m p = sub p := by
  ext v
  rw [mem_box, mem_sub]
  constructor
  · intro h; funext k; exact h k k.2
  · rintro rfl k _; rfl

lemma box_zero (p : Fin m → Bool) : box 0 p = univ := by
  ext v; simp [mem_box]

lemma mem_box_succ {j : ℕ} (hj : j < m) {p : Fin m → Bool} {b : Bool} {v : Fin (m + 5) → Bool} :
    v ∈ box (j + 1) (Function.update p ⟨j, hj⟩ b) ↔
      v ∈ box j p ∧ v (Fin.castAdd 5 ⟨j, hj⟩) = b := by
  rw [mem_box, mem_box]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by omega)
      rwa [Function.update_of_ne (fun h => by rw [h] at hk; simp at hk)] at this
    · have := h ⟨j, hj⟩ (by simp)
      rwa [Function.update_self] at this
  · rintro ⟨h, hb⟩ k hk
    by_cases hkj : k = ⟨j, hj⟩
    · subst hkj; rw [Function.update_self]; exact hb
    · rw [Function.update_of_ne hkj]
      apply h k
      have : k.val ≠ j := fun h => hkj (Fin.ext h)
      omega

lemma box_split {j : ℕ} (hj : j < m) (p : Fin m → Bool) :
    box j p = box (j + 1) (Function.update p ⟨j, hj⟩ false) ∪
      box (j + 1) (Function.update p ⟨j, hj⟩ true) := by
  ext v
  rw [mem_union, mem_box_succ, mem_box_succ]
  cases v (Fin.castAdd 5 ⟨j, hj⟩) <;> simp

lemma box_disjoint {j : ℕ} (hj : j < m) (p : Fin m → Bool) :
    Disjoint (box (j + 1) (Function.update p ⟨j, hj⟩ false))
      (box (j + 1) (Function.update p ⟨j, hj⟩ true)) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_box_succ] at h1 h2
  rw [h1.2] at h2; exact absurd h2.2 (by decide)

lemma box_succ_subset {j : ℕ} (hj : j < m) (p : Fin m → Bool) (b : Bool) :
    box (j + 1) (Function.update p ⟨j, hj⟩ b) ⊆ box j p := by
  intro v hv; exact (mem_box_succ hj).mp hv |>.1

section gluing

variable (T : Finset (Fin (m + 5) → Bool))

lemma balanced_box (hT : ∀ q, Balanced (T ∩ sub q)) :
    ∀ d j, j + d = m → ∀ p, Balanced (T ∩ box j p) := by
  intro d
  induction d with
  | zero => intro j hj p; rw [show j = m by omega, box_m]; exact hT p
  | succ d ih =>
    intro j hjd p
    have hj : j < m := by omega
    rw [box_split hj, inter_union_distrib_left, Balanced,
      sum_union ((box_disjoint hj p).mono inter_subset_right inter_subset_right)]
    rw [ih (j + 1) (by omega), ih (j + 1) (by omega), add_zero]

/-- Theorem 5.3 of Dvořák and Fink, for the subcubes of the last five coordinates, with the
connectivity of the interconnection graph replaced by a fixed edge across every box. -/
theorem t53 (L : Finset (Finset (Fin (m + 5) → Bool)))
    (hT : ∀ q, Balanced (T ∩ sub q) ∧ #(T ∩ sub q) ≤ 16)
    (hH : ∀ j (hj : j < m), ∀ p, ∃ e ∈ L, e ⊆ box j p ∧
      ¬ e ⊆ box (j + 1) (Function.update p ⟨j, hj⟩ false) ∧
      ¬ e ⊆ box (j + 1) (Function.update p ⟨j, hj⟩ true)) :
    ∀ d j, j + d = m → ∀ p (R : Finset (Finset (Fin (m + 5) → Bool))), IsMatching R →
      verts R = T ∩ box j p → (∀ e ∈ L, e ⊆ box j p → e ∈ R) →
      Ext (hypercube (m + 5)) (box j p) R := by
  intro d
  induction d with
  | zero =>
    intro j hj p R hR hv _
    rw [show j = m by omega, box_m] at hv ⊢
    have hc := card_verts hR
    rw [hv] at hc
    refine p45_sub p R hR (by rw [hv]; exact inter_subset_right) (by rw [hv]; exact (hT p).1) ?_
    have := (hT p).2
    omega
  | succ d ih =>
    intro j hjd p R hR hv hL
    have hj : j < m := by omega
    set A := box (j + 1) (Function.update p ⟨j, hj⟩ false) with hA
    set B := box (j + 1) (Function.update p ⟨j, hj⟩ true) with hB
    have hAB : box j p = A ∪ B := box_split hj p
    rw [hAB]
    have hvA : verts R ∩ A = T ∩ A := by
      rw [hv, inter_assoc, inter_eq_right.mpr (box_succ_subset hj p false)]
    have hvB : verts R ∩ B = T ∩ B := by
      rw [hv, inter_assoc, inter_eq_right.mpr (box_succ_subset hj p true)]
    apply ext_glue (box_disjoint hj p) hR (by rw [hv, ← hAB]; exact inter_subset_right)
    · obtain ⟨e, he, hej, h1, h2⟩ := hH j hj p
      exact ⟨e, hL e he hej, h1, h2⟩
    · rw [hvB]
      exact even_card_of_balanced (balanced_box T (fun q => (hT q).1) d (j + 1) (by omega) _)
    · intro M' hM' hv' hsub
      apply ih (j + 1) (by omega) _ M' hM' (by rw [hv', hvA])
      intro e he heA
      exact hsub (mem_filter.mpr ⟨hL e he (heA.trans (box_succ_subset hj p false)), heA⟩)
    · intro M' hM' hv' hsub
      apply ih (j + 1) (by omega) _ M' hM' (by rw [hv', hvB])
      intro e he heB
      exact hsub (mem_filter.mpr ⟨hL e he (heB.trans (box_succ_subset hj p true)), heB⟩)

end gluing

end LeanAportes.QuadraticMatchings
