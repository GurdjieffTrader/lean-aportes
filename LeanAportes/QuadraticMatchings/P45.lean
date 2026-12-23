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

public import LeanAportes.QuadraticMatchings.Q4

@[expose] public section

/-! Lemma 4.4 (balancing along the first coordinate) and Proposition 4.5 of Dvořák and Fink:
every balanced matching of `K(Q_k)`, `k ≥ 3`, with at most eight edges extends. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {k : ℕ}

lemma sgn_cs_false (x : Fin k → Bool) : sgn (cs false x) = sgn x := by
  rw [sgn_cons]; simp

lemma sgn_cs_true (x : Fin k → Bool) : sgn (cs true x) = - sgn x := by
  rw [sgn_cons]; simp

/-- Splitting a count by the two signs. -/
lemma card_split_sgn (S : Finset (Fin k → Bool)) {q : ℤ} (hq : q = 1 ∨ q = -1) :
    #S = #(S.filter (sgn · = q)) + #(S.filter (sgn · = -q)) := by
  rw [← card_filter_add_card_filter_not (s := S) (fun v => sgn v = q)]
  congr 2
  apply filter_congr
  intro v _
  rcases sgn_eq_one_or v with h | h <;> rcases hq with rfl | rfl <;> simp [h]

lemma sum_split_sgn (S : Finset (Fin k → Bool)) {q : ℤ} (hq : q = 1 ∨ q = -1) :
    ∑ v ∈ S, sgn v = q * #(S.filter (sgn · = q)) - q * #(S.filter (sgn · = -q)) := by
  rw [← sum_filter_add_sum_filter_not S (sgn · = q)]
  rw [sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, nsmul_eq_mul]
  have : S.filter (fun v => ¬ sgn v = q) = S.filter (sgn · = -q) := by
    apply filter_congr
    intro v _
    rcases sgn_eq_one_or v with h | h <;> rcases hq with rfl | rfl <;> simp [h]
  rw [this, sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, nsmul_eq_mul]
  ring

lemma card_sgn_univ (hk : 1 ≤ k) {q : ℤ} (hq : q = 1 ∨ q = -1) :
    #((univ : Finset (Fin k → Bool)).filter (sgn · = q)) = 2 ^ (k - 1) := by
  have h1 := balanced_univ (k := k) (by omega)
  rw [Balanced, sum_split_sgn _ hq] at h1
  have h2 := card_split_sgn (univ : Finset (Fin k → Bool)) hq
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
  have h3 : (#((univ : Finset (Fin k → Bool)).filter (sgn · = q)) : ℤ) =
      #((univ : Finset (Fin k → Bool)).filter (sgn · = -q)) := by
    rcases hq with rfl | rfl
    · linarith
    · linarith
  have h4 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

lemma image_cs_filter (b : Bool) (S : Finset (Fin (k + 1) → Bool)) (P : (Fin (k + 1) → Bool) → Prop)
    [DecidablePred P] :
    #((S ∩ half b).filter P) = #((univ : Finset (Fin k → Bool)).filter (fun y => cs b y ∈ S ∧ P (cs b y))) := by
  have h : ((univ : Finset (Fin k → Bool)).filter (fun y => cs b y ∈ S ∧ P (cs b y))).image (cs b)
      = (S ∩ half b).filter P := by
    ext v
    simp only [mem_filter, mem_inter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨hyS, hP⟩, rfl⟩
      exact ⟨⟨hyS, cs_mem_half b y⟩, hP⟩
    · rintro ⟨⟨hvS, hvb⟩, hP⟩
      exact ⟨Fin.tail v, by rw [cs_tail hvb]; exact ⟨hvS, hP⟩, cs_tail hvb⟩
  rw [← h, card_image_of_injective _ (cs_injective b)]

/-- Lemma 4.4 of Dvořák and Fink along the first coordinate. -/
theorem balance0 (hk : 1 ≤ k) (M : Finset (Finset (Fin (k + 1) → Bool))) (hM : IsMatching M)
    (hb : Balanced (verts M)) (hsize : #M ≤ 2 ^ (k - 1)) :
    ∃ M' : Finset (Finset (Fin (k + 1) → Bool)), M ⊆ M' ∧ IsMatching M' ∧
      (∀ e ∈ M', e ∉ M → ∃ y, e = {cs false y, cs true y}) ∧
      ∀ b, Balanced (verts M' ∩ half b) ∧ #(verts M' ∩ half b) ≤ 2 * #M := by
  classical
  set V := verts M with hV
  -- choose the deficient sign `q` of the first half
  obtain ⟨q, hq, hle⟩ : ∃ q : ℤ, (q = 1 ∨ q = -1) ∧
      #((V ∩ half false).filter (sgn · = q)) ≤ #((V ∩ half false).filter (sgn · = -q)) := by
    by_cases h : #((V ∩ half false).filter (sgn · = 1)) ≤ #((V ∩ half false).filter (sgn · = -1))
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_neg]; omega⟩
  have hnq : -q = 1 ∨ -q = -1 := by rcases hq with rfl | rfl <;> simp
  set a0 := #((V ∩ half false).filter (sgn · = q))
  set b0 := #((V ∩ half false).filter (sgn · = -q))
  set a1 := #((V ∩ half true).filter (sgn · = q))
  set b1 := #((V ∩ half true).filter (sgn · = -q))
  have hVsplit : V = (V ∩ half false) ∪ (V ∩ half true) := by
    rw [← inter_union_distrib_left, half_union, inter_univ]
  have hVdisj : Disjoint (V ∩ half false) (V ∩ half true) :=
    half_disjoint.mono inter_subset_right inter_subset_right
  have hcardV : #V = 2 * #M := card_verts hM
  have hcount : a0 + b0 + a1 + b1 = 2 * #M := by
    rw [← hcardV, hVsplit, card_union_of_disjoint hVdisj, card_split_sgn (V ∩ half false) hq,
      card_split_sgn (V ∩ half true) hq]
    ring
  have hbal : a0 + a1 = b0 + b1 := by
    have h := hb
    rw [Balanced, hVsplit, sum_union hVdisj, sum_split_sgn _ hq, sum_split_sgn _ hq] at h
    have h' : q * ((a0 : ℤ) + a1 - b0 - b1) = 0 := by rw [← h]; ring
    have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
    have := (mul_eq_zero.mp h').resolve_left hq0
    omega
  set c := b0 - a0 with hc
  -- candidates
  set C := (univ : Finset (Fin k → Bool)).filter
    (fun y => sgn (cs false y) = q ∧ cs false y ∉ V ∧ cs true y ∉ V) with hC
  have hCcard : c ≤ #C := by
    set U := (univ : Finset (Fin k → Bool)).filter (fun y => sgn (cs false y) = q)
    have hU : #U = 2 ^ (k - 1) := by
      rw [← card_sgn_univ hk hq]; congr 1; apply filter_congr; intro y _; rw [sgn_cs_false]
    set E1 := (univ : Finset (Fin k → Bool)).filter (fun y => cs false y ∈ V ∧ sgn (cs false y) = q)
    set E2 := (univ : Finset (Fin k → Bool)).filter (fun y => cs true y ∈ V ∧ sgn (cs true y) = -q)
    have hE1 : #E1 = a0 := (image_cs_filter false V (sgn · = q)).symm
    have hE2 : #E2 = b1 := (image_cs_filter true V (sgn · = -q)).symm
    have hsub : U ⊆ C ∪ E1 ∪ E2 := by
      intro y hy
      have hyq := (mem_filter.mp hy).2
      by_cases h1 : cs false y ∈ V
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1, hyq⟩))
      by_cases h2 : cs true y ∈ V
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2, ?_⟩)
        rw [sgn_cs_true, ← sgn_cs_false, hyq]
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hyq, h1, h2⟩))
    have h1 := card_le_card hsub
    have h2 := card_union_le (C ∪ E1) E2
    have h3 := card_union_le C E1
    omega
  obtain ⟨Y, hYC, hYc⟩ := exists_subset_card_eq hCcard
  set NE := Y.image (fun y => ({cs false y, cs true y} : Finset (Fin (k + 1) → Bool))) with hNE
  have hYmem : ∀ y ∈ Y, sgn (cs false y) = q ∧ cs false y ∉ V ∧ cs true y ∉ V :=
    fun y hy => (mem_filter.mp (hYC hy)).2
  have hNEm : IsMatching NE := by
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨y, _, rfl⟩ := mem_image.mp he
      exact card_pair (cs_false_ne_true y y)
    · intro e he f hf hef
      obtain ⟨y, _, rfl⟩ := mem_image.mp he
      obtain ⟨y', _, rfl⟩ := mem_image.mp hf
      have hyy : y ≠ y' := by rintro rfl; exact hef rfl
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [mem_insert, mem_singleton] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with h | h
      · exact hyy (cs_injective false h)
      · exact cs_false_ne_true _ _ h
      · exact cs_false_ne_true _ _ h.symm
      · exact hyy (cs_injective true h)
  have hvNE : verts NE = Y.image (cs false) ∪ Y.image (cs true) := by
    ext v
    simp only [hNE, mem_verts, mem_image, mem_union]
    constructor
    · rintro ⟨e, ⟨y, hy, rfl⟩, hv⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨_, ⟨y, hy, rfl⟩, mem_insert_self _ _⟩
      · exact ⟨_, ⟨y, hy, rfl⟩, by simp⟩
  have hdVNE : Disjoint V (verts NE) := by
    rw [hvNE, Finset.disjoint_left]
    intro v hvV hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h; exact (hYmem y hy).2.1 hvV
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h; exact (hYmem y hy).2.2 hvV
  refine ⟨M ∪ NE, subset_union_left, hM.union_of_disjoint hNEm hdVNE, ?_, ?_⟩
  · intro e he heM
    rcases mem_union.mp he with h | h
    · exact absurd h heM
    · obtain ⟨y, _, rfl⟩ := mem_image.mp h; exact ⟨y, rfl⟩
  · have hv' : verts (M ∪ NE) = V ∪ (Y.image (cs false) ∪ Y.image (cs true)) := by
      rw [verts_union, hvNE]
    have hf : (Y.image (cs false) ∪ Y.image (cs true)) ∩ half false = Y.image (cs false) := by
      rw [union_inter_distrib_right, inter_eq_left.mpr (by
        intro v hv; obtain ⟨y, _, rfl⟩ := mem_image.mp hv; exact cs_mem_half _ _)]
      rw [disjoint_iff_inter_eq_empty.mp (by
        rw [Finset.disjoint_left]; intro v hv hv'
        obtain ⟨y, _, rfl⟩ := mem_image.mp hv; exact cs_not_mem_half true y hv'), union_empty]
    have ht : (Y.image (cs false) ∪ Y.image (cs true)) ∩ half true = Y.image (cs true) := by
      rw [union_inter_distrib_right, inter_eq_left.mpr (show Y.image (cs true) ⊆ half true by
        intro v hv; obtain ⟨y, _, rfl⟩ := mem_image.mp hv; exact cs_mem_half _ _)]
      rw [disjoint_iff_inter_eq_empty.mp (by
        rw [Finset.disjoint_left]; intro v hv hv'
        obtain ⟨y, _, rfl⟩ := mem_image.mp hv; exact cs_not_mem_half false y hv'), empty_union]
    have hdisjb : ∀ b, Disjoint (V ∩ half b) (Y.image (cs b)) := fun b =>
      hdVNE.mono inter_subset_left (by rw [hvNE]; cases b
                                       · exact subset_union_left
                                       · exact subset_union_right)
    have hsumY : ∀ b, ∑ v ∈ Y.image (cs b), sgn v = (if b then -q else q) * #Y := by
      intro b
      rw [sum_image (fun x _ y _ h => cs_injective b h)]
      rw [sum_congr rfl (fun y hy => show sgn (cs b y) = (if b then -q else q) by
        have := (hYmem y hy).1
        cases b
        · exact this
        · simp only [ite_true]; rw [sgn_cs_true, ← sgn_cs_false, this])]
      rw [sum_const, nsmul_eq_mul, mul_comm]
    intro b
    rw [hv', union_inter_distrib_right]
    cases b
    · rw [hf]
      refine ⟨?_, ?_⟩
      · rw [Balanced, sum_union (hdisjb false), sum_split_sgn _ hq, hsumY false, hYc]
        simp only [Bool.false_eq_true, ite_false]
        push_cast [hc]
        rw [Nat.cast_sub hle]; ring
      · rw [card_union_of_disjoint (hdisjb false), card_split_sgn _ hq,
          card_image_of_injective _ (cs_injective false), hYc]
        omega
    · rw [ht]
      refine ⟨?_, ?_⟩
      · rw [Balanced, sum_union (hdisjb true), sum_split_sgn _ hq, hsumY true, hYc]
        simp only [ite_true]
        have : (a1 : ℤ) = b1 + (b0 - a0) := by omega
        rw [hc, Nat.cast_sub hle]
        change q * (a1 : ℤ) - q * (b1 : ℤ) + -q * ((b0 : ℤ) - a0) = 0
        rw [this]; ring
      · rw [card_union_of_disjoint (hdisjb true), card_split_sgn _ hq,
          card_image_of_injective _ (cs_injective true), hYc]
        omega

lemma balanced_tail (b : Bool) {S : Finset (Fin (k + 1) → Bool)} (hS : S ⊆ half b)
    (hb : Balanced S) : Balanced (S.image Fin.tail) := by
  have hSeq : (S.image Fin.tail).image (cs b) = S := by
    rw [image_image]
    conv_rhs => rw [← image_id (s := S)]
    apply image_congr
    intro v hv
    exact cs_tail (hS hv)
  rw [← hSeq] at hb
  refine (balanced_image_iff (cs_injective b) (if b then -1 else 1) (by cases b <;> norm_num)
    (fun v => sgn_cons b v)).mp hb

lemma even_card_of_balanced {S : Finset (Fin k → Bool)} (hS : Balanced S) : Even #S := by
  have h1 := balanced_iff_card.mp hS
  have h2 := card_filter_add_card_filter_not (s := S) (fun v => sgn v = 1)
  exact ⟨#(S.filter (sgn · = 1)), by omega⟩

lemma balanced_perm (σ : Equiv.Perm (Fin k)) {S : Finset (Fin k → Bool)} (hS : Balanced S) :
    Balanced (S.image (fun v => v ∘ σ)) :=
  (balanced_image_iff (perm_injective σ) 1 (by norm_num) (fun v => by rw [sgn_perm, one_mul])).mpr hS

/-- Proposition 4.5 of Dvořák and Fink. -/
theorem p45 : ∀ k, 3 ≤ k → ∀ M : Finset (Finset (Fin k → Bool)), IsMatching M →
    Balanced (verts M) → #M ≤ 8 → Ext (hypercube k) univ M := by
  intro k hk
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · obtain rfl : k = 3 := by omega
    exact fun M hM hb _ => q3_ext M hM hb
  clear hk
  induction k, h4 using Nat.le_induction with
  | base => exact fun M hM hb _ => q4_ext M hM hb
  | succ k hk ih =>
    have hmain : ∀ M : Finset (Finset (Fin (k + 1) → Bool)), IsMatching M → Balanced (verts M) →
        #M ≤ 8 → M.Nonempty → Ext (hypercube (k + 1)) univ M := by
      intro M hM hb hcard hne
      obtain ⟨e, he⟩ := hne
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (hM.1 _ he)
      obtain ⟨σ, hσ⟩ := exists_swap_cross hxy
      apply ext_of_perm σ
      set Mσ := M.image (image (fun v => v ∘ σ)) with hMσdef
      have hMσ : IsMatching Mσ := hM.map (perm_injective σ)
      have hbσ : Balanced (verts Mσ) := by rw [verts_map]; exact balanced_perm σ hb
      have hcσ : #Mσ ≤ 8 := card_image_le.trans hcard
      have hpow : 8 ≤ 2 ^ (k - 1) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      obtain ⟨M', hMM', hM'm, hnew, hhalf⟩ := balance0 (by omega) Mσ hMσ hbσ (hcσ.trans hpow)
      have hxσ : x ∘ σ ∈ image (fun v => v ∘ σ) {x, y} := mem_image_of_mem _ (mem_insert_self _ _)
      have hyσ : y ∘ σ ∈ image (fun v => v ∘ σ) {x, y} := mem_image_of_mem _ (by simp)
      have hext : Ext (hypercube (k + 1)) univ M' := by
        apply ext_split hM'm ⟨_, hMM' (mem_image_of_mem _ he), not_sub_half hxσ hyσ hσ false,
          not_sub_half hxσ hyσ hσ true⟩
        · exact even_card_of_balanced (hhalf true).1
        all_goals
          intro M'' hM'' hv
          refine ih M'' hM'' ?_ ?_
        · rw [hv]; exact balanced_tail _ inter_subset_right (hhalf false).1
        · have h1 := card_verts hM''
          rw [hv, card_image_tail] at h1
          have h2 := (hhalf false).2
          omega
        · rw [hv]; exact balanced_tail _ inter_subset_right (hhalf true).1
        · have h1 := card_verts hM''
          rw [hv, card_image_tail] at h1
          have h2 := (hhalf true).2
          omega
      apply hext.drop hMM'
      intro f hf hfM a ha b hb' hab
      obtain ⟨z, rfl⟩ := hnew f hf hfM
      simp only [mem_insert, mem_singleton] at ha hb'
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd rfl hab
      · exact adj_cs_flip _
      · exact (adj_cs_flip _).symm
      · exact absurd rfl hab
    intro M hM hb hcard
    rcases M.eq_empty_or_nonempty with rfl | hne
    · set z : Fin k → Bool := fun _ => false
      have hadj := adj_cs_flip z
      apply ext_of_insert_short hadj
      apply hmain _ (IsMatching.insert_free hM (by simp [verts]) (by simp [verts])
        (cs_false_ne_true z z))
      · rw [verts_insert]
        have := balanced_insert_adj (S := ∅) (by simp [Balanced]) (notMem_empty _) (notMem_empty _)
          hadj
        convert this using 2
        simp [verts]
      · simp
      · exact ⟨_, mem_insert_self _ _⟩
    · exact hmain M hM hb hcard hne

end LeanAportes.QuadraticMatchings
