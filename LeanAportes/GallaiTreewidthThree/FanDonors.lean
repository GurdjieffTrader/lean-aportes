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

public import LeanAportes.GallaiTreewidthThree.FanChain

@[expose] public section

/-! # Fan's Lemma 3.4, with several donors

Let `D` be a decomposition of `F`, `u` a vertex and `S` a set of non-neighbours of `u`. If the sum of the ends in
`S` exceeds the number of passing neighbours of `u` (those that are not an end of any path), some edge `s(u, b)`
with `b ∈ S` can be added without changing the number of paths; `b` loses an end and `u` gains it.

Proof: let `T` be the set reachable from `S` by runs. If some vertex of `T` is free, a chain without repetitions
joins it to `S` and the chain adds the edge. Otherwise, each end in `T` belongs to a path passing through `u`, and
its edge at `u` on the side of that end goes to a neighbour in `T` outside `S`; distinct ends give distinct edges.
This bounds the sum of ends in `T` by `|T \ S|`, which is at most the sum of ends in `T \ S` plus the passing
neighbours. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma IsDec.not_diag {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) (u : V) : s(u, u) ∉ F := by
  intro hm
  obtain ⟨P, hP, he⟩ := List.mem_flatMap.mp ((h.2.2 _).mpr hm)
  exact not_isDiag_of_mem_pedges (h.1 P hP).1 he (Sym2.mk_isDiag_iff.mpr rfl)

lemma exists_nodup_chain {R : V → V → Prop} {a b : V} (h : Relation.ReflTransGen R a b) :
    ∃ l, (a :: l).Nodup ∧ List.IsChain R (a :: l) ∧ (a :: l).getLast (List.cons_ne_nil a l) = b := by
  induction h with
  | refl => exact ⟨[], by simp, List.IsChain.singleton a, rfl⟩
  | @tail c d _ hcd ih =>
    obtain ⟨l, hnd, hch, hlast⟩ := ih
    by_cases hd : d ∈ a :: l
    · obtain ⟨M, N, hMN⟩ := List.append_of_mem hd
      have hpre : (M ++ [d]).Nodup ∧ List.IsChain R (M ++ [d]) := by
        rw [show a :: l = (M ++ [d]) ++ N by simp [hMN]] at hnd hch
        exact ⟨hnd.sublist (List.sublist_append_left _ _), hch.left_of_append⟩
      cases M with
      | nil =>
        have : a = d := (List.cons.inj hMN).1
        exact ⟨[], by simp, List.IsChain.singleton a, this⟩
      | cons m M' =>
        have hm : a = m := (List.cons.inj hMN).1
        subst hm
        exact ⟨M' ++ [d], hpre.1, hpre.2, by simp⟩
    · refine ⟨l ++ [d], ?_, ?_, by simp⟩
      · rw [← List.cons_append]
        exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy hxy => by
          simp at hy; subst hy; subst hxy; exact hd hx⟩
      · rw [← List.cons_append]
        refine hch.append (List.IsChain.singleton d) ?_
        intro x hx y hy
        simp at hy; subst hy
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l), hlast] at hx
        simp at hx; subst hx; exact hcd

lemma IsChain.mem_tail {R : V → V → Prop} : ∀ {a : V} {l : List V}, List.IsChain R (a :: l) →
    ∀ z ∈ l, ∃ y, R y z
  | _, [], _, z, hz => by simp at hz
  | a, b :: l, h, z, hz => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨a, h.1⟩
    · exact IsChain.mem_tail h.2 z hz

lemma sum_count_eq_countP (T : Finset V) : ∀ L : List V,
    ∑ x ∈ T, L.count x = L.countP (fun x => decide (x ∈ T))
  | [] => by simp
  | a :: L => by
    rw [List.countP_cons, ← sum_count_eq_countP T L]
    simp only [List.count_cons, Finset.sum_add_distrib, beq_iff_eq]
    congr 1
    rw [Finset.sum_ite_eq]
    simp

lemma countP_flatMap_le {α β γ : Type*} {p : α → Bool} {q : β → Bool} {f : γ → List α} {g : γ → List β} :
    ∀ l : List γ, (∀ x ∈ l, (f x).countP p ≤ (g x).countP q) → (l.flatMap f).countP p ≤ (l.flatMap g).countP q
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.flatMap_cons, List.countP_append]
    have := countP_flatMap_le l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega

lemma mem_pedges_of_orient {P X : List V} (hX : P = X ∨ P = X.reverse) {e : Sym2 V} (he : e ∈ pedges X) :
    e ∈ pedges P := by
  rcases hX with rfl | rfl
  · exact he
  · rw [pedges_reverse, List.mem_reverse]; exact he

/-- Fan's Lemma 3.4 with several donors. -/
theorem multi_donor [Fintype V] {F : Finset (Sym2 V)} {D : List (List V)} (h : IsDec F D) (u : V)
    (S : Finset V) (hSu : u ∉ S) (hSF : ∀ b ∈ S, s(u, b) ∉ F)
    (hlt : ((vs F).filter fun w => s(u, w) ∈ F ∧ ends D w = 0).card < ∑ b ∈ S, ends D b) :
    ∃ b ∈ S, ∃ D', IsDec (insert s(u, b) F) D' ∧ D'.length = D.length ∧
      ∀ v, ends D' v + (if v = b then 1 else 0) = ends D v + (if v = u then 1 else 0) := by
  classical
  set T : Finset V := univ.filter fun y => ∃ b ∈ S, Relation.ReflTransGen (Run D u) b y with hT
  have memT : ∀ {y}, y ∈ T ↔ ∃ b ∈ S, Relation.ReflTransGen (Run D u) b y := by intro y; simp [hT]
  have hST : S ⊆ T := fun b hb => memT.mpr ⟨b, hb, Relation.ReflTransGen.refl⟩
  have closed : ∀ {y z}, y ∈ T → Run D u y z → z ∈ T := by
    intro y z hy hr; obtain ⟨b, hb, hby⟩ := memT.mp hy; exact memT.mpr ⟨b, hb, hby.tail hr⟩
  have nbr : ∀ {z}, z ∈ T → z ∉ S → s(u, z) ∈ F := by
    intro z hz hzS
    obtain ⟨b, hb, hbz⟩ := memT.mp hz
    rcases hbz.cases_tail with rfl | ⟨c, -, hcz⟩
    · exact absurd hb hzS
    · exact hcz.mem_edge h
  have huT : u ∉ T := fun hu => by
    by_cases huS : u ∈ S
    · exact hSu huS
    · exact h.not_diag u (nbr hu huS)
  by_cases hfree : ∃ y ∈ T, Free D u y
  · obtain ⟨y, hy, hfy⟩ := hfree
    obtain ⟨b, hb, hby⟩ := memT.mp hy
    obtain ⟨l, hnd, hch, hlast⟩ := exists_nodup_chain hby
    have hu : u ∉ b :: l := by
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hSu hb
      · obtain ⟨y', hy'⟩ := IsChain.mem_tail hch u hm
        exact h.not_diag u (hy'.mem_edge h)
    exact ⟨b, hb, chain_add l h hnd hu (hSF b hb) hch (by rw [hlast]; exact hfy)⟩
  · exfalso
    push Not at hfree
    -- the end `a` of an orientation `X` of a path, if it is in `T`, gives a neighbour `w ∈ T \ S` before `u`
    have hedge : ∀ P ∈ D, ∀ X : List V, (P = X ∨ P = X.reverse) → ∀ a t, X = a :: t → a ∈ T →
        ∃ w M R, X = M ++ w :: u :: R ∧ w ∈ T \ S := by
      intro P hP X hX a t hXa haT
      have huX : u ∈ X := by
        by_contra hu
        apply hfree a haT
        refine ⟨P, hP, ?_, ?_⟩
        · rcases hX with rfl | rfl
          · exact hu
          · rwa [List.mem_reverse]
        · rcases hX with rfl | rfl
          · subst hXa; simp [endsL]
          · subst hXa; simp [endsL, List.getLast?_reverse]
      obtain ⟨L₁, R₁, hLR⟩ := List.append_of_mem huX
      rcases List.eq_nil_or_concat L₁ with rfl | ⟨M, w, rfl⟩
      · rw [hXa] at hLR
        have : a = u := (List.cons.inj hLR).1
        exact absurd (this ▸ haT) huT
      · have hX' : X = M ++ w :: u :: R₁ := by rw [hLR]; simp
        have hwT : w ∈ T := by
          cases M with
          | nil =>
            rw [hXa] at hX'
            have : a = w := (List.cons.inj hX').1
            exact this ▸ haT
          | cons m M' =>
            rw [hXa] at hX'
            have hm : a = m := (List.cons.inj hX').1
            subst hm
            refine closed haT ⟨P, hP, M', R₁, ?_⟩
            rcases hX with h1 | h1
            · left; rw [h1, hXa, hX']
            · right; rw [h1, hXa, hX']
        refine ⟨w, M, R₁, hX', Finset.mem_sdiff.mpr ⟨hwT, fun hwS => hSF w hwS ?_⟩⟩
        have hm : s(w, u) ∈ pedges X := by rw [hX']; exact mem_pedges_mid _ _ _ _
        rw [Sym2.eq_swap]; exact h.mem hP (mem_pedges_of_orient hX hm)
    -- bound per path
    set q : Sym2 V → Prop := fun e => ∃ w ∈ T \ S, e = s(u, w) with hq
    have hper : ∀ P ∈ D, (endsL P).countP (fun x => decide (x ∈ T)) ≤ (pedges P).countP (fun e => decide (q e)) := by
      intro P hP
      have hPP := h.1 P hP
      obtain ⟨a, t, rfl⟩ : ∃ a t, P = a :: t := by
        cases P with
        | nil => have := hPP.2; simp at this
        | cons a t => exact ⟨a, t, rfl⟩
      set z := (a :: t).getLast (List.cons_ne_nil a t) with hz
      have hends : endsL (a :: t) = [a, z] := by
        simp only [endsL, List.head?_cons, Option.toList_some, List.getLast?_eq_some_getLast (List.cons_ne_nil a t),
          hz]; rfl
      obtain ⟨b', t', hrev⟩ : ∃ b' t', (a :: t).reverse = b' :: t' := by
        cases hr : (a :: t).reverse with
        | nil => simp at hr
        | cons b' t' => exact ⟨b', t', rfl⟩
      have hb' : b' = z := by
        have := congrArg List.head? hrev
        rw [List.head?_reverse, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at this
        simp at this; rw [hz]; exact this.symm
      have qmem : ∀ w, w ∈ T \ S → q s(u, w) := fun w hw => ⟨w, hw, rfl⟩
      have hcnt1 : ∀ e, e ∈ pedges (a :: t) → q e → 1 ≤ (pedges (a :: t)).countP (fun e => decide (q e)) := by
        intro e he hqe
        exact List.countP_pos_iff.mpr ⟨e, he, by simpa using hqe⟩
      rw [hends, List.countP_cons, List.countP_cons, List.countP_nil]
      by_cases haT : a ∈ T <;> by_cases hzT : z ∈ T <;> simp only [haT, hzT, decide_true, decide_false,
        Bool.false_eq_true, ite_true, ite_false, ↓reduceIte] <;> try omega
      · -- both ends in `T`
        obtain ⟨w₁, M₁, R₁, h1, hw₁⟩ := hedge _ hP (a :: t) (Or.inl rfl) a t rfl haT
        obtain ⟨w₂, M₂, R₂, h2, hw₂⟩ := hedge _ hP ((a :: t).reverse) (Or.inr (by simp)) b' t' hrev (hb' ▸ hzT)
        have hnd := hPP.1
        have e2 : a :: t = R₂.reverse ++ u :: (w₂ :: M₂.reverse) := by
          rw [← List.reverse_reverse (a :: t), h2]; simp
        rw [show M₁ ++ w₁ :: u :: R₁ = (M₁ ++ [w₁]) ++ u :: R₁ by simp] at h1
        have hu1 : u ∉ M₁ ++ [w₁] := not_mem_left_of_nodup (h1 ▸ hnd)
        have hu2 : u ∉ R₂.reverse := not_mem_left_of_nodup (e2 ▸ hnd)
        obtain ⟨-, k2⟩ := append_cons_cancel (h1.symm.trans e2) hu1 hu2
        have hw12 : w₁ ≠ w₂ := by
          intro he; subst he
          have hnd' := h1 ▸ hnd
          rw [k2] at hnd'
          exact (List.nodup_append.mp hnd').2.2 w₁ (by simp) w₁ (by simp) rfl
        have hw1u : w₁ ≠ u := fun he => huT (he ▸ (Finset.mem_sdiff.mp hw₁).1)
        have hne : s(u, w₁) ≠ s(u, w₂) := by
          intro he
          rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨-, h⟩
          · exact hw12 h
          · exact hw1u h
        have hm1 : s(u, w₁) ∈ pedges (a :: t) := by
          rw [h1, show (M₁ ++ [w₁]) ++ u :: R₁ = M₁ ++ w₁ :: u :: R₁ by simp, Sym2.eq_swap]
          exact mem_pedges_mid _ _ _ _
        have hm2 : s(u, w₂) ∈ pedges (a :: t) := by
          rw [e2]; exact mem_pedges_mid _ _ _ _
        rw [List.countP_eq_length_filter]
        have hsub : ({s(u, w₁), s(u, w₂)} : Finset (Sym2 V)) ⊆
            ((pedges (a :: t)).filter (fun e => decide (q e))).toFinset := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · simpa using ⟨hm1, qmem _ hw₁⟩
          · simpa using ⟨hm2, qmem _ hw₂⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this
        have h4 := this.trans (List.toFinset_card_le _)
        omega
      · obtain ⟨w₁, M₁, R₁, h1, hw₁⟩ := hedge _ hP (a :: t) (Or.inl rfl) a t rfl haT
        have := hcnt1 _ (by rw [h1, Sym2.eq_swap]; exact mem_pedges_mid _ _ _ _) (qmem _ hw₁)
        omega
      · obtain ⟨w₂, M₂, R₂, h2, hw₂⟩ := hedge _ hP ((a :: t).reverse) (Or.inr (by simp)) b' t' hrev (hb' ▸ hzT)
        have e2 : a :: t = R₂.reverse ++ u :: (w₂ :: M₂.reverse) := by
          rw [← List.reverse_reverse (a :: t), h2]; simp
        have := hcnt1 _ (by rw [e2]; exact mem_pedges_mid _ _ _ _) (qmem _ hw₂)
        omega
    -- sum over the paths
    have hup1 : (D.flatMap endsL).countP (fun x => decide (x ∈ T)) ≤
        (D.flatMap pedges).countP (fun e => decide (q e)) := by
      exact countP_flatMap_le D hper
    have hup2 : (D.flatMap pedges).countP (fun e => decide (q e)) ≤ (T \ S).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.2.1.filter _)]
      refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun w => s(u, w)))
      intro e he
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨w, hw, rfl⟩ := he.2
      exact Finset.mem_image_of_mem _ hw
    have hsumT : ∑ x ∈ T, ends D x = (D.flatMap endsL).countP (fun x => decide (x ∈ T)) :=
      sum_count_eq_countP T _
    have hsplit := Finset.sum_sdiff (f := fun x => ends D x) hST
    -- lower bound on `T \ S`
    have hlow : (T \ S).card ≤ ∑ x ∈ T \ S, ends D x +
        ((vs F).filter fun w => s(u, w) ∈ F ∧ ends D w = 0).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := T \ S) (fun x => ends D x = 0)
      have h2 : ((T \ S).filter fun x => ends D x = 0).card ≤
          ((vs F).filter fun w => s(u, w) ∈ F ∧ ends D w = 0).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hx ⊢
        have hxF := nbr hx.1.1 hx.1.2
        exact ⟨mem_vs.mpr ⟨_, hxF, Sym2.mem_mk_right _ _⟩, hxF, hx.2⟩
      have h3 : ((T \ S).filter fun x => ¬ ends D x = 0).card ≤ ∑ x ∈ T \ S, ends D x := by
        rw [Finset.card_eq_sum_ones]
        calc ∑ x ∈ (T \ S).filter (fun x => ¬ ends D x = 0), 1
            ≤ ∑ x ∈ (T \ S).filter (fun x => ¬ ends D x = 0), ends D x :=
              Finset.sum_le_sum fun x hx => by
                simp only [Finset.mem_filter] at hx; omega
          _ ≤ ∑ x ∈ T \ S, ends D x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      omega
    omega

end LeanAportes.GallaiTwoDegenerate
