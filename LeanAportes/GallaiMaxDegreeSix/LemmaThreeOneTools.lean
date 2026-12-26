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

public import LeanAportes.GallaiMaxDegreeSix.LiftTwo

@[expose] public section

/-! # Tools for Lemma 3.1: good components and odd ends -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## Degrees in the K-graphs -/

lemma deg_le_of_vs_sub {C : Finset (Sym2 V)} (hll : Loopless C) {S : Finset V} (hS : vs C ⊆ S) (hS5 : S.card ≤ 5)
    (x : V) : deg C x ≤ 4 := by
  by_cases hx : x ∈ vs C
  · have h1 := deg_le_erase hll x
    have h2 : ((vs C).erase x).card < (vs C).card := Finset.card_erase_lt_of_mem hx
    have h3 := Finset.card_le_card hS
    omega
  · have : deg C x = 0 := by
      unfold deg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hxe; exact hx (mem_vs.mpr ⟨e, he, hxe⟩)
    omega

lemma card_five_le (a b c d e : V) : ({a, b, c, d, e} : Finset V).card ≤ 5 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

lemma Kg.deg_le {C : Finset (Sym2 V)} (hC : Kg C) (x : V) : deg C x ≤ 4 := by
  rcases hC with ⟨a, b, c, hab, hbc, hac, rfl⟩ | ⟨a, b, c, d, e, h5, rfl⟩ | ⟨a, b, c, d, e, h5, rfl⟩
  · refine deg_le_of_vs_sub (S := {a, b, c, c, c}) ?_ ?_ (card_five_le _ _ _ _ _) x
    · intro f hf
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> simp [hab, hbc, hac]
    · intro t ht
      obtain ⟨f, hf, htf⟩ := mem_vs.mp ht
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp htf with rfl | rfl <;> simp
  · refine deg_le_of_vs_sub (S := {a, b, c, d, e}) ?_ ?_ (card_five_le _ _ _ _ _) x
    · intro f hf
      simp only [k5m, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [h5.uv, h5.ux, h5.uy, h5.uz, h5.vx, h5.vy, h5.vz, h5.xy, h5.xz, h5.yz]
    · intro t ht
      obtain ⟨f, hf, htf⟩ := mem_vs.mp ht
      simp only [k5m, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases Sym2.mem_iff.mp htf with rfl | rfl <;> simp
  · refine deg_le_of_vs_sub (S := {a, b, c, d, e}) ?_ vs_k5_sub (card_five_le _ _ _ _ _) x
    intro f hf
    simp only [k5, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h5.uv, h5.ux, h5.uy, h5.uz, h5.vx, h5.vy, h5.vz, h5.xy, h5.xz, h5.yz]

lemma not_kg_of_deg {C : Finset (Sym2 V)} {x : V} (h : 5 ≤ deg C x) : ¬ Kg C := fun hC => by
  have := hC.deg_le x; omega

/-! ## Unions of components -/

lemma deg_cc_self (G : Finset (Sym2 V)) (a : V) : deg (cc G a) a = deg G a := deg_cc a

lemma disj_of_closed {G Y : Finset (Sym2 V)} (hcl : ∀ x ∈ vs Y, cc G x ⊆ Y) : Disjoint (vs Y) (vs (G \ Y)) := by
  rw [Finset.disjoint_left]
  intro x hxY hxR
  obtain ⟨e, he, hxe⟩ := mem_vs.mp hxR
  obtain ⟨heG, heY⟩ := Finset.mem_sdiff.mp he
  exact heY (hcl x hxY (edge_mem_comp heG hxe SimpleGraph.Reachable.rfl))

lemma split_closed {G Y : Finset (Sym2 V)} (hYG : Y ⊆ G) (hcl : ∀ x ∈ vs Y, cc G x ⊆ Y) :
    (vs G).card = (vs Y).card + (vs (G \ Y)).card := by
  rw [← Finset.card_union_of_disjoint (disj_of_closed hcl), ← vs_union, Finset.union_sdiff_of_subset hYG]

lemma deg_closed {G Y : Finset (Sym2 V)} (hYG : Y ⊆ G) (hcl : ∀ x ∈ vs Y, cc G x ⊆ Y) {a : V} (ha : a ∈ vs Y) :
    deg Y a = deg G a := by
  refine le_antisymm (deg_mono hYG a) (Finset.card_le_card fun e he => ?_)
  rw [Finset.mem_filter] at he ⊢
  exact ⟨hcl a ha (edge_mem_comp he.1 he.2 SimpleGraph.Reachable.rfl), he.2⟩

namespace MinCE6

variable {F : Finset (Sym2 V)}

/-- The components of `G` that pass through `A` and are not K-graphs are decomposed together. -/
theorem comps_dec (h : MinCE6 F) {G : Finset (Sym2 V)} (hok : Ok6 G) (hlt : G.card < F.card) :
    ∀ A : List V, (∀ a ∈ A, a ∈ vs G ∧ ¬ Kg (cc G a)) →
    ∃ Y D, Y ⊆ G ∧ IsDec Y D ∧ 2 * D.length ≤ (vs Y).card ∧ (∀ a ∈ A, a ∈ vs Y) ∧
      ∀ x ∈ vs Y, cc G x ⊆ Y
  | [], _ => ⟨∅, [], Finset.empty_subset _, IsDec.empty, by simp, by simp, fun x hx => by simp [vs] at hx⟩
  | a :: A, hA => by
    obtain ⟨Y, D, hYG, hD, hl, hAY, hcl⟩ := comps_dec h hok hlt A fun b hb => hA b (List.mem_cons_of_mem _ hb)
    obtain ⟨haG, hak⟩ := hA a List.mem_cons_self
    by_cases haY : a ∈ vs Y
    · exact ⟨Y, D, hYG, hD, hl, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        exacts [haY, hAY b hb], hcl⟩
    set C := cc G a with hCdef
    have hCG : C ⊆ G := comp_subset _ _
    have hCg : Good C := by
      rcases h.ih C (lt_of_le_of_lt (Finset.card_le_card hCG) hlt) (hok.mono hCG) (conn_cc _ _) with hg | hk
      exacts [hg, absurd hk hak]
    obtain ⟨DC, hDC, hlC⟩ := hCg
    have hvdis : Disjoint (vs Y) (vs C) := by
      rw [Finset.disjoint_left]
      intro x hxY hxC
      have := hcl x hxY
      rw [cc_eq_of_vs hxC] at this
      exact haY (vs_mono this (self_mem_vs_comp haG))
    have hdis : Disjoint Y C := by
      rw [Finset.disjoint_left]
      intro e heY heC
      obtain ⟨x, hx⟩ : ∃ x, x ∈ e := ⟨e.out.1, Sym2.out_fst_mem e⟩
      exact Finset.disjoint_left.mp hvdis (mem_vs.mpr ⟨e, heY, hx⟩) (mem_vs.mpr ⟨e, heC, hx⟩)
    refine ⟨Y ∪ C, D ++ DC, Finset.union_subset hYG hCG, hD.append hDC hdis, ?_, fun b hb => ?_, fun x hx => ?_⟩
    · rw [List.length_append, vs_union, Finset.card_union_of_disjoint hvdis]
      have : 2 * DC.length ≤ (vs C).card := by
        have := Nat.mul_le_mul_left 2 hlC
        have := Nat.mul_div_le (vs C).card 2
        omega
      omega
    · rw [vs_union]
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Finset.mem_union_right _ (self_mem_vs_comp haG)
      · exact Finset.mem_union_left _ (hAY b hb)
    · rw [vs_union] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (hcl x hx).trans Finset.subset_union_left
      · rw [cc_eq_of_vs hx]; exact Finset.subset_union_right

end MinCE6

/-! ## Extending paths at vertices of odd degree -/

lemma IsDec.grow_end {F : Finset (Sym2 V)} {P : List V} {D : List (List V)} (h : IsDec F (P :: D)) {a z : V}
    (ha : a ∈ endsL P) (hzP : z ∉ P) (hf : s(z, a) ∉ F) : ∃ P', IsDec (insert s(z, a) F) (P' :: D) := by
  obtain ⟨P1, h1, hl, hz1⟩ : ∃ P1, IsDec F (P1 :: D) ∧ P1.getLast? = some a ∧ z ∉ P1 := by
    simp only [endsL, List.mem_append, Option.mem_toList] at ha
    rcases ha with h' | h'
    · exact ⟨P.reverse, h.reverse_head, by rw [List.getLast?_reverse]; exact h', by simpa using hzP⟩
    · exact ⟨P, h, h', hzP⟩
  have hP1 := h1.1 _ List.mem_cons_self
  obtain ⟨q, R, rfl⟩ : ∃ q R, P1 = q :: R := by
    rcases P1 with _ | ⟨q, R⟩
    · exact absurd hP1.2 (by simp)
    · exact ⟨q, R, rfl⟩
  obtain ⟨Q, t, rfl⟩ : ∃ Q t, R = Q ++ [t] := by
    rcases R.eq_nil_or_concat with rfl | ⟨Q, t, rfl⟩
    · exact absurd hP1.2 (by simp)
    · exact ⟨Q, t, by simp⟩
  have hta : t = a := by
    rw [show q :: (Q ++ [t]) = (q :: Q) ++ [t] by simp, glast, Option.some.injEq] at hl
    exact hl
  subst hta
  exact ⟨_, IsDec.snoc (by simpa using h1) (by simpa using hz1) hf⟩

lemma endsL_two {P : List V} {a b x : V} (ha : a ∈ endsL P) (hb : b ∈ endsL P) (hab : a ≠ b) (hx : x ∈ endsL P) :
    x = a ∨ x = b := by
  unfold endsL at ha hb hx
  generalize P.head? = o1 at ha hb hx
  generalize P.getLast? = o2 at ha hb hx
  rcases o1 with _ | h0 <;> rcases o2 with _ | l0 <;> simp at ha hb hx
  all_goals (try (rcases ha with rfl | rfl)) <;> (try (rcases hb with rfl | rfl)) <;>
    (try (rcases hx with rfl | rfl)) <;> simp_all

/-- Three vertices of odd degree: two of them are ends of distinct paths and are extended to `z`. -/
theorem ext_three {C : Finset (Sym2 V)} {D : List (List V)} (h : IsDec C D) {a b c z : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : deg C a % 2 = 1) (hb : deg C b % 2 = 1) (hc : deg C c % 2 = 1)
    (hz : z ∉ vs C) :
    (∃ D', IsDec (insert s(z, a) (insert s(z, b) C)) D' ∧ D'.length = D.length) ∨
    (∃ D', IsDec (insert s(z, a) (insert s(z, c) C)) D' ∧ D'.length = D.length) := by
  have epos : ∀ x, deg C x % 2 = 1 → 0 < ends D x := fun x hx => by
    have := h.ends_parity x; omega
  obtain ⟨P, hPD, haP⟩ : ∃ P ∈ D, a ∈ endsL P := by
    have hpos := epos a ha
    unfold ends at hpos
    exact List.mem_flatMap.mp (List.count_pos_iff.mp hpos)
  have h1 : IsDec C (P :: D.erase P) := h.perm (List.perm_cons_erase hPD)
  have hzv : ∀ Q ∈ D, z ∉ Q := fun Q hQ hm => hz (h.vmem hQ hm)
  have hzC : ∀ x, s(z, x) ∉ C := fun x hm => hz (mem_vs.mpr ⟨_, hm, Sym2.mem_mk_left _ _⟩)
  obtain ⟨P', h2⟩ := h1.grow_end haP (hzv P hPD) (hzC a)
  have hlen : (D.erase P).length + 1 = D.length := by
    rw [List.length_erase_of_mem hPD]; have := List.length_pos_of_mem hPD; omega
  have second : ∀ d, d ≠ a → ∀ Q ∈ D.erase P, d ∈ endsL Q →
      ∃ D', IsDec (insert s(z, a) (insert s(z, d) C)) D' ∧ D'.length = D.length := by
    intro d hda Q hQ hdQ
    have h3 : IsDec (insert s(z, a) C) (Q :: P' :: (D.erase P).erase Q) :=
      h2.perm (((List.perm_cons_erase hQ).cons P').trans (List.Perm.swap Q P' _))
    have hf : s(z, d) ∉ insert s(z, a) C := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => hda (by rcases Sym2.eq_iff.mp e with ⟨-, e⟩ | ⟨e1, e2⟩ <;> [exact e; exact e2.trans e1]),
        hzC d⟩
    obtain ⟨Q', h4⟩ := h3.grow_end hdQ (hzv Q (List.mem_of_mem_erase hQ)) hf
    refine ⟨Q' :: P' :: (D.erase P).erase Q, by rw [Finset.insert_comm]; exact h4, ?_⟩
    rw [List.length_cons, List.length_cons, List.length_erase_of_mem hQ]
    have := List.length_pos_of_mem hQ; omega
  have eD : ∀ x, ends D x = (endsL P).count x + ends (D.erase P) x := fun x => by
    rw [ends_perm (List.perm_cons_erase hPD), ends_cons]
  have pick : ∀ d, 0 < ends (D.erase P) d → ∃ Q ∈ D.erase P, d ∈ endsL Q := fun d hd => by
    unfold ends at hd; exact List.mem_flatMap.mp (List.count_pos_iff.mp hd)
  by_cases hbE : 0 < ends (D.erase P) b
  · obtain ⟨Q, hQ, hbQ⟩ := pick b hbE
    exact Or.inl (second b hab.symm Q hQ hbQ)
  · have hbP : b ∈ endsL P := by
      have := eD b; have := h.ends_parity b
      exact List.count_pos_iff.mp (by omega)
    have hcP : (endsL P).count c = 0 := List.count_eq_zero.mpr fun hm => by
      rcases endsL_two haP hbP hab hm with rfl | rfl
      exacts [hac rfl, hbc rfl]
    have hcE : 0 < ends (D.erase P) c := by
      have := eD c; have := h.ends_parity c; omega
    obtain ⟨Q, hQ, hcQ⟩ := pick c hcE
    exact Or.inr (second c hac.symm Q hQ hcQ)

namespace MinCE6

variable {F : Finset (Sym2 V)}

/-- Closing with an already solved region `H` (good components of `G` and extended paths) and the element `T`. -/
theorem close_Y (h : MinCE6 F) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F)
    {G Y H : Finset (Sym2 V)} {D : List (List V)} (hHF : H ⊆ F) (hD : IsDec H D) (hl : 2 * D.length ≤ (vs Y).card)
    (hdis : ∀ f ∈ Ed k T, f ∉ H) (hmeet : k = true → ∃ t ∈ T, t ∈ vs H)
    (hout : F \ ((Ed k T).toFinset ∪ H) ⊆ G \ Y) (hsplit : (vs G).card = (vs Y).card + (vs (G \ Y)).card)
    (hiso : (vs G).card + 2 ≤ (vs F).card) : False := by
  have hsub : (Ed k T).toFinset ∪ H ⊆ F :=
    Finset.union_subset (fun f hf => hTF f (List.mem_toFinset.mp hf)) hHF
  obtain ⟨f0, hf0⟩ := hT.edge
  have hne : ((Ed k T).toFinset ∪ H).Nonempty := ⟨f0, Finset.mem_union_left _ (List.mem_toFinset.mpr hf0)⟩
  cases k
  · have hP : IsP T := hT
    have hD1 : IsDec ((Ed false T).toFinset ∪ H) ([T] ++ D) :=
      (IsDec.single hP).append hD (Finset.disjoint_left.mpr fun f hf hfH => hdis f (List.mem_toFinset.mp hf) hfH)
    refine h.no_red_G hsub hD1 hne hout ?_ hiso
    simp only [List.length_append, List.length_singleton]; omega
  · obtain ⟨hn, h3, h4⟩ := hT
    obtain ⟨D', hD', hl'⟩ := add_short_cycle hD hn h3 h4 (fun f hf => hdis f hf) (hmeet rfl)
    rw [Finset.union_comm] at hD'
    refine h.no_red_G hsub hD' hne hout ?_ hiso
    omega

end MinCE6

end LeanAportes.GallaiTwoDegenerate
