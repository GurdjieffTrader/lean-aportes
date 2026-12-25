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

public import LeanAportes.GallaiTreewidthThree.ClaimSeven

@[expose] public section

/-! # Property 1

Two non-adjacent terminals of degree 3, with neighbourhoods that are cliques of the 3-tree, have at least two
common neighbours. The closing argument uses Claim 6, Claim 7 and, with a two-edge cut, Claim 4. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma reach_inv {R : Finset (Sym2 V)} {X : V → Prop} (hX : ∀ p q, s(p, q) ∈ R → X p → X q) {p q : V}
    (hr : (gr R).Reachable p q) (hp : X p) : X q := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hp
  | tail _ hbc ih => exact hX _ _ (gr_adj.mp hbc).1 ih

lemma reach_or_hit {R : Finset (Sym2 V)} {n m v : V} (hr : (gr R).Reachable n m) :
    (gr (R.filter (v ∉ ·))).Reachable n m ∨ (gr R).Reachable n v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  obtain ⟨l, hnd, hch, hlast⟩ := exists_nodup_chain hr
  by_cases hv : v ∈ n :: l
  · exact Or.inr (chain_all_reach hch v hv)
  · left
    have hl : (n :: l).getLast? = some m := by
      rw [← hlast]; exact List.getLast?_eq_some_getLast (List.cons_ne_nil n l)
    have hE : ∀ e ∈ pedges (n :: l), e ∈ R.filter (v ∉ ·) := by
      intro e he
      simp only [Finset.mem_filter]
      exact ⟨pedges_sub_of_chain hch e he, fun hve => hv (mem_of_mem_pedges he hve)⟩
    exact reach_of_path hE rfl m (List.mem_of_getLast? hl)

lemma reach_del2_self {F : Finset (Sym2 V)} {u v w : V} (hr : (gr (del2 F u v)).Reachable u w) : w = u :=
  reach_inv (X := (· = u)) (fun p q he hp => by
    subst hp; exact absurd (Sym2.mem_mk_left _ _) (mem_del2.mp he).2.1) hr rfl

/-- Going from `G - u` to `G - u - v`: one arrives, or first touches a neighbour of `v`. -/
lemma exit_v {F : Finset (Sym2 V)} {u v n m : V} (hr : (gr (F.filter (u ∉ ·))).Reachable n m) (hnv : n ≠ v) :
    (gr (del2 F u v)).Reachable n m ∨ ∃ k, s(v, k) ∈ F ∧ (gr (del2 F u v)).Reachable n k := by
  have hsub : (F.filter (u ∉ ·)).filter (v ∉ ·) ⊆ del2 F u v := by
    intro e he; simp only [Finset.mem_filter] at he; exact mem_del2.mpr ⟨he.1.1, he.1.2, he.2⟩
  rcases reach_or_hit (v := v) hr with h1 | h1
  · exact Or.inl (h1.mono (gr_mono hsub))
  · obtain ⟨k, hk, hrk⟩ := reach_to_nbr h1 hnv
    exact Or.inr ⟨k, by rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp hk).1, hrk.mono (gr_mono hsub)⟩

namespace MinCE

variable {F : Finset (Sym2 V)}

/-- Property 1 with `yz` an edge. -/
theorem prop1_yz (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (t : TP F Te u v) {p : List V} {a x : V} (hst : STPath F (nb F u) (nb F v) p a x) (hpu : u ∉ p)
    (hpv : v ∉ p) (hax : ∀ w, w ∈ nb F u → w ∈ nb F v → a = x) {b c y z : V} (hNu : nb F u = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hNv : nb F v = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hyzF : s(y, z) ∈ F) : False := by
  obtain ⟨haN, hbN, hcN⟩ := mem3 hNu
  obtain ⟨hxN, hyN, hzN⟩ := mem3 hNv
  have hu_ : ∀ w, w ∈ nb F u ↔ w = a ∨ w = b ∨ w = c := by intro w; rw [hNu]; simp
  have hv_ : ∀ w, w ∈ nb F v ↔ w = x ∨ w = y ∨ w = z := by intro w; rw [hNv]; simp
  have hdel : ∀ {p q : V}, s(p, q) ∈ F → p ≠ u → p ≠ v → q ≠ u → q ≠ v → s(p, q) ∈ del2 F u v := by
    intro p q he h1 h2 h3 h4
    exact mem_del2.mpr ⟨he, by simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm h1, Ne.symm h3⟩,
      by simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm h2, Ne.symm h4⟩⟩
  have hR_ax : (gr (del2 F u v)).Reachable a x :=
    reach_in_path (fun e he => mem_del2.mpr ⟨hst.edges e he, path_avoid_edges hpu e he, path_avoid_edges hpv e he⟩)
      (List.mem_of_mem_head? hst.head) (List.mem_of_getLast? hst.last)
  have hR_yz : (gr (del2 F u v)).Reachable y z :=
    reach_of_edge (hdel hyzF (nb_ne' t.symm hyN) (h.nb_ne hyN) (nb_ne' t.symm hzN) (h.nb_ne hzN))
  have hvn := h.v_ncut t hst hpv hNv hxy hxz hyz hyzF
  obtain ⟨hun_b, hun_c⟩ := h.u_ncut hT hFT t hst hpu hpv hNu hab hac hbc hNv hxy hxz hyz hyzF
  -- step 1: `y` does not reach `a` in `G - u - v`
  have step1 : ¬ (gr (del2 F u v)).Reachable y a := by
    intro hya
    have hNa : ∀ k ∈ nb F v, (gr (del2 F u v)).Reachable k a := by
      intro k hk
      rcases (hv_ k).mp hk with rfl | rfl | rfl
      · exact hR_ax.symm
      · exact hya
      · exact hR_yz.symm.trans hya
    have hUa : ∀ n, n ∈ nb F u → (gr (F.filter (u ∉ ·))).Reachable n a → (gr (del2 F u v)).Reachable n a := by
      intro n hn hr
      rcases exit_v hr (nb_ne' t hn) with h1 | ⟨k, hk, h1⟩
      · exact h1
      · exact h1.trans (hNa k (mem_nb.mpr hk))
    have hall : ∀ n ∈ nb F u ∪ nb F v, (gr (del2 F u v)).Reachable n a := by
      intro n hn
      rcases Finset.mem_union.mp hn with hn | hn
      · rcases (hu_ n).mp hn with rfl | rfl | rfl
        · exact SimpleGraph.Reachable.rfl
        · exact hUa n hn hun_b
        · exact hUa n hn hun_c
      · exact hNa n hn
    exact h.claim6 hT hFT t (fun p hp q hq => (hall p hp).trans (hall q hq).symm)
  -- `y` reaches in `G - u - v` a neighbour of `u` distinct from `a`
  obtain ⟨m, hmN, hym⟩ : ∃ m, m ∈ nb F u ∧ (gr (del2 F u v)).Reachable y m := by
    have hvn' : (gr (F.filter (v ∉ ·))).Reachable y x := hvn.symm
    rw [del2_comm]
    rcases exit_v hvn' (nb_ne' t.symm hyN) with h1 | ⟨k, hk, h1⟩
    · rw [← del2_comm] at h1; exact absurd (h1.trans hR_ax.symm) step1
    · exact ⟨k, mem_nb.mpr hk, h1⟩
  have hma : m ≠ a := by rintro rfl; exact step1 hym
  -- closing step, with `c'` the neighbour of `u` that reaches `y`
  have fin : ∀ b' c', nb F u = {a, b', c'} → b' ≠ c' → a ≠ b' → a ≠ c' →
      (gr (F.filter (u ∉ ·))).Reachable b' a → (gr (del2 F u v)).Reachable c' y → False := by
    intro b' c' hNu' hbc' hab' hac' hb'a hc'y
    obtain ⟨-, hb'N, hc'N⟩ := mem3 hNu'
    have hu'_ : ∀ w, w ∈ nb F u ↔ w = a ∨ w = b' ∨ w = c' := by intro w; rw [hNu']; simp
    have hsubR : ∀ e₁ e₂ : Sym2 V, (u ∈ e₁ ∨ v ∈ e₁) → (u ∈ e₂ ∨ v ∈ e₂) →
        del2 F u v ⊆ (F.erase e₁).erase e₂ := by
      intro e₁ e₂ h1 h2 e he
      obtain ⟨heF, heu, hev⟩ := mem_del2.mp he
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, heF⟩⟩
      · rintro rfl; rcases h2 with h2 | h2
        · exact heu h2
        · exact hev h2
      · rintro rfl; rcases h1 with h1 | h1
        · exact heu h1
        · exact hev h1
    have hyv : s(y, v) ∈ F := by rw [Sym2.eq_swap]; exact mem_nb.mp hyN
    by_cases hb'y : (gr (del2 F u v)).Reachable b' y
    · -- cut `{ua, vx}`
      refine h.claim4 (a := a) (b := u) (c := x) (d := v) rfl (by rw [Sym2.eq_swap]; exact mem_nb.mp haN)
        (by rw [Sym2.eq_swap]; exact mem_nb.mp hxN)
        (hR_ax.mono (gr_mono (hsubR _ _ (Or.inl (Sym2.mem_mk_right _ _)) (Or.inr (Sym2.mem_mk_right _ _)))))
        ?_ ?_ t.huv t.hnuv
      · have h1 : s(u, c') ∈ (F.erase s(a, u)).erase s(x, v) := by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, mem_nb.mp hc'N⟩⟩
          · intro h'; rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact nb_ne' t.symm hxN h1.symm
            · exact t.huv h1
          · intro h'; rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, h2⟩
            · exact h.nb_ne haN h1.symm
            · exact hac' h2.symm
        have h2 : s(y, v) ∈ (F.erase s(a, u)).erase s(x, v) := by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hyv⟩⟩
          · intro h'; rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact hxy h1.symm
            · exact h.nb_ne hyN h1
          · intro h'; rcases Sym2.eq_iff.mp h' with ⟨-, h1⟩ | ⟨-, h1⟩
            · exact t.huv h1.symm
            · exact nb_ne' t haN h1.symm
        exact (reach_of_edge h1).trans ((hc'y.mono (gr_mono (hsubR _ _ (Or.inl (Sym2.mem_mk_right _ _))
          (Or.inr (Sym2.mem_mk_right _ _))))).trans (reach_of_edge h2))
      · intro hr
        refine reach_inv (X := fun w => w = u ∨ w = v ∨ (gr (del2 F u v)).Reachable w y) ?_ hr (Or.inl rfl)
          |>.elim (fun h' => h.nb_ne haN h') (fun h' => h'.elim (fun h'' => nb_ne' t haN h'')
            (fun h'' => step1 h''.symm))
        intro p q he hp
        have he' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
        by_cases hpu' : p = u
        · subst hpu'
          have hqN := mem_nb.mpr he'
          rcases (hu'_ q).mp hqN with rfl | rfl | rfl
          · exact absurd Sym2.eq_swap (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
          · exact Or.inr (Or.inr hb'y)
          · exact Or.inr (Or.inr hc'y)
        by_cases hpv' : p = v
        · subst hpv'
          have hqN := mem_nb.mpr he'
          rcases (hv_ q).mp hqN with rfl | rfl | rfl
          · exact absurd Sym2.eq_swap (Finset.mem_erase.mp he).1
          · exact Or.inr (Or.inr SimpleGraph.Reachable.rfl)
          · exact Or.inr (Or.inr hR_yz.symm)
        rcases hp with hp | hp | hp
        · exact absurd hp hpu'
        · exact absurd hp hpv'
        by_cases hqu : q = u
        · exact Or.inl hqu
        by_cases hqv : q = v
        · exact Or.inr (Or.inl hqv)
        exact Or.inr (Or.inr ((reach_of_edge (hdel he' hpu' hpv' hqu hqv)).symm.trans hp))
    · -- cut `{uc', vx}`
      have hb'a0 : (gr (del2 F u v)).Reachable b' a := by
        rcases exit_v hb'a (nb_ne' t hb'N) with h1 | ⟨k, hk, h1⟩
        · exact h1
        · rcases (hv_ k).mp (mem_nb.mpr hk) with rfl | rfl | rfl
          · exact h1.trans hR_ax.symm
          · exact absurd h1 hb'y
          · exact absurd (h1.trans hR_yz.symm) hb'y
      have hc'v : s(c', v) ∉ F := by
        intro h'
        have hc'vN : c' ∈ nb F v := mem_nb.mpr (by rw [Sym2.eq_swap]; exact h')
        have := hax c' hc'N hc'vN
        subst this
        exact hac' (t.hcom a c' haN hxN hc'N hc'vN)
      refine h.claim4 (a := u) (b := c') (c := x) (d := v) rfl (mem_nb.mp hc'N)
        (by rw [Sym2.eq_swap]; exact mem_nb.mp hxN) ?_ ?_ ?_ (nb_ne' t hc'N) hc'v
      · have h1 : s(u, a) ∈ (F.erase s(u, c')).erase s(x, v) := by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, mem_nb.mp haN⟩⟩
          · intro h'; rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact nb_ne' t.symm hxN h1.symm
            · exact t.huv h1
          · intro h'; rcases Sym2.eq_iff.mp h' with ⟨-, h1⟩ | ⟨h1, -⟩
            · exact hac' h1
            · exact h.nb_ne hc'N h1.symm
        exact (reach_of_edge h1).trans (hR_ax.mono (gr_mono (hsubR _ _ (Or.inl (Sym2.mem_mk_left _ _))
          (Or.inr (Sym2.mem_mk_right _ _)))))
      · have h2 : s(y, v) ∈ (F.erase s(u, c')).erase s(x, v) := by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hyv⟩⟩
          · intro h'; rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact hxy h1.symm
            · exact h.nb_ne hyN h1
          · intro h'; rcases Sym2.eq_iff.mp h' with ⟨-, h1⟩ | ⟨-, h1⟩
            · exact nb_ne' t hc'N h1.symm
            · exact t.huv h1.symm
        exact (hc'y.mono (gr_mono (hsubR _ _ (Or.inl (Sym2.mem_mk_left _ _))
          (Or.inr (Sym2.mem_mk_right _ _))))).trans (reach_of_edge h2)
      · intro hr
        refine reach_inv (X := fun w => w = v ∨ (gr (del2 F u v)).Reachable w y) ?_ hr (Or.inr hc'y)
          |>.elim (fun h' => t.huv h') (fun h' => nb_ne' t.symm hyN (reach_del2_self h'))
        intro p q he hp
        have he' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
        by_cases hpv' : p = v
        · subst hpv'
          have hqN := mem_nb.mpr he'
          rcases (hv_ q).mp hqN with rfl | rfl | rfl
          · exact absurd Sym2.eq_swap (Finset.mem_erase.mp he).1
          · exact Or.inr SimpleGraph.Reachable.rfl
          · exact Or.inr hR_yz.symm
        rcases hp with hp | hp
        · exact absurd hp hpv'
        have hpu' : p ≠ u := by
          rintro rfl; exact nb_ne' t.symm hyN (reach_del2_self hp)
        by_cases hqv : q = v
        · exact Or.inl hqv
        by_cases hqu : q = u
        · subst hqu
          have hpN : p ∈ nb F q := mem_nb.mpr (by rw [Sym2.eq_swap]; exact he')
          rcases (hu'_ p).mp hpN with rfl | rfl | rfl
          · exact absurd hp.symm step1
          · exact absurd hp hb'y
          · exact absurd Sym2.eq_swap (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
        exact Or.inr ((reach_of_edge (hdel he' hpu' hpv' hqu hqv)).symm.trans hp)
  rcases (hu_ m).mp hmN with rfl | rfl | rfl
  · exact hma rfl
  · exact fin c m (by rw [hNu]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) (Ne.symm hbc)
      hac hab hun_c hym.symm
  · exact fin b m hNu hbc hab hac hun_b hym.symm

/-- Property 1: two non-adjacent terminals of degree 3, with neighbourhoods that are cliques of the 3-tree, have at
least two common neighbours. -/
theorem prop1 (h : MinCE F) {Wv : Finset V} {Te : Finset (Sym2 V)} (hT : KTree 3 Wv Te) (hFT : F ⊆ Te)
    {u v : V} (huv : u ≠ v) (hnuv : s(u, v) ∉ F) (hdu : (nb F u).card = 3) (hdv : (nb F v).card = 3)
    (hcu : IsClq Te (nb F u)) (hcv : IsClq Te (nb F v)) :
    ∃ p q, p ≠ q ∧ p ∈ nb F u ∧ p ∈ nb F v ∧ q ∈ nb F u ∧ q ∈ nb F v := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have t : TP F Te u v := ⟨huv, hnuv, hdu, hdv, hcu, hcv, fun p q h1 h2 h3 h4 => by
    by_contra hpq; exact hno p q hpq h1 h2 h3 h4⟩
  obtain ⟨p, a, x, hst, hpu, hpv, hax⟩ := h.pmin t
  obtain ⟨b, c, hNu, hab, hac, hbc⟩ := split3 t.hdu hst.hs
  obtain ⟨y, z, hNv, hxy, hxz, hyz⟩ := split3 t.hdv hst.ht
  rcases h.bc_or_yz hT hFT t hst hpu hpv hNu hab hac hbc hNv hxy hxz hyz with hbcF | hyzF
  · exact h.prop1_yz hT hFT t.symm hst.rev (by simpa using hpv) (by simpa using hpu)
      (fun w h1 h2 => (hax w h2 h1).symm) hNv hxy hxz hyz hNu hab hac hbc hbcF
  · exact h.prop1_yz hT hFT t hst hpu hpv hax hNu hab hac hbc hNv hxy hxz hyz hyzF

end MinCE

end LeanAportes.GallaiTwoDegenerate
