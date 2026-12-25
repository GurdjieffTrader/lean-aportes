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

public import LeanAportes.GallaiTreewidthThree.TheoremThreeTwo

@[expose] public section

/-! # Whitney's theorem: in a graph with no cut vertex, two vertices lie on a common cycle

The proof is the usual induction on the distance. For adjacent `u v`, a path from `u` to `v` avoiding the edge
`uv` goes through a third vertex. Otherwise let `w` be the vertex before `v` on a shortest path from `u` to `v`, `C`
a cycle through `u` and `w`, `Q` a path from `u` to `v` avoiding `w` and `z` its last vertex on `C`: the arc of `C`
from `z` to `w` through `u`, the edge `wv` and the part of `Q` from `v` to `z` form the cycle. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- No cut vertex: after deleting any vertex, the other vertices of `F` stay connected. -/
def NoCut (F : Finset (Sym2 V)) : Prop :=
  ∀ w ∈ vs F, ∀ x ∈ vs F, ∀ y ∈ vs F, x ≠ w → y ≠ w → (gr (delv F {w})).Reachable x y

/-- `c` is a cycle of `F`. -/
def IsCycOf (F : Finset (Sym2 V)) (c : List V) : Prop := c.Nodup ∧ 3 ≤ c.length ∧ ∀ e ∈ cyc c, e ∈ F

lemma path_form {p : List V} {u v : V} (hu : p.head? = some u) (hv : p.getLast? = some v) (h2 : 2 ≤ p.length) :
    ∃ M, p = u :: M ++ [v] := by
  obtain ⟨a, p', rfl⟩ : ∃ a p', p = a :: p' := by
    cases p with
    | nil => simp at h2
    | cons a p' => exact ⟨a, p', rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hu
  subst hu
  have hne : p' ≠ [] := by rintro rfl; simp at h2
  obtain ⟨M, b, hMb⟩ : ∃ M b, p' = M ++ [b] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  subst hMb
  have : b = v := by simpa [List.getLast?_cons] using hv
  subst this
  exact ⟨M, by simp⟩

lemma mem_edge_of_mem_path {p : List V} {x : V} (hx : x ∈ p) (h2 : 2 ≤ p.length) : ∃ e ∈ pedges p, x ∈ e := by
  induction p with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨b, l', rfl⟩ : ∃ b l', l = b :: l' := by
      cases l with
      | nil => simp at h2
      | cons b l' => exact ⟨b, l', rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s(x, b), by simp, Sym2.mem_mk_left _ _⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨s(a, x), by simp, Sym2.mem_mk_right _ _⟩
      · obtain ⟨e, he, hxe⟩ := ih hx (by simp; cases l' with | nil => simp at hx' | cons _ _ => simp)
        exact ⟨e, by rw [pedges_cons_cons]; exact List.mem_cons_of_mem _ he, hxe⟩

/-- Base case: an edge `uv` lies on a cycle. -/
theorem cycle_of_edge {F : Finset (Sym2 V)} (hNC : NoCut F) (h3 : 3 ≤ (vs F).card) {u v : V}
    (huv : u ≠ v) (he : s(u, v) ∈ F) : ∃ c, IsCycOf F c ∧ u ∈ c ∧ v ∈ c := by
  have huF : u ∈ vs F := mem_vs.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩
  have hvF : v ∈ vs F := mem_vs.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩
  obtain ⟨z, hz⟩ : ((vs F).erase u |>.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [huv.symm, hvF]), Finset.card_erase_of_mem huF]
    omega
  simp only [Finset.mem_erase] at hz
  obtain ⟨hzv, hzu, hzF⟩ := hz
  have hsub1 : delv F {v} ⊆ F.erase s(u, v) := by
    intro e h
    rw [mem_delv] at h
    exact Finset.mem_erase.mpr ⟨fun h' => h.2 v (by simp) (h' ▸ Sym2.mem_mk_right _ _), h.1⟩
  have hsub2 : delv F {u} ⊆ F.erase s(u, v) := by
    intro e h
    rw [mem_delv] at h
    exact Finset.mem_erase.mpr ⟨fun h' => h.2 u (by simp) (h' ▸ Sym2.mem_mk_left _ _), h.1⟩
  have hr : (gr (F.erase s(u, v))).Reachable u v :=
    ((hNC v hvF u huF z hzF huv hzv).mono (gr_mono hsub1)).trans
      ((hNC u huF z hzF v hvF hzu huv.symm).mono (gr_mono hsub2))
  obtain ⟨p, hnd, hpu, hpv, hpF, -⟩ := exists_shortest hr
  have h2 : 2 ≤ p.length := by
    rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at hpu
    · simp at hpu hpv; exact absurd (hpu.symm.trans hpv) huv
    · simp
  obtain ⟨M, rfl⟩ := path_form hpu hpv h2
  have hM : M ≠ [] := by
    rintro rfl
    have := hpF s(u, v) (by simp)
    simp at this
  refine ⟨u :: M ++ [v], ⟨hnd, ?_, ?_⟩, by simp, by simp⟩
  · obtain ⟨x, M', rfl⟩ := List.exists_cons_of_ne_nil hM
    simp
  · intro e h
    rw [cyc_snoc, List.mem_append] at h
    rcases h with h | h
    · exact (Finset.mem_erase.mp (hpF e h)).2
    · rw [List.mem_singleton] at h
      rw [h, Sym2.eq_swap]; exact he

/-- The inductive step: the arc `z R1 w`, the edge `wv` and the part `Q2` from `z` to `v`, reversed. -/
theorem build_cycle {F : Finset (Sym2 V)} {z w v : V} {R1 R2 Q2 : List V}
    (hc : (z :: R1 ++ w :: R2).Nodup) (hcF : ∀ e ∈ cyc (z :: R1 ++ w :: R2), e ∈ F)
    (hQ : (z :: Q2).Nodup) (hQv : Q2.getLast? = some v) (hQF : ∀ e ∈ pedges (z :: Q2), e ∈ F)
    (hdis : ∀ t ∈ Q2, t ∉ z :: R1 ++ w :: R2) (hwv : s(w, v) ∈ F) :
    IsCycOf F (z :: R1 ++ w :: Q2.reverse) := by
  have hQne : Q2 ≠ [] := by rintro rfl; simp at hQv
  obtain ⟨Q', v', hQ'⟩ : ∃ Q' v', Q2 = Q' ++ [v'] := ⟨_, _, (List.dropLast_append_getLast hQne).symm⟩
  subst hQ'
  have : v' = v := by simpa using hQv
  subst this
  have hvQ : v' ∈ Q' ++ [v'] := by simp
  have hvc := hdis v' hvQ
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (z :: R1 ++ [w]).Nodup := by
      have := hc
      rw [show z :: R1 ++ w :: R2 = (z :: R1 ++ [w]) ++ R2 by simp] at this
      exact (List.nodup_append.mp this).1
    rw [show z :: R1 ++ w :: (Q' ++ [v']).reverse = (z :: R1 ++ [w]) ++ (Q' ++ [v']).reverse by simp]
    refine List.nodup_append.mpr ⟨h1, List.nodup_reverse.mpr hQ.of_cons, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_reverse] at hb
    refine hdis a hb ?_
    rw [show z :: R1 ++ w :: R2 = (z :: R1 ++ [w]) ++ R2 by simp]
    exact List.mem_append_left _ ha
  · simp
    omega
  · intro e he
    rw [List.cons_append, cyc_cons, show z :: (R1 ++ w :: (Q' ++ [v']).reverse) ++ [z] =
      (z :: R1) ++ w :: ((z :: (Q' ++ [v'])) ++ [w]).reverse.tail by simp, pedges_join] at he
    rw [List.mem_append] at he
    rcases he with he | he
    · apply hcF
      rw [List.cons_append, cyc_cons, show z :: (R1 ++ w :: R2) ++ [z] = (z :: R1) ++ w :: (R2 ++ [z]) by simp,
        pedges_join]
      exact List.mem_append_left _ he
    · have hrev : w :: ((z :: (Q' ++ [v'])) ++ [w]).reverse.tail = ((z :: Q') ++ [v', w]).reverse := by simp
      rw [hrev, pedges_reverse, List.mem_reverse, pedges_snoc2, List.mem_append] at he
      rcases he with he | he
      · exact hQF e (by simpa using he)
      · rw [List.mem_singleton] at he
        rw [he, Sym2.eq_swap]; exact hwv

/-- Whitney's theorem, for lists. -/
theorem whitney {F : Finset (Sym2 V)} (hNC : NoCut F) (h3 : 3 ≤ (vs F).card) (hc : Conn F) :
    ∀ d, ∀ u v, (gr F).dist u v = d → u ∈ vs F → v ∈ vs F → u ≠ v → ∃ c, IsCycOf F c ∧ u ∈ c ∧ v ∈ c := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro u v hd huF hvF huv
  have hr := hc u huF v hvF
  have hpos := hr.pos_dist_of_ne huv
  by_cases hd1 : d = 1
  · subst hd1
    have hadj := SimpleGraph.dist_eq_one_iff_adj.mp hd
    exact cycle_of_edge hNC h3 huv (gr_adj.mp hadj).1
  obtain ⟨p, hnd, hpu, hpv, hpF, hlen⟩ := exists_shortest hr
  have h3p : 3 ≤ p.length := by omega
  obtain ⟨M, rfl⟩ := path_form hpu hpv (by omega)
  have hM : M ≠ [] := by rintro rfl; simp at h3p
  obtain ⟨A, w, hAw⟩ : ∃ A w, M = A ++ [w] := ⟨_, _, (List.dropLast_append_getLast hM).symm⟩
  subst hAw
  have hnd' : (u :: A ++ [w, v]).Nodup := by simpa using hnd
  have hwv : s(w, v) ∈ F := hpF _ (by
    rw [show u :: (A ++ [w]) ++ [v] = (u :: A) ++ [w, v] by simp, pedges_snoc2]; simp)
  have hwF : w ∈ vs F := mem_vs.mpr ⟨_, hwv, Sym2.mem_mk_left _ _⟩
  have huw : u ≠ w := by
    intro h; subst h
    have := List.nodup_cons.mp hnd'
    exact this.1 (by simp)
  have hvw : v ≠ w := by
    intro h; subst h
    rw [show u :: A ++ [v, v] = (u :: A) ++ [v, v] by simp] at hnd'
    have := (List.nodup_append.mp hnd').2.1
    simp at this
  have hdw : (gr F).dist u w < d := by
    have := dist_le_of_list (F := F) (p := u :: A ++ [w]) (u := u) (v := w)
      (by rw [show u :: A ++ [w, v] = (u :: A ++ [w]) ++ [v] by simp] at hnd'; exact (List.nodup_append.mp hnd').1)
      (by simp) (by rw [show u :: A ++ [w] = (u :: A) ++ [w] by simp]; exact glast _ _)
      (fun e he => hpF e (by
        rw [show u :: (A ++ [w]) ++ [v] = (u :: A ++ [w]) ++ [v] by simp]
        exact pedges_prefix _ _ he))
    simp at hlen this
    omega
  obtain ⟨c, ⟨hcnd, hc3, hcF⟩, huc, hwc⟩ := ih _ hdw u w rfl huF hwF huw
  by_cases hvc : v ∈ c
  · exact ⟨c, ⟨hcnd, hc3, hcF⟩, huc, hvc⟩
  obtain ⟨Q, hQnd, hQu, hQv, hQF, -⟩ := exists_shortest (hNC w hwF u huF v hvF huw hvw)
  have hwQ : w ∉ Q := by
    intro h
    have h2 : 2 ≤ Q.length := by
      rcases Q with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp at hQu
      · simp at hQu hQv; exact absurd (hQu.symm.trans hQv) huv
      · simp
    obtain ⟨e, he, hwe⟩ := mem_edge_of_mem_path h h2
    exact (mem_delv.mp (hQF e he)).2 w (by simp) hwe
  have huQ : u ∈ Q := by
    rcases Q with _ | ⟨a, l⟩
    · simp at hQu
    · simp at hQu; subst hQu; simp
  obtain ⟨Q1, z, Q2, hQeq, hzc, hQ2⟩ := last_split (S := (· ∈ c)) ⟨u, huQ, huc⟩
  have hvQ2 : Q2.getLast? = some v := by
    rcases Q2.eq_nil_or_concat' with h | ⟨B, b, hB⟩
    · subst h
      have : z = v := by rw [hQeq, glast] at hQv; simpa using hQv
      subst this; exact absurd hzc hvc
    · subst hB
      rw [hQeq, show Q1 ++ z :: (B ++ [b]) = Q1 ++ z :: B ++ [b] by simp, glast] at hQv
      rw [glast]; exact hQv
  have hzw : z ≠ w := fun h => hwQ (h ▸ hQeq ▸ by simp)
  have hzQ2 : (z :: Q2).Nodup := by rw [hQeq] at hQnd; exact (List.nodup_append.mp hQnd).2.1
  have hQ2F : ∀ e ∈ pedges (z :: Q2), e ∈ F := fun e he =>
    delv_subset _ _ (hQF e (pedges_sub_of_suffix (by rw [hQeq]; exact List.suffix_append _ _) he))
  obtain ⟨R, hRc, hRp⟩ := exists_rotate hzc
  have hzR : (z :: R).Nodup := hRp.nodup_iff.mp hcnd
  have hRF : ∀ e ∈ cyc (z :: R), e ∈ F := fun e he => hcF e (hRc.symm.subset he)
  have hwR : w ∈ R := by
    have := hRp.subset hwc
    rcases List.mem_cons.mp this with h | h
    · exact absurd h.symm hzw
    · exact h
  have huR : u ∈ z :: R := hRp.subset huc
  have hdisR : ∀ t ∈ Q2, t ∉ z :: R := fun t ht h => hQ2 t ht (hRp.symm.subset h)
  obtain ⟨R1, R2, hR⟩ := List.append_of_mem hwR
  by_cases hu1 : u ∈ z :: R1
  · subst hR
    refine ⟨_, build_cycle (R1 := R1) (R2 := R2) hzR hRF hzQ2 hvQ2 hQ2F hdisR hwv, ?_,
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr (List.mem_of_getLast? hvQ2)))⟩
    rcases List.mem_cons.mp hu1 with h | h
    · simp [h]
    · simp [h]
  · -- `u` is in `R2`: go around the cycle backwards
    have hu2 : u ∈ R2 := by
      subst hR
      have : u ∈ z :: R1 ++ w :: R2 := by simpa using huR
      simp only [List.cons_append, List.mem_cons, List.mem_append] at this hu1
      push Not at hu1
      rcases this with h | (h | h | h)
      · exact absurd h hu1.1
      · exact absurd h hu1.2
      · exact absurd h huw
      · exact h
    have hrevP : (z :: R.reverse).Perm (z :: R) := List.Perm.cons _ (List.reverse_perm R)
    have hzR' : (z :: R.reverse).Nodup := hrevP.nodup_iff.mpr hzR
    have hRF' : ∀ e ∈ cyc (z :: R.reverse), e ∈ F := fun e he => hRF e ((cyc_reverse z R).subset he)
    have hdis' : ∀ t ∈ Q2, t ∉ z :: R.reverse := fun t ht h => hdisR t ht (hrevP.subset h)
    have hRr : R.reverse = R2.reverse ++ w :: R1.reverse := by rw [hR]; simp
    rw [hRr] at hzR' hRF' hdis'
    refine ⟨_, build_cycle (R1 := R2.reverse) (R2 := R1.reverse) hzR' hRF' hzQ2 hvQ2 hQ2F hdis' hwv, ?_,
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr (List.mem_of_getLast? hvQ2)))⟩
    simp [hu2]

end LeanAportes.GallaiTwoDegenerate
