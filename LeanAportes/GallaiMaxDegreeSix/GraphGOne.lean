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

public import LeanAportes.GallaiMaxDegreeSix.Configuration

@[expose] public section

/-! # The graph `G1` and closing with extended paths -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `G1 = (G − E(P)) − {u, v}`. -/
def G1 (F : Finset (Sym2 V)) (u v : V) (P : List V) : Finset (Sym2 V) :=
  (F \ (pedges P).toFinset).filter fun e => u ∉ e ∧ v ∉ e

lemma mem_G1 {F : Finset (Sym2 V)} {u v : V} {P : List V} {e : Sym2 V} :
    e ∈ G1 F u v P ↔ e ∈ F ∧ e ∉ pedges P ∧ u ∉ e ∧ v ∉ e := by
  simp [G1, and_assoc]

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma G1_sub (c : Cfg F u v P Su Tv) : G1 F u v P ⊆ F := fun e he => (mem_G1.mp he).1

lemma u_nvs (c : Cfg F u v P Su Tv) : u ∉ vs (G1 F u v P) := fun h' => by
  obtain ⟨e, he, hue⟩ := mem_vs.mp h'; exact (mem_G1.mp he).2.2.1 hue

lemma v_nvs (c : Cfg F u v P Su Tv) : v ∉ vs (G1 F u v P) := fun h' => by
  obtain ⟨e, he, hve⟩ := mem_vs.mp h'; exact (mem_G1.mp he).2.2.2 hve

lemma G1_lt (c : Cfg F u v P Su Tv) : (G1 F u v P).card < F.card := by
  obtain ⟨e, he, hue⟩ := mem_vs.mp c.u_vs
  exact Finset.card_lt_card ⟨c.G1_sub, fun h' => (mem_G1.mp (h' he)).2.2.1 hue⟩

lemma G1_ok (c : Cfg F u v P Su Tv) : Ok6 (G1 F u v P) := c.h.ok.mono c.G1_sub

lemma G1_iso (c : Cfg F u v P Su Tv) : (vs (G1 F u v P)).card + 2 ≤ (vs F).card := by
  have := vs_sdiff_two (F := F) (H := F \ G1 F u v P) c.huv c.u_vs c.v_vs
    (fun f hf hu => Finset.mem_sdiff.mpr ⟨hf, fun h' => (mem_G1.mp h').2.2.1 hu⟩)
    (fun f hf hv => Finset.mem_sdiff.mpr ⟨hf, fun h' => (mem_G1.mp h').2.2.2 hv⟩)
  rwa [Finset.sdiff_sdiff_eq_self c.G1_sub] at this

lemma su_ne_u (c : Cfg F u v P Su Tv) {z : V} (hz : z ∈ Su) : z ≠ u := fun e => c.Su_out z hz (e ▸ c.u_mem)
lemma su_ne_v (c : Cfg F u v P Su Tv) {z : V} (hz : z ∈ Su) : z ≠ v := fun e => c.Su_out z hz (e ▸ c.v_mem)
lemma tv_ne_u (c : Cfg F u v P Su Tv) {z : V} (hz : z ∈ Tv) : z ≠ u := fun e => c.Tv_out z hz (e ▸ c.u_mem)
lemma tv_ne_v (c : Cfg F u v P Su Tv) {z : V} (hz : z ∈ Tv) : z ≠ v := fun e => c.Tv_out z hz (e ▸ c.v_mem)

/-- Degree in `G1` of a vertex outside `P`. -/
lemma deg_G1 (c : Cfg F u v P Su Tv) {z : V} (hz : z ∉ P) :
    deg F z = deg (G1 F u v P) z + (if z ∈ Su then 1 else 0) + (if z ∈ Tv then 1 else 0) := by
  have hzu : z ≠ u := fun e => hz (e ▸ c.u_mem)
  have hzv : z ≠ v := fun e => hz (e ▸ c.v_mem)
  have key : (F \ G1 F u v P).filter (fun e => z ∈ e) =
      (if z ∈ Su then {s(u, z)} else ∅) ∪ (if z ∈ Tv then {s(v, z)} else ∅) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_G1, Finset.mem_union]
    constructor
    · rintro ⟨⟨heF, hn⟩, hze⟩
      have hP : e ∉ pedges P := fun he => hz (mem_of_mem_pedges he hze)
      by_cases hue : u ∈ e
      · obtain ⟨y, rfl⟩ := eq_mk_of_mem hue
        have hy : y = z := by rcases Sym2.mem_iff.mp hze with h' | h'; exacts [absurd h' hzu, h'.symm]
        subst hy
        rcases (c.eu y).mp heF with h' | h'
        · exact absurd h' hP
        · left; simp [h']
      · by_cases hve : v ∈ e
        · obtain ⟨y, rfl⟩ := eq_mk_of_mem hve
          have hy : y = z := by rcases Sym2.mem_iff.mp hze with h' | h'; exacts [absurd h' hzv, h'.symm]
          subst hy
          rcases (c.ev y).mp heF with h' | h'
          · exact absurd h' hP
          · right; simp [h']
        · exact absurd ⟨heF, hP, hue, hve⟩ hn
    · rintro (h' | h')
      · split_ifs at h' with hS
        · simp at h'; subst h'
          exact ⟨⟨c.Su_F hS, fun h'' => h''.2.2.1 (Sym2.mem_mk_left _ _)⟩, Sym2.mem_mk_right _ _⟩
        · simp at h'
      · split_ifs at h' with hT
        · simp at h'; subst h'
          exact ⟨⟨c.Tv_F hT, fun h'' => h''.2.2.2 (Sym2.mem_mk_left _ _)⟩, Sym2.mem_mk_right _ _⟩
        · simp at h'
  have hd := deg_sdiff_add c.G1_sub z
  have : deg (F \ G1 F u v P) z = (if z ∈ Su then 1 else 0) + (if z ∈ Tv then 1 else 0) := by
    unfold deg; rw [key]
    have hne : s(u, z) ≠ s(v, z) := fun h' => by
      rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, h2⟩
      exacts [c.huv h1, hzv h2]
    split_ifs <;> simp [Finset.card_union_of_disjoint, hne]
  omega

lemma deg_G1_le (c : Cfg F u v P Su Tv) {z : V} (hz : z ∉ P) (hS : z ∈ Su) : deg (G1 F u v P) z ≤ 5 := by
  have := c.deg_G1 hz; have := c.h.ok.2.1 z; simp [hS] at *; omega

/-- Closing with a solved region `H ⊇ Y`, where `Y` is a union of components of `G1`. -/
theorem closeG1 (c : Cfg F u v P Su Tv) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F)
    (hPT : ∀ f ∈ pedges P, f ∈ Ed k T) {Y H : Finset (Sym2 V)} {D : List (List V)} (hYG : Y ⊆ G1 F u v P)
    (hcl : ∀ x ∈ vs Y, cc (G1 F u v P) x ⊆ Y) (hYH : Y ⊆ H) (hHF : H ⊆ F) (hD : IsDec H D)
    (hl : 2 * D.length ≤ (vs Y).card) (hdis : ∀ f ∈ Ed k T, f ∉ H) (hmeet : k = true → ∃ t ∈ T, t ∈ vs H)
    (hu : ∀ f ∈ F, u ∈ f → f ∈ Ed k T ∨ f ∈ H) (hv : ∀ f ∈ F, v ∈ f → f ∈ Ed k T ∨ f ∈ H) : False := by
  refine c.h.close_Y hT hTF hHF hD hl hdis hmeet (G := G1 F u v P) (Y := Y) ?_ (split_closed hYG hcl) c.G1_iso
  intro f hf
  obtain ⟨hfF, hfX⟩ := Finset.mem_sdiff.mp hf
  have hE : f ∉ Ed k T := fun h' => hfX (Finset.mem_union_left _ (List.mem_toFinset.mpr h'))
  have hH : f ∉ H := fun h' => hfX (Finset.mem_union_right _ h')
  refine Finset.mem_sdiff.mpr ⟨mem_G1.mpr ⟨hfF, fun h' => hE (hPT f h'), fun h' => ?_, fun h' => ?_⟩,
    fun h' => hH (hYH h')⟩
  · rcases hu f hfF h' with h'' | h''; exacts [hE h'', hH h'']
  · rcases hv f hfF h' with h'' | h''; exacts [hE h'', hH h'']

/-- The version with the element `uc u P v vc` and paths extended to `u` and `v` through the other neighbors. -/
theorem closePend (c : Cfg F u v P Su Tv) {uc vc : V} (huc : uc ∈ Su) (hvc : vc ∈ Tv) (hne : uc ≠ vc)
    {Y H : Finset (Sym2 V)} {D : List (List V)} (hYG : Y ⊆ G1 F u v P)
    (hcl : ∀ x ∈ vs Y, cc (G1 F u v P) x ⊆ Y) (hYH : Y ⊆ H) (hHF : H ⊆ F) (hD : IsDec H D)
    (hl : 2 * D.length ≤ (vs Y).card)
    (hHu : ∀ z ∈ Su, z ≠ uc → s(u, z) ∈ H) (hHv : ∀ z ∈ Tv, z ≠ vc → s(v, z) ∈ H)
    (hHY : ∀ f ∈ H, f ∉ Y → (∃ z ∈ Su, z ≠ uc ∧ f = s(u, z)) ∨ (∃ z ∈ Tv, z ≠ vc ∧ f = s(v, z))) : False := by
  have hucP := c.Su_out uc huc
  have hvcP := c.Tv_out vc hvc
  refine c.closeG1 (c.okT_path huc hvc hne) (c.edT_path huc hvc)
    (fun f hf => by rw [Ed_false, mem_pedges_wrap c.hd c.hl]; exact Or.inr (Or.inl hf))
    hYG hcl hYH hHF hD hl ?_ (fun h' => absurd h' (by simp)) ?_ ?_
  · intro f hf hfH
    rw [Ed_false, mem_pedges_wrap c.hd c.hl] at hf
    by_cases hfY : f ∈ Y
    · have := mem_G1.mp (hYG hfY)
      rcases hf with rfl | hf | rfl
      · exact this.2.2.1 (Sym2.mem_mk_right _ _)
      · exact this.2.1 hf
      · exact this.2.2.2 (Sym2.mem_mk_left _ _)
    · rcases hHY f hfH hfY with ⟨z, hz, hzc, rfl⟩ | ⟨z, hz, hzc, rfl⟩
      · rcases hf with h' | h' | h'
        · rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact hucP (by rw [← h1]; exact c.u_mem)
          · exact hzc h2
        · exact c.Su_out z hz (mem_of_mem_pedges h' (Sym2.mem_mk_right _ _))
        · rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact c.huv h1
          · exact hvcP (by rw [← h1]; exact c.u_mem)
      · rcases hf with h' | h' | h'
        · rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hucP (by rw [← h1]; exact c.v_mem)
          · exact c.huv h1.symm
        · exact c.Tv_out z hz (mem_of_mem_pedges h' (Sym2.mem_mk_right _ _))
        · rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact hzc h2
          · exact c.Tv_out z hz (by rw [h2]; exact c.v_mem)
  · intro f hf hu'
    rw [Ed_false, mem_pedges_wrap c.hd c.hl]
    rcases c.edge_u hf hu' with h' | ⟨z, hz, rfl⟩
    · exact Or.inl (Or.inr (Or.inl h'))
    · by_cases hzc : z = uc
      · subst hzc; exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inr (hHu z hz hzc)
  · intro f hf hv'
    rw [Ed_false, mem_pedges_wrap c.hd c.hl]
    rcases c.edge_v hf hv' with h' | ⟨z, hz, rfl⟩
    · exact Or.inl (Or.inr (Or.inl h'))
    · by_cases hzc : z = vc
      · subst hzc; exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (hHv z hz hzc)

end Cfg

end LeanAportes.GallaiTwoDegenerate
