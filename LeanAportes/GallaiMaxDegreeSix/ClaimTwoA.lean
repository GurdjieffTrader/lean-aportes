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

public import LeanAportes.GallaiMaxDegreeSix.GraphGOne

@[expose] public section

/-! # Claim 2, first part: the three neighbors of `v` have degree 5 in `G1` -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `ext_three` in abstract form: one vertex `w` remains and the other two are extended to `z`. -/
theorem ext3 {C : Finset (Sym2 V)} {D : List (List V)} (h : IsDec C D) {a b c z : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : deg C a % 2 = 1) (hb : deg C b % 2 = 1) (hc : deg C c % 2 = 1)
    (hz : z ∉ vs C) : ∃ w ∈ [a, b, c], ∃ C' D', IsDec C' D' ∧ D'.length = D.length ∧ C ⊆ C' ∧
      (∀ x ∈ [a, b, c], x ≠ w → s(z, x) ∈ C') ∧ (∀ f ∈ C', f ∉ C → ∃ x ∈ [a, b, c], x ≠ w ∧ f = s(z, x)) := by
  rcases ext_three h hab hac hbc ha hb hc hz with ⟨D', hD', hl⟩ | ⟨D', hD', hl⟩
  · refine ⟨c, by simp, _, D', hD', hl, fun f hf => by simp [hf], fun x hx hxc => ?_, fun f hf hfC => ?_⟩
    · simp at hx; rcases hx with rfl | rfl | rfl <;> simp_all
    · simp only [Finset.mem_insert] at hf
      rcases hf with rfl | rfl | hf
      · exact ⟨a, by simp, hac, rfl⟩
      · exact ⟨b, by simp, hbc, rfl⟩
      · exact absurd hf hfC
  · refine ⟨b, by simp, _, D', hD', hl, fun f hf => by simp [hf], fun x hx hxb => ?_, fun f hf hfC => ?_⟩
    · simp at hx; rcases hx with rfl | rfl | rfl <;> simp_all
    · simp only [Finset.mem_insert] at hf
      rcases hf with rfl | rfl | hf
      · exact ⟨a, by simp, hab, rfl⟩
      · exact ⟨c, by simp, hbc.symm, rfl⟩
      · exact absurd hf hfC

lemma vs_insert_pair_sub {C : Finset (Sym2 V)} {z t : V} {f : Sym2 V} (hf : f ∈ insert s(z, t) C) {x : V}
    (hx : x ∈ f) : x = z ∨ x = t ∨ x ∈ vs C := by
  rcases Finset.mem_insert.mp hf with rfl | hf
  · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  · exact Or.inr (Or.inr (mem_vs.mpr ⟨f, hf, hx⟩))

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma odd5 {n : ℕ} (h : n = 5) : n % 2 = 1 := by subst h; rfl

/-- The step at `v`: components of `G1` through `A ⊇ Tv`, and two of the three neighbors of `v` extended to `v`. -/
theorem vstep (c : Cfg F u v P Su Tv) (hT3 : Tv.length = 3) {A : List V}
    (hA : ∀ a ∈ A, deg (G1 F u v P) a = 5) (hTA : ∀ z ∈ Tv, z ∈ A) :
    ∃ vc ∈ Tv, ∃ Y C1 D1, Y ⊆ G1 F u v P ∧ (∀ x ∈ vs Y, cc (G1 F u v P) x ⊆ Y) ∧ Y ⊆ C1 ∧ C1 ⊆ F ∧
      IsDec C1 D1 ∧ 2 * D1.length ≤ (vs Y).card ∧ (∀ a ∈ A, deg Y a = 5) ∧
      (∀ z ∈ Tv, z ≠ vc → s(v, z) ∈ C1) ∧ (∀ f ∈ C1, f ∉ Y → ∃ z ∈ Tv, z ≠ vc ∧ f = s(v, z)) := by
  obtain ⟨Y, D, hYG, hD, hl, hAY, hcl⟩ := c.h.comps_dec c.G1_ok c.G1_lt A fun a ha => by
    have h5 := hA a ha
    refine ⟨vs_of_deg_ne (by omega), not_kg_of_deg (x := a) ?_⟩
    rw [deg_cc]; omega
  have hdY : ∀ a ∈ A, deg Y a = 5 := fun a ha => by rw [deg_closed hYG hcl (hAY a ha)]; exact hA a ha
  obtain ⟨v1, v2, v3, rfl⟩ : ∃ v1 v2 v3, Tv = [v1, v2, v3] := by
    rcases Tv with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩ <;> simp at hT3; exact ⟨a, b, d, rfl⟩
  have hn := c.nTv
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or] at hn
  have hvY : v ∉ vs Y := fun h' => c.v_nvs (vs_mono hYG h')
  obtain ⟨vc, hvc, C1, D1, hD1, hl1, hYC, hC1, hC1Y⟩ := ext3 hD hn.1.1 hn.1.2 hn.2.1
    (odd5 (hdY v1 (hTA v1 (by simp)))) (odd5 (hdY v2 (hTA v2 (by simp)))) (odd5 (hdY v3 (hTA v3 (by simp)))) hvY
  refine ⟨vc, hvc, Y, C1, D1, hYG, hcl, hYC, fun f hf => ?_, hD1, by omega, hdY, hC1, hC1Y⟩
  by_cases hfY : f ∈ Y
  · exact c.G1_sub (hYG hfY)
  · obtain ⟨z, hz, -, rfl⟩ := hC1Y f hf hfY
    exact c.Tv_F hz

/-- Claim 2, first part. -/
theorem claim2A (c : Cfg F u v P Su Tv) (hT3 : Tv.length = 3) (hT5 : ∀ z ∈ Tv, deg (G1 F u v P) z = 5)
    (hS : Su.length = 1 ∨ (Su.length = 3 ∧ ∀ z ∈ Su, deg (G1 F u v P) z = 5)) : False := by
  have hST : ∀ z ∈ Su, z ∉ Tv := fun z hzS hzT => by
    have := c.deg_G1 (c.Su_out z hzS); have := c.h.ok.2.1 z; have := hT5 z hzT
    simp [hzS, hzT] at *; omega
  rcases hS with hS1 | ⟨hS3, hS5⟩
  · obtain ⟨vc, hvc, Y, C1, D1, hYG, hcl, hYC, hC1F, hD1, hl1, -, hC1, hC1Y⟩ :=
      c.vstep hT3 (A := Tv) hT5 (fun z hz => hz)
    obtain ⟨u1, rfl⟩ : ∃ u1, Su = [u1] := List.length_eq_one_iff.mp hS1
    refine c.closePend (List.mem_singleton_self u1) hvc (fun e => hST u1 (by simp) (e ▸ hvc)) hYG hcl hYC hC1F hD1
      hl1 (fun z hz hz1 => by simp at hz; exact absurd hz hz1) hC1 (fun f hf hfY => Or.inr (hC1Y f hf hfY))
  · obtain ⟨vc, hvc, Y, C1, D1, hYG, hcl, hYC, hC1F, hD1, hl1, hdY, hC1, hC1Y⟩ :=
      c.vstep hT3 (A := Tv ++ Su) (fun a ha => by
        rcases List.mem_append.mp ha with h' | h'; exacts [hT5 a h', hS5 a h']) (fun z hz => by simp [hz])
    obtain ⟨u1, u2, u3, rfl⟩ : ∃ u1 u2 u3, Su = [u1, u2, u3] := by
      rcases Su with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩ <;> simp at hS3; exact ⟨a, b, d, rfl⟩
    have hn := c.nSu
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or] at hn
    -- degrees of the neighbors of `u` in `C1`
    have hdC1 : ∀ z ∈ [u1, u2, u3], deg C1 z = 5 := fun z hz => by
      have hzT : z ∉ Tv := hST z hz
      have hzv : z ≠ v := c.su_ne_v hz
      rw [← hdY z (by simp [hz])]
      refine le_antisymm (Finset.card_le_card fun f hf => ?_) (deg_mono hYC z)
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨?_, hf.2⟩
      by_contra hfY
      obtain ⟨y, hy, -, rfl⟩ := hC1Y f hf.1 hfY
      rcases Sym2.mem_iff.mp hf.2 with h' | h'
      · exact hzv h'
      · exact hzT (h' ▸ hy)
    have huC1 : u ∉ vs C1 := fun h' => by
      obtain ⟨f, hf, huf⟩ := mem_vs.mp h'
      by_cases hfY : f ∈ Y
      · exact c.u_nvs (vs_mono hYG (mem_vs.mpr ⟨f, hfY, huf⟩))
      · obtain ⟨y, hy, -, rfl⟩ := hC1Y f hf hfY
        rcases Sym2.mem_iff.mp huf with h'' | h''
        exacts [c.huv h'', c.tv_ne_u hy h''.symm]
    obtain ⟨uc, huc, C2, D2, hD2, hl2, hC12, hC2, hC2C1⟩ := ext3 hD1 hn.1.1 hn.1.2 hn.2.1
      (odd5 (hdC1 u1 (by simp))) (odd5 (hdC1 u2 (by simp))) (odd5 (hdC1 u3 (by simp))) huC1
    refine c.closePend huc hvc (fun e => hST uc huc (e ▸ hvc)) hYG hcl (hYC.trans hC12) (fun f hf => ?_) hD2
      (by omega) hC2 (fun z hz hzc => hC12 (hC1 z hz hzc)) (fun f hf hfY => ?_)
    · by_cases hf1 : f ∈ C1
      · exact hC1F hf1
      · obtain ⟨z, hz, -, rfl⟩ := hC2C1 f hf hf1
        exact c.Su_F hz
    · by_cases hf1 : f ∈ C1
      · exact Or.inr (hC1Y f hf1 hfY)
      · exact Or.inl (hC2C1 f hf hf1)

end Cfg

end LeanAportes.GallaiTwoDegenerate
