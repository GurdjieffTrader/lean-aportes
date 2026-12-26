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

public import LeanAportes.GallaiMaxDegreeSix.ReplacePath

@[expose] public section

/-! # Lemma 2.6, Case 3 without auxiliary edges: a K₅ that meets a path is absorbed with two more paths -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

lemma mem_five_iff {a b c d e x : V} : x ∈ [a, c, e, b, d] ↔ x ∈ [a, b, c, d, e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

theorem k5_local {a b c d e : V} (h5 : D5 a b c d e) {p : List V} (hp : IsP p)
    (ht : ∃ x ∈ p, x ∈ [a, b, c, d, e]) (hdis : ∀ f ∈ pedges p, f ∉ k5 a b c d e) :
    ∃ Qs : List (List V), Qs.length = 3 ∧ (∀ q ∈ Qs, IsP q) ∧
      (Qs.flatMap pedges).Perm (pedges p ++ (cyc [a, c, e, b, d] ++ cyc [a, b, c, d, e])) := by
  set c₂ : List V := [a, c, e, b, d] with hc₂
  set c₁ : List V := [a, b, c, d, e] with hc₁
  obtain ⟨hnd, -⟩ := k5_split h5
  have hn2 : c₂.Nodup := h5.nodup2
  have hn1 : c₁.Nodup := h5.nodup
  have hk : ∀ f, f ∈ k5 a b c d e ↔ f ∈ cyc c₂ ∨ f ∈ cyc c₁ := fun f => mem_k5_cyc h5
  have hd12 : ∀ f ∈ cyc c₂, f ∉ cyc c₁ := fun f h1 h2 => (List.nodup_append.mp hnd).2.2 f h1 f h2 rfl
  have hp2 : ∀ f ∈ pedges p, f ∉ cyc c₂ := fun f hf h => hdis f hf ((hk f).mpr (Or.inl h))
  have hp1 : ∀ f ∈ pedges p, f ∉ cyc c₁ := fun f hf h => hdis f hf ((hk f).mpr (Or.inr h))
  have hE : (pedges p ++ cyc c₂).Nodup :=
    List.nodup_append.mpr ⟨pedges_nodup hp.1, (List.nodup_append.mp hnd).1, fun x hx y hy hxy => by
      subst hxy; exact hp2 x hx hy⟩
  have hpair1 : ∀ x ∈ c₁, ∀ y ∈ c₁, x ≠ y → s(x, y) ∈ cyc c₂ ∨ s(x, y) ∈ cyc c₁ :=
    fun x hx y hy hxy => (hk _).mp (k5_pairs hx hy hxy)
  have hpair2 : ∀ x ∈ c₂, ∀ y ∈ c₂, x ≠ y → s(x, y) ∈ cyc c₁ ∨ s(x, y) ∈ cyc c₂ :=
    fun x hx y hy hxy => ((hk _).mp (k5_pairs (mem_five_iff.mp hx) (mem_five_iff.mp hy) hxy)).symm
  obtain ⟨x, hxp, hxc⟩ := ht
  rcases lemma21 _ p c₂ rfl hp.1 hn2 (by simp [hc₂]) hE ⟨x, hxp, mem_five_iff.mpr hxc⟩
      (by simpa [hc₂] using length_filter_le (c := c₂) hp.1) with ⟨P₁, P₂, hD⟩ | hx
  · have hL := perm_of_isDec2 hE hD
    obtain ⟨Q₁, Q₂, Q₃, hQ⟩ := step2 (M := cyc c₂) hE (hD.1 P₁ (by simp)) (hD.1 P₂ (by simp)) hL hn2
      (by simp [hc₂]) (fun f hf => List.mem_append_right _ hf)
      (fun f hf => by
        induction f using Sym2.ind with
        | h y z => exact ⟨y, Sym2.mem_mk_left _ _, mem_five_iff.mp (mem_of_mem_cyc hf (Sym2.mem_mk_left _ _))⟩)
      hn1 (by simp [hc₁])
      (fun f hf => by
        rcases List.mem_append.mp hf with hf | hf
        · exact hp1 f hf
        · exact hd12 f hf)
      hpair1
      (le_trans (four_le_of_nodup (hE.filter _) (M := cyc c₂) fun f hf => by simpa using (List.mem_filter.mp hf).2)
        (by simp [hc₂, cyc_cons]))
    have hLc : (pedges p ++ cyc c₂ ++ cyc c₁).Nodup :=
      List.nodup_append.mpr ⟨hE, cyc_nodup hn1 (by simp [hc₁]), fun f hf g hg hfg => by
        subst hfg
        rcases List.mem_append.mp hf with hf | hf
        · exact hp1 f hf hg
        · exact hd12 f hf hg⟩
    refine ⟨[Q₁, Q₂, Q₃], rfl, hQ.1, ?_⟩
    rw [← List.append_assoc]; exact perm_of_isDec hLc hQ
  · exfalso
    have := exc_four hp.1 hx hpair2 hp2
    have h0 : (pedges p).filter (· ∈ cyc c₁) = [] := List.filter_eq_nil_iff.mpr fun f hf => by simpa using hp1 f hf
    rw [h0] at this; simp at this

theorem add_k5 [Fintype V] {H : Finset (Sym2 V)} {D : List (List V)} (h : IsDec H D) {a b c d e : V}
    (h5 : D5 a b c d e) (hdis : Disjoint H (k5 a b c d e)) (hmeet : ∃ w ∈ vs (k5 a b c d e), w ∈ vs H) :
    ∃ D', IsDec (H ∪ k5 a b c d e) D' ∧ D'.length = D.length + 2 := by
  obtain ⟨hnd, heq⟩ := k5_split h5
  obtain ⟨t, htK, htH⟩ := hmeet
  have htc : t ∈ [a, b, c, d, e] := by
    obtain ⟨f, hf, htf⟩ := mem_vs.mp htK
    rcases (mem_k5_cyc h5).mp hf with hf | hf
    · exact mem_five_iff.mp (mem_of_mem_cyc hf htf)
    · exact mem_of_mem_cyc hf htf
  have hNH : ∀ f ∈ cyc [a, c, e, b, d] ++ cyc [a, b, c, d, e], f ∉ H := fun f hf hH =>
    Finset.disjoint_left.mp hdis hH (by rw [← heq, List.mem_toFinset]; exact hf)
  obtain ⟨D', hD', hlen⟩ := absorb_into h htH hnd hNH 2 fun p hp htp hpN =>
    k5_local h5 hp ⟨t, htp, htc⟩ fun f hf hk => hpN f hf (by rw [← heq] at hk; simpa using hk)
  exact ⟨D', by rwa [heq] at hD', hlen⟩

end LeanAportes.GallaiTwoDegenerate
