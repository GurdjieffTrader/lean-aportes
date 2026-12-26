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

public import LeanAportes.GallaiMaxDegreeSix.LemmaTwoSixCaseThree

@[expose] public section

/-! # The class of Theorem 3.2 and the absorption of components

`Ok6 F`: no loops, maximum degree at most 6 and the vertices of degree 6 independent. `Kg F`: `F` is a K3, a K5 − e
or a K5 (the K-graphs). `MinCE6`: minimal counterexample by number of edges. `absorb6` and `MinCE6.no_red` follow
`absorb` and `MinCE.no_red` from `GallaiTreewidthThree`, with the K5. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

def Ok6 (F : Finset (Sym2 V)) : Prop :=
  Loopless F ∧ (∀ v, deg F v ≤ 6) ∧ ∀ x y, s(x, y) ∈ F → deg F x = 6 → deg F y = 6 → False

lemma Ok6.mono {F G : Finset (Sym2 V)} (h : Ok6 F) (hG : G ⊆ F) : Ok6 G := by
  refine ⟨fun e he => h.1 e (hG he), fun v => (deg_mono hG v).trans (h.2.1 v), fun x y he hx hy => ?_⟩
  have h1 := deg_mono hG x; have h2 := deg_mono hG y; have h3 := h.2.1 x; have h4 := h.2.1 y
  exact h.2.2 x y (hG he) (by omega) (by omega)

def Kg (F : Finset (Sym2 V)) : Prop := IsK3 F ∨ IsK5m F ∨ IsK5 F

lemma card_vs_k5 {a b c d e : V} (h : D5 a b c d e) : 5 ≤ (vs (k5 a b c d e)).card := by
  have hsub : ({a, b, c, d, e} : Finset V) ⊆ vs (k5 a b c d e) := by
    intro w hw
    have hw' : w ∈ [a, b, c, d, e] := by simpa using hw
    obtain ⟨t, ht, htw⟩ : ∃ t ∈ [a, b, c, d, e], t ≠ w := by
      by_cases hwa : w = a
      · exact ⟨b, by simp, by rw [hwa]; exact Ne.symm h.uv⟩
      · exact ⟨a, by simp, Ne.symm hwa⟩
    exact mem_vs.mpr ⟨s(w, t), k5_pairs hw' ht (Ne.symm htw), Sym2.mem_mk_left _ _⟩
  have := Finset.card_le_card hsub
  have h1 := h.uv; have h2 := h.ux; have h3 := h.uy; have h4 := h.uz; have h5 := h.vx
  have h6 := h.vy; have h7 := h.vz; have h8 := h.xy; have h9 := h.xz; have h10 := h.yz
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]), Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
    Finset.card_insert_of_notMem (by simp [h8, h9]), Finset.card_pair h10] at this
  exact this

/-- Absorption: the good components of `R` are decomposed separately; those that are K-graphs and meet `H` go in
with one or two more paths. -/
theorem absorb6 : ∀ (n : ℕ) (R H : Finset (Sym2 V)) (D : List (List V)), R.card < n → IsDec H D →
    Disjoint H R →
    (∀ v ∈ vs R, Good (cc R v) ∨ (Kg (cc R v) ∧ ∃ w ∈ vs (cc R v), w ∈ vs H)) →
    ∃ D', IsDec (H ∪ R) D' ∧ 2 * D'.length ≤ 2 * D.length + (vs R).card := by
  intro n
  induction n with
  | zero => intro R H D h; omega
  | succ n ih =>
  intro R H D hn hD hdis hR
  by_cases hR0 : R = ∅
  · subst hR0; exact ⟨D, by simpa using hD, by simp⟩
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
  obtain ⟨v, hv⟩ : ∃ v, v ∈ e₀ := by
    induction e₀ using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
  have hvR : v ∈ vs R := mem_vs.mpr ⟨e₀, he₀, hv⟩
  have hCR : cc R v ⊆ R := comp_subset R v
  have hcard' : (R \ cc R v).card < n := by
    have := Finset.card_lt_card (Finset.sdiff_ssubset hCR (comp_nonempty hvR)); omega
  have hsplit := vs_split R v
  have hRR : cc R v ∪ (R \ cc R v) = R := comp_union_sdiff R v
  have hdisCR' : Disjoint (cc R v) (R \ cc R v) := Finset.disjoint_sdiff
  have hdisHR' : Disjoint H (R \ cc R v) := Finset.disjoint_of_subset_right Finset.sdiff_subset hdis
  have hdisHC : Disjoint H (cc R v) := Finset.disjoint_of_subset_right hCR hdis
  have hR' : ∀ H' : Finset (Sym2 V), vs H ⊆ vs H' → ∀ w ∈ vs (R \ cc R v), Good (cc (R \ cc R v) w) ∨
      (Kg (cc (R \ cc R v) w) ∧ ∃ t ∈ vs (cc (R \ cc R v) w), t ∈ vs H') := by
    intro H' hHH' w hw
    rw [comp_sdiff hw]
    rcases hR w (vs_mono Finset.sdiff_subset hw) with hg | ⟨hk, t, ht, htH⟩
    · exact Or.inl hg
    · exact Or.inr ⟨hk, t, ht, hHH' htH⟩
  -- common step: `cc R v` has already gone in with `k` more paths
  have step : ∀ (k : ℕ) (D₀ : List (List V)), IsDec (H ∪ cc R v) D₀ → D₀.length = D.length + k →
      2 * k ≤ (vs (cc R v)).card →
      ∃ D', IsDec (H ∪ R) D' ∧ 2 * D'.length ≤ 2 * D.length + (vs R).card := by
    intro k D₀ hD₀ hlen₀ hk
    obtain ⟨D₁, hD₁, hlen₁⟩ := ih (R \ cc R v) (H ∪ cc R v) D₀ hcard' hD₀
      (by rw [Finset.disjoint_union_left]; exact ⟨hdisHR', hdisCR'⟩)
      (hR' (H ∪ cc R v) (vs_mono Finset.subset_union_left))
    refine ⟨D₁, by rwa [Finset.union_assoc, hRR] at hD₁, ?_⟩
    omega
  rcases hR v hvR with hg | ⟨hk, t, ht, htH⟩
  · obtain ⟨DC, hDC, hlenC⟩ := hg
    obtain ⟨D₁, hD₁, hlen₁⟩ := ih (R \ cc R v) H D hcard' hD hdisHR' (hR' H subset_rfl)
    have hdis₁ : Disjoint (H ∪ (R \ cc R v)) (cc R v) := by
      rw [Finset.disjoint_union_left]; exact ⟨hdisHC, hdisCR'.symm⟩
    refine ⟨D₁ ++ DC, ?_, ?_⟩
    · have := hD₁.append hDC hdis₁
      convert this using 1
      conv_lhs => rw [← hRR]
      ext f; simp only [Finset.mem_union]; tauto
    · rw [List.length_append]
      have : 2 * DC.length ≤ (vs (cc R v)).card := by
        have := Nat.mul_div_le (vs (cc R v)).card 2
        rw [Nat.le_div_iff_mul_le (by norm_num)] at hlenC; omega
      omega
  · rcases hk with ⟨a, b, c, hab, hbc, hac, hC⟩ | ⟨u, w, x, y, z, h5, hC⟩ | ⟨a, b, c, d, e, h5, hC⟩
    · have hcnd : [a, b, c].Nodup := by simp [hab, hbc, hac]
      have hcF : ∀ f ∈ cyc [a, b, c], f ∉ H := fun f hf hH => by
        have : f ∈ cc R v := by rw [hC, ← cyc_tri, List.mem_toFinset]; exact hf
        exact Finset.disjoint_left.mp hdisHC hH this
      obtain ⟨D₀, hD₀, hlen₀⟩ := add_short_cycle hD hcnd (by simp) (by simp) hcF
        ⟨t, mem_vs_tri (hC ▸ ht), htH⟩
      rw [cyc_tri, ← hC] at hD₀
      have := card_vs_tri hab hbc hac
      rw [← hC] at this
      exact step 1 D₀ hD₀ hlen₀ (by omega)
    · obtain ⟨D₀, hD₀, hlen₀⟩ := add_k5m hD h5 (hC ▸ hdisHC) ⟨t, hC ▸ ht, htH⟩
      rw [← hC] at hD₀
      have := card_vs_k5m h5
      rw [← hC] at this
      exact step 2 D₀ hD₀ hlen₀ (by omega)
    · obtain ⟨D₀, hD₀, hlen₀⟩ := add_k5 hD h5 (hC ▸ hdisHC) ⟨t, hC ▸ ht, htH⟩
      rw [← hC] at hD₀
      have := card_vs_k5 h5
      rw [← hC] at this
      exact step 2 D₀ hD₀ hlen₀ (by omega)

/-- Minimal counterexample to Theorem 3.2, by number of edges. -/
structure MinCE6 (F : Finset (Sym2 V)) : Prop where
  ok : Ok6 F
  conn : Conn F
  bad : ¬ Good F
  nk : ¬ Kg F
  ih : ∀ G : Finset (Sym2 V), G.card < F.card → Ok6 G → Conn G → Good G ∨ Kg G

namespace MinCE6

variable {F : Finset (Sym2 V)}

/-- There is no reducing subgraph: a decomposition of `H ⊆ F` with `2|D| + |V(F − E(H))| ≤ |V(F)|` would make `F`
good. -/
theorem no_red (h : MinCE6 F) {H : Finset (Sym2 V)} {D : List (List V)} (hHF : H ⊆ F) (hD : IsDec H D)
    (hne : H.Nonempty) (hiso : 2 * D.length + (vs (F \ H)).card ≤ (vs F).card) : False := by
  apply h.bad
  obtain ⟨D', hD', hlen⟩ := absorb6 _ (F \ H) H D (Nat.lt_succ_self _) hD Finset.disjoint_sdiff (fun v hv => by
    have hsub : cc (F \ H) v ⊆ F := (comp_subset _ _).trans Finset.sdiff_subset
    have hlt : (cc (F \ H) v).card < F.card := by
      obtain ⟨e, he⟩ := hne
      exact Finset.card_lt_card ⟨hsub, fun h' => (Finset.mem_sdiff.mp ((comp_subset _ _) (h' (hHF he)))).2 he⟩
    rcases h.ih _ hlt (h.ok.mono hsub) (conn_cc _ _) with hg | hk
    · exact Or.inl hg
    · exact Or.inr ⟨hk, touch h.conn hHF hne hv⟩)
  rw [Finset.union_sdiff_of_subset hHF] at hD'
  refine ⟨D', hD', ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

end MinCE6

end LeanAportes.GallaiTwoDegenerate
