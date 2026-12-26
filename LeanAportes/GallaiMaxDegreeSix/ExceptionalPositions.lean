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

public import LeanAportes.GallaiMaxDegreeSix.ClaimFourEnds

@[expose] public section

/-! # Positions in the exceptional configuration and `lift2` with the position condition -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma idx_split {T L M R : List V} {a b : V} (hTn : T.Nodup) (hT : T = L ++ a :: (M ++ b :: R)) :
    T.idxOf a = L.length ∧ T.idxOf b = L.length + 1 + M.length := by
  have hn2 := hTn
  rw [hT, List.nodup_append] at hn2
  have haL : a ∉ L := fun h => hn2.2.2 a h a (List.mem_cons_self) rfl
  have hbL : b ∉ L := fun h => hn2.2.2 b h b (by simp) rfl
  have hn3 := hn2.2.1
  rw [List.nodup_cons] at hn3
  have hbM : b ∉ M := fun h => (List.nodup_append.mp hn3.2).2.2 b h b (List.mem_cons_self) rfl
  have hab : b ≠ a := fun e => hn3.1 (by rw [← e]; simp)
  refine ⟨by rw [hT, List.idxOf_append_of_notMem haL, List.idxOf_cons_self]; simp, ?_⟩
  rw [hT, List.idxOf_append_of_notMem hbL, List.idxOf_cons_ne _ (Ne.symm hab),
    List.idxOf_append_of_notMem hbM, List.idxOf_cons_self]
  omega

lemma pedges_of_idx : ∀ {T : List V}, T.Nodup → ∀ {x y : V}, x ∈ T → y ∈ T →
    T.idxOf y = T.idxOf x + 1 → s(x, y) ∈ pedges T
  | [], _, _, _, hx, _, _ => by simp at hx
  | t :: T', hTn, x, y, hx, hy, h => by
    rw [List.nodup_cons] at hTn
    by_cases hxt : x = t
    · subst hxt
      rw [List.idxOf_cons_self] at h
      have hyx : y ≠ x := fun e => by subst e; rw [List.idxOf_cons_self] at h; omega
      rw [List.idxOf_cons_ne _ (Ne.symm hyx)] at h
      rcases T' with _ | ⟨a, l⟩
      · simp at hy; exact absurd hy hyx
      · have hya : y = a := by
          by_contra hne
          rw [List.idxOf_cons_ne _ (Ne.symm hne)] at h
          simp at h
        subst hya; simp [pedges]
    · have hyt : y ≠ t := fun e => by
        subst e; rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hxt)] at h; omega
      rw [List.idxOf_cons_ne _ (Ne.symm hxt), List.idxOf_cons_ne _ (Ne.symm hyt)] at h
      have hx' : x ∈ T' := by simpa [hxt] using hx
      have hy' : y ∈ T' := by simpa [hyt] using hy
      have := pedges_of_idx hTn.2 hx' hy' (by simpa using h)
      rcases T' with _ | ⟨a, l⟩
      · simp at hx'
      · simp only [pedges, List.mem_cons]; exact Or.inr this

/-- Indices of the window of the exceptional configuration and of the edges of its cycle. -/
lemma exc_idx {T c : List V} (hTn : T.Nodup) (hx : Exc T c) : ∃ n,
    (∀ x ∈ c, n ≤ T.idxOf x ∧ T.idxOf x < n + 5) ∧
    ∀ w q, s(w, q) ∈ cyc c → (T.idxOf w + 2 ≤ T.idxOf q ∧ T.idxOf q ≤ T.idxOf w + 3) ∨
      (T.idxOf q + 2 ≤ T.idxOf w ∧ T.idxOf w ≤ T.idxOf q + 3) := by
  obtain ⟨A, B, p1, p2, p3, p4, p5, hT, hcp, hv⟩ := exc_window hx
  have hn := hTn
  rw [hT, List.nodup_append] at hn
  have hw := hn.2.1
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or, List.nil_append] at hw
  obtain ⟨⟨h12, h13, h14, h15, -⟩, ⟨h23, h24, h25, -⟩, ⟨h34, h35, -⟩, ⟨h45, -⟩, -, -⟩ := hw
  have hA : ∀ x ∈ [p1, p2, p3, p4, p5], x ∉ A := fun x hx h => hn.2.2 x h x (List.mem_append_left _ hx) rfl
  have key : ∀ x ∈ [p1, p2, p3, p4, p5], T.idxOf x = A.length + [p1, p2, p3, p4, p5].idxOf x := fun x hx => by
    rw [hT, List.idxOf_append_of_notMem (hA x hx), List.idxOf_append_of_mem hx]
  have i1 := key p1 (by simp); have i2 := key p2 (by simp); have i3 := key p3 (by simp)
  have i4 := key p4 (by simp); have i5 := key p5 (by simp)
  simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ h12, List.idxOf_cons_ne _ h13,
    List.idxOf_cons_ne _ h14, List.idxOf_cons_ne _ h15, List.idxOf_cons_ne _ h23,
    List.idxOf_cons_ne _ h24, List.idxOf_cons_ne _ h25, List.idxOf_cons_ne _ h34,
    List.idxOf_cons_ne _ h35, List.idxOf_cons_ne _ h45, Nat.succ_eq_add_one] at i1 i2 i3 i4 i5
  refine ⟨A.length, fun x hxc => ?_, fun w q h => ?_⟩
  · have := hv x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  · have h' := hcp.subset h
    simp only [cyc, List.cons_append, List.nil_append, pedges, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at h'
    rcases h' with h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- If the two neighbors of `w` in the exceptional cycle do not form an edge of the path, `w` is the center of the
window. -/
lemma exc_center {T c : List V} (hTn : T.Nodup) (hx : Exc T c) {w q r : V} (hw : w ∈ c)
    (hq : s(w, q) ∈ cyc c) (hr : s(w, r) ∈ cyc c) (hqr : q ≠ r) (hn : s(q, r) ∉ pedges T) :
    ∀ a ∈ c, ∀ L M R : List V, (T = L ++ a :: (M ++ w :: R) ∨ T = L ++ w :: (M ++ a :: R)) → M.length ≤ 1 := by
  obtain ⟨n, hin, hcy⟩ := exc_idx hTn hx
  have hqc := mem_of_mem_cyc hq (Sym2.mem_mk_right _ _)
  have hrc := mem_of_mem_cyc hr (Sym2.mem_mk_right _ _)
  have hqT := exc_sub hx hqc
  have hrT := exc_sub hx hrc
  have e1 := hcy _ _ hq
  have e2 := hcy _ _ hr
  have h1 := hin _ hw
  have h2 := hin _ hqc
  have h3 := hin _ hrc
  have hne : T.idxOf q ≠ T.idxOf r := fun h => hqr ((List.idxOf_inj hqT).mp h)
  have hn1 : T.idxOf r ≠ T.idxOf q + 1 := fun h => hn (pedges_of_idx hTn hqT hrT h)
  have hn2 : T.idxOf q ≠ T.idxOf r + 1 := fun h => hn (by rw [Sym2.eq_swap]; exact pedges_of_idx hTn hrT hqT h)
  have hw2 : T.idxOf w = n + 2 := by omega
  intro a ha L M R hT
  have h4 := hin _ ha
  rcases hT with hT | hT
  · obtain ⟨i1, i2⟩ := idx_split hTn hT; omega
  · obtain ⟨i1, i2⟩ := idx_split hTn hT; omega

lemma deg_sdiff_lt6 {F E : Finset (Sym2 V)} (hF : ∀ t, deg F t ≤ 6) {f : Sym2 V} (hfF : f ∈ F) (hfE : f ∈ E)
    {t : V} (ht : t ∈ f) : deg (F \ E) t < 6 := by
  have h1 : F \ E ⊆ F.erase f := fun g hg => by
    rw [Finset.mem_sdiff] at hg
    exact Finset.mem_erase.mpr ⟨fun e => hg.2 (e ▸ hfE), hg.1⟩
  have h2 := deg_mono h1 t
  have h3 := deg_erase_add hfF t
  rw [if_pos ht] at h3
  have := hF t
  omega

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

/-- `lift2` with the exceptional configuration reduced to position conditions in `T`. -/
theorem lift2y (c : Cfg F u v P Su Tv) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F)
    {x1 y1 x2 y2 : V} (hx1u : x1 ≠ u) (hy1u : y1 ≠ u) (hx1v : x1 ≠ v) (hy1v : y1 ≠ v) (hx2u : x2 ≠ u)
    (hy2u : y2 ≠ u) (hx2v : x2 ≠ v) (hy2v : y2 ≠ v)
    (h1a : s(x1, u) ∈ F) (h1b : s(u, y1) ∈ F) (h2a : s(x2, v) ∈ F) (h2b : s(v, y2) ∈ F)
    (h1aT : s(x1, u) ∉ Ed k T) (h1bT : s(u, y1) ∉ Ed k T) (h2aT : s(x2, v) ∉ Ed k T) (h2bT : s(v, y2) ∉ Ed k T)
    (hxy1 : x1 ≠ y1) (hxy2 : x2 ≠ y2) (h1F : s(x1, y1) ∈ F → s(x1, y1) ∈ Ed k T)
    (h2F : s(x2, y2) ∈ F → s(x2, y2) ∈ Ed k T) (huT : u ∈ T) (hvT : v ∈ T) (hne : s(x1, y1) ≠ s(x2, y2))
    (hEu : ∀ f ∈ F, u ∈ f → f ∈ Ed k T ∨ f = s(x1, u) ∨ f = s(u, y1))
    (hEv : ∀ f ∈ F, v ∈ f → f ∈ Ed k T ∨ f = s(x2, v) ∨ f = s(v, y2))
    (hd1 : s(x1, y1) ∈ F ∨ deg (F \ (Ed k T).toFinset) x1 < 6 ∨ deg (F \ (Ed k T).toFinset) y1 < 6)
    (hd2 : s(x2, y2) ∈ F ∨ deg (F \ (Ed k T).toFinset) x2 < 6 ∨ deg (F \ (Ed k T).toFinset) y2 < 6)
    (hnx : k = false → x1 ∈ T → y1 ∈ T → x2 ∈ T → y2 ∈ T → T.length ≠ 5 →
      (∀ a ∈ [u, v, x1, y1, x2, y2], ∀ b ∈ [u, v, x1, y1, x2, y2], ∀ L M R : List V,
        T = L ++ a :: (M ++ b :: R) → M.length ≤ 3) →
      (s(x1, y1) ∉ F → ∀ a ∈ [v, x1, y1, x2, y2], ∀ L M R : List V,
        (T = L ++ a :: (M ++ u :: R) ∨ T = L ++ u :: (M ++ a :: R)) → M.length ≤ 1) →
      (s(x2, y2) ∉ F → ∀ a ∈ [u, x1, y1, x2, y2], ∀ L M R : List V,
        (T = L ++ a :: (M ++ v :: R) ∨ T = L ++ v :: (M ++ a :: R)) → M.length ≤ 1) →
      (∃ n : ℕ, (∀ a ∈ [u, v, x1, y1, x2, y2], n ≤ T.idxOf a ∧ T.idxOf a < n + 5) ∧
        ∀ t ∈ [x1, y1, x2, y2], ∀ w, s(t, w) ∈ F → s(t, w) ∈ pedges T ∨ (n ≤ T.idxOf w ∧ T.idxOf w < n + 5)) →
      False) : False := by
  refine c.lift2 hT hTF hx1u hy1u hx1v hy1v hx2u hy2u hx2v hy2v h1a h1b h2a h2b h1aT h1bT h2aT h2bT hxy1 hxy2
    h1F h2F huT hvT hne hEu hEv hd1 hd2 ?_
  intro hk c' hlen hcF hu hv hcl hX
  subst hk
  have hTn : T.Nodup := hT.1
  have hPT : ∀ f ∈ pedges T, f ∈ F := fun f hf => hTF f (by rw [Ed_false]; exact hf)
  have nbU : ∀ q, s(u, q) ∈ cyc c' → q = x1 ∨ q = y1 := fun q hq => by
    obtain ⟨hF', hE'⟩ := hcF _ hq
    rcases hEu _ hF' (Sym2.mem_mk_left _ _) with h | h | h
    · exact absurd h hE'
    · rcases Sym2.eq_iff.mp h with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd e.symm hx1u
      · exact Or.inl e
    · rcases Sym2.eq_iff.mp h with ⟨-, e⟩ | ⟨e, -⟩
      · exact Or.inr e
      · exact absurd e.symm hy1u
  have nbV : ∀ q, s(v, q) ∈ cyc c' → q = x2 ∨ q = y2 := fun q hq => by
    obtain ⟨hF', hE'⟩ := hcF _ hq
    rcases hEv _ hF' (Sym2.mem_mk_left _ _) with h | h | h
    · exact absurd h hE'
    · rcases Sym2.eq_iff.mp h with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd e.symm hx2v
      · exact Or.inl e
    · rcases Sym2.eq_iff.mp h with ⟨-, e⟩ | ⟨e, -⟩
      · exact Or.inr e
      · exact absurd e.symm hy2v
  obtain ⟨-, hx1c, hy1c, hx1T, hy1T, hux1, huy1⟩ := exc_lifted hTn hX hu nbU
  obtain ⟨-, hx2c, hy2c, hx2T, hy2T, hvx2, hvy2⟩ := exc_lifted hTn hX hv nbV
  by_cases h5 : T.length = 5
  · refine c.h.no_exc_closed' hTn hX h5 hPT (fun f hf => (hcF f hf).1) (fun t ht f hf htf => ?_)
    by_cases htu : t = u
    · subst htu
      rcases hEu f hf htf with h | h | h
      · exact Or.inr (by rwa [Ed_false] at h)
      · exact Or.inl (by rw [h, Sym2.eq_swap]; exact hux1)
      · exact Or.inl (by rw [h]; exact huy1)
    by_cases htv : t = v
    · subst htv
      rcases hEv f hf htf with h | h | h
      · exact Or.inr (by rwa [Ed_false] at h)
      · exact Or.inl (by rw [h, Sym2.eq_swap]; exact hvx2)
      · exact Or.inl (by rw [h]; exact hvy2)
    rcases hcl t ht htu htv f hf htf with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [Ed_false] at h)
  have hL : ∀ a ∈ [u, v, x1, y1, x2, y2], a ∈ c' := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h <;> rw [h] <;> assumption
  refine hnx rfl hx1T hy1T hx2T hy2T h5 (fun a ha b hb L M R hTd => exc_span hTn hX (hL a ha) (hL b hb) hTd)
    (fun hn a ha => exc_center hTn hX hu hux1 huy1 hxy1 (fun h => hn (hPT _ h)) a (hL a (List.mem_cons_of_mem _ ha)))
    (fun hn a ha => exc_center hTn hX hv hvx2 hvy2 hxy2 (fun h => hn (hPT _ h)) a (hL a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with h | h | h | h | h <;> simp only [h, true_or, or_true]))) ?_
  obtain ⟨n, hin, -⟩ := exc_idx hTn hX
  refine ⟨n, fun a ha => hin a (hL a ha), fun t ht w hw => ?_⟩
  have htc : t ∈ c' := hL t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
  have htuv : t ≠ u ∧ t ≠ v := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [⟨hx1u, hx1v⟩, ⟨hy1u, hy1v⟩, ⟨hx2u, hx2v⟩, ⟨hy2u, hy2v⟩]
  rcases hcl t htc htuv.1 htuv.2 _ hw (Sym2.mem_mk_left _ _) with h | h
  · exact Or.inr (hin w (mem_of_mem_cyc h (Sym2.mem_mk_right _ _)))
  · exact Or.inl (by rwa [Ed_false] at h)

theorem lift2x (c : Cfg F u v P Su Tv) {k : Bool} {T : List V} (hT : OkT k T) (hTF : ∀ f ∈ Ed k T, f ∈ F)
    {x1 y1 x2 y2 : V} (hx1u : x1 ≠ u) (hy1u : y1 ≠ u) (hx1v : x1 ≠ v) (hy1v : y1 ≠ v) (hx2u : x2 ≠ u)
    (hy2u : y2 ≠ u) (hx2v : x2 ≠ v) (hy2v : y2 ≠ v)
    (h1a : s(x1, u) ∈ F) (h1b : s(u, y1) ∈ F) (h2a : s(x2, v) ∈ F) (h2b : s(v, y2) ∈ F)
    (h1aT : s(x1, u) ∉ Ed k T) (h1bT : s(u, y1) ∉ Ed k T) (h2aT : s(x2, v) ∉ Ed k T) (h2bT : s(v, y2) ∉ Ed k T)
    (hxy1 : x1 ≠ y1) (hxy2 : x2 ≠ y2) (h1F : s(x1, y1) ∈ F → s(x1, y1) ∈ Ed k T)
    (h2F : s(x2, y2) ∈ F → s(x2, y2) ∈ Ed k T) (huT : u ∈ T) (hvT : v ∈ T) (hne : s(x1, y1) ≠ s(x2, y2))
    (hEu : ∀ f ∈ F, u ∈ f → f ∈ Ed k T ∨ f = s(x1, u) ∨ f = s(u, y1))
    (hEv : ∀ f ∈ F, v ∈ f → f ∈ Ed k T ∨ f = s(x2, v) ∨ f = s(v, y2))
    (hd1 : s(x1, y1) ∈ F ∨ deg (F \ (Ed k T).toFinset) x1 < 6 ∨ deg (F \ (Ed k T).toFinset) y1 < 6)
    (hd2 : s(x2, y2) ∈ F ∨ deg (F \ (Ed k T).toFinset) x2 < 6 ∨ deg (F \ (Ed k T).toFinset) y2 < 6)
    (hnx : k = false → x1 ∈ T → y1 ∈ T → x2 ∈ T → y2 ∈ T → T.length ≠ 5 →
      (∀ a ∈ [u, v, x1, y1, x2, y2], ∀ b ∈ [u, v, x1, y1, x2, y2], ∀ L M R : List V,
        T = L ++ a :: (M ++ b :: R) → M.length ≤ 3) →
      (s(x1, y1) ∉ F → ∀ a ∈ [v, x1, y1, x2, y2], ∀ L M R : List V,
        (T = L ++ a :: (M ++ u :: R) ∨ T = L ++ u :: (M ++ a :: R)) → M.length ≤ 1) →
      (s(x2, y2) ∉ F → ∀ a ∈ [u, x1, y1, x2, y2], ∀ L M R : List V,
        (T = L ++ a :: (M ++ v :: R) ∨ T = L ++ v :: (M ++ a :: R)) → M.length ≤ 1) → False) : False :=
  c.lift2y hT hTF hx1u hy1u hx1v hy1v hx2u hy2u hx2v hy2v h1a h1b h2a h2b h1aT h1bT h2aT h2bT hxy1 hxy2 h1F h2F
    huT hvT hne hEu hEv hd1 hd2 fun hk a b d e f g h i _ => hnx hk a b d e f g h i

end Cfg

end LeanAportes.GallaiTwoDegenerate
