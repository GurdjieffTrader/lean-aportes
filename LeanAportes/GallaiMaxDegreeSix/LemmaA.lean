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

public import LeanAportes.GallaiMaxDegreeSix.ExceptionalPositions

@[expose] public section

/-! # Closing with a path `A ++ P ++ C` and both ends lifted; Lemma A -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace Cfg

variable {F : Finset (Sym2 V)} {u v : V} {P Su Tv : List V}

lemma deg_G1_both (c : Cfg F u v P Su Tv) {z : V} (hS : z ∈ Su) (hT : z ∈ Tv) : deg (G1 F u v P) z ≤ 4 := by
  have := c.deg_G1 (c.Su_out z hS); have := c.h.ok.2.1 z; simp [hS, hT] at *; omega

lemma deg_G1_leT (c : Cfg F u v P Su Tv) {z : V} (hT : z ∈ Tv) : deg (G1 F u v P) z ≤ 5 := by
  have := c.deg_G1 (c.Tv_out z hT); have := c.h.ok.2.1 z; simp [hT] at *; omega

lemma deg_G1_ind (c : Cfg F u v P Su Tv) {z a b : V} (hz : z ∈ Tv) (ha : a ∈ Su) (hb : b ∈ Su) :
    deg (G1 F u v P) z + (if z = a ∨ z = b then 1 else 0) ≤ 5 := by
  split_ifs with h
  · have hzS : z ∈ Su := by rcases h with rfl | rfl <;> assumption
    have := c.deg_G1_both hzS hz; omega
  · have := c.deg_G1_leT hz; omega

lemma P_cons (c : Cfg F u v P Su Tv) : ∃ P', P = u :: P' := by
  have hd := c.hd
  rcases P with _ | ⟨a, P'⟩
  · simp at hd
  · simp at hd; exact ⟨P', by rw [hd]⟩

/-- Closing with the path `A ++ P ++ C`, lifting `u` between `x1, y1 ∈ Su` and `v` between `x2, y2 ∈ Tv`. -/
theorem liftAPCy (c : Cfg F u v P Su Tv) (A C : List V) (hT : IsP (A ++ (P ++ C)))
    (hAF : ∀ e ∈ pedges (A ++ [u]), e ∈ F) (hCF : ∀ e ∈ pedges (v :: C), e ∈ F) {x1 y1 x2 y2 : V}
    (hx1 : x1 ∈ Su) (hy1 : y1 ∈ Su) (hx2 : x2 ∈ Tv) (hy2 : y2 ∈ Tv) (hxy1 : x1 ≠ y1) (hxy2 : x2 ≠ y2)
    (hx1A : s(u, x1) ∉ pedges (A ++ [u])) (hy1A : s(u, y1) ∉ pedges (A ++ [u]))
    (hx2C : s(v, x2) ∉ pedges (v :: C)) (hy2C : s(v, y2) ∉ pedges (v :: C))
    (hEu : ∀ a ∈ Su, a = x1 ∨ a = y1 ∨ s(u, a) ∈ pedges (A ++ [u]))
    (hEv : ∀ b ∈ Tv, b = x2 ∨ b = y2 ∨ s(v, b) ∈ pedges (v :: C))
    (h1F : s(x1, y1) ∈ F → s(x1, y1) ∈ pedges (A ++ (P ++ C)))
    (h2F : s(x2, y2) ∈ F → s(x2, y2) ∈ pedges (A ++ (P ++ C))) (hne : s(x1, y1) ≠ s(x2, y2))
    (hd1 : s(x1, y1) ∈ F ∨ deg (F \ (pedges (A ++ (P ++ C))).toFinset) x1 < 6 ∨
      deg (F \ (pedges (A ++ (P ++ C))).toFinset) y1 < 6)
    (hd2 : s(x2, y2) ∈ F ∨ deg (F \ (pedges (A ++ (P ++ C))).toFinset) x2 < 6 ∨
      deg (F \ (pedges (A ++ (P ++ C))).toFinset) y2 < 6)
    (hnx : x1 ∈ A ++ (P ++ C) → y1 ∈ A ++ (P ++ C) → x2 ∈ A ++ (P ++ C) → y2 ∈ A ++ (P ++ C) →
      (A ++ (P ++ C)).length ≠ 5 →
      (∀ a ∈ [u, v, x1, y1, x2, y2], ∀ b ∈ [u, v, x1, y1, x2, y2], ∀ L M R : List V,
        A ++ (P ++ C) = L ++ a :: (M ++ b :: R) → M.length ≤ 3) →
      (s(x1, y1) ∉ F → ∀ a ∈ [v, x1, y1, x2, y2], ∀ L M R : List V,
        (A ++ (P ++ C) = L ++ a :: (M ++ u :: R) ∨ A ++ (P ++ C) = L ++ u :: (M ++ a :: R)) → M.length ≤ 1) →
      (s(x2, y2) ∉ F → ∀ a ∈ [u, x1, y1, x2, y2], ∀ L M R : List V,
        (A ++ (P ++ C) = L ++ a :: (M ++ v :: R) ∨ A ++ (P ++ C) = L ++ v :: (M ++ a :: R)) → M.length ≤ 1) →
      (∃ n : ℕ, (∀ a ∈ [u, v, x1, y1, x2, y2], n ≤ (A ++ (P ++ C)).idxOf a ∧ (A ++ (P ++ C)).idxOf a < n + 5) ∧
        ∀ t ∈ [x1, y1, x2, y2], ∀ w, s(t, w) ∈ F → s(t, w) ∈ pedges (A ++ (P ++ C)) ∨
          (n ≤ (A ++ (P ++ C)).idxOf w ∧ (A ++ (P ++ C)).idxOf w < n + 5)) →
      False) : False := by
  have hn := hT.1
  rw [List.nodup_append, List.nodup_append] at hn
  have huC : u ∉ C := fun h => hn.2.1.2.2 u c.u_mem u h rfl
  have hvA : v ∉ A := fun h => hn.2.2 v h v (List.mem_append_left _ c.v_mem) rfl
  have mT : ∀ e, e ∈ Ed false (A ++ (P ++ C)) ↔ e ∈ pedges (A ++ [u]) ∨ e ∈ pedges P ∨ e ∈ pedges (v :: C) :=
    fun e => by rw [Ed_false]; exact mem_pedges_APC c.hd c.hl A C
  have nC : ∀ x, s(u, x) ∉ pedges (v :: C) := fun x h => by
    rcases List.mem_cons.mp (mem_of_mem_pedges h (Sym2.mem_mk_left _ _)) with e | e
    exacts [c.huv e, huC e]
  have nA : ∀ x, s(v, x) ∉ pedges (A ++ [u]) := fun x h => by
    have := mem_of_mem_pedges h (Sym2.mem_mk_left _ _)
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with e | e
    exacts [hvA e, c.huv e.symm]
  refine c.lift2y (k := false) (T := A ++ (P ++ C)) hT (fun f hf => ?_) (c.su_ne_u hx1) (c.su_ne_u hy1)
    (c.su_ne_v hx1) (c.su_ne_v hy1) (c.tv_ne_u hx2) (c.tv_ne_u hy2) (c.tv_ne_v hx2) (c.tv_ne_v hy2)
    (by rw [Sym2.eq_swap]; exact c.Su_F hx1) (c.Su_F hy1) (by rw [Sym2.eq_swap]; exact c.Tv_F hx2) (c.Tv_F hy2)
    ?_ ?_ ?_ ?_ hxy1 hxy2 h1F h2F (List.mem_append_right _ (List.mem_append_left _ c.u_mem))
    (List.mem_append_right _ (List.mem_append_left _ c.v_mem)) hne (fun f hf hu => ?_) (fun f hf hv => ?_)
    hd1 hd2 (fun _ => hnx)
  · rcases (mT f).mp hf with h | h | h
    exacts [hAF f h, c.hPF f h, hCF f h]
  · rw [mT]; rintro (h | h | h)
    · rw [Sym2.eq_swap] at h; exact hx1A h
    · exact c.not_pedges_of (c.Su_out x1 hx1) h
    · rw [Sym2.eq_swap] at h; exact nC _ h
  · rw [mT]; rintro (h | h | h)
    · exact hy1A h
    · exact c.not_pedges_of' (c.Su_out y1 hy1) h
    · exact nC _ h
  · rw [mT]; rintro (h | h | h)
    · rw [Sym2.eq_swap] at h; exact nA _ h
    · exact c.not_pedges_of (c.Tv_out x2 hx2) h
    · rw [Sym2.eq_swap] at h; exact hx2C h
  · rw [mT]; rintro (h | h | h)
    · exact nA _ h
    · exact c.not_pedges_of' (c.Tv_out y2 hy2) h
    · exact hy2C h
  · rcases c.edge_u hf hu with h | ⟨z, hz, rfl⟩
    · exact Or.inl ((mT _).mpr (Or.inr (Or.inl h)))
    · rcases hEu z hz with rfl | rfl | h
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ((mT _).mpr (Or.inl h))
  · rcases c.edge_v hf hv with h | ⟨z, hz, rfl⟩
    · exact Or.inl ((mT _).mpr (Or.inr (Or.inl h)))
    · rcases hEv z hz with rfl | rfl | h
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ((mT _).mpr (Or.inr (Or.inr h)))

theorem liftAPC (c : Cfg F u v P Su Tv) (A C : List V) (hT : IsP (A ++ (P ++ C)))
    (hAF : ∀ e ∈ pedges (A ++ [u]), e ∈ F) (hCF : ∀ e ∈ pedges (v :: C), e ∈ F) {x1 y1 x2 y2 : V}
    (hx1 : x1 ∈ Su) (hy1 : y1 ∈ Su) (hx2 : x2 ∈ Tv) (hy2 : y2 ∈ Tv) (hxy1 : x1 ≠ y1) (hxy2 : x2 ≠ y2)
    (hx1A : s(u, x1) ∉ pedges (A ++ [u])) (hy1A : s(u, y1) ∉ pedges (A ++ [u]))
    (hx2C : s(v, x2) ∉ pedges (v :: C)) (hy2C : s(v, y2) ∉ pedges (v :: C))
    (hEu : ∀ a ∈ Su, a = x1 ∨ a = y1 ∨ s(u, a) ∈ pedges (A ++ [u]))
    (hEv : ∀ b ∈ Tv, b = x2 ∨ b = y2 ∨ s(v, b) ∈ pedges (v :: C))
    (h1F : s(x1, y1) ∈ F → s(x1, y1) ∈ pedges (A ++ (P ++ C)))
    (h2F : s(x2, y2) ∈ F → s(x2, y2) ∈ pedges (A ++ (P ++ C))) (hne : s(x1, y1) ≠ s(x2, y2))
    (hd1 : s(x1, y1) ∈ F ∨ deg (F \ (pedges (A ++ (P ++ C))).toFinset) x1 < 6 ∨
      deg (F \ (pedges (A ++ (P ++ C))).toFinset) y1 < 6)
    (hd2 : s(x2, y2) ∈ F ∨ deg (F \ (pedges (A ++ (P ++ C))).toFinset) x2 < 6 ∨
      deg (F \ (pedges (A ++ (P ++ C))).toFinset) y2 < 6)
    (hnx : x1 ∈ A ++ (P ++ C) → y1 ∈ A ++ (P ++ C) → x2 ∈ A ++ (P ++ C) → y2 ∈ A ++ (P ++ C) →
      (A ++ (P ++ C)).length ≠ 5 →
      (∀ a ∈ [u, v, x1, y1, x2, y2], ∀ b ∈ [u, v, x1, y1, x2, y2], ∀ L M R : List V,
        A ++ (P ++ C) = L ++ a :: (M ++ b :: R) → M.length ≤ 3) →
      (s(x1, y1) ∉ F → ∀ a ∈ [v, x1, y1, x2, y2], ∀ L M R : List V,
        (A ++ (P ++ C) = L ++ a :: (M ++ u :: R) ∨ A ++ (P ++ C) = L ++ u :: (M ++ a :: R)) → M.length ≤ 1) →
      (s(x2, y2) ∉ F → ∀ a ∈ [u, x1, y1, x2, y2], ∀ L M R : List V,
        (A ++ (P ++ C) = L ++ a :: (M ++ v :: R) ∨ A ++ (P ++ C) = L ++ v :: (M ++ a :: R)) → M.length ≤ 1) →
      False) : False :=
  c.liftAPCy A C hT hAF hCF hx1 hy1 hx2 hy2 hxy1 hxy2 hx1A hy1A hx2C hy2C hEu hEv h1F h2F hne hd1 hd2
    fun a b d e f g h i _ => hnx a b d e f g h i

end Cfg

end LeanAportes.GallaiTwoDegenerate
