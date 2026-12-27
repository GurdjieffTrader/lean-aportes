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

public import LeanAportes.PerfectFactorizationTwoP.Colouring

@[expose] public section

/-! The union of two colour classes is connected. Two factors `F_k`, `F_l` give the translation by
`2(l - k)` on each side, two factors `G_d`, `G_e` the translation by `d - e`, and `F_k` with
`G_d` the translation by `-2d`, each a composition of two reflections or of two cross edges.
Since `p` is an odd prime, these translations generate `ZMod p`. -/

namespace PerfectTwoP

open SimpleGraph

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
lemma adj_of {R : W p → W p → Prop} {x y : W p} (hxy : x ≠ y) (h : R x y) :
    (fromRel R).Adj x y := ⟨hxy, Or.inl h⟩

omit hp in
lemma ne_of_snd {s : Bool} {a b : ZMod p} (h : a ≠ b) : ((s, a) : W p) ≠ (s, b) := by
  intro e; exact h (Prod.ext_iff.1 e).2

omit hp in
lemma ne_of_fst {a b : ZMod p} {s t : Bool} (h : s ≠ t) : ((s, a) : W p) ≠ (t, b) := by
  intro e; exact h (Prod.ext_iff.1 e).1

lemma refl_ne (hp2 : p ≠ 2) {k a : ZMod p} (h : a ≠ k) : a ≠ 2 * k - a := by
  intro e; apply h
  have h2 := two_ne_zero' hp2
  have : 2 * a = 2 * k := by linear_combination e
  exact mul_left_cancel₀ h2 this

lemma F_same (k a : ZMod p) (s : Bool) : isF k ((s, a) : W p) (s, 2 * k - a) :=
  Or.inl ⟨rfl, by ring⟩

lemma F_cross (k : ZMod p) : isF k ((false, k) : W p) (true, k) :=
  Or.inr ⟨by simp, rfl, rfl⟩

lemma G_cross (d a : ZMod p) : isG d ((false, a) : W p) (true, a + d) :=
  ⟨by simp, by simp [yx]⟩

omit hp in
/-- A graph in which every vertex reaches `(false, k)` is connected. -/
lemma connected_of_reach {G : SimpleGraph (W p)} (k : ZMod p)
    (h : ∀ x, G.Reachable x (false, k)) : G.Connected :=
  { preconnected := fun x y => (h x).trans (h y).symm, nonempty := ⟨(false, k)⟩ }

/-- Two factors `F_k` and `F_l` with `k ≠ l` form a connected graph. -/
lemma conn_FF (hp2 : p ≠ 2) {k l : ZMod p} (hkl : k ≠ l) :
    (fromRel fun x y => isF k x y ∨ isF l x y).Connected := by
  set G := fromRel fun x y : W p => isF k x y ∨ isF l x y
  have h2 := two_ne_zero' hp2
  have hFk : ∀ s a, a ≠ k → G.Adj (s, a) (s, 2 * k - a) := fun s a ha =>
    adj_of (ne_of_snd (refl_ne hp2 ha)) (Or.inl (F_same k a s))
  have hFl : ∀ s a, a ≠ l → G.Adj (s, a) (s, 2 * l - a) := fun s a ha =>
    adj_of (ne_of_snd (refl_ne hp2 ha)) (Or.inr (F_same l a s))
  have step : ∀ s a, G.Reachable (s, a) (s, a + 2 * (l - k)) := by
    intro s a
    by_cases ha : a = k
    · subst ha
      have := (hFl s a (hkl)).reachable
      convert this using 3; ring
    · have r1 := (hFk s a ha).reachable
      by_cases hb : 2 * k - a = l
      · convert r1 using 3; linear_combination -2 * hb
      · have r2 := (hFl s _ hb).reachable
        convert r1.trans r2 using 3; ring
  have ht : 2 * (l - k) ≠ 0 := mul_ne_zero h2 (sub_ne_zero.2 (Ne.symm hkl))
  apply connected_of_reach k
  rintro ⟨s, a⟩
  have r := reach_side s _ ht (step s) a k
  cases s
  · exact r
  · exact r.trans (adj_of (ne_of_fst (by simp)) (Or.inl (isF_symm (F_cross k)))).reachable

/-- Two factors `G_d` and `G_e` with `d ≠ e` form a connected graph. -/
lemma conn_GG {d e : ZMod p} (hde : d ≠ e) :
    (fromRel fun x y => isG d x y ∨ isG e x y).Connected := by
  set G := fromRel fun x y : W p => isG d x y ∨ isG e x y
  have hGd : ∀ a, G.Adj (false, a) (true, a + d) := fun a =>
    adj_of (ne_of_fst (by simp)) (Or.inl (G_cross d a))
  have hGe : ∀ a, G.Adj (false, a) (true, a + e) := fun a =>
    adj_of (ne_of_fst (by simp)) (Or.inr (G_cross e a))
  have step : ∀ a, G.Reachable (false, a) (false, a + (d - e)) := by
    intro a
    have r1 := (hGd a).reachable
    have r2 := (hGe (a + (d - e))).reachable
    have e2 : a + (d - e) + e = a + d := by ring
    rw [e2] at r2
    exact r1.trans r2.symm
  apply connected_of_reach 0
  rintro ⟨s, a⟩
  cases s
  · exact reach_side false _ (sub_ne_zero.2 hde) step a 0
  · have r := (hGd (a - d)).reachable.symm
    rw [sub_add_cancel] at r
    exact r.trans (reach_side false _ (sub_ne_zero.2 hde) step _ 0)

/-- The factors `F_k` and `G_d` with `d ≠ 0` form a connected graph. -/
lemma conn_FG (hp2 : p ≠ 2) {k d : ZMod p} (hd : d ≠ 0) :
    (fromRel fun x y => isF k x y ∨ isG d x y).Connected := by
  set G := fromRel fun x y : W p => isF k x y ∨ isG d x y
  have h2 := two_ne_zero' hp2
  have hF : ∀ s a, a ≠ k → G.Adj (s, a) (s, 2 * k - a) := fun s a ha =>
    adj_of (ne_of_snd (refl_ne hp2 ha)) (Or.inl (F_same k a s))
  have hG : ∀ a, G.Adj (false, a) (true, a + d) := fun a =>
    adj_of (ne_of_fst (by simp)) (Or.inr (G_cross d a))
  have step : ∀ a, G.Reachable (false, a) (false, a + -(2 * d)) := by
    intro a
    by_cases ha : a = k
    · subst ha
      have r1 := (hG a).reachable
      have hne : a + d ≠ a := by
        intro e; exact hd (by linear_combination e)
      have r2 := (hF true (a + d) hne).reachable
      have r3 := (hG (a + -(2 * d))).reachable
      have e3 : a + -(2 * d) + d = 2 * a - (a + d) := by ring
      rw [e3] at r3
      exact (r1.trans r2).trans r3.symm
    · have r1 := (hF false a ha).reachable
      have r2 := (hG (2 * k - a)).reachable
      by_cases hb : 2 * k - a + d = k
      · convert r1 using 3; linear_combination -2 * hb
      · have r3 := (hF true _ hb).reachable
        have r4 := (hG (a + -(2 * d))).reachable
        have e4 : a + -(2 * d) + d = 2 * k - (2 * k - a + d) := by ring
        rw [e4] at r4
        exact ((r1.trans r2).trans r3).trans r4.symm
  have ht : -(2 * d) ≠ 0 := neg_ne_zero.2 (mul_ne_zero h2 hd)
  apply connected_of_reach k
  rintro ⟨s, a⟩
  cases s
  · exact reach_side false _ ht step a k
  · have r := (hG (a - d)).reachable.symm
    rw [sub_add_cancel] at r
    exact r.trans (reach_side false _ ht step _ k)

omit hp in
lemma fromRel_congr {R R' : W p → W p → Prop} (h : ∀ x y, R x y ↔ R' x y) :
    fromRel R = fromRel R' := by
  have : R = R' := funext fun x => funext fun y => propext (h x y)
  rw [this]

omit hp in
lemma fromRel_or_comm (R R' : W p → W p → Prop) :
    fromRel (fun x y => R x y ∨ R' x y) = fromRel (fun x y => R' x y ∨ R x y) :=
  fromRel_congr fun _ _ => or_comm

/-- The union of any two colour classes is connected. -/
theorem col_connected (hp2 : p ≠ 2) {i j : ℕ} (hi : i < 2 * p - 1) (hj : j < 2 * p - 1)
    (hij : i ≠ j) : (fromRel fun x y : W p => col x y = i ∨ col x y = j).Connected := by
  rcases colour_cases i hi with ⟨k, rfl⟩ | ⟨d, hd, rfl⟩ <;>
    rcases colour_cases j hj with ⟨l, rfl⟩ | ⟨e, he, rfl⟩
  · rw [fromRel_congr fun x y => or_congr (col_eq_F hp2 k x y) (col_eq_F hp2 l x y)]
    exact conn_FF hp2 fun h => hij (by rw [h])
  · rw [fromRel_congr fun x y => or_congr (col_eq_F hp2 k x y) (col_eq_G e he x y)]
    exact conn_FG hp2 he
  · rw [fromRel_congr fun x y => or_congr (col_eq_G d hd x y) (col_eq_F hp2 l x y),
      fromRel_or_comm]
    exact conn_FG hp2 hd
  · rw [fromRel_congr fun x y => or_congr (col_eq_G d hd x y) (col_eq_G e he x y)]
    exact conn_GG fun h => hij (by rw [h])

end PerfectTwoP
