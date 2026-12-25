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

public import LeanAportes.GallaiTreewidthThree.Subdivide

@[expose] public section

/-! # K₅ − e: its one-edge subdivisions decompose into two paths (Proposition 2.8) -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace LeanAportes.GallaiTwoDegenerate

variable {V : Type*} [DecidableEq V]

/-- K₅ minus the edge `s(u, v)`: `u` and `v` have degree 3; `x`, `y`, `z`, degree 4. -/
def k5m (u v x y z : V) : Finset (Sym2 V) :=
  {s(u, x), s(u, y), s(u, z), s(v, x), s(v, y), s(v, z), s(x, y), s(x, z), s(y, z)}

/-- Six pairwise distinct vertices. -/
structure D6 (u v x y z w : V) : Prop where
  uv : u ≠ v
  ux : u ≠ x
  uy : u ≠ y
  uz : u ≠ z
  uw : u ≠ w
  vx : v ≠ x
  vy : v ≠ y
  vz : v ≠ z
  vw : v ≠ w
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w
  zw : z ≠ w

/-- Proposition 2.8, edge from a vertex of degree 3 to one of degree 4. -/
theorem prop28_A {u v x y z w : V} (h : D6 u v x y z w) :
    IsDec (((k5m u v x y z).erase s(u, x)) ∪ {s(u, w), s(w, x)}) [[w, x, y, v, z, u], [w, u, y, z, x, v]] := by
  have := h.uv; have := h.ux; have := h.uy; have := h.uz; have := h.uw; have := h.vx; have := h.vy
  have := h.vz; have := h.vw; have := h.xy; have := h.xz; have := h.xw; have := h.yz; have := h.yw
  have := h.zw
  have := h.uv.symm; have := h.ux.symm; have := h.uy.symm; have := h.uz.symm; have := h.uw.symm
  have := h.vx.symm; have := h.vy.symm; have := h.vz.symm; have := h.vw.symm; have := h.xy.symm
  have := h.xz.symm; have := h.xw.symm; have := h.yz.symm; have := h.yw.symm; have := h.zw.symm
  refine ⟨?_, ?_, fun e => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by simp [*], by simp⟩
  · simp [pedges, Sym2.eq_iff, *]
  · simp only [List.flatMap_cons, List.flatMap_nil, pedges_cons_cons, pedges_single, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, k5m,
      Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_iff, *]
    · rintro (⟨hne, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ | rfl | rfl) <;>
        simp_all [Sym2.eq_iff]

/-- Proposition 2.8, edge between two vertices of degree 4. -/
theorem prop28_B {u v x y z w : V} (h : D6 u v x y z w) :
    IsDec (((k5m u v x y z).erase s(y, z)) ∪ {s(y, w), s(w, z)}) [[w, z, x, v, y, u], [w, y, x, u, z, v]] := by
  have := h.uv; have := h.ux; have := h.uy; have := h.uz; have := h.uw; have := h.vx; have := h.vy
  have := h.vz; have := h.vw; have := h.xy; have := h.xz; have := h.xw; have := h.yz; have := h.yw
  have := h.zw
  have := h.uv.symm; have := h.ux.symm; have := h.uy.symm; have := h.uz.symm; have := h.uw.symm
  have := h.vx.symm; have := h.vy.symm; have := h.vz.symm; have := h.vw.symm; have := h.xy.symm
  have := h.xz.symm; have := h.xw.symm; have := h.yz.symm; have := h.yw.symm; have := h.zw.symm
  refine ⟨?_, ?_, fun e => ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by simp [*], by simp⟩
  · simp [pedges, Sym2.eq_iff, *]
  · simp only [List.flatMap_cons, List.flatMap_nil, pedges_cons_cons, pedges_single, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, k5m,
      Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_iff, *]
    · rintro (⟨hne, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ | rfl | rfl) <;>
        simp_all [Sym2.eq_iff]

/-- Replace the edge `s(a, b)` by `a, w, b`. -/
def sub1 (F : Finset (Sym2 V)) (a b w : V) : Finset (Sym2 V) := (F.erase s(a, b)) ∪ {s(a, w), s(w, b)}

lemma sub1_swap (F : Finset (Sym2 V)) (a b w : V) : sub1 F a b w = sub1 F b a w := by
  ext e; simp only [sub1, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := b) (b := w), Sym2.eq_swap (a := w) (b := a)]
  tauto

lemma k5m_swap_uv (u v x y z : V) : k5m v u x y z = k5m u v x y z := by
  ext e; simp only [k5m, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma k5m_swap_xy (u v x y z : V) : k5m u v y x z = k5m u v x y z := by
  ext e; simp only [k5m, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := y) (b := x)]; tauto

lemma k5m_swap_yz (u v x y z : V) : k5m u v x z y = k5m u v x y z := by
  ext e; simp only [k5m, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := z) (b := y)]; tauto

lemma k5m_swap_xz (u v x y z : V) : k5m u v z y x = k5m u v x y z := by
  ext e; simp only [k5m, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := z) (b := y), Sym2.eq_swap (a := y) (b := x), Sym2.eq_swap (a := z) (b := x)]; tauto

/-- Five pairwise distinct vertices. -/
structure D5 (u v x y z : V) : Prop where
  uv : u ≠ v
  ux : u ≠ x
  uy : u ≠ y
  uz : u ≠ z
  vx : v ≠ x
  vy : v ≠ y
  vz : v ≠ z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

lemma D6.of_D5 {u v x y z w : V} (h : D5 u v x y z) (hw : w ∉ ({u, v, x, y, z} : Finset V)) :
    D6 u v x y z w := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ⟨h.uv, h.ux, h.uy, h.uz, Ne.symm hw.1, h.vx, h.vy, h.vz, Ne.symm hw.2.1, h.xy, h.xz,
    Ne.symm hw.2.2.1, h.yz, Ne.symm hw.2.2.2.1, Ne.symm hw.2.2.2.2⟩

/-- Proposition 2.8 for any edge of K₅ − e. -/
theorem k5m_sub1 {u v x y z w a b : V} (h : D5 u v x y z) (hw : w ∉ ({u, v, x, y, z} : Finset V))
    (he : s(a, b) ∈ k5m u v x y z) : ∃ D, IsDec (sub1 (k5m u v x y z) a b w) D ∧ D.length = 2 := by
  -- Reduce to `s(a, b)` in one of the nine oriented forms.
  have key : ∀ p q : V, (s(a, b) = s(p, q)) → (∃ D, IsDec (sub1 (k5m u v x y z) p q w) D ∧ D.length = 2) →
      ∃ D, IsDec (sub1 (k5m u v x y z) a b w) D ∧ D.length = 2 := by
    intro p q hpq hD
    rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hD
    · rw [sub1_swap]; exact hD
  have hw' : ∀ {u' v' x' y' z' : V}, ({u', v', x', y', z'} : Finset V) = {u, v, x, y, z} →
      w ∉ ({u', v', x', y', z'} : Finset V) := fun h' => h' ▸ hw
  simp only [k5m, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he | he | he | he | he | he | he | he
  · exact key _ _ he ⟨_, prop28_A (D6.of_D5 h hw), rfl⟩
  · apply key _ _ he
    rw [← k5m_swap_xy]
    refine ⟨_, prop28_A (D6.of_D5 ⟨h.uv, h.uy, h.ux, h.uz, h.vy, h.vx, h.vz, h.xy.symm, h.yz, h.xz⟩
      (hw' (by ext t; simp; tauto))), rfl⟩
  · apply key _ _ he
    rw [← k5m_swap_xz]
    refine ⟨_, prop28_A (D6.of_D5 ⟨h.uv, h.uz, h.uy, h.ux, h.vz, h.vy, h.vx, h.yz.symm, h.xz.symm, h.xy.symm⟩
      (hw' (by ext t; simp; tauto))), rfl⟩
  · apply key _ _ he
    rw [← k5m_swap_uv]
    refine ⟨_, prop28_A (D6.of_D5 ⟨h.uv.symm, h.vx, h.vy, h.vz, h.ux, h.uy, h.uz, h.xy, h.xz, h.yz⟩
      (hw' (by ext t; simp; tauto))), rfl⟩
  · apply key _ _ he
    rw [← k5m_swap_uv, ← k5m_swap_xy]
    refine ⟨_, prop28_A (D6.of_D5 ⟨h.uv.symm, h.vy, h.vx, h.vz, h.uy, h.ux, h.uz, h.xy.symm, h.yz, h.xz⟩
      (hw' (by ext t; simp; tauto))), rfl⟩
  · apply key _ _ he
    rw [← k5m_swap_uv, ← k5m_swap_xz]
    refine ⟨_, prop28_A (D6.of_D5 ⟨h.uv.symm, h.vz, h.vy, h.vx, h.uz, h.uy, h.ux, h.yz.symm, h.xz.symm,
      h.xy.symm⟩ (hw' (by ext t; simp; tauto))), rfl⟩
  · -- `s(x, y)`: as `s(y', z')` with `x' = z`, `y' = x`, `z' = y`.
    apply key _ _ he
    rw [show k5m u v x y z = k5m u v z x y by
      ext e; simp only [k5m, Finset.mem_insert, Finset.mem_singleton]
      rw [Sym2.eq_swap (a := z) (b := x), Sym2.eq_swap (a := z) (b := y)]; tauto]
    refine ⟨_, prop28_B (D6.of_D5 ⟨h.uv, h.uz, h.ux, h.uy, h.vz, h.vx, h.vy, h.xz.symm, h.yz.symm, h.xy⟩
      (hw' (by ext t; simp; tauto))), rfl⟩
  · apply key _ _ he
    rw [← k5m_swap_xy]
    refine ⟨_, prop28_B (D6.of_D5 ⟨h.uv, h.uy, h.ux, h.uz, h.vy, h.vx, h.vz, h.xy.symm, h.yz, h.xz⟩
      (hw' (by ext t; simp; tauto))), rfl⟩
  · exact key _ _ he ⟨_, prop28_B (D6.of_D5 h hw), rfl⟩

end LeanAportes.GallaiTwoDegenerate
