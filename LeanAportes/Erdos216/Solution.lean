/-
Copyright 2025-2026 The Formal Conjectures Authors.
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

public import Mathlib

@[expose] public section

/-! The definitions and the statement are copied verbatim from google-deepmind/formal-conjectures
(commit 30829e0ab): `Set.Triplewise` from FormalConjecturesForMathlib/Data/Set/Triplewise.lean,
the notation `ℝ²`, its two instances, `NonTrilinear`, `ConvexIndep` and `HasEmptyConvexNGon` from
FormalConjecturesForMathlib/Geometry/2d.lean, and `cardSet`, `g` and the statement from
FormalConjectures/ErdosProblems/216.lean, without the `@[category]` attribute. -/

namespace Set

variable {α : Type*} {r : α → α → α → Prop} {s t : Set α} {x y z : α}

/--
The ternary relation `r` holds triplewise on the set `s`
if `r x y z` for all *distinct* `x y z ∈ s`.
-/
protected def Triplewise (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry Finset

/-- Oriented angles make sense in 2d.

Note: this can't blindly be added to mathlib as it creates an "instance diamond"
with an instance for modules satisfying `is_empty`. -/
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- Two dimensional euclidean space is two-dimensional. -/
instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

open scoped EuclideanGeometry

open scoped Real

namespace EuclideanGeometry

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

/-- We say a subset `A` of points in the plane is non-trilinear
if it contains no three points that lie on the same line. -/
def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

/-- `ConvexIndep S` means that `S` consists of extremal points of its convex hull,
i.e., the point set encloses a convex shape.
Also known as a "convex-independent set". -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

/-- The set `P` contains an empty convex `n`-gon: `n` points of `P` in convex position
whose convex hull has no point of `P` in its interior. -/
def HasEmptyConvexNGon (n : ℕ) (P : Set ℝ²) : Prop :=
  ∃ S : Finset ℝ², S.card = n ∧ ↑S ⊆ P ∧ ConvexIndep (S : Set ℝ²) ∧
    ∀ p ∈ P, p ∉ interior (convexHull ℝ (S : Set ℝ²))

end EuclideanGeometry

open EuclideanGeometry

namespace Erdos216

/-- The set of $N$ such that any $N$ points in the plane, no three on a line,
contain an empty convex $k$-gon. -/
def cardSet (k : ℕ) := { N | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
    HasEmptyConvexNGon k pts }

/-- The function $g(k)$ specified in `erdos_216`, when the infimum is taken in `ℕ`.
This is a genuine Ramsey number only when `cardSet k` is nonempty; otherwise
`g k = 0` by the convention `sInf ∅ = 0`. -/
noncomputable def g (k : ℕ) : ℕ :=
  sInf (cardSet k)

end Erdos216

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Aportes.Erdos216

/-- Orientación: el doble del área con signo del triángulo `a b c`. -/
noncomputable def D (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma D_comb (u v x y : ℝ²) (a b : ℝ) (hab : a + b = 1) :
    D u v (a • x + b • y) = a * D u v x + b * D u v y := by
  simp only [D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((v 0 - u 0) * u 1 - (v 1 - u 1) * u 0) * hab

lemma D_left (u v : ℝ²) : D u v u = 0 := by unfold D; ring
lemma D_right (u v : ℝ²) : D u v v = 0 := by unfold D; ring

/-- Lo que está de un lado de la recta `u v` deja de ese lado a su envolvente convexa. -/
lemma lado_envolvente {u v : ℝ²} {s : ℝ} {T : Set ℝ²} (h : ∀ z ∈ T, 0 ≤ s * D u v z) :
    ∀ z ∈ convexHull ℝ T, 0 ≤ s * D u v z := by
  intro z hz
  have hc : Convex ℝ {z : ℝ² | 0 ≤ s * D u v z} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [D_comb u v x y a b hab]
    have h1 := mul_nonneg ha hx
    have h2 := mul_nonneg hb hy
    nlinarith
  have hsub : T ⊆ {z : ℝ² | 0 ≤ s * D u v z} := fun z hz => by
    simp only [Set.mem_ofPred_eq]; exact h z hz
  exact convexHull_min hsub hc hz

lemma fuera_envolvente {u v q : ℝ²} {s : ℝ} {T : Set ℝ²} (h : ∀ z ∈ T, 0 ≤ s * D u v z)
    (hq : s * D u v q < 0) : q ∉ convexHull ℝ T := fun hm => by
  have := lado_envolvente h q hm
  linarith

/-- Un punto `p` con toda `T` de un lado de una recta por `p`, y un punto de `T` estrictamente,
no está en el interior de la envolvente de `T`. -/
lemma vertice_no_interior {p v w : ℝ²} {s : ℝ} {T : Set ℝ²} (h : ∀ z ∈ T, 0 ≤ s * D p v z)
    (hw : 0 < s * D p v w) : p ∉ interior (convexHull ℝ T) := by
  intro hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hn := norm_nonneg (w - p)
  set t : ℝ := -(ε / (2 * (‖w - p‖ + 1))) with ht_def
  have ht : t < 0 := by rw [ht_def]; have : 0 < ε / (2 * (‖w - p‖ + 1)) := by positivity
                        linarith
  have hmem : p + t • (w - p) ∈ interior (convexHull ℝ T) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_neg ht, ht_def, neg_neg, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := lado_envolvente h _ (interior_subset hmem)
  have hD : D p v (p + t • (w - p)) = t * D p v w := by
    simp only [D, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [hD] at this
  nlinarith

lemma D_eq_zero_of_collinear {x y z : ℝ²} (h : Collinear ℝ {x, y, z}) : D x y z = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := x) (by simp)).mp h
  obtain ⟨r, hr⟩ := hv y (by simp)
  obtain ⟨q, hq⟩ := hv z (by simp)
  rw [hr, hq]
  simp only [D, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma collinear_of_D_eq_zero {x y z : ℝ²} (h : D x y z = 0) : Collinear ℝ {x, y, z} := by
  rw [collinear_iff_of_mem (p₀ := x) (by simp)]
  unfold D at h
  by_cases hyx : y = x
  · subst hyx
    refine ⟨z - y, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
  · refine ⟨y - x, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
    have : y 0 - x 0 ≠ 0 ∨ y 1 - x 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hyx
      ext i
      fin_cases i <;> simp <;> linarith [hc.1, hc.2]
    rcases this with h0 | h1
    · refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
      ext i
      fin_cases i <;> simp [vadd_eq_add] <;> field_simp <;> linarith
    · refine ⟨(z 1 - x 1) / (y 1 - x 1), ?_⟩
      ext i
      fin_cases i <;> simp [vadd_eq_add] <;> field_simp <;> linarith

/-- Las diez ternas ordenadas de índices de cinco puntos. -/
def ternas : List (ℕ × ℕ × ℕ) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

/-- La terna `a b c` ordenada. -/
def orden (a b c : ℕ) : ℕ × ℕ × ℕ :=
  (min a (min b c), a + b + c - min a (min b c) - max a (max b c), max a (max b c))

/-- Paridad de la permutación que ordena `a b c`. -/
def paridad (a b c : ℕ) : Bool := (decide (b < a) ^^ decide (c < a)) ^^ decide (c < b)

/-- Orientación positiva de `a b c`, leída de los signos `f` de las ternas ordenadas. -/
def pos (f : ℕ × ℕ × ℕ → Bool) (a b c : ℕ) : Bool := f (orden a b c) ^^ paridad a b c

/-- Signos de las ternas ordenadas a partir de una lista de diez bits. -/
def deBits (bits : List Bool) (t : ℕ × ℕ × ℕ) : Bool := ((ternas.zip bits).lookup t).getD false

/-- Las cinco identidades lineales de cuatro puntos: los cuatro términos de
`D b c d - D a c d + D a b d - D a b c = 0` no tienen todos el mismo signo. -/
def axiomas (f : ℕ × ℕ × ℕ → Bool) : Bool :=
  [(0,1,2,3), (0,1,2,4), (0,1,3,4), (0,2,3,4), (1,2,3,4)].all fun (a, b, c, d) =>
    let t := [pos f b c d, !pos f a c d, pos f a b d, !pos f a b c]
    !(t.all id) && !(t.all (!·))

def distintos3 (a b c : ℕ) : Bool := a != b && a != c && b != c

def distintos4 (a b c d : ℕ) : Bool := distintos3 a b c && a != d && b != d && c != d

/-- Sin el punto `m`, los otros cuatro forman un cuadrilátero convexo vacío, con testigos
de semiplano: (i) cada uno queda fuera del triángulo de los otros tres, (ii) `m` queda fuera
del cuadrilátero, (iii) cada uno tiene una recta por él con los otros tres de un lado. -/
def bueno (f : ℕ × ℕ × ℕ → Bool) (m : ℕ) : Bool :=
  let S := (List.range 5).filter (· != m)
  (S.all fun a => S.any fun u => S.any fun v => S.any fun w =>
      distintos4 a u v w && (pos f u v w != pos f u v a)) &&
  (S.any fun u => S.any fun v => S.any fun w₁ => S.any fun w₂ =>
      distintos4 u v w₁ w₂ && (pos f u v w₁ == pos f u v w₂) && (pos f u v w₁ != pos f u v m)) &&
  (S.all fun p => S.any fun v => S.any fun w₁ => S.any fun w₂ =>
      distintos4 p v w₁ w₂ && (pos f p v w₁ == pos f p v w₂))

def listas : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (listas n).flatMap fun l => [false :: l, true :: l]

lemma mem_listas (l : List Bool) : l ∈ listas l.length := by
  induction l with
  | nil => simp [listas]
  | cons x l ih => cases x <;> simp [listas, ih]

/-- El núcleo combinatorio: con las identidades de cuatro puntos, siempre hay un `m` bueno. -/
theorem nucleo : (listas 10).all (fun bits => !axiomas (deBits bits) ||
    (List.range 5).any (bueno (deBits bits))) = true := by
  decide +kernel


/-! ## Puente entre los signos booleanos y las orientaciones reales -/

lemma lookup_zip_map {L : List (ℕ × ℕ × ℕ)} (g : ℕ × ℕ × ℕ → Bool) {t : ℕ × ℕ × ℕ} (ht : t ∈ L) :
    ((L.zip (L.map g)).lookup t).getD false = g t := by
  induction L with
  | nil => simp at ht
  | cons x L ih =>
    by_cases hx : t = x
    · subst hx; simp [List.lookup]
    · have ht' : t ∈ L := by simpa [hx] using ht
      have hb : (t == x) = false := by simpa using hx
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, hb]
      exact ih ht'

lemma orden_mem : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → orden a b c ∈ ternas := by decide

lemma xor_signo (X : ℝ) (hX : X ≠ 0) (b : Bool) (Y : ℝ) (hY : Y = if b then -X else X) :
    (decide (0 < X) ^^ b) = decide (0 < Y) := by
  subst hY
  rcases lt_or_gt_of_ne hX with h | h <;> cases b <;> simp [h, h.le, not_lt.mpr h.le] <;> linarith

lemma pos_real (P : ℕ → ℝ²) {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hD : ∀ x y z, x < 5 → y < 5 → z < 5 → x ≠ y → x ≠ z → y ≠ z →
      D (P x) (P y) (P z) ≠ 0) :
    pos (deBits (ternas.map fun t => decide (0 < D (P t.1) (P t.2.1) (P t.2.2)))) a b c =
      decide (0 < D (P a) (P b) (P c)) := by
  have hm := orden_mem ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ (by simp [Fin.ext_iff, hab]) (by simp [Fin.ext_iff, hac])
    (by simp [Fin.ext_iff, hbc])
  simp only [pos, deBits, lookup_zip_map _ hm]
  have pd : ∀ x y z : ℕ, paridad x y z = ((decide (y < x) ^^ decide (z < x)) ^^ decide (z < y)) :=
    fun _ _ _ => rfl
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · have : orden a b c = (a, b, c) := by simp only [orden, Prod.mk.injEq]; omega
    rw [this, pd, decide_eq_false (by omega : ¬ b < a), decide_eq_false (by omega : ¬ c < a),
      decide_eq_false (by omega : ¬ c < b)]
    exact xor_signo _ (hD a b c ha hb hc hab hac hbc) false _ (by simp)
  · have : orden a b c = (a, c, b) := by simp only [orden, Prod.mk.injEq]; omega
    rw [this, pd, decide_eq_false (by omega : ¬ b < a), decide_eq_false (by omega : ¬ c < a),
      decide_eq_true (by omega : c < b)]
    exact xor_signo _ (hD a c b ha hc hb hac hab (Ne.symm hbc)) true _ (by simp [D]; ring)
  · omega
  · have : orden a b c = (c, a, b) := by simp only [orden, Prod.mk.injEq]; omega
    rw [this, pd, decide_eq_false (by omega : ¬ b < a), decide_eq_true (by omega : c < a),
      decide_eq_true (by omega : c < b)]
    exact xor_signo _ (hD c a b hc ha hb (Ne.symm hac) (Ne.symm hbc) hab) false _ (by simp [D]; ring)
  · have : orden a b c = (b, a, c) := by simp only [orden, Prod.mk.injEq]; omega
    rw [this, pd, decide_eq_true (by omega : b < a), decide_eq_false (by omega : ¬ c < a),
      decide_eq_false (by omega : ¬ c < b)]
    exact xor_signo _ (hD b a c hb ha hc (Ne.symm hab) hbc hac) true _ (by simp [D]; ring)
  · omega
  · have : orden a b c = (b, c, a) := by simp only [orden, Prod.mk.injEq]; omega
    rw [this, pd, decide_eq_true (by omega : b < a), decide_eq_true (by omega : c < a),
      decide_eq_false (by omega : ¬ c < b)]
    exact xor_signo _ (hD b c a hb hc ha hbc (Ne.symm hab) (Ne.symm hac)) false _ (by simp [D]; ring)
  · have : orden a b c = (c, b, a) := by simp only [orden, Prod.mk.injEq]; omega
    rw [this, pd, decide_eq_true (by omega : b < a), decide_eq_true (by omega : c < a),
      decide_eq_true (by omega : c < b)]
    exact xor_signo _ (hD c b a hc hb ha (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab)) true _
      (by simp [D]; ring)

lemma cuatro_terminos {X₁ X₂ X₃ X₄ : ℝ} (h : X₁ - X₂ + X₃ - X₄ = 0) (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0)
    (h₃ : X₃ ≠ 0) (h₄ : X₄ ≠ 0) :
    (!([decide (0 < X₁), !decide (0 < X₂), decide (0 < X₃), !decide (0 < X₄)].all id) &&
      !([decide (0 < X₁), !decide (0 < X₂), decide (0 < X₃), !decide (0 < X₄)].all (!·))) = true := by
  rcases lt_or_gt_of_ne h₁ with g₁ | g₁ <;> rcases lt_or_gt_of_ne h₂ with g₂ | g₂ <;>
    rcases lt_or_gt_of_ne h₃ with g₃ | g₃ <;> rcases lt_or_gt_of_ne h₄ with g₄ | g₄ <;>
    simp [g₁, g₂, g₃, g₄, not_lt.mpr g₁.le, not_lt.mpr g₂.le, not_lt.mpr g₃.le,
      not_lt.mpr g₄.le] <;> linarith

lemma identidad (a b c d : ℝ²) : D b c d - D a c d + D a b d - D a b c = 0 := by unfold D; ring

lemma separa {X Y : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (h : decide (0 < X) ≠ decide (0 < Y)) :
    ∃ s : ℝ, 0 < s * X ∧ s * Y < 0 := by
  rcases lt_or_gt_of_ne hX with g | g <;> rcases lt_or_gt_of_ne hY with k | k
  · simp [g, k, not_lt.mpr g.le, not_lt.mpr k.le] at h
  · exact ⟨-1, by linarith, by linarith⟩
  · exact ⟨1, by linarith, by linarith⟩
  · simp [g, k] at h

lemma mismo_lado {X Y : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (h : decide (0 < X) = decide (0 < Y)) :
    ∃ s : ℝ, 0 < s * X ∧ 0 < s * Y := by
  rcases lt_or_gt_of_ne hX with g | g <;> rcases lt_or_gt_of_ne hY with k | k
  · exact ⟨-1, by linarith, by linarith⟩
  · simp [g, k, not_lt.mpr g.le] at h
  · simp [g, k, not_lt.mpr k.le] at h
  · exact ⟨1, by linarith, by linarith⟩

lemma separa2 {X₁ X₂ Y : ℝ} (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0) (hY : Y ≠ 0)
    (he : decide (0 < X₁) = decide (0 < X₂)) (hn : decide (0 < X₁) ≠ decide (0 < Y)) :
    ∃ s : ℝ, 0 < s * X₁ ∧ 0 < s * X₂ ∧ s * Y < 0 := by
  obtain ⟨s, hs₁, hs₂⟩ := mismo_lado h₁ h₂ he
  obtain ⟨r, hr₁, hr₂⟩ := separa h₁ hY hn
  have hsr : 0 < s * r := by
    rcases lt_or_gt_of_ne h₁ with g | g
    · have : s < 0 := by nlinarith
      have : r < 0 := by nlinarith
      nlinarith
    · have : 0 < s := by nlinarith
      have : 0 < r := by nlinarith
      nlinarith
  refine ⟨s, hs₁, hs₂, ?_⟩
  have : s * r * (r * Y) < 0 := by nlinarith
  nlinarith [sq_nonneg r]

/-! ## Cinco puntos sin tres alineados tienen un cuadrilátero convexo vacío -/

set_option maxHeartbeats 1000000 in
theorem cinco (pts : Finset ℝ²) (hcard : pts.card = 5) (hnt : NonTrilinear (pts : Set ℝ²)) :
    HasEmptyConvexNGon 4 (pts : Set ℝ²) := by
  classical
  set e := pts.equivFin
  let P : ℕ → ℝ² := fun k => if h : k < 5 then (e.symm (Fin.cast hcard.symm ⟨k, h⟩) : ℝ²) else 0
  have hP : ∀ k, k < 5 → P k ∈ pts := fun k h => by simp only [P, dif_pos h]; exact Finset.coe_mem _
  have hinj : ∀ i j, i < 5 → j < 5 → P i = P j → i = j := by
    intro i j hi hj h
    simp only [P, dif_pos hi, dif_pos hj] at h
    have := e.symm.injective (Subtype.ext h)
    simpa [Fin.ext_iff] using this
  have hsurj : ∀ x ∈ pts, ∃ k, k < 5 ∧ P k = x := by
    intro x hx
    refine ⟨e ⟨x, hx⟩, by have := (e ⟨x, hx⟩).isLt; omega, ?_⟩
    have h5 : ((e ⟨x, hx⟩ : Fin pts.card) : ℕ) < 5 := by have := (e ⟨x, hx⟩).isLt; omega
    simp only [P, dif_pos h5]
    have : Fin.cast hcard.symm ⟨(e ⟨x, hx⟩ : ℕ), h5⟩ = e ⟨x, hx⟩ := Fin.ext rfl
    rw [this, Equiv.symm_apply_apply]
  have hD : ∀ x y z, x < 5 → y < 5 → z < 5 → x ≠ y → x ≠ z → y ≠ z → D (P x) (P y) (P z) ≠ 0 := by
    intro x y z hx hy hz hxy hxz hyz h0
    exact hnt (hP x hx) (hP y hy) (hP z hz) (fun h => hxy (hinj x y hx hy h))
      (fun h => hyz (hinj y z hy hz h)) (fun h => hxz (hinj x z hx hz h)) (collinear_of_D_eq_zero h0)
  set bits := ternas.map fun t => decide (0 < D (P t.1) (P t.2.1) (P t.2.2)) with hbits
  have hpos : ∀ a b c, a < 5 → b < 5 → c < 5 → a ≠ b → a ≠ c → b ≠ c →
      pos (deBits bits) a b c = decide (0 < D (P a) (P b) (P c)) :=
    fun a b c ha hb hc hab hac hbc => pos_real P ha hb hc hab hac hbc hD
  have t : ∀ a b c d, a < 5 → b < 5 → c < 5 → d < 5 → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → (!([decide (0 < D (P b) (P c) (P d)), !decide (0 < D (P a) (P c) (P d)),
        decide (0 < D (P a) (P b) (P d)), !decide (0 < D (P a) (P b) (P c))].all id) &&
      !([decide (0 < D (P b) (P c) (P d)), !decide (0 < D (P a) (P c) (P d)),
        decide (0 < D (P a) (P b) (P d)), !decide (0 < D (P a) (P b) (P c))].all (!·))) = true :=
    fun a b c d ha hb hc hd hab hac had hbc hbd hcd =>
      cuatro_terminos (identidad _ _ _ _) (hD b c d hb hc hd hbc hbd hcd)
        (hD a c d ha hc hd hac had hcd) (hD a b d ha hb hd hab had hbd) (hD a b c ha hb hc hab hac hbc)
  have hax : axiomas (deBits bits) = true := by
    unfold axiomas
    rw [List.all_eq_true]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · dsimp only
      rw [hpos 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · dsimp only
      rw [hpos 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t 0 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · dsimp only
      rw [hpos 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t 0 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · dsimp only
      rw [hpos 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 0 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t 0 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · dsimp only
      rw [hpos 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hpos 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlen : bits.length = 10 := by simp [hbits, ternas]
  have hn := List.all_eq_true.mp nucleo bits (hlen ▸ mem_listas bits)
  rw [hax, Bool.not_true, Bool.false_or, List.any_eq_true] at hn
  obtain ⟨m, hm5, hm⟩ := hn
  rw [List.mem_range] at hm5
  simp only [bueno, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_filter,
    List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq, distintos4, distintos3, beq_iff_eq] at hm
  obtain ⟨⟨hi, hii⟩, hiii⟩ := hm
  set I := (Finset.range 5).filter (· ≠ m) with hI
  refine ⟨I.image P, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · rw [hI, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_range.mpr hm5)]; simp
    · intro i hi' j hj' h
      simp only [hI, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi' hj'
      exact hinj i j hi'.1 hj'.1 h
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hI, Finset.mem_filter,
      Finset.mem_range] at hx
    obtain ⟨k, ⟨hk, -⟩, rfl⟩ := hx
    exact hP k hk
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hI, Finset.mem_filter,
      Finset.mem_range] at hx
    obtain ⟨a, ⟨ha, ham⟩, rfl⟩ := hx
    obtain ⟨u, ⟨hu, hum⟩, v, ⟨hv, hvm⟩, w, ⟨hw, hwm⟩, ⟨⟨⟨⟨⟨⟨hau, hav⟩, huv⟩, haw⟩, huw⟩, hvw⟩, hsg⟩⟩ :=
      hi a ⟨ha, ham⟩
    rw [hpos u v w hu hv hw huv huw hvw, hpos u v a hu hv ha huv (Ne.symm hau) (Ne.symm hav)] at hsg
    obtain ⟨s, hs₁, hs₂⟩ := separa (hD u v w hu hv hw huv huw hvw)
      (hD u v a hu hv ha huv (Ne.symm hau) (Ne.symm hav)) hsg
    apply fuera_envolvente (u := P u) (v := P v) (s := s) _ hs₂
    intro z hz
    simp only [Set.mem_diff, Finset.coe_image, Set.mem_image, Finset.mem_coe, hI, Finset.mem_filter,
      Finset.mem_range, Set.mem_singleton_iff] at hz
    obtain ⟨⟨j, ⟨hj, hjm⟩, rfl⟩, hja⟩ := hz
    have hja' : j ≠ a := fun h => hja (h ▸ rfl)
    rcases (by omega : j = u ∨ j = v ∨ j = w) with h | h | h
    · rw [h, D_left]; simp
    · rw [h, D_right]; simp
    · rw [h]; exact hs₁.le
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := hsurj x hx
    have enS : ∀ z ∈ (↑(I.image P) : Set ℝ²), ∃ k, k < 5 ∧ k ≠ m ∧ P k = z := by
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hI, Finset.mem_filter,
        Finset.mem_range] at hz
      obtain ⟨k, ⟨hk, hkm⟩, rfl⟩ := hz
      exact ⟨k, hk, hkm, rfl⟩
    by_cases hjm : j = m
    · subst hjm
      obtain ⟨u, ⟨hu, hum⟩, v, ⟨hv, hvm⟩, w₁, ⟨hw₁, hw₁m⟩, w₂, ⟨hw₂, hw₂m⟩,
        ⟨⟨⟨⟨⟨⟨⟨huv, huw₁⟩, hvw₁⟩, huw₂⟩, hvw₂⟩, hw₁₂⟩, heq⟩, hne⟩⟩ := hii
      rw [hpos u v w₁ hu hv hw₁ huv huw₁ hvw₁, hpos u v w₂ hu hv hw₂ huv huw₂ hvw₂] at heq
      rw [hpos u v w₁ hu hv hw₁ huv huw₁ hvw₁, hpos u v j hu hv hj huv hum hvm] at hne
      obtain ⟨s, hs₁, hs₂, hs₃⟩ := separa2 (hD u v w₁ hu hv hw₁ huv huw₁ hvw₁)
        (hD u v w₂ hu hv hw₂ huv huw₂ hvw₂) (hD u v j hu hv hj huv hum hvm) heq hne
      refine fun h => fuera_envolvente (u := P u) (v := P v) (s := s) ?_ hs₃ (interior_subset h)
      intro z hz
      obtain ⟨k, hk, hkm, rfl⟩ := enS z hz
      rcases (by omega : k = u ∨ k = v ∨ k = w₁ ∨ k = w₂) with h | h | h | h
      · rw [h, D_left]; simp
      · rw [h, D_right]; simp
      · rw [h]; exact hs₁.le
      · rw [h]; exact hs₂.le
    · obtain ⟨v, ⟨hv, hvm⟩, w₁, ⟨hw₁, hw₁m⟩, w₂, ⟨hw₂, hw₂m⟩,
        ⟨⟨⟨⟨⟨⟨hjv, hjw₁⟩, hvw₁⟩, hjw₂⟩, hvw₂⟩, hw₁₂⟩, heq⟩⟩ := hiii j ⟨hj, hjm⟩
      rw [hpos j v w₁ hj hv hw₁ hjv hjw₁ hvw₁, hpos j v w₂ hj hv hw₂ hjv hjw₂ hvw₂] at heq
      obtain ⟨s, hs₁, hs₂⟩ := mismo_lado (hD j v w₁ hj hv hw₁ hjv hjw₁ hvw₁)
        (hD j v w₂ hj hv hw₂ hjv hjw₂ hvw₂) heq
      refine vertice_no_interior (v := P v) (w := P w₁) (s := s) ?_ hs₁
      intro z hz
      obtain ⟨k, hk, hkm, rfl⟩ := enS z hz
      rcases (by omega : k = j ∨ k = v ∨ k = w₁ ∨ k = w₂) with h | h | h | h
      · rw [h, D_left]; simp
      · rw [h, D_right]; simp
      · rw [h]; exact hs₁.le
      · rw [h]; exact hs₂.le

/-! ## Con cuatro puntos no basta: un triángulo con un punto dentro -/

noncomputable def pA : ℝ² := !₂[0, 0]
noncomputable def pB : ℝ² := !₂[4, 0]
noncomputable def pC : ℝ² := !₂[0, 4]
noncomputable def pQ : ℝ² := !₂[1, 1]

lemma distintos_puntos : pA ≠ pB ∧ pA ≠ pC ∧ pA ≠ pQ ∧ pB ≠ pC ∧ pB ≠ pQ ∧ pC ≠ pQ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have h0 := congrArg (fun p : ℝ² => p 0) h <;>
    have h1 := congrArg (fun p : ℝ² => p 1) h <;> simp [pA, pB, pC, pQ] at h0 h1 <;> norm_num at h0 h1

lemma nt_mono {s t : Set ℝ²} (hst : s ⊆ t) (h : NonTrilinear t) : NonTrilinear s :=
  fun _ hx _ hy _ hz hxy hyz hxz => h (hst hx) (hst hy) (hst hz) hxy hyz hxz

lemma nt_cuatro : NonTrilinear ({pA, pB, pC, pQ} : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz hcol
  have h0 := D_eq_zero_of_collinear hcol
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first
    | exact hxy rfl
    | exact hyz rfl
    | exact hxz rfl
    | (simp [D, pA, pB, pC, pQ] at h0 <;> norm_num at h0)

theorem no_cuatro (N : ℕ) (hN : N < 5) : N ∉ Erdos216.cardSet 4 := by
  classical
  obtain ⟨hAB, hAC, hAQ, hBC, hBQ, hCQ⟩ := distintos_puntos
  have chico : ∀ (pts : Finset ℝ²), pts.card < 4 → NonTrilinear (pts : Set ℝ²) →
      pts.card ∉ Erdos216.cardSet 4 := by
    intro pts hc hnt h
    obtain ⟨S, hS, hsub, -⟩ := h pts rfl hnt
    have := Finset.card_le_card (Finset.coe_subset.mp hsub)
    omega
  have sub : ∀ (pts : Finset ℝ²), (pts : Set ℝ²) ⊆ {pA, pB, pC, pQ} → NonTrilinear (pts : Set ℝ²) :=
    fun pts h => nt_mono h nt_cuatro
  interval_cases N
  · have := chico ∅ (by simp) (sub ∅ (by simp)); simpa using this
  · have := chico {pA} (by simp) (sub {pA} (by simp)); simpa using this
  · have := chico {pA, pB} (by rw [Finset.card_pair hAB]; norm_num)
      (sub {pA, pB} (by intro x; simp; tauto))
    rwa [Finset.card_pair hAB] at this
  · have h3 : ({pA, pB, pC} : Finset ℝ²).card = 3 :=
      Finset.card_eq_three.mpr ⟨pA, pB, pC, hAB, hAC, hBC, rfl⟩
    have := chico {pA, pB, pC} (by rw [h3]; norm_num) (sub {pA, pB, pC} (by intro x; simp; tauto))
    rwa [h3] at this
  · intro h
    set pts : Finset ℝ² := {pA, pB, pC, pQ} with hpts
    have h4 : pts.card = 4 := by
      rw [hpts, Finset.card_insert_of_notMem (by simp [hAB, hAC, hAQ]),
        Finset.card_eq_three.mpr ⟨pB, pC, pQ, hBC, hBQ, hCQ, rfl⟩]
    obtain ⟨S, hS, hsub, hconv, -⟩ := h pts h4 (sub pts (by simp [hpts]))
    have hSp : S = pts :=
      Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp hsub) (by rw [hS, h4])
    subst hSp
    apply hconv pQ (by simp [hpts])
    set T : Set ℝ² := (↑pts : Set ℝ²) \ {pQ}
    have mA : pA ∈ convexHull ℝ T := subset_convexHull ℝ T (by simp [T, hpts, hAQ])
    have mB : pB ∈ convexHull ℝ T := subset_convexHull ℝ T (by simp [T, hpts, hBQ])
    have mC : pC ∈ convexHull ℝ T := subset_convexHull ℝ T (by simp [T, hpts, hCQ])
    have mM := convex_convexHull ℝ T mB mC (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have mQ := convex_convexHull ℝ T mA mM (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hQ : pQ = (1 / 2 : ℝ) • pA + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • pB + (1 / 2 : ℝ) • pC) := by
      ext i; fin_cases i <;> simp [pA, pB, pC, pQ] <;> norm_num
    rw [hQ]; exact mQ

end Aportes.Erdos216

namespace Erdos216

open Aportes.Erdos216 in
/-- Erdős observed $g(4)=5$ (as with the happy ending problem). -/
theorem erdos_216.variants.g4 : (cardSet 4).Nonempty ∧ g 4 = 5 := by
  have h5 : 5 ∈ Erdos216.cardSet 4 := fun pts hc hnt => cinco pts hc hnt
  refine ⟨⟨5, h5⟩, ?_⟩
  unfold Erdos216.g
  refine le_antisymm (Nat.sInf_le h5) (le_csInf ⟨5, h5⟩ fun N hN => ?_)
  by_contra h
  push Not at h
  exact no_cuatro N h hN

end Erdos216

end
