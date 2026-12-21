/- Adapted for LeanAportes: the declarations of `PaperLib.Topology.BorsukUlam.AntipodalSphere` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/Topology/BorsukUlam/AntipodalSphere.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.PaperLib.Topology.BorsukUlam.SignCharacter
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Normed.Module.Ball.Action

set_option maxSynthPendingDepth 3

@[expose] public section

section AntipodalSphereBasic

/-- `AntipodalSphere n` is the unit Euclidean sphere $S^{n-1} \subset \mathbb{R}^n$
(`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`) equipped with the antipodal action of
`Multiplicative (ZMod 2)`. -/
def AntipodalSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

namespace AntipodalSphere

export SignCharacter (zmod2SignInt zmod2SignInt_one zmod2SignInt_of_ne_one zmod2SignInt_gen zmod2SignInt_mul zmod2SignInt_sq zmod2Sign_one zmod2Sign_of_ne_one realSignToZMod2_of_nonneg realSignToZMod2_of_pos realSignToZMod2_of_neg)

variable {n : ℕ}

/-- `AntipodalSphere n` carries the subspace topology induced from `EuclideanSpace ℝ (Fin n)`. -/
instance instTopologicalSpace : TopologicalSpace (AntipodalSphere n) :=
  instTopologicalSpaceSubtype

/-- The unit Euclidean sphere `AntipodalSphere n` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceSubtype : T2Space (AntipodalSphere n) :=
  inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- The unit Euclidean sphere `AntipodalSphere n` is a compact topological space. -/
instance instCompactSpaceSubtype : CompactSpace (AntipodalSphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- `AntipodalSphere n` coerces into the ambient space `EuclideanSpace ℝ (Fin n)`. -/
instance instCoe : CoeOut (AntipodalSphere n) (EuclideanSpace ℝ (Fin n)) where
  coe x := x.1

/-- The canonical inclusion from `AntipodalSphere n` into `EuclideanSpace ℝ (Fin n)` is
continuous. -/
lemma continuous_val : Continuous (fun x : AntipodalSphere n ↦ x.1) :=
  continuous_subtype_val

/-- Two points of `AntipodalSphere n` are equal if their coordinates in
`EuclideanSpace ℝ (Fin n)` are equal. -/
@[ext]
lemma ext {x y : AntipodalSphere n} (h : ∀ i : Fin n, x.1 i = y.1 i) : x = y :=
  Subtype.ext (PiLp.ext h)

/-- A vector `v : EuclideanSpace ℝ (Fin n)` belongs to the unit sphere if and only if
`∑ i : Fin n, (v i) ^ 2 = 1`. -/
lemma mem_sphere_iff_sum_sq (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ∑ i : Fin n, (v i) ^ 2 = 1 := by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, one_pow]

/-- Every `x : AntipodalSphere n` has `‖x.1‖ = 1`. -/
@[simp, grind =]
lemma norm_val (x : AntipodalSphere n) : ‖x.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

/-- Every `x : AntipodalSphere n` satisfies `∑ i : Fin n, (x.1 i) ^ 2 = 1`. -/
lemma sum_sq_val (x : AntipodalSphere n) : ∑ i : Fin n, (x.1 i) ^ 2 = 1 :=
  (mem_sphere_iff_sum_sq x.1).mp x.2

/-- `Multiplicative (ZMod 2)` acts on `AntipodalSphere n` via multiplication by `zmod2Sign g`. -/
instance instSMul : SMul (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  smul g x :=
    ⟨zmod2Sign g • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_zmod2Sign,
        norm_val, mul_one]⟩

/-- The underlying vector of `g • x` in `EuclideanSpace ℝ (Fin n)` is `zmod2Sign g • x.1`. -/
@[simp, grind =]
lemma val_smul (g : Multiplicative (ZMod 2)) (x : AntipodalSphere n) :
    (g • x).1 = zmod2Sign g • x.1 :=
  rfl

/-- Coordinate `i` of `g • x` on `AntipodalSphere n` equals `zmod2Sign g * x.1 i`. -/
@[simp, grind =]
lemma val_smul_apply (g : Multiplicative (ZMod 2)) (x : AntipodalSphere n) (i : Fin n) :
    (g • x).1 i = zmod2Sign g * x.1 i :=
  rfl

/-- `Multiplicative (ZMod 2)` forms a `MulAction` on `AntipodalSphere n` via the antipodal sign
action. -/
instance instMulAction : MulAction (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  one_smul x := by
    ext i
    simp
  mul_smul g₁ g₂ x := by
    ext i
    simp [zmod2Sign_mul, mul_assoc]

/-- For each `g : Multiplicative (ZMod 2)`, the antipodal action `fun u ↦ g • u` on
`AntipodalSphere n` is continuous. -/
lemma continuous_const_smul_antipodalSphere (g : Multiplicative (ZMod 2)) :
    Continuous (fun u : AntipodalSphere n ↦ g • u) :=
  Continuous.subtype_mk ((continuous_const (y := zmod2Sign g)).smul continuous_val) _

/-- The antipodal `Multiplicative (ZMod 2)`-action on `AntipodalSphere n` is continuous in the
second variable. -/
instance instContinuousConstSMul :
    ContinuousConstSMul (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  continuous_const_smul := continuous_const_smul_antipodalSphere

/-- The antipodal `Multiplicative (ZMod 2)`-action on `AntipodalSphere n` is jointly
continuous. -/
instance instContinuousSMulZMod2 :
    ContinuousSMul (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  continuous_smul :=
    continuous_prod_of_discrete_left.mpr continuous_const_smul_antipodalSphere

end AntipodalSphere

end AntipodalSphereBasic
