/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Stack.Delineation` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Stack/Delineation.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Section 5.1 (Theorem 5.16).
 -/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import LeanAportes.Erdos1208.Vendor.TauCeti.Analysis.Polynomial.RealRoots.Common
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Stack.Sign
import Mathlib.Analysis.Normed.Module.Convex
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.MvPolynomial.Equiv
import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Polynomial.Thom.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import LeanAportes.Erdos1208.Vendor.TauCeti.FieldTheory.RealClosure.IVT
import Mathlib.Algebra.Polynomial.FieldDivision
import LeanAportes.Erdos1208.Vendor.TauCeti.RingTheory.Polynomial.Roots
import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Algebra.Polynomial.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Function Polynomial Set

namespace TauCeti

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : ι → X → ℝ[X]}

/-- A *delineation* of a family `P k x` of real polynomials over a base `X` is a common stack of
their roots: continuous functions `root 0 < ⋯ < root (count - 1)` on `X` such that each member is
zero everywhere or nowhere and has constant degree, the roots of each nonzero member are among
the `root i x`, each `root i` is a root of some member, the multiplicity of `root i x` as a root of
`P k x` is a constant `multiplicity k i`, and each member is sign-invariant on every section and
every sector of the stack. -/
structure Delineation (P : ι → X → ℝ[X]) where
  /-- The number of sections of the stack. -/
  count : ℕ
  /-- The root functions, listed in increasing order. -/
  root : Fin count → X → ℝ
  /-- Each root function is continuous. -/
  continuous_root (i : Fin count) : Continuous (root i)
  /-- At each point the root functions are strictly increasing in their index. -/
  strictMono_root (x : X) : StrictMono fun i ↦ root i x
  /-- The multiplicity of the `i`-th root function as a root of the `k`-th member. -/
  multiplicity : ι → Fin count → ℕ
  /-- The multiplicity of `root i x` as a root of `P k x` is `multiplicity k i` at every `x`. -/
  rootMultiplicity_root (k : ι) (i : Fin count) (x : X) :
    (P k x).rootMultiplicity (root i x) = multiplicity k i
  /-- Every root of a nonzero member is the value of a root function. -/
  exists_root_eq (k : ι) (x : X) : P k x ≠ 0 → ∀ t, (P k x).IsRoot t → ∃ i, root i x = t
  /-- Every root function is a root of some member. -/
  exists_multiplicity_pos (i : Fin count) : ∃ k, 0 < multiplicity k i
  /-- Each member is the zero polynomial at every point or at none. -/
  eq_zero_or_ne_zero (k : ι) : (∀ x, P k x = 0) ∨ ∀ x, P k x ≠ 0
  /-- Each member has the same degree at every point. -/
  natDegree_eq (k : ι) (x y : X) : (P k x).natDegree = (P k y).natDegree
  /-- Each member is sign-invariant on each section. -/
  signInvariant_sectionSet (k : ι) (i : Fin count) :
    SignInvariant (fun z : X × ℝ ↦ (P k z.1).eval z.2) (sectionSet root i)
  /-- Each member is sign-invariant on each sector. -/
  signInvariant_sectorSet (k : ι) (j : Fin (count + 1)) :
    SignInvariant (fun z : X × ℝ ↦ (P k z.1).eval z.2) (sectorSet root j)

namespace Delineation

/-- Construct a delineation from continuous ordered roots with specified constant
multiplicities. The roots must cover every nonzero member, and each section must have
positive multiplicity in some member. On a preconnected base these data imply
sign-invariance on all sections and sectors. -/
def ofRoots [PreconnectedSpace X] {n : ℕ} {θ : Fin n → X → ℝ} {m : ι → Fin n → ℕ}
    (hcoeff : ∀ k j, Continuous fun x ↦ (P k x).coeff j)
    (hnull : ∀ k, (∀ x, P k x = 0) ∨ ∀ x, P k x ≠ 0)
    (hdeg : ∀ k x y, (P k x).natDegree = (P k y).natDegree)
    (hθ : ∀ i, Continuous (θ i)) (hmono : ∀ x, StrictMono fun i ↦ θ i x)
    (hmult : ∀ k i x, (P k x).rootMultiplicity (θ i x) = m k i)
    (hroots : ∀ k x, P k x ≠ 0 → ∀ t, (P k x).IsRoot t → ∃ i, θ i x = t)
    (hpos : ∀ i, ∃ k, 0 < m k i) : Delineation P := by
  have hP (k : ι) : Continuous fun z : X × ℝ ↦ (P k z.1).eval z.2 := by
    rcases isEmpty_or_nonempty X with hX | hX
    · exact continuous_of_const fun z ↦ isEmptyElim z.1
    · obtain ⟨x₀⟩ := hX
      exact continuous_eval_of_continuous_coeff (fun j _ ↦ hcoeff k j)
        fun x ↦ (hdeg k x x₀).le
  exact {
    count := n
    root := θ
    continuous_root := hθ
    strictMono_root := hmono
    multiplicity := m
    rootMultiplicity_root := hmult
    exists_root_eq := hroots
    exists_multiplicity_pos := hpos
    eq_zero_or_ne_zero := hnull
    natDegree_eq := hdeg
    signInvariant_sectionSet := fun k i ↦ signInvariant_eval_sectionSet
      (I := {i | 0 < m k i}) (hP k) (hθ i) (fun x ↦ (hmono x).injective) (hnull k)
      fun x hk t ↦ (isRoot_iff_of_rootMultiplicity (fun i ↦ hmult k i x)
        (hroots k x hk) hk t).trans (by simp only [mem_ofPred_eq, and_comm])
    signInvariant_sectorSet := fun k _ ↦
      signInvariant_eval_sectorSet (hP k) hθ hmono (hnull k) fun x hk ↦ hroots k x hk }

section

variable [PreconnectedSpace X] {n : ℕ} {θ : Fin n → X → ℝ} {m : ι → Fin n → ℕ}
  (hcoeff : ∀ k j, Continuous fun x ↦ (P k x).coeff j)
  (hnull : ∀ k, (∀ x, P k x = 0) ∨ ∀ x, P k x ≠ 0)
  (hdeg : ∀ k x y, (P k x).natDegree = (P k y).natDegree)
  (hθ : ∀ i, Continuous (θ i)) (hmono : ∀ x, StrictMono fun i ↦ θ i x)
  (hmult : ∀ k i x, (P k x).rootMultiplicity (θ i x) = m k i)
  (hroots : ∀ k x, P k x ≠ 0 → ∀ t, (P k x).IsRoot t → ∃ i, θ i x = t)
  (hpos : ∀ i, ∃ k, 0 < m k i)

end

/-- Any family of real polynomials over an empty base has a delineation. -/
theorem nonempty_of_isEmpty [IsEmpty X] (P : ι → X → ℝ[X]) : Nonempty (Delineation P) :=
  ⟨{
    count := 0
    root := Fin.elim0
    continuous_root := fun i ↦ i.elim0
    strictMono_root := fun x ↦ isEmptyElim x
    multiplicity := fun _ ↦ Fin.elim0
    rootMultiplicity_root := fun _ i ↦ i.elim0
    exists_root_eq := fun _ x ↦ isEmptyElim x
    exists_multiplicity_pos := fun i ↦ i.elim0
    eq_zero_or_ne_zero := fun _ ↦ .inl isEmptyElim
    natDegree_eq := fun _ x ↦ isEmptyElim x
    signInvariant_sectionSet := fun _ i ↦ i.elim0
    signInvariant_sectorSet := fun _ _ ↦ subsingleton_of_subsingleton.signInvariant }⟩

variable (D : Delineation P)

/-- A member of the family has positive multiplicity in a root function exactly when it is
nonzero and vanishes there. -/
theorem multiplicity_pos_iff {k : ι} {i : Fin D.count} (x : X) :
    0 < D.multiplicity k i ↔ P k x ≠ 0 ∧ (P k x).IsRoot (D.root i x) := by
  rw [← D.rootMultiplicity_root k i x, rootMultiplicity_pos']

/-- At every point of the base, the values of the root functions are exactly the real roots of
the nonzero members of the family. -/
theorem range_root (x : X) :
    range (fun i ↦ D.root i x) = {t | ∃ k, P k x ≠ 0 ∧ (P k x).IsRoot t} := by
  ext t
  refine ⟨?_, fun ⟨k, hk, ht⟩ ↦ D.exists_root_eq k x hk t ht⟩
  rintro ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := D.exists_multiplicity_pos i
  exact ⟨k, (D.multiplicity_pos_iff x).1 hk⟩

/-- The shared distinct root set of a finite family is exactly the image of the ordered
root list of its delineation. Nullified members contribute no roots. -/
theorem biUnion_roots_toFinset_eq [Fintype ι] (x : X) :
    Finset.univ.biUnion (fun k ↦ (P k x).roots.toFinset) =
      Finset.univ.image (fun i ↦ D.root i x) := by
  classical
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset,
    mem_roots', Finset.mem_image]
  exact (Set.ext_iff.1 (D.range_root x) t).symm

/-- Over a nonempty base a family of real polynomials has at most one delineation: the root
functions are the increasing enumeration of the real roots of the nonzero members, and the
multiplicities are their root multiplicities. -/
instance instSubsingleton [Nonempty X] : Subsingleton (Delineation P) where
  allEq D D' := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have hrange (y : X) : range (fun i ↦ D.root i y) = range fun i ↦ D'.root i y := by
      rw [D.range_root, D'.range_root]
    -- the two stacks have the same number of sections, the number of roots at `x`
    have hcount : D.count = D'.count := by
      have h := congrArg (fun s : Set ℝ ↦ Nat.card s) (hrange x)
      simp only [Nat.card_range_of_injective (D.strictMono_root x).injective,
        Nat.card_range_of_injective (D'.strictMono_root x).injective, Nat.card_eq_fintype_card,
        Fintype.card_fin] at h
      exact h
    revert hrange hcount
    obtain ⟨c, r, -, hr, m, hm, -⟩ := D
    obtain ⟨c', r', -, hr', m', hm', -⟩ := D'
    rintro hrange (rfl : c = c')
    obtain rfl : r = r' := funext fun i ↦ funext fun y ↦ congrFun
      (((hr y).range_inj_of_wellFoundedLT (hr' y)).1 (hrange y)) i
    obtain rfl : m = m' := funext fun k ↦ funext fun i ↦ (hm k i x).symm.trans (hm' k i x)
    rfl

end Delineation

/-- **Delineability from invariant fiber data.** Let `P k x`, for `k` in a finite index type, be
real polynomials whose coefficients depend continuously on a parameter `x` in a preconnected
space. Suppose that each member is zero everywhere or nowhere, and that the degree of each member,
its number of distinct complex roots and the degree of the gcd of every pair of distinct members
do not depend on `x`. Then the family has a delineation. -/
theorem nonempty_delineation [Finite ι] [PreconnectedSpace X]
    (hcoeff : ∀ k i, Continuous fun x ↦ (P k x).coeff i)
    (hnull : ∀ k, (∀ x, P k x = 0) ∨ ∀ x, P k x ≠ 0)
    (hdeg : ∀ k x y, (P k x).natDegree = (P k y).natDegree)
    (hcard : ∀ k x y, ((P k x).aroots ℂ).toFinset.card = ((P k y).aroots ℂ).toFinset.card)
    (hgcd : Pairwise fun k l ↦ ∀ x y, (EuclideanDomain.gcd (P k x) (P l x)).natDegree =
      (EuclideanDomain.gcd (P k y) (P l y)).natDegree) :
    Nonempty (Delineation P) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Delineation.nonempty_of_isEmpty P
  obtain ⟨x₀⟩ := id hX
  -- the common ordered real roots of the members that are nowhere zero
  obtain ⟨n, r, hrc, hrm, hroot, hmult⟩ :=
    exists_continuous_ordered_common_roots_of_preconnectedSpace
      (ι := {k // ∀ x, P k x ≠ 0}) (F := fun k ↦ P k.1) (d := fun k ↦ (P k.1 x₀).natDegree)
      (fun k i _ ↦ hcoeff k.1 i)
      (fun k x ↦ by rw [degree_eq_natDegree (k.2 x), hdeg k.1 x x₀])
      (fun k x₀ ↦ .of_forall fun x ↦ (hcard k.1 x x₀).le)
      (fun k l hkl x₀ ↦ .of_forall fun x ↦ hgcd (Subtype.coe_ne_coe.2 hkl) x x₀)
  -- a member which is zero somewhere is zero everywhere
  have hzero {k : ι} (h : ¬∀ x, P k x ≠ 0) (x : X) : P k x = 0 :=
    (hnull k).resolve_right h x
  let m (k : ι) (i : Fin n) : ℕ := (P k x₀).rootMultiplicity (r x₀ i)
  have hm (k : ι) (i : Fin n) (x : X) : (P k x).rootMultiplicity (r x i) = m k i := by
    by_cases hk : ∀ x, P k x ≠ 0
    · exact hmult ⟨k, hk⟩ i x x₀
    · simp only [m, hzero hk, rootMultiplicity_zero]
  have hsub (k : ι) (x : X) (hk : P k x ≠ 0) (t : ℝ) (ht : (P k x).IsRoot t) :
      ∃ i, r x i = t :=
    (hroot x t).1 ⟨⟨k, fun y h ↦ hk (hzero (fun h' ↦ h' y h) x)⟩, ht⟩
  refine ⟨Delineation.ofRoots hcoeff hnull hdeg hrc hrm hm hsub fun i ↦ ?_⟩
  obtain ⟨⟨k, hk⟩, hki⟩ := (hroot x₀ (r x₀ i)).2 ⟨i, rfl⟩
  exact ⟨k, (rootMultiplicity_pos (hk x₀)).2 hki⟩

namespace Delineation

variable (D : Delineation P)

end Delineation

section MvPolynomial

variable {A : Type*} [CommRing A] {n : ℕ} {φ : A →+* ℝ}
  {F : Finset (MvPolynomial (Fin n) A)[X]} {S : Set (Fin n → ℝ)}

/-- For a delineation of the fibers of `MvPolynomial.finSuccEquiv A n f` over `S`, the polynomial
`f` in `n + 1` variables, evaluated along `φ`, is sign-invariant on every cell of the stack in
`ℝ^(n + 1)`. -/
theorem Delineation.signInvariant_eval₂_of_mem_stackCells
    (D : Delineation fun (p : F) (x : S) ↦ p.1.map (MvPolynomial.eval₂Hom φ x.1))
    {f : MvPolynomial (Fin (n + 1)) A} (hf : MvPolynomial.finSuccEquiv A n f ∈ F)
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells S D.root) :
    SignInvariant (fun y ↦ MvPolynomial.eval₂ φ y f) E := by
  have key : (fun y ↦ MvPolynomial.eval₂ φ y f) ∘ cylinder S =
      fun z ↦ ((MvPolynomial.finSuccEquiv A n f).map (MvPolynomial.eval₂Hom φ z.1.1)).eval z.2 :=
    funext fun z ↦ by
      rw [Function.comp_apply, cylinder_def, MvPolynomial.polynomial_eval_map_finSuccEquiv]
  rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rw [signInvariant_image, key]
  exacts [D.signInvariant_sectionSet ⟨_, hf⟩ i, D.signInvariant_sectorSet ⟨_, hf⟩ j]

end MvPolynomial

end TauCeti
