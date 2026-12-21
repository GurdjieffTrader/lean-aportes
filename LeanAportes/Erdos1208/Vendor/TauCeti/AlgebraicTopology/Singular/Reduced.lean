/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.AlgebraicTopology.Singular.Reduced` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/AlgebraicTopology/Singular/Reduced.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
public import LeanAportes.Erdos1208.Vendor.TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import LeanAportes.Erdos1208.Vendor.TauCeti.CategoryTheory.Limits.Shapes.Products
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.RingTheory.Finiteness.Prod

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- The augmentation of zeroth singular homology is natural in the space. -/
@[reassoc (attr := simp)]
lemma singularHomologyMap_singularHomology₀ε {X Y : TopCat.{w}} (f : X ⟶ Y) :
    ((singularHomologyFunctor C 0).obj R).map f ≫ Y.singularHomology₀ε R =
      X.singularHomology₀ε R :=
  SSet.homologyMap_homology₀ε R (TopCat.toSSet.map f)

/-- The class of a chosen point gives a section of the singular augmentation. -/
def singularHomology₀Section {X : TopCat.{w}} (x : X) :
    R ⟶ ((singularHomologyFunctor C 0).obj R).obj X :=
  SSet.ιHomology₀ R (TopCat.toSSetObj₀Equiv.symm x)

/-- The class of a chosen point is a right inverse to the augmentation. -/
@[reassoc (attr := simp)]
lemma singularHomology₀Section_singularHomology₀ε {X : TopCat.{w}} (x : X) :
    singularHomology₀Section R x ≫ X.singularHomology₀ε R = 𝟙 R :=
  SSet.ιHomology₀_homology₀ε R _

variable [HasKernels C]

/-- Reduced singular homology: the augmentation kernel in degree zero and ordinary singular
homology in positive degrees. -/
def reducedSingularHomologyFunctor : ℕ → TopCat.{w} ⥤ C
  | 0 =>
    { obj X := kernel (X.singularHomology₀ε R)
      map {X Y} f := kernel.map _ _ (((singularHomologyFunctor C 0).obj R).map f)
        (𝟙 R) (by simp)
      map_id X := by simp
      map_comp f g := by ext; simp }
  | n + 1 => (singularHomologyFunctor C (n + 1)).obj R

@[simp]
lemma reducedSingularHomologyFunctor_zero_obj (X : TopCat.{w}) :
    (reducedSingularHomologyFunctor R 0).obj X = kernel (X.singularHomology₀ε R) := (rfl)

@[simp]
lemma reducedSingularHomologyFunctor_succ (n : ℕ) :
    reducedSingularHomologyFunctor R (n + 1) =
      (singularHomologyFunctor C (n + 1)).obj R := (rfl)

/-- The canonical inclusion from reduced to ordinary singular homology. -/
def reducedSingularHomologyι : (n : ℕ) →
    reducedSingularHomologyFunctor R n ⟶ (singularHomologyFunctor C n).obj R
  | 0 =>
    { app X := kernel.ι (X.singularHomology₀ε R)
      naturality f := by simp [reducedSingularHomologyFunctor] }
  | _ + 1 => 𝟙 _

@[simp]
lemma reducedSingularHomologyι_zero_app (X : TopCat.{w}) :
    (reducedSingularHomologyι R 0).app X =
      eqToHom (reducedSingularHomologyFunctor_zero_obj R X) ≫
        kernel.ι (X.singularHomology₀ε R) := by
  exact (Category.id_comp (kernel.ι (X.singularHomology₀ε R))).symm

@[simp]
lemma reducedSingularHomologyι_succ_app (n : ℕ) (X : TopCat.{w}) :
    (reducedSingularHomologyι R (n + 1)).app X =
      eqToHom (Functor.congr_obj (reducedSingularHomologyFunctor_succ R n) X) := (rfl)

instance (n : ℕ) (X : TopCat.{w}) : Mono ((reducedSingularHomologyι R n).app X) := by
  cases n <;> simp only [reducedSingularHomologyι_zero_app,
    reducedSingularHomologyι_succ_app] <;> infer_instance

/-- Reduced and ordinary singular homology agree naturally in positive degrees. -/
def reducedSingularHomologySuccIso (n : ℕ) :
    reducedSingularHomologyFunctor R (n + 1) ≅
      (singularHomologyFunctor C (n + 1)).obj R :=
  eqToIso (reducedSingularHomologyFunctor_succ R n)

@[simp]
lemma reducedSingularHomologySuccIso_hom (n : ℕ) :
    (reducedSingularHomologySuccIso R n).hom = reducedSingularHomologyι R (n + 1) := (rfl)

/-- Homotopic continuous maps induce the same map on reduced singular homology. -/
lemma reducedSingularHomologyFunctor_map_eq_of_homotopy {X Y : TopCat.{w}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    (reducedSingularHomologyFunctor R n).map f =
      (reducedSingularHomologyFunctor R n).map g := by
  apply (cancel_mono ((reducedSingularHomologyι R n).app Y)).1
  rw [(reducedSingularHomologyι R n).naturality,
    (reducedSingularHomologyι R n).naturality]
  exact congrArg (((reducedSingularHomologyι R n).app X) ≫ ·)
    (H.congr_homologyMap_singularChainComplexFunctor R n)

/-- A homotopy equivalence induces an isomorphism on reduced singular homology in every degree,
with inverse induced by the homotopy inverse. -/
def _root_.ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.of X) ≅
      (reducedSingularHomologyFunctor R n).obj (TopCat.of Y) where
  hom := (reducedSingularHomologyFunctor R n).map (TopCat.ofHom e.toFun)
  inv := (reducedSingularHomologyFunctor R n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact reducedSingularHomologyFunctor_map_eq_of_homotopy R e.left_inv.some n
  inv_hom_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact reducedSingularHomologyFunctor_map_eq_of_homotopy R e.right_inv.some n

/-- The reduced zeroth homology of a path-connected space is zero. -/
lemma isZero_reducedSingularHomologyFunctor_zero (X : TopCat.{w}) [PathConnectedSpace X] :
    IsZero ((reducedSingularHomologyFunctor R 0).obj X) :=
  isZero_kernel_of_mono (X.singularHomology₀ε R)

omit [HasKernels C] in
/-- The zeroth singular homology of the empty space vanishes. -/
lemma isZero_singularHomologyFunctor_zero_of_isEmpty (X : TopCat.{w}) [IsEmpty X] :
    IsZero (((singularHomologyFunctor C 0).obj R).obj X) := by
  have hπ : IsEmpty (ZerothHomotopy X) :=
    ⟨fun c ↦ ZerothHomotopy.rec (motive := fun _ ↦ False) (fun x ↦ isEmptyElim x) c⟩
  exact ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun c ↦ isEmptyElim c)).of_iso
    (X.singularHomology₀Iso R)

/-- The reduced singular homology of the empty space vanishes in every degree. -/
lemma isZero_reducedSingularHomologyFunctor_of_isEmpty (X : TopCat.{w}) [IsEmpty X] (n : ℕ) :
    IsZero ((reducedSingularHomologyFunctor R n).obj X) := by
  cases n with
  | zero =>
    have h₀ := isZero_singularHomologyFunctor_zero_of_isEmpty R X
    rw [reducedSingularHomologyFunctor_zero_obj, IsZero.iff_id_eq_zero,
      ← cancel_mono (kernel.ι (X.singularHomology₀ε R))]
    exact h₀.eq_of_tgt _ _
  | succ n =>
    exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C (n + 1) R X
      n.succ_ne_zero).of_iso ((reducedSingularHomologySuccIso R n).app X)

/-- **Reduced homology in degree zero is free on the path components other than that of a
basepoint.**  A point `x` identifies the reduced zeroth singular homology of `X` with the
coproduct of copies of `R` indexed by the path components of `X` different from that of `x`.  The
generator at the component of `y` corresponds to the class `[y] - [x]`
(`TauCeti.ι_reducedSingularHomology₀Iso_inv_ι`). -/
def reducedSingularHomology₀Iso {X : TopCat.{w}} (x : X) :
    (reducedSingularHomologyFunctor R 0).obj X ≅
      ∐ fun _ : {c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x} ↦ R :=
  eqToIso (reducedSingularHomologyFunctor_zero_obj R X) ≪≫
    kernelIsoOfEq (X.singularHomology₀Iso_sigma_desc_id R).symm ≪≫
    kernelIsIsoComp (X.singularHomology₀Iso R).hom (Sigma.desc fun _ ↦ 𝟙 R) ≪≫
    kernelSigmaDescIdIso R (ZerothHomotopy.mk x)

/-- The augmentation sequence split by the class of a chosen point. -/
private def singularHomology₀Splitting {X : TopCat.{w}} (x : X) :
    (ShortComplex.mk (kernel.ι (X.singularHomology₀ε R)) (X.singularHomology₀ε R)
      (kernel.condition _)).Splitting where
  r := kernel.lift _ (𝟙 _ - X.singularHomology₀ε R ≫ singularHomology₀Section R x)
    (by simp [Preadditive.sub_comp])
  s := singularHomology₀Section R x
  f_r := by
    apply (cancel_mono (kernel.ι (X.singularHomology₀ε R))).1
    simp [Preadditive.comp_sub]
  s_g := singularHomology₀Section_singularHomology₀ε R x
  id := by simp

variable [HasBinaryBiproducts C]

/-- A basepoint splits ordinary zeroth singular homology into its reduced part and one copy of
the coefficient object. -/
def singularHomology₀SplitIso {X : TopCat.{w}} (x : X) :
    ((singularHomologyFunctor C 0).obj R).obj X ≅
      (reducedSingularHomologyFunctor R 0).obj X ⊞ R :=
  (singularHomology₀Splitting R x).isoBinaryBiproduct

section Rank

variable {K : Type w} [Ring K] [StrongRankCondition K]

/-- **The rank of reduced zeroth homology counts path components.** With coefficients in a ring
with the strong rank condition, such as a field, the rank of the reduced zeroth singular homology
of `X` is the number of path components of `X` other than that of a chosen point `x`. -/
theorem rank_reducedSingularHomologyFunctor_zero {X : TopCat.{w}} (x : X) :
    Module.rank K ((reducedSingularHomologyFunctor (ModuleCat.of K K) 0).obj X) =
      Cardinal.mk {c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x} := by
  classical
  have := ((ModuleCat.coprodIsoDirectSum _).symm ≪≫
    (reducedSingularHomology₀Iso (ModuleCat.of K K) x).symm).toLinearEquiv.rank_eq
  simpa only [rank_directSum, Module.rank_self, Cardinal.sum_const', mul_one] using this.symm

end Rank

/-- A nonempty space whose reduced zeroth singular homology vanishes, with coefficients in a
nontrivial ring, is path-connected. This is the converse of
`TauCeti.isZero_reducedSingularHomologyFunctor_zero`. -/
theorem pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero {K : Type w} [Ring K]
    [Nontrivial K] {X : TopCat.{w}} [Nonempty X]
    (h : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of K K) 0).obj X)) :
    PathConnectedSpace X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  -- Every summand `K` of the coproduct `reducedSingularHomology₀Iso` is a retract of it, so
  -- there is no path component other than that of `x`.
  have hc : ∀ c : ZerothHomotopy X, c = .mk x := fun c ↦ by_contra fun hc ↦
    not_subsingleton K <| ModuleCat.subsingleton_of_isZero <|
      (h.of_iso (reducedSingularHomology₀Iso (ModuleCat.of K K) x).symm).of_mono
        (Sigma.ι (fun _ : {c : ZerothHomotopy X // c ≠ .mk x} ↦ ModuleCat.of K K) ⟨c, hc⟩)
  exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨⟨.mk x⟩, ⟨fun c d ↦ by rw [hc c, hc d]⟩⟩

end TauCeti

namespace ModuleCat

open TauCeti

section Free

variable {k : Type v} [Ring k] (M : ModuleCat.{w} k) {X : TopCat.{w}}

/-- A point of `X` splits the zeroth singular homology with coefficients in a module as the
product of the reduced zeroth homology and the coefficient module. -/
private def singularHomology₀LinearEquiv (x : X) :
    ((singularHomologyFunctor (ModuleCat.{w} k) 0).obj M).obj X ≃ₗ[k]
      (reducedSingularHomologyFunctor M 0).obj X × M :=
  (singularHomology₀SplitIso M x ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- The zeroth singular homology with coefficients in a free module is free: it is a direct sum of
copies of the coefficient module, one for each path component. -/
instance free_singularHomology_zero [Module.Free k M] :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) 0).obj M).obj X) := by
  classical
  exact .of_equiv (X.singularHomology₀Iso M ≪≫ coprodIsoDirectSum _).toLinearEquiv.symm

/-- The zeroth reduced singular homology with coefficients in a free module is free: it is zero
for the empty space, and otherwise a direct sum of copies of the coefficient module, one for each
path component other than that of a chosen point. -/
instance free_reducedSingularHomology_zero [Module.Free k M] :
    Module.Free k ((reducedSingularHomologyFunctor M 0).obj X) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have : Subsingleton ((reducedSingularHomologyFunctor M 0).obj X) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_reducedSingularHomologyFunctor_of_isEmpty M X 0)
    infer_instance
  · exact .of_equiv (reducedSingularHomology₀Iso M (Classical.arbitrary X) ≪≫
      coprodIsoDirectSum _).toLinearEquiv.symm

/-- The zeroth homology of the singular chain complex with free module coefficients is free.
Mathlib's `singularHomologyFunctor` is the composite of the singular-chain functor with
`HomologicalComplex.homologyFunctor`; evaluating that composite gives this chain-homology
module by definitional equality. -/
instance free_singularChainComplex_homology_zero [Module.Free k M] :
    Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj M).obj X).homology 0) :=
  inferInstanceAs (Module.Free k
    (((singularHomologyFunctor (ModuleCat.{w} k) 0).obj M).obj X))

/-- The singular homology of a space with coefficients in a free module is free in each degree in
which its reduced homology is. -/
theorem free_singularHomology_of_free_reducedSingularHomology (q : ℕ)
    [Module.Free k ((reducedSingularHomologyFunctor M q).obj X)] [Module.Free k M] :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj X) := by
  cases q with
  | zero => infer_instance
  | succ q => exact .of_equiv ((reducedSingularHomologySuccIso M q).app X).toLinearEquiv

/-- The singular homology of a space with coefficients in a finitely generated module is finitely
generated in each degree in which its reduced homology is. -/
theorem finite_singularHomology_of_finite_reducedSingularHomology (q : ℕ)
    [Module.Finite k ((reducedSingularHomologyFunctor M q).obj X)] [Module.Finite k M] :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj M).obj X) := by
  cases q with
  | zero =>
    rcases isEmpty_or_nonempty X with hX | hX
    · have : Subsingleton (((singularHomologyFunctor (ModuleCat.{w} k) 0).obj M).obj X) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_singularHomologyFunctor_zero_of_isEmpty M X)
      infer_instance
    · exact .equiv (singularHomology₀LinearEquiv M (Classical.arbitrary X)).symm
  | succ q => exact .equiv ((reducedSingularHomologySuccIso M q).app X).toLinearEquiv

variable [Nonempty X]

end Free

end ModuleCat
