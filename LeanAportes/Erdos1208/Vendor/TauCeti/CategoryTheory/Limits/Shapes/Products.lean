/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.CategoryTheory.Limits.Shapes.Products` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/CategoryTheory/Limits/Shapes/Products.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Int

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open CategoryTheory Limits

namespace TauCeti

section PiMap

variable {C : Type*} [Category* C] {β : Type*} {f g : β → C} [HasProduct f] [HasProduct g]

/-- A product of split epimorphisms is a split epimorphism, with section the product of the
sections. -/
instance isSplitEpi_piMap (p : ∀ b, f b ⟶ g b) [∀ b, IsSplitEpi (p b)] :
    IsSplitEpi (Limits.Pi.map p) :=
  IsSplitEpi.mk' { section_ := Limits.Pi.map fun b ↦ section_ (p b), id := by ext; simp }

end PiMap

section Reindex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {I J : Type*}

open scoped Classical in
/-- Reindexing a coproduct along an injective map of index types is a split monomorphism. -/
theorem isSplitMono_sigmaMap' (X : I → C) (f : J → I) (hf : Function.Injective f)
    [HasCoproduct X] [HasCoproduct fun j ↦ X (f j)] :
    IsSplitMono (Sigma.map' f fun j ↦ 𝟙 (X (f j))) :=
  IsSplitMono.mk'
    { retraction := Sigma.desc fun i ↦
        if h : i ∈ Set.range f then
          eqToHom (congrArg X h.choose_spec).symm ≫ Sigma.ι (fun j ↦ X (f j)) h.choose
        else 0
      id := by
        refine Sigma.hom_ext _ _ fun j ↦ ?_
        have h : f j ∈ Set.range f := ⟨j, rfl⟩
        have hj : h.choose = j := hf h.choose_spec
        rw [← Category.assoc, Sigma.ι_comp_map', Category.id_comp, Sigma.ι_comp_desc,
          dite_eq_left h, Category.comp_id]
        exact Sigma.eqToHom_comp_ι (fun j ↦ X (f j)) hj }

end Reindex

noncomputable section Codiagonal

variable {C : Type*} [Category* C] [Preadditive C] (R : C) {ι : Type*} (i₀ : ι)
  [HasCoproduct fun _ : ι ↦ R] [HasCoproduct fun _ : {i // i ≠ i₀} ↦ R]

/-- The morphism `∐_{i ≠ i₀} R ⟶ ∐_ι R` whose component at `i` is the difference `ι_i - ι_{i₀}`
of coproduct inclusions.  It is a kernel of the codiagonal `∐_ι R ⟶ R`
(`TauCeti.isKernelSigmaιSubι`). -/
def sigmaιSubι : (∐ fun _ : {i // i ≠ i₀} ↦ R) ⟶ ∐ fun _ : ι ↦ R :=
  Sigma.desc fun i ↦ Sigma.ι (fun _ : ι ↦ R) i.1 - Sigma.ι (fun _ : ι ↦ R) i₀

@[reassoc (attr := simp)]
lemma ι_sigmaιSubι (i : {i // i ≠ i₀}) :
    Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) i ≫ sigmaιSubι R i₀ =
      Sigma.ι (fun _ : ι ↦ R) i.1 - Sigma.ι (fun _ : ι ↦ R) i₀ :=
  Sigma.ι_comp_desc _ _

/-- The differences of coproduct inclusions are killed by the codiagonal. -/
@[reassoc (attr := simp)]
lemma sigmaιSubι_desc_id : sigmaιSubι R i₀ ≫ Sigma.desc (fun _ ↦ 𝟙 R) = 0 := by
  ext i
  simp [Preadditive.sub_comp]

open scoped Classical in
/-- The retraction of `TauCeti.sigmaιSubι`: the identity on the summands indexed by `i ≠ i₀` and
zero on the summand indexed by `i₀`. -/
def sigmaιSubιRetraction : (∐ fun _ : ι ↦ R) ⟶ ∐ fun _ : {i // i ≠ i₀} ↦ R :=
  Sigma.desc fun i ↦ if h : i = i₀ then 0 else Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) ⟨i, h⟩

@[reassoc (attr := simp)]
lemma ι_sigmaιSubιRetraction_of_ne {i : ι} (h : i ≠ i₀) :
    Sigma.ι (fun _ : ι ↦ R) i ≫ sigmaιSubιRetraction R i₀ =
      Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) ⟨i, h⟩ := by
  simp [sigmaιSubιRetraction, h]

@[reassoc (attr := simp)]
lemma ι_sigmaιSubιRetraction_self :
    Sigma.ι (fun _ : ι ↦ R) i₀ ≫ sigmaιSubιRetraction R i₀ = 0 := by
  simp [sigmaιSubιRetraction]

/-- The short complex `∐_{i ≠ i₀} R ⟶ ∐_ι R ⟶ R` formed by the differences of coproduct
inclusions and the codiagonal. -/
abbrev sigmaDescIdShortComplex : ShortComplex C :=
  ShortComplex.mk (sigmaιSubι R i₀) (Sigma.desc fun _ ↦ 𝟙 R) (sigmaιSubι_desc_id R i₀)

/-- The short complex `∐_{i ≠ i₀} R ⟶ ∐_ι R ⟶ R` is split: the inclusion of the summand `i₀`
sections the codiagonal, and `TauCeti.sigmaιSubιRetraction` retracts the differences. -/
def sigmaDescIdSplitting : (sigmaDescIdShortComplex R i₀).Splitting where
  r := sigmaιSubιRetraction R i₀
  s := Sigma.ι (fun _ : ι ↦ R) i₀
  f_r := by
    ext ⟨i, hi⟩
    simp [Preadditive.sub_comp, hi]
  s_g := by simp
  id := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp
    · simp [Preadditive.comp_add, h]

/-- The differences of coproduct inclusions form a kernel of the codiagonal: a morphism killed by
the codiagonal lifts through the retraction `TauCeti.sigmaιSubιRetraction`.  Unlike
`CategoryTheory.ShortComplex.Splitting.fIsKernel`, this needs no zero object. -/
def isKernelSigmaιSubι :
    IsLimit (KernelFork.ofι (sigmaιSubι R i₀) (sigmaιSubι_desc_id R i₀)) :=
  KernelFork.IsLimit.ofι _ _ (fun x _ ↦ x ≫ (sigmaDescIdSplitting R i₀).r)
    (fun x hx ↦ by
      -- `r ≫ f + g ≫ s = 𝟙`, and `x ≫ g = 0` kills the second summand.
      simpa [Preadditive.comp_add, reassoc_of% hx] using x ≫= (sigmaDescIdSplitting R i₀).id)
    (fun x _ m hm ↦ by
      -- `f ≫ r = 𝟙`, so `m = m ≫ f ≫ r = x ≫ r`.
      simpa [← hm] using m ≫= (sigmaDescIdSplitting R i₀).f_r.symm)

/-- The kernel of the codiagonal `∐_ι R ⟶ R` is the coproduct of the copies of `R` indexed by
`i ≠ i₀`. -/
def kernelSigmaDescIdIso [HasKernel (Sigma.desc fun _ : ι ↦ 𝟙 R)] :
    kernel (Sigma.desc fun _ : ι ↦ 𝟙 R) ≅ ∐ fun _ : {i // i ≠ i₀} ↦ R :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel _) (isKernelSigmaιSubι R i₀)

end Codiagonal

section Cokernel

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {X Y : ι → C}
  {f : ∀ i, X i ⟶ Y i} {c : ∀ i, CokernelCofork (f i)} (hc : ∀ i, IsColimit (c i))
  {cX : Cofan X} (hX : IsColimit cX) {cY : Cofan Y} (hY : IsColimit cY) {g : cX.pt ⟶ cY.pt}
  (hg : ∀ i, cX.inj i ≫ g = f i ≫ cY.inj i) {c' : CokernelCofork g} (hc' : IsColimit c')
  (φ : ∀ i, (c i).pt ⟶ c'.pt) (hφ : ∀ i, (c i).π ≫ φ i = cY.inj i ≫ c'.π)

end Cokernel

noncomputable section Shift

variable {C : Type*} [Category* C] [Preadditive C] {S : Type*} {R : C}
  {c : Cofan fun _ : S ↦ R} (hc : IsColimit c) (e : Equiv.Perm S) (h : S → ℤ)

variable {e h}

end Shift

section FiniteSupport

variable {C : Type*} [Category* C] [HasFiniteCoproducts C]

end FiniteSupport

end TauCeti

namespace CategoryTheory.Limits.Cofan.IsColimit

end CategoryTheory.Limits.Cofan.IsColimit
