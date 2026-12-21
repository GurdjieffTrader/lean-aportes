/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Homology.Ext.Equivalence` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Homology/Ext/Equivalence.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Algebra.Homology.Ext.Map.Adjunction
public import LeanAportes.Erdos1208.Vendor.TauCeti.CategoryTheory.Abelian.Projective.Dimension

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w w' v v' u u' t

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

section Ext

variable [HasExt.{w} C] [HasExt.{w'} D]

/-- **`Ext` groups are invariant under an additive equivalence.** The additive equivalence
`Extⁿ(X, Y) ≃+ Extⁿ(e X, e Y)` has underlying map
`CategoryTheory.Abelian.Ext.mapExactFunctor` for `e.functor`. -/
noncomputable def _root_.CategoryTheory.Equivalence.extAddEquiv
    (e : C ≌ D) [e.functor.Additive] (X Y : C) (n : ℕ) :
    Ext.{w} X Y n ≃+ Ext.{w'} (e.functor.obj X) (e.functor.obj Y) n :=
  AddEquiv.ofBijective (e.functor.mapExtAddHom X Y n)
    (e.toAdjunction.mapExt_bijective_of_isIso_unit_app X Y n)

end Ext

end TauCeti
