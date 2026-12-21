/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.JordanCurve.Monotone` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/JordanCurve/Monotone.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* G. T. Whyburn, *Analytic Topology*, Ch. VII.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Subcontinuum

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace TauCeti

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T1Space Y] {C : Set X} {g : C → Y}

/-- **A preconnected interiorless fibre of a map from a Jordan curve is a subsingleton.** Let `C`
be a Jordan curve and `g : C → Y` a continuous map to a `T₁` space. If the fibre of `g` over `y` is
preconnected and has empty interior in `C`, then it has at most one point. -/
theorem IsJordanCurve.subsingleton_fiber_of_isPreconnected_of_interior_eq_empty
    (hC : IsJordanCurve C) (hg : Continuous g) {y : Y}
    (hpre : IsPreconnected {x | g x = y}) (hinterior : interior {x | g x = y} = ∅) :
    {x | g x = y}.Subsingleton := by
  -- the fibre is closed, hence compact, and its complement is dense: it is a nowhere-dense
  -- subcontinuum of the Jordan curve
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have hJ : IsJordanCurve (univ : Set C) := by
    obtain ⟨e⟩ := isJordanCurve_iff.mp hC
    exact isJordanCurve_iff.mpr ⟨(Homeomorph.Set.univ C).trans e⟩
  have hdense : Dense {x | g x = y}ᶜ := interior_eq_empty_iff_dense_compl.mp hinterior
  refine hJ.subsingleton_of_subset_closure_sdiff (subset_univ _)
    (isClosed_singleton.preimage hg).isCompact hpre ?_
  rw [← compl_eq_univ_sdiff, hdense.closure_eq]
  exact subset_univ _

/-- **A monotone map from a Jordan curve with interiorless fibres is injective.** Let `C` be a
Jordan curve and `g : C → Y` a continuous map to a `T₁` space. If every point fibre of `g` is
preconnected and has empty interior in `C`, then `g` is injective, by
`TauCeti.IsJordanCurve.subsingleton_fiber_of_isPreconnected_of_interior_eq_empty`. -/
theorem IsJordanCurve.injective_of_isPreconnected_fiber_of_interior_fiber_eq_empty
    (hC : IsJordanCurve C) (hg : Continuous g)
    (hpre : ∀ y, IsPreconnected {x | g x = y})
    (hinterior : ∀ y, interior {x | g x = y} = ∅) : Function.Injective g := fun x _ hxy =>
  hC.subsingleton_fiber_of_isPreconnected_of_interior_eq_empty hg (hpre (g x)) (hinterior (g x))
    rfl hxy.symm

end TauCeti
