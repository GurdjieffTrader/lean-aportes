/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.OpenPartialHomeomorph.Constructions` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/OpenPartialHomeomorph/Constructions.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
This construction abstracts the concrete subtype charts in the following Tau Ceti formalizations:

* `boundaryChart` in `TauCeti/Geometry/Manifold/Boundary/Charts.lean`.
* `TauCeti.levelSetChart` in `TauCeti/Analysis/Fredholm/LevelSet/Basic.lean`.
 -/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Set Topology

namespace OpenPartialHomeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- An open embedding of a nonempty open subset `U` of `X` into `Y` is the restriction of an open
partial homeomorphism of `X` into `Y` with source `U`, obtained from
`OpenPartialHomeomorph.lift_openEmbedding`. -/
theorem exists_source_eq_of_isOpenEmbedding {U : Set X} (hU : IsOpen U) {g : U → Y}
    (hg : IsOpenEmbedding g) (x : U) :
    ∃ c : OpenPartialHomeomorph X Y, c.source = U ∧ ∀ y : U, c y = g y := by
  have : Nonempty U := ⟨x⟩
  have : Nonempty Y := ⟨g x⟩
  have hi := hU.isOpenEmbedding_subtypeVal
  exact ⟨(hg.toOpenPartialHomeomorph g).lift_openEmbedding hi, by simp, fun y ↦ by simp⟩

section SubtypeCoord

variable (e : OpenPartialHomeomorph X Y) (s : Set X) (hs : Nonempty s) (ι : Z → Y) (π : Y → Z)
  (hι : ∀ {z}, ι z ∈ e.target → e.symm (ι z) ∈ s)
  (hslice : ∀ {x}, x ∈ e.source → x ∈ s → ι (π (e x)) = e x)
  (hπι : Set.LeftInvOn π ι (ι ⁻¹' e.target)) (hιc : Continuous ι)
  (hπc : ContinuousOn π (e.target ∩ Set.range ι))

end SubtypeCoord

section Pi

variable {ι : Type*} [Finite ι] {X Y Z : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] [∀ i, TopologicalSpace (Z i)]

end Pi

end OpenPartialHomeomorph

namespace ContinuousOn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} {U : Set X} {V : Set Y}
    (hf : ContinuousOn f U) (hg : ContinuousOn g V) (hU : IsOpen U) (hV : IsOpen V)
    (hgf : LeftInvOn g f (U ∩ f ⁻¹' V)) (hfg : RightInvOn g f (V ∩ g ⁻¹' U))

end ContinuousOn
