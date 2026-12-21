/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Topology.Category.TopCat.Subspace` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Topology/Category/TopCat/Subspace.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.CategoryTheory.CommSq

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open CategoryTheory Topology

universe u

namespace TopCat

variable {α : Type u} [TopologicalSpace α]

/-- The inclusion of a subspace is a monomorphism of topological spaces. -/
instance mono_ofHom_subtypeVal (S : Set α) : Mono (ofHom (ContinuousMap.subtypeVal S)) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

/-- The inclusion of one subspace in another is a monomorphism of topological spaces. -/
instance mono_ofHom_inclusion {S T : Set α} (h : S ⊆ T) :
    Mono (ofHom (ContinuousMap.inclusion h)) :=
  (TopCat.mono_iff_injective _).mpr (Set.inclusion_injective h)

/-- Composing the inclusions `r ⊆ s` and `s ⊆ t` gives the inclusion `r ⊆ t`. -/
@[reassoc (attr := simp)]
lemma ofHom_inclusion_comp_ofHom_inclusion {r s t : Set α} (hrs : r ⊆ s) (hst : s ⊆ t) :
    ofHom (ContinuousMap.inclusion hrs) ≫ ofHom (ContinuousMap.inclusion hst) =
      ofHom (ContinuousMap.inclusion (hrs.trans hst)) := by
  rw [← ofHom_comp, ContinuousMap.inclusion_comp_inclusion]

section Restrict

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Restricting `f` to a map `A ⟶ B` of subspaces commutes with the inclusions of `A` and `B`. -/
@[reassoc]
lemma ofHom_subtypeVal_comp {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    ofHom (ContinuousMap.subtypeVal A) ≫ f =
      ofHom ⟨hf.restrict, f.hom.continuous.restrict hf⟩ ≫ ofHom (ContinuousMap.subtypeVal B) :=
  rfl

/-- Restricting `f` to nested subspaces commutes with the inclusions between them. -/
@[reassoc]
lemma ofHom_inclusion_comp {A A' : Set X} {B B' : Set Y} (hA : A ⊆ A') (hB : B ⊆ B')
    (hf : Set.MapsTo f A B) (hf' : Set.MapsTo f A' B') :
    ofHom (ContinuousMap.inclusion hA) ≫ ofHom ⟨hf'.restrict, f.hom.continuous.restrict hf'⟩ =
      ofHom ⟨hf.restrict, f.hom.continuous.restrict hf⟩ ≫ ofHom (ContinuousMap.inclusion hB) :=
  rfl

end Restrict

variable (U V : Set α)

end TopCat
