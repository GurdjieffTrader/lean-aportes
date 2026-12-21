/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Geometry/RealAlgebraic/Semialgebraic/Components.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  Sections 2.4 and 8.1 (connected components and locally semialgebraic sets).
 -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected
public import Mathlib.Topology.Algebra.MvPolynomial
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Polynomial
public import LeanAportes.Erdos1208.Vendor.TauCeti.Data.Set.Lattice
public import LeanAportes.Erdos1208.Vendor.TauCeti.Data.SignType.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.MeasureTheory.SetAlgebra
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.ConnectedComponents

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Filter Set Topology

namespace TauCeti

variable {σ : Type*} [Finite σ] {s V : Set (σ → ℝ)} {x : σ → ℝ}

/-- Every connected component of a semialgebraic set is semialgebraic, including the empty
component assigned to a point outside the set. -/
theorem IsSemialgebraic.connectedComponentIn (hs : IsSemialgebraic s) (x : σ → ℝ) :
    IsSemialgebraic (_root_.connectedComponentIn s x) := by
  obtain ⟨𝒞, h𝒞, -, hc, hcover⟩ := hs.exists_finite_isConnected_partition
  have hcover' : ⋃₀ 𝒞 = s ∩ univ := by simpa using hcover
  rw [← inter_univ (_root_.connectedComponentIn s x),
    connectedComponentIn_inter_eq_sUnion (fun t ht ↦ (hc t ht).1.isPreconnected) hcover',
    sUnion_eq_biUnion]
  exact .biUnion (h𝒞.subset (sep_subset _ _)) fun t ht ↦ (hc t ht.1).2

/-- The distinct nonempty connected components of a semialgebraic set form a finite set. -/
theorem IsSemialgebraic.finite_image_connectedComponentIn (hs : IsSemialgebraic s) :
    (_root_.connectedComponentIn s '' s).Finite := by
  obtain ⟨𝒞, h𝒞, -, hc, hcover⟩ := hs.exists_finite_isConnected_partition
  rw [← hcover]
  exact h𝒞.image_connectedComponentIn_sUnion (fun t ht ↦ (hc t ht).1.isPreconnected)
    (hcover ▸ Subset.rfl)

end TauCeti
