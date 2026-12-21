/- Adapted for LeanAportes: the declarations of `PaperLib.Topology.Path.Arc` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/Topology/Path/Arc.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Subpath
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.JordanCurve.Path
public import LeanAportes.Erdos1208.Vendor.TauCeti.Topology.Path.Extend.Ioo
public import Mathlib.Topology.Path
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc

set_option maxSynthPendingDepth 3

public section

open Function Filter Set Topology
open scoped unitInterval

namespace Path

section Injective

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- Along an injective path `γ : Path x y`, a value `γ t` belongs to `{x, y}` if and only if
`t = 0` or `t = 1`. -/
theorem apply_mem_endpoints_iff {γ : Path x y} (hγ : Injective γ) (t : I) :
    γ t ∈ ({x, y} : Set X) ↔ t = 0 ∨ t = 1 := by
  have h0 : γ t = x ↔ t = 0 := (show γ t = x ↔ γ t = γ 0 by rw [γ.source]).trans hγ.eq_iff
  have h1 : γ t = y ↔ t = 1 := (show γ t = y ↔ γ t = γ 1 by rw [γ.target]).trans hγ.eq_iff
  rw [mem_insert_iff, mem_singleton_iff, h0, h1]

/-- Removing both endpoints from the range of an injective path leaves the image of `(0, 1)`. -/
theorem range_sdiff_endpoints_eq_image_Ioo {γ : Path x y} (hγ : Injective γ) :
    range γ \ {x, y} = γ '' Ioo (0 : I) 1 := by
  ext z
  constructor
  · rintro ⟨⟨t, rfl⟩, hnot⟩
    rw [apply_mem_endpoints_iff hγ, not_or] at hnot
    exact ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm hnot.1), lt_of_le_of_ne t.2.2 hnot.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mem_range_self t, ?_⟩
    rw [apply_mem_endpoints_iff hγ]
    rintro (rfl | rfl)
    · exact lt_irrefl (0 : I) ht.1
    · exact lt_irrefl (1 : I) ht.2

end Injective

section RangeHomeomorph

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

end RangeHomeomorph

section PuncturePieces

variable {X : Type*} [TopologicalSpace X] {x y : X}

end PuncturePieces

section CutPoints

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

end CutPoints

section EndpointRigidity

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

end EndpointRigidity

section ReparamRigidity

variable {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}

end ReparamRigidity

end Path

namespace TauCeti.Path

section OpenIntervalGeneral

variable {X : Type*} [TopologicalSpace X] {a b : ℝ} {u v : X} {g : ℝ → X}

end OpenIntervalGeneral

section OpenIntervalHausdorff

variable {X : Type*} [TopologicalSpace X] [T2Space X] {a b : ℝ} {g : ℝ → X}

end OpenIntervalHausdorff

end TauCeti.Path

namespace Path

end Path

end
