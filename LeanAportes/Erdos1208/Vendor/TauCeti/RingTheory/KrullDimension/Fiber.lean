/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.RingTheory.KrullDimension.Fiber` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/RingTheory/KrullDimension/Fiber.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* [Stacks Project, Tag 00OM](https://stacks.math.columbia.edu/tag/00OM)
* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON)
 -/
module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Nakayama

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Order

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

namespace Ideal

/-- The height of the image in `S ⧸ pS` of a prime `P` of `S` lying over `p` is at most the
Krull dimension of the fibre `κ(p) ⊗[R] S`. -/
theorem height_map_quotientMk_le_ringKrullDim_fiber (p : Ideal R) [p.IsPrime] (P : Ideal S)
    [P.IsPrime] [P.LiesOver p] :
    ((P.map (Quotient.mk (p.map (algebraMap R S)))).height : WithBot ℕ∞) ≤
      ringKrullDim (p.Fiber S) := by
  set I := p.map (algebraMap R S)
  have hIP : I ≤ P := map_le_iff_le_comap.mpr (over_def P p).le
  have : (P.map (Quotient.mk I)).IsPrime := isPrime_map_quotientMk_of_isPrime hIP
  have hcomap : (P.map (Quotient.mk I)).comap (Quotient.mk I) = P := comap_map_mk hIP
  -- The fibre of `Spec S → Spec R` over `p`, as a set of points of `Spec S`.
  let F := PrimeSpectrum.comap (algebraMap R S) ⁻¹' {⟨p, ‹_›⟩}
  -- Every prime of `S ⧸ pS` contained in the image of `P` lies over `p`.
  have hmem (Q : PrimeSpectrum (S ⧸ I)) (hQ : Q.asIdeal ≤ P.map (Quotient.mk I)) :
      PrimeSpectrum.comap (Quotient.mk I) Q ∈ F := by
    refine PrimeSpectrum.ext (le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_)
    · exact (mem_of_liesOver P p x).mpr (hcomap ▸ hQ hx)
    · have h0 : algebraMap R (S ⧸ I) x = 0 := by
        rw [← Quotient.mk_algebraMap]
        exact Quotient.eq_zero_iff_mem.mpr (mem_map_of_mem _ hx)
      simp [h0]
  have hP : (⟨P, ‹_›⟩ : PrimeSpectrum S) ∈ F := PrimeSpectrum.ext (over_def P p).symm
  rw [ringKrullDim, ← krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R S ⟨p, ‹_›⟩)]
  refine le_trans ?_ (height_le_krullDim (⟨⟨P, ‹_›⟩, hP⟩ : F))
  rw [PrimeSpectrum.height_eq_orderHeight ⟨_, this⟩]
  refine WithBot.coe_le_coe.mpr (height_le_iff'.mpr fun l hl ↦ ?_)
  have hle (i : Fin (l.length + 1)) : (l i).asIdeal ≤ P.map (Quotient.mk I) :=
    ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr (l.monotone (Fin.le_last i))).trans
      (congrArg PrimeSpectrum.asIdeal hl).le
  -- Pull the chain back to `Spec S`; it stays inside the fibre over `p`.
  let l' : LTSeries F :=
    { length := l.length
      toFun i := ⟨PrimeSpectrum.comap (Quotient.mk I) (l i), hmem _ (hle i)⟩
      step i := RingHom.strictMono_comap_of_surjective Quotient.mk_surjective (l.step i) }
  have hlast : l'.last = ⟨⟨P, ‹_›⟩, hP⟩ :=
    Subtype.ext (PrimeSpectrum.ext ((congrArg (fun Q ↦ (PrimeSpectrum.asIdeal Q).comap
      (Quotient.mk I)) hl).trans hcomap))
  exact hlast ▸ length_le_height_last (p := l')

/-- Let `S` be a Noetherian `R`-algebra which is quasi-finite and satisfies going down, for
instance a flat quasi-finite algebra. Then the height of a prime `P` of `S` is the height of the
prime of `R` below it. -/
@[stacks 00ON]
theorem height_eq_height_under_of_quasiFinite [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra.HasGoingDown R S] [Algebra.QuasiFinite R S] (P : Ideal S) [P.IsPrime] :
    P.height = (P.under R).height := by
  rw [height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R) P]
  -- The fibre over `P.under R` is Artinian, so the image of `P` in it has height zero.
  have h := (height_map_quotientMk_le_ringKrullDim_fiber (P.under R) P).trans
    (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 ((P.under R).Fiber S)))
  have h0 : (P.map (Quotient.mk ((P.under R).map (algebraMap R S)))).height = 0 :=
    nonpos_iff_eq_zero.mp (by exact_mod_cast h)
  rw [h0, add_zero]

end Ideal

namespace TauCeti

end TauCeti
