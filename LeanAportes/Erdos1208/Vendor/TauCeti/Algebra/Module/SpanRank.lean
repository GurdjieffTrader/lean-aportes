/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li, Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
/- Adapted for LeanAportes: the declarations of `TauCeti.Algebra.Module.SpanRank` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/TauCetiProject/TauCeti
(commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, file `TauCeti/Algebra/Module/SpanRank.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too.

References given in the original file:
* The bound through a quotient is the generator-lifting step in the proof of
  [Stacks Project, Lemma 10.106.7](https://stacks.math.columbia.edu/tag/00NU). It is ported from
  T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0),
  `lean/Pcf/Bounding/PrincipalQuotientRegular.lean`, and generalizes its
  `Pcf.spanFinrank_maximalIdeal_le_add_one_of_principal_kernel` from a principal kernel and the
  maximal ideal of a local ring to any submodules `p ≤ q` with `p` finitely generated.
 -/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The span of the entries of a list needs at most as many generators as the list has entries. -/
theorem spanFinrank_span_list_le_length (l : List M) :
    (span R {x | x ∈ l}).spanFinrank ≤ l.length := by
  classical
  rw [← List.coe_toFinset]
  exact (spanFinrank_span_le_ncard_of_finite l.toFinset.finite_toSet).trans
    ((Set.ncard_coe_finset _).trans_le l.toFinset_card_le)

section RestrictScalars

variable {R S : Type*} {M : Type u} [CommSemiring R] [Semiring S] [AddCommMonoid M]
  [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Along a surjective `algebraMap R S`, restricting scalars does not change the least number of
generators of an `S`-submodule. -/
theorem spanFinrank_restrictScalars_eq (H : Function.Surjective (algebraMap R S))
    (N : Submodule S M) : (N.restrictScalars R).spanFinrank = N.spanFinrank := by
  rw [spanFinrank, spanFinrank, spanRank_restrictScalars_eq H]

end RestrictScalars

end Submodule

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `p ≤ q` are submodules with `p` finitely generated, then `q.spanFinrank` is at most the
sum of the `spanFinrank`s of `p` and of the image of `q` in `M ⧸ p`. When `q` is finitely
generated, this is a generator bound: generators of `p` and lifts of generators of the image
generate `q`. For non-finitely-generated `q`, `q.spanFinrank` is defined to be `0`. -/
theorem spanFinrank_le_spanFinrank_map_mkQ_add_spanFinrank {p q : Submodule R M} (hpq : p ≤ q)
    (hp : p.FG) : q.spanFinrank ≤ (q.map p.mkQ).spanFinrank + p.spanFinrank := by
  classical
  by_cases hq : q.FG
  swap
  · simp [spanFinrank_of_not_fg hq]
  obtain ⟨t, ht, htspan⟩ := (hq.map p.mkQ).exists_span_finset_card_eq_spanFinrank
  obtain ⟨s, hs, hsspan⟩ := hp.exists_span_finset_card_eq_spanFinrank
  let g : M ⧸ p → M := Function.surjInv p.mkQ_surjective
  have hg : ∀ y, p.mkQ (g y) = y := Function.surjInv_eq p.mkQ_surjective
  -- generators of `p` together with lifts of generators of the image of `q` generate `q`
  have hspan : span R (s ∪ t.image g : Finset M) = q := by
    have hlift : (span R (t.image g : Set M)).map p.mkQ = q.map p.mkQ := by
      simp [← htspan, ← span_image, Set.image_image, hg]
    have hsup := congrArg (comap p.mkQ) hlift
    rw [comap_map_mkQ, comap_map_mkQ, sup_eq_right.mpr hpq] at hsup
    rw [Finset.coe_union, span_union, hsspan, hsup]
  calc q.spanFinrank ≤ (s ∪ t.image g).card := hspan ▸
        (spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans_eq
          (Set.ncard_coe_finset _)
    _ ≤ s.card + t.card := (Finset.card_union_le _ _).trans (by grw [Finset.card_image_le])
    _ = _ := by omega

end Submodule
