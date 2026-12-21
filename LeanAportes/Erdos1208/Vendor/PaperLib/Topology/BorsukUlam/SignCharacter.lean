/- Adapted for LeanAportes: the declarations of `PaperLib.Topology.BorsukUlam.SignCharacter` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/Topology/BorsukUlam/SignCharacter.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite

set_option maxSynthPendingDepth 3

@[expose] public section

section ZMod2SignCharacter

/-- Every non-identity element of `Multiplicative (ZMod 2)` equals the generator
`Multiplicative.ofAdd 1`. -/
lemma eq_ofAdd_one_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    g = Multiplicative.ofAdd (1 : ZMod 2) := by
  revert g hg
  decide

namespace SignCharacter

/-- The integer sign character on `Multiplicative (ZMod 2)` sending `1` to `1` and any
non-identity element to `-1`. -/
def zmod2SignInt (g : Multiplicative (ZMod 2)) : ℤ :=
  if g = 1 then 1 else -1

/-- Evaluating `SignCharacter.zmod2SignInt` at the identity element `1` gives `1`. -/
@[simp, grind =]
lemma zmod2SignInt_one : zmod2SignInt 1 = 1 :=
  rfl

/-- Evaluating `SignCharacter.zmod2SignInt` at any non-identity element gives `-1`. -/
lemma zmod2SignInt_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    zmod2SignInt g = -1 := by
  simp [zmod2SignInt, hg]

/-- Evaluating `SignCharacter.zmod2SignInt` at `Multiplicative.ofAdd 1` gives `-1`. -/
@[simp, grind =]
lemma zmod2SignInt_gen : zmod2SignInt (Multiplicative.ofAdd (1 : ZMod 2)) = -1 :=
  rfl

/-- The integer sign character `SignCharacter.zmod2SignInt` is multiplicative. -/
lemma zmod2SignInt_mul (g₁ g₂ : Multiplicative (ZMod 2)) :
    zmod2SignInt (g₁ * g₂) = zmod2SignInt g₁ * zmod2SignInt g₂ := by
  revert g₁ g₂
  decide

/-- The square of `SignCharacter.zmod2SignInt g` equals `1` for every `g`. -/
@[simp, grind =]
lemma zmod2SignInt_sq (g : Multiplicative (ZMod 2)) :
    zmod2SignInt g ^ 2 = 1 := by
  revert g
  decide

end SignCharacter

/-- The real sign character on `Multiplicative (ZMod 2)` sending `1` to `1` and the generator to
`-1`. -/
def zmod2Sign (g : Multiplicative (ZMod 2)) : ℝ :=
  (SignCharacter.zmod2SignInt g : ℝ)

namespace SignCharacter

/-- Evaluating `zmod2Sign` at the identity element `1` gives `1`. -/
@[simp, grind =]
lemma zmod2Sign_one : zmod2Sign 1 = 1 := by
  simp [zmod2Sign]

/-- Evaluating `zmod2Sign` at any non-identity element gives `-1`. -/
lemma zmod2Sign_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    zmod2Sign g = -1 := by
  simp [zmod2Sign, zmod2SignInt_of_ne_one hg]

end SignCharacter

/-- Evaluating `zmod2Sign` at the generator `Multiplicative.ofAdd 1` gives `-1`. -/
@[simp, grind =]
lemma zmod2Sign_gen : zmod2Sign (Multiplicative.ofAdd (1 : ZMod 2)) = -1 :=
  SignCharacter.zmod2Sign_of_ne_one (by decide)

/-- The real sign character `zmod2Sign` is multiplicative. -/
lemma zmod2Sign_mul (g₁ g₂ : Multiplicative (ZMod 2)) :
    zmod2Sign (g₁ * g₂) = zmod2Sign g₁ * zmod2Sign g₂ := by
  simp [zmod2Sign, SignCharacter.zmod2SignInt_mul]

/-- The square of `zmod2Sign g` equals `1` for every `g : Multiplicative (ZMod 2)`. -/
@[simp, grind =]
lemma zmod2Sign_sq (g : Multiplicative (ZMod 2)) :
    zmod2Sign g ^ 2 = 1 := by
  simp [zmod2Sign, ← Int.cast_pow]

/-- The absolute value of `zmod2Sign g` equals `1` for every `g : Multiplicative (ZMod 2)`. -/
@[simp, grind =]
lemma abs_zmod2Sign (g : Multiplicative (ZMod 2)) :
    |zmod2Sign g| = 1 := by
  rcases eq_or_ne g 1 with rfl | hg
  · simp
  · simp [SignCharacter.zmod2Sign_of_ne_one hg]

/-- The sign indicator map `ℝ → Multiplicative (ZMod 2)` sending nonnegative reals `0 ≤ z` to `1`
and negative reals `z < 0` to the generator `Multiplicative.ofAdd 1`. -/
noncomputable def realSignToZMod2 (z : ℝ) : Multiplicative (ZMod 2) :=
  if 0 ≤ z then 1 else Multiplicative.ofAdd (1 : ZMod 2)

namespace SignCharacter

/-- For `0 ≤ z`, the real sign indicator `realSignToZMod2 z` equals `1`. -/
@[simp low, grind =]
lemma realSignToZMod2_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    realSignToZMod2 z = 1 := by
  simp [realSignToZMod2, hz]

/-- For `0 < z`, the real sign indicator `realSignToZMod2 z` equals `1`. -/
lemma realSignToZMod2_of_pos {z : ℝ} (hz : 0 < z) :
    realSignToZMod2 z = 1 :=
  realSignToZMod2_of_nonneg hz.le

/-- For `z < 0`, the real sign indicator `realSignToZMod2 z` equals `Multiplicative.ofAdd 1`. -/
@[simp low, grind =]
lemma realSignToZMod2_of_neg {z : ℝ} (hz : z < 0) :
    realSignToZMod2 z = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [realSignToZMod2, hz.not_ge]

end SignCharacter

/-- Applying `realSignToZMod2` to `zmod2Sign g` recovers `g` for every
`g : Multiplicative (ZMod 2)`. -/
@[simp, grind =]
lemma realSignToZMod2_zmod2Sign (g : Multiplicative (ZMod 2)) :
    realSignToZMod2 (zmod2Sign g) = g := by
  rcases eq_or_ne g 1 with rfl | hg
  · rw [SignCharacter.zmod2Sign_one]
    exact SignCharacter.realSignToZMod2_of_nonneg zero_le_one
  · rw [eq_ofAdd_one_of_ne_one hg, zmod2Sign_gen]
    exact SignCharacter.realSignToZMod2_of_neg neg_one_lt_zero

/-- The real sign character `zmod2Sign` is injective. -/
lemma zmod2Sign_injective : Function.Injective zmod2Sign :=
  Function.LeftInverse.injective realSignToZMod2_zmod2Sign

export SignCharacter (zmod2SignInt zmod2SignInt_one zmod2SignInt_of_ne_one zmod2SignInt_gen zmod2SignInt_mul zmod2SignInt_sq zmod2Sign_one zmod2Sign_of_ne_one realSignToZMod2_of_nonneg realSignToZMod2_of_pos realSignToZMod2_of_neg)

end ZMod2SignCharacter
