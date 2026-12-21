/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Gonzalo Olivares Velázquez.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-! The definitions `IsDicutShore`, `outArcs` and `IsDijoin` and the statement
`woodall_conjecture.variants.source_sink_connected` are copied verbatim from
google-deepmind/formal-conjectures (commit 738549022),
FormalConjectures/Other/WoodallConjecture.lean, without the `@[category]` attribute.

* [FY87] P. Feofiloff and D. H. Younger, *Directed cut transversal packing for source-sink
  connected graphs*, Combinatorica 7 (1987), pp. 255--263. -/

open Function

namespace WoodallConjecture

variable {V : Type*}

/-- `X` is the shore of a directed cut of `G`: a nonempty proper vertex set that no arc enters.
The dicut itself is `outArcs G X`. -/
def IsDicutShore (G : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ u v, G.Adj u v → v ∈ X → u ∈ X

/-- The arcs of `G` leaving `X`. -/
def outArcs (G : Digraph V) (X : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ X ∧ e.2 ∉ X}

/-- A dijoin of `G`: a set of arcs of `G` meeting every directed cut. -/
def IsDijoin (G : Digraph V) (J : Set (V × V)) : Prop :=
  (∀ e ∈ J, G.Adj e.1 e.2) ∧ ∀ X, IsDicutShore G X → (J ∩ outArcs G X).Nonempty

end WoodallConjecture

/-!
# Woodall's conjecture for source-sink connected digraphs

Feofiloff and Younger (Combinatorica 7, 1987), following the self-contained rewrite of their proof
by P. Feofiloff (2026): in a source-sink connected digraph, if every directed cut has at least `k`
active arcs, the active arcs contain `k` pairwise disjoint dijoins.

An instance is a relation `R` on `V` (all arcs, active and passive), a type `ι` of arcs with ends
`p n : ι → V`, and a finite set `A` of active arcs with `R (p a) (n a)`. Everything the proof uses is
a function of the sourcesets (sets that no arc of `R` enters): sources and sinks are the minimal
nonempty sourcesets and sinksets, and strong components never appear. The transpose of `(R, p, n)`
is `(tr R, n, p)`, and every lemma on the positive side gives the negative one by instantiation.
Source-sink connectivity is taken in the form of Proposition 5.3 (`SSC`).

* Constituents (`C`, `c`) are the atoms of the splittings of a sourceset into two sourcesets, and
  their supermodularity (`c_supermod`) is proved by induction, without components of graphs.
* Theorem 3 (bi-join packing), through Lemmas 6.1 to 6.4: `bijoin_pack`.
* Lemma 6.5 (`lemma65`) glues each margin of a nonperipheral tight cut by enlarging `R`, which
  lowers the number of sourcesets. It needs no orientation of the cut.
* Lemma 6.6 (`lemma66`) points the arc `d` at the head of `e` and drops `e`, so the arcs keep their
  names and no vertex is added. The arc `e` comes back next to `d` only when `d` is used.
* Theorem 2 (`thm2`) is an induction on the number of sourcesets and then on the number of active
  arcs. `source_sink_connected` specializes it to `Digraph`, with every arc active.
-/

namespace SourceSinkWoodall

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {V ι : Type*} [Fintype V]

/- ### Sourcesets, sources, sinks -/

section Basic

variable (R : V → V → Prop) (p n : ι → V)

/-- The transpose. -/
def tr : V → V → Prop := fun u v => R v u

/-- No arc enters `X`. -/
def SS (X : Finset V) : Prop := ∀ u v, R u v → v ∈ X → u ∈ X

/-- A source: a minimal nonempty sourceset. -/
def IsSrc (S : Finset V) : Prop :=
  S.Nonempty ∧ SS R S ∧ ∀ X, SS R X → X.Nonempty → X ⊆ S → X = S

/-- The positive side: the union of the sources. -/
def Ps : Finset V := univ.filter fun v => ∃ S, IsSrc R S ∧ v ∈ S

/-- The negative side: the union of the sinks. -/
def Ns : Finset V := Ps (tr R)

/-- A p-set: a sourceset disjoint from every sink. -/
def PS (X : Finset V) : Prop := SS R X ∧ Disjoint X (Ns R)

/-- The arcs of `B` that leave `X`. -/
def out (X : Finset V) (B : Finset ι) : Finset ι := B.filter fun a => p a ∈ X ∧ n a ∉ X

/-- The number of arcs of `B` that leave `X`. -/
def cr (X : Finset V) (B : Finset ι) : ℕ := (out p n X B).card

/-- The arcs of `B` that leave the positive side. -/
def AP (B : Finset ι) : Finset ι := out p n (Ps R) B

end Basic

theorem tr_tr (R : V → V → Prop) : tr (tr R) = R := rfl

section Facts

variable {R : V → V → Prop} {p n : ι → V}

theorem mem_out {X : Finset V} {B : Finset ι} {a : ι} :
    a ∈ out p n X B ↔ a ∈ B ∧ p a ∈ X ∧ n a ∉ X := mem_filter

theorem out_mono {X : Finset V} {B B' : Finset ι} (h : B ⊆ B') : out p n X B ⊆ out p n X B' :=
  filter_subset_filter _ h

theorem out_subset {X : Finset V} {B : Finset ι} : out p n X B ⊆ B := filter_subset _ _

theorem out_out {X Y : Finset V} {B : Finset ι} : out p n X (out p n Y B) = out p n Y (out p n X B) :=
  filter_comm _ _ _

theorem out_compl {X : Finset V} {B : Finset ι} : out n p Xᶜ B = out p n X B := by
  ext a; simp only [mem_out, mem_compl, not_not]; tauto

theorem cr_mono {X : Finset V} {B B' : Finset ι} (h : B ⊆ B') : cr p n X B ≤ cr p n X B' :=
  card_le_card (out_mono h)

theorem cr_submod (X Y : Finset V) (B : Finset ι) :
    cr p n (X ∪ Y) B + cr p n (X ∩ Y) B ≤ cr p n X B + cr p n Y B := by
  simp only [cr, out, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : p e ∈ X <;> by_cases h2 : n e ∈ X <;> by_cases h3 : p e ∈ Y <;>
    by_cases h4 : n e ∈ Y <;> simp [h1, h2, h3, h4]

theorem SS.union {X Y : Finset V} (hX : SS R X) (hY : SS R Y) : SS R (X ∪ Y) := by
  intro u v h hv
  rcases mem_union.1 hv with hv | hv
  · exact mem_union_left _ (hX u v h hv)
  · exact mem_union_right _ (hY u v h hv)

theorem SS.inter {X Y : Finset V} (hX : SS R X) (hY : SS R Y) : SS R (X ∩ Y) := fun u v h hv =>
  mem_inter.2 ⟨hX u v h (mem_inter.1 hv).1, hY u v h (mem_inter.1 hv).2⟩

theorem SS_empty : SS R (∅ : Finset V) := fun _ _ _ h => absurd h (notMem_empty _)

theorem SS_univ : SS R (univ : Finset V) := fun _ _ _ _ => mem_univ _

theorem SS_tr {X : Finset V} : SS (tr R) X ↔ SS R Xᶜ := by
  constructor
  · intro h u v huv hv
    exact mem_compl.2 fun hu => mem_compl.1 hv (h v u huv hu)
  · intro h u v huv hv
    by_contra hu
    exact (mem_compl.1 (h v u huv (mem_compl.2 hu))) hv

theorem SS_tr' {X : Finset V} : SS (tr R) Xᶜ ↔ SS R X := by
  rw [SS_tr, compl_compl]

/-- Every arc that ends in a sourceset starts in it, along paths too. -/
theorem SS.rtg {X : Finset V} (hX : SS R X) {u v : V} (h : Relation.ReflTransGen R u v)
    (hv : v ∈ X) : u ∈ X := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head h _ ih => exact hX _ _ h ih

theorem SS.biUnion {F : Finset (Finset V)} (h : ∀ X ∈ F, SS R X) : SS R (F.biUnion id) := by
  intro u v huv hv
  obtain ⟨X, hX, hvX⟩ := mem_biUnion.1 hv
  exact mem_biUnion.2 ⟨X, hX, h X hX u v huv hvX⟩

/-- Every nonempty sourceset contains a source. -/
theorem exists_src {X : Finset V} (hX : SS R X) (h0 : X.Nonempty) : ∃ S, IsSrc R S ∧ S ⊆ X := by
  let F := univ.filter fun Y : Finset V => SS R Y ∧ Y.Nonempty ∧ Y ⊆ X
  obtain ⟨S, hS, hmin⟩ := exists_min_image F card ⟨X, mem_filter.2 ⟨mem_univ _, hX, h0, Subset.rfl⟩⟩
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hS
  refine ⟨S, ⟨h2, h1, fun Y hY hY0 hYS => ?_⟩, h3⟩
  exact eq_of_subset_of_card_le hYS (hmin Y (mem_filter.2 ⟨mem_univ _, hY, hY0, hYS.trans h3⟩))

/-- A source is inside or outside every sourceset. -/
theorem IsSrc.sub_or_disj {S X : Finset V} (hS : IsSrc R S) (hX : SS R X) : S ⊆ X ∨ Disjoint S X := by
  by_cases h : (S ∩ X).Nonempty
  · left
    have := hS.2.2 _ (hS.2.1.inter hX) h inter_subset_left
    rw [← this]; exact inter_subset_right
  · right
    rw [disjoint_iff_inter_eq_empty]
    exact not_nonempty_iff_eq_empty.1 h

theorem IsSrc.sub_Ps {S : Finset V} (hS : IsSrc R S) : S ⊆ Ps R := fun v hv =>
  mem_filter.2 ⟨mem_univ _, S, hS, hv⟩

theorem mem_Ps {v : V} : v ∈ Ps R ↔ ∃ S, IsSrc R S ∧ v ∈ S := by
  simp [Ps]

theorem SS_Ps : SS R (Ps R) := by
  intro u v huv hv
  obtain ⟨S, hS, hvS⟩ := mem_Ps.1 hv
  exact mem_Ps.2 ⟨S, hS, hS.2.1 u v huv hvS⟩

/-- A nonempty sourceset meets the positive side. -/
theorem SS.meets_Ps {X : Finset V} (hX : SS R X) (h0 : X.Nonempty) : ∃ v ∈ X, v ∈ Ps R := by
  obtain ⟨S, hS, hSX⟩ := exists_src hX h0
  obtain ⟨v, hv⟩ := hS.1
  exact ⟨v, hSX hv, hS.sub_Ps hv⟩

/-- The sides are nonempty when `V` is. -/
theorem Ps_nonempty [Nonempty V] : (Ps R).Nonempty := by
  obtain ⟨v, -, hv⟩ := SS_univ.meets_Ps (R := R) univ_nonempty
  exact ⟨v, hv⟩

/-- A p-set is never everything when `V` is nonempty. -/
theorem PS.ne_univ [Nonempty V] {X : Finset V} (hX : PS R X) : X ≠ univ := by
  intro h
  obtain ⟨v, hv⟩ := Ps_nonempty (R := tr R)
  exact disjoint_left.1 hX.2 (h ▸ mem_univ v) hv

theorem PS.union {X Y : Finset V} (hX : PS R X) (hY : PS R Y) : PS R (X ∪ Y) :=
  ⟨hX.1.union hY.1, disjoint_union_left.2 ⟨hX.2, hY.2⟩⟩

theorem PS.inter {X Y : Finset V} (hX : PS R X) (hY : PS R Y) : PS R (X ∩ Y) :=
  ⟨hX.1.inter hY.1, disjoint_of_subset_left inter_subset_left hX.2⟩

theorem PS_empty : PS R (∅ : Finset V) := ⟨SS_empty, disjoint_empty_left _⟩

theorem PS.mono {X Y : Finset V} (hY : PS R Y) (hX : SS R X) (h : X ⊆ Y) : PS R X :=
  ⟨hX, disjoint_of_subset_left h hY.2⟩

/-- Proposition 5.2: an arc that leaves a p-set and enters `N` leaves every larger p-set. -/
theorem out_AN_sub {X Y : Finset V} (hY : PS R Y) (h : X ⊆ Y) {B : Finset ι} :
    out p n X (out n p (Ns R) B) ⊆ out p n Y B := by
  intro a ha
  obtain ⟨⟨hB, hN, -⟩, hX, -⟩ := (mem_out.1 ha).imp_left mem_out.1
  exact mem_out.2 ⟨hB, h hX, fun hY' => disjoint_left.1 hY.2 hY' hN⟩

end Facts

/- ### Constituents: the atoms of `{Z ⊆ X : Z and X \ Z are sourcesets}` -/

section Atoms

variable (R : V → V → Prop)

/-- `Z` splits off `X`. -/
def Sp (X Z : Finset V) : Prop := Z ⊆ X ∧ SS R Z ∧ SS R (X \ Z)

/-- `Z` is a constituent of `X`. -/
def IsAt (X Z : Finset V) : Prop :=
  Z.Nonempty ∧ Sp R X Z ∧ ∀ Z', Z'.Nonempty → Sp R X Z' → Z' ⊆ Z → Z' = Z

/-- The constituents of `X`. -/
def C (X : Finset V) : Finset (Finset V) := univ.filter (IsAt R X)

/-- The number of constituents. -/
def c (X : Finset V) : ℕ := (C R X).card

variable {R}

theorem mem_C {X Z : Finset V} : Z ∈ C R X ↔ IsAt R X Z := by simp [C]

theorem Sp_self {X : Finset V} (hX : SS R X) : Sp R X X := ⟨Subset.rfl, hX, by simpa using SS_empty⟩

theorem Sp.union {X Z W : Finset V} (hZ : Sp R X Z) (hW : Sp R X W) : Sp R X (Z ∪ W) := by
  refine ⟨union_subset hZ.1 hW.1, hZ.2.1.union hW.2.1, ?_⟩
  rw [sdiff_union_distrib]; exact hZ.2.2.inter hW.2.2

theorem Sp.inter {X Z W : Finset V} (hZ : Sp R X Z) (hW : Sp R X W) : Sp R X (Z ∩ W) := by
  refine ⟨inter_subset_left.trans hZ.1, hZ.2.1.inter hW.2.1, ?_⟩
  rw [sdiff_inter_distrib_right]; exact hZ.2.2.union hW.2.2

theorem Sp.compl {X Z : Finset V} (hZ : Sp R X Z) : Sp R X (X \ Z) :=
  ⟨sdiff_subset, hZ.2.2, by rw [Finset.sdiff_sdiff_eq_self hZ.1]; exact hZ.2.1⟩

theorem Sp.ss_X {X Z : Finset V} (hZ : Sp R X Z) : SS R X := by
  have := hZ.2.1.union hZ.2.2
  rwa [union_sdiff_of_subset hZ.1] at this

theorem Sp.biUnion {X : Finset V} {F : Finset (Finset V)} (hF : ∀ Z ∈ F, Sp R X Z) (hX : SS R X) :
    Sp R X (F.biUnion id) := by
  induction F using Finset.induction_on with
  | empty => simpa using (Sp_self hX).compl
  | insert Z F _ ih =>
    rw [biUnion_insert]
    exact (hF Z (mem_insert_self _ _)).union (ih fun W hW => hF W (mem_insert_of_mem hW))

theorem IsAt.sub_or_disj {X Z W : Finset V} (hZ : IsAt R X Z) (hW : Sp R X W) :
    Z ⊆ W ∨ Disjoint Z W := by
  by_cases h : (Z ∩ W).Nonempty
  · left
    have := hZ.2.2 _ h (hZ.2.1.inter hW) inter_subset_left
    rw [← this]; exact inter_subset_right
  · right
    rw [disjoint_iff_inter_eq_empty]
    exact not_nonempty_iff_eq_empty.1 h

theorem IsAt.eq_of_meet {X Z W : Finset V} (hZ : IsAt R X Z) (hW : IsAt R X W)
    (h : ¬ Disjoint Z W) : Z = W := by
  rcases hZ.sub_or_disj hW.2.1 with h1 | h1
  · exact hW.2.2 Z hZ.1 hZ.2.1 h1
  · exact absurd h1 h

theorem IsAt.disj {X Z W : Finset V} (hZ : IsAt R X Z) (hW : IsAt R X W) (h : Z ≠ W) :
    Disjoint Z W := by
  by_contra h'; exact h (hZ.eq_of_meet hW h')

/-- Every nonempty piece contains a constituent. -/
theorem exists_at {X W : Finset V} (hW : Sp R X W) (h0 : W.Nonempty) : ∃ Z, IsAt R X Z ∧ Z ⊆ W := by
  let F := univ.filter fun Y : Finset V => Sp R X Y ∧ Y.Nonempty ∧ Y ⊆ W
  obtain ⟨Z, hZ, hmin⟩ := exists_min_image F card ⟨W, mem_filter.2 ⟨mem_univ _, hW, h0, Subset.rfl⟩⟩
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hZ
  refine ⟨Z, ⟨h2, h1, fun Y hY0 hY hYZ => ?_⟩, h3⟩
  exact eq_of_subset_of_card_le hYZ (hmin Y (mem_filter.2 ⟨mem_univ _, hY, hY0, hYZ.trans h3⟩))

/-- Every vertex of a sourceset lies in a constituent. -/
theorem exists_at_mem {X : Finset V} (hX : SS R X) {v : V} (hv : v ∈ X) : ∃ Z, IsAt R X Z ∧ v ∈ Z := by
  let F := univ.filter fun Y : Finset V => Sp R X Y ∧ v ∈ Y
  obtain ⟨Z, hZ, hmin⟩ := exists_min_image F card ⟨X, mem_filter.2 ⟨mem_univ _, Sp_self hX, hv⟩⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hZ
  refine ⟨Z, ⟨⟨v, h2⟩, h1, fun Y hY0 hY hYZ => ?_⟩, h2⟩
  by_cases hvY : v ∈ Y
  · exact eq_of_subset_of_card_le hYZ (hmin Y (mem_filter.2 ⟨mem_univ _, hY, hvY⟩))
  · exfalso
    have h3 : Sp R X (Z ∩ (X \ Y)) := h1.inter hY.compl
    have h4 := hmin _ (mem_filter.2 ⟨mem_univ _, h3, mem_inter.2 ⟨h2, mem_sdiff.2 ⟨h1.1 h2, hvY⟩⟩⟩)
    obtain ⟨y, hy⟩ := hY0
    have : Z ∩ (X \ Y) ⊂ Z := ⟨inter_subset_left, fun h => by
      have := mem_inter.1 (h (hYZ hy)); exact (mem_sdiff.1 this.2).2 hy⟩
    exact absurd (card_lt_card this) (not_lt.2 h4)

/-- A family of disjoint nonempty pieces has at most `c X` members. -/
theorem card_le_c {X : Finset V} {F : Finset (Finset V)} (hF : ∀ W ∈ F, Sp R X W ∧ W.Nonempty)
    (hd : ∀ W ∈ F, ∀ W' ∈ F, W ≠ W' → Disjoint W W') : F.card ≤ c R X := by
  have hc : ∀ W ∈ F, ∃ Z, IsAt R X Z ∧ Z ⊆ W := fun W hW => exists_at (hF W hW).1 (hF W hW).2
  choose! f hf1 hf2 using hc
  refine card_le_card_of_injOn f (fun W hW => mem_C.2 (hf1 W hW)) ?_
  intro W hW W' hW' h
  by_contra hne
  obtain ⟨z, hz⟩ := (hf1 W hW).1
  have hz' : z ∈ f W' := h ▸ hz
  exact disjoint_left.1 (hd W hW W' hW' hne) (hf2 W hW hz) (hf2 W' hW' hz')

theorem c_pos {X : Finset V} (hX : SS R X) (h0 : X.Nonempty) : 1 ≤ c R X := by
  obtain ⟨Z, hZ, -⟩ := exists_at (Sp_self hX) h0
  exact card_pos.2 ⟨Z, mem_C.2 hZ⟩

theorem c_empty : c R (∅ : Finset V) = 0 := by
  rw [c, card_eq_zero, eq_empty_iff_forall_notMem]
  intro Z hZ
  obtain ⟨z, hz⟩ := (mem_C.1 hZ).1
  exact notMem_empty _ ((mem_C.1 hZ).2.1.1 hz)

/-- Proposition 6.7 for two parts. -/
theorem C_union {X Y : Finset V} (hX : SS R X) (hY : SS R Y) (hXY : Disjoint X Y) :
    C R (X ∪ Y) = C R X ∪ C R Y := by
  have up : ∀ {X Y Z : Finset V}, SS R Y → Disjoint X Y → Sp R X Z → Sp R (X ∪ Y) Z := by
    intro X Y Z hY hXY hZ
    refine ⟨hZ.1.trans subset_union_left, hZ.2.1, ?_⟩
    have : (X ∪ Y) \ Z = (X \ Z) ∪ Y := by
      ext v; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h
      · rintro (⟨h, h'⟩ | h)
        · exact ⟨Or.inl h, h'⟩
        · exact ⟨Or.inr h, fun hz => disjoint_left.1 hXY (hZ.1 hz) h⟩
    rw [this]; exact hZ.2.2.union hY
  have down : ∀ {X Y Z : Finset V}, Z ⊆ X → Sp R (X ∪ Y) Z → SS R X → Sp R X Z := by
    intro X Y Z hZX hZ hX
    refine ⟨hZX, hZ.2.1, ?_⟩
    have : X \ Z = X ∩ ((X ∪ Y) \ Z) := by
      ext v; simp only [mem_sdiff, mem_inter, mem_union]; tauto
    rw [this]; exact hX.inter hZ.2.2
  have atUp : ∀ {X Y Z : Finset V}, SS R X → SS R Y → Disjoint X Y → IsAt R X Z → IsAt R (X ∪ Y) Z := by
    intro X Y Z hX hY hXY hZ
    refine ⟨hZ.1, up hY hXY hZ.2.1, fun Z' h0 hZ' hsub => hZ.2.2 Z' h0 ?_ hsub⟩
    exact down (hsub.trans hZ.2.1.1) hZ' hX
  have atDown : ∀ {X Y Z : Finset V}, SS R X → SS R Y → Disjoint X Y → IsAt R (X ∪ Y) Z → Z ⊆ X →
      IsAt R X Z := by
    intro X Y Z hX hY hXY hZ hZX
    refine ⟨hZ.1, down hZX hZ.2.1 hX, fun Z' h0 hZ' hsub => hZ.2.2 Z' h0 (up hY hXY hZ') hsub⟩
  ext Z
  simp only [mem_union, mem_C]
  constructor
  · intro hZ
    have hXs : Sp R (X ∪ Y) X := up hY hXY (Sp_self hX)
    rcases hZ.sub_or_disj hXs with h | h
    · exact Or.inl (atDown hX hY hXY hZ h)
    · right
      have hZY : Z ⊆ Y := fun z hz => by
        rcases mem_union.1 (hZ.2.1.1 hz) with h' | h'
        · exact absurd h' (disjoint_left.1 h hz)
        · exact h'
      rw [union_comm] at hZ
      exact atDown hY hX hXY.symm hZ hZY
  · rintro (h | h)
    · exact atUp hX hY hXY h
    · rw [union_comm]; exact atUp hY hX hXY.symm h

theorem c_union {X Y : Finset V} (hX : SS R X) (hY : SS R Y) (hXY : Disjoint X Y) :
    c R (X ∪ Y) = c R X + c R Y := by
  rw [c, C_union hX hY hXY, card_union_of_disjoint]
  · rfl
  · rw [disjoint_left]
    intro Z h1 h2
    obtain ⟨z, hz⟩ := (mem_C.1 h1).1
    exact disjoint_left.1 hXY ((mem_C.1 h1).2.1.1 hz) ((mem_C.1 h2).2.1.1 hz)

/-- The key step of supermodularity. -/
theorem c_add_one {Y Z : Finset V} (hY : SS R Y) (hZ : SS R Z) (h0 : Z.Nonempty) :
    c R Y + 1 ≤ c R (Y ∩ Z) + c R (Y ∪ Z) := by
  let F1 := (C R Y).filter fun W => Disjoint W Z
  let F2 := (C R Y).filter fun W => ¬ Disjoint W Z
  have hsplit : c R Y = F1.card + F2.card := (card_filter_add_card_filter_not _).symm
  have mem1 : ∀ W ∈ F1, IsAt R Y W ∧ Disjoint W Z := fun W hW =>
    ⟨mem_C.1 (mem_filter.1 hW).1, (mem_filter.1 hW).2⟩
  have mem2 : ∀ W ∈ F2, IsAt R Y W ∧ ¬ Disjoint W Z := fun W hW =>
    ⟨mem_C.1 (mem_filter.1 hW).1, (mem_filter.1 hW).2⟩
  -- the constituents of `Y` that meet `Z` give disjoint pieces of `Y ∩ Z`
  have h2 : F2.card ≤ c R (Y ∩ Z) := by
    have inj : Set.InjOn (fun W => W ∩ Z) F2 := by
      intro W hW W' hW' h
      simp only at h
      refine (mem2 W hW).1.eq_of_meet (mem2 W' hW').1 fun hd => ?_
      obtain ⟨z, hz⟩ := not_disjoint_iff_nonempty_inter.1 (mem2 W hW).2
      have hz' : z ∈ W' ∩ Z := h ▸ hz
      exact disjoint_left.1 hd (mem_inter.1 hz).1 (mem_inter.1 hz').1
    rw [← card_image_of_injOn inj]
    refine card_le_c (fun W hW => ?_) ?_
    · obtain ⟨W0, hW0, rfl⟩ := mem_image.1 hW
      obtain ⟨hWa, hWZ⟩ := mem2 W0 hW0
      refine ⟨⟨inter_subset_inter hWa.2.1.1 Subset.rfl, hWa.2.1.2.1.inter hZ, ?_⟩,
        not_disjoint_iff_nonempty_inter.1 hWZ⟩
      have : (Y ∩ Z) \ (W0 ∩ Z) = (Y \ W0) ∩ Z := by
        ext v; simp only [mem_sdiff, mem_inter]; tauto
      rw [this]; exact hWa.2.1.2.2.inter hZ
    · intro W hW W' hW' hne
      obtain ⟨W0, hW0, rfl⟩ := mem_image.1 hW
      obtain ⟨W1, hW1, rfl⟩ := mem_image.1 hW'
      have : W0 ≠ W1 := fun h => hne (h ▸ rfl)
      exact disjoint_of_subset_left inter_subset_left
        (disjoint_of_subset_right inter_subset_left ((mem2 W0 hW0).1.disj (mem2 W1 hW1).1 this))
  -- the constituents of `Y` that avoid `Z`, plus at least one more
  have h1 : F1.card + 1 ≤ c R (Y ∪ Z) := by
    let U := F1.biUnion id
    have hU : Sp R Y U := Sp.biUnion (fun W hW => (mem1 W hW).1.2.1) hY
    have hUZ : Disjoint U Z := by
      rw [disjoint_left]
      intro v hv hvZ
      obtain ⟨W, hW, hvW⟩ := mem_biUnion.1 hv
      exact disjoint_left.1 (mem1 W hW).2 hvW hvZ
    have hrest : (Y ∪ Z) \ U = (Y \ U) ∪ Z := by
      ext v; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h
      · rintro (⟨h, h'⟩ | h)
        · exact ⟨Or.inl h, h'⟩
        · exact ⟨Or.inr h, fun hu => disjoint_left.1 hUZ hu h⟩
    have hsplitU : Y ∪ Z = U ∪ ((Y ∪ Z) \ U) := by
      rw [union_sdiff_of_subset (hU.1.trans subset_union_left)]
    have e := c_union hU.2.1 (hrest ▸ hU.2.2.union hZ : SS R ((Y ∪ Z) \ U)) disjoint_sdiff
    rw [← hsplitU] at e
    have hpos : 1 ≤ c R ((Y ∪ Z) \ U) := by
      refine c_pos (hrest ▸ hU.2.2.union hZ) ?_
      obtain ⟨z, hz⟩ := h0
      exact ⟨z, hrest ▸ mem_union_right _ hz⟩
    have hF1 : F1.card ≤ c R U := by
      refine card_le_c (fun W hW => ⟨⟨?_, (mem1 W hW).1.2.1.2.1, ?_⟩, (mem1 W hW).1.1⟩) ?_
      · exact subset_biUnion_of_mem id hW
      · have : U \ W = U ∩ (Y \ W) := by
          ext v; simp only [mem_sdiff, mem_inter]
          constructor
          · rintro ⟨h, h'⟩; exact ⟨h, hU.1 h, h'⟩
          · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
        rw [this]; exact hU.2.1.inter (mem1 W hW).1.2.1.2.2
      · intro W hW W' hW' hne
        exact (mem1 W hW).1.disj (mem1 W' hW').1 hne
    omega
  omega

/-- Proposition 6.8: the number of constituents is supermodular on sourcesets. -/
theorem c_supermod : ∀ (m : ℕ) (X Y : Finset V), Y.card ≤ m → SS R X → SS R Y →
    c R X + c R Y ≤ c R (X ∩ Y) + c R (X ∪ Y) := by
  intro m
  induction m with
  | zero =>
    intro X Y hm _ _
    rw [card_eq_zero.1 (Nat.le_zero.1 hm)]
    simp [c_empty]
  | succ m ih =>
    intro X Y hm hX hY
    rcases Y.eq_empty_or_nonempty with h | h
    · subst h; simp [c_empty]
    obtain ⟨Z, hZ, -⟩ := exists_at (Sp_self hY) h
    let Y' := Y \ Z
    have hY' : SS R Y' := hZ.2.1.2.2
    have hZs : SS R Z := hZ.2.1.2.1
    have hcard : Y'.card ≤ m := by
      have : Y' ⊂ Y := ⟨sdiff_subset, fun hh => by
        obtain ⟨z, hz⟩ := hZ.1
        exact (mem_sdiff.1 (hh (hZ.2.1.1 hz))).2 hz⟩
      have := card_lt_card this
      omega
    have IH := ih X Y' hcard hX hY'
    have hYsplit : Y = Y' ∪ Z := by rw [sdiff_union_of_subset hZ.2.1.1]
    have hd : Disjoint Y' Z := sdiff_disjoint
    -- `c Z ≤ 1`
    have hcZ : c R Z ≤ 1 := by
      refine card_le_one.2 fun A hA B hB => ?_
      have key : ∀ W, IsAt R Z W → W = Z := by
        intro W hW
        refine hZ.2.2 W hW.1 ⟨hW.2.1.1.trans hZ.2.1.1, hW.2.1.2.1, ?_⟩ hW.2.1.1
        have : Y \ W = (Y \ Z) ∪ (Z \ W) := by
          ext v; simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases h3 : v ∈ Z
            · exact Or.inr ⟨h3, h2⟩
            · exact Or.inl ⟨h1, h3⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, fun h => h2 (hW.2.1.1 h)⟩
            · exact ⟨hZ.2.1.1 h1, h2⟩
        rw [this]; exact hY'.union hW.2.1.2.2
      rw [key A (mem_C.1 hA), key B (mem_C.1 hB)]
    have e1 : c R Y = c R Y' + c R Z := by rw [hYsplit]; exact c_union hY' hZs hd
    have e2 : c R (X ∩ Y) = c R (X ∩ Y') + c R (X ∩ Z) := by
      have : X ∩ Y = (X ∩ Y') ∪ (X ∩ Z) := by rw [hYsplit, inter_union_distrib_left]
      rw [this]
      exact c_union (hX.inter hY') (hX.inter hZs)
        (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd))
    have step := c_add_one (hX.union hY') hZs hZ.1
    have e3 : (X ∪ Y') ∩ Z = X ∩ Z := by
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hd, union_empty]
    have e4 : (X ∪ Y') ∪ Z = X ∪ Y := by rw [union_assoc, ← hYsplit]
    rw [e3, e4] at step
    omega

/-- Proposition 6.9 for any arc set consistent with `R`: the cuts of the constituents fit in the
cut of `X`. -/
theorem sum_cr_le {p n : ι → V} {X : Finset V} (hX : SS R X) {B : Finset ι}
    (hB : ∀ a ∈ B, R (p a) (n a)) : ∑ Z ∈ C R X, cr p n Z B ≤ cr p n X B := by
  simp only [cr]
  rw [← card_biUnion]
  · refine card_le_card fun a ha => ?_
    obtain ⟨Z, hZ, ha⟩ := mem_biUnion.1 ha
    obtain ⟨haB, hp, hn⟩ := mem_out.1 ha
    have hZ' := (mem_C.1 hZ).2.1
    refine mem_out.2 ⟨haB, hZ'.1 hp, fun hnX => ?_⟩
    exact (mem_sdiff.1 (hZ'.2.2 _ _ (hB a haB) (mem_sdiff.2 ⟨hnX, hn⟩))).2 hp
  · intro Z hZ W hW hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro a h1 h2
    exact disjoint_left.1 ((mem_C.1 hZ).disj (mem_C.1 hW) hne) (mem_out.1 h1).2.1 (mem_out.1 h2).2.1

end Atoms

/- ### Ports, shades and feasibility (Sections 6.1.1 to 6.1.5) -/

section Defs

variable (R : V → V → Prop) (p n : ι → V) (A : Finset ι)

/-- An n-port: an n-set whose arcs of `A_N` all lie in `A_P`. -/
def NPort (Y : Finset V) : Prop := PS (tr R) Y ∧ out n p Y (AP (tr R) n p A) ⊆ AP R p n A

/-- A minimal nonempty n-port. -/
def MinNPort (Y : Finset V) : Prop :=
  NPort R p n A Y ∧ Y.Nonempty ∧ ∀ Y', NPort R p n A Y' → Y'.Nonempty → Y' ⊆ Y → Y' = Y

/-- The n-port `Y` is shaded by the p-set `X`. -/
def Shd (Y X : Finset V) : Prop := out n p Y (AP (tr R) n p A) ⊆ out p n X A

/-- `H_J(X)`: the minimal nonempty n-ports shaded by `X` that `J_N` does not cover. -/
def H (J : Finset ι) (X : Finset V) : Finset (Finset V) :=
  univ.filter fun Y => MinNPort R p n A Y ∧ Shd R p n A Y X ∧ out n p Y (AP (tr R) n p J) = ∅

/-- `B_P` is a `k`-join of p-cuts. -/
def KJ (k : ℕ) (B : Finset ι) : Prop := ∀ X, PS R X → X.Nonempty → k ≤ cr p n X (AP R p n B)

/-- `J_P` is a join of p-cuts. -/
def PJoin (J : Finset ι) : Prop := ∀ X, PS R X → X.Nonempty → (out p n X (AP R p n J)).Nonempty

/-- p-feasibility, condition (8). -/
def PFeas (k : ℕ) (J : Finset ι) : Prop :=
  ∀ X, PS R X → (H R p n A J X).card + (k - 1) * c R X ≤ cr p n X (AP R p n (A \ J))

/-- A marginal p-set. -/
def Marg (k : ℕ) (J : Finset ι) (X : Finset V) : Prop :=
  PS R X ∧ cr p n X (AP R p n (A \ J)) = (H R p n A J X).card + (k - 1) * c R X

/-- A p-safe arc. -/
def PSafe (k : ℕ) (J : Finset ι) (a : ι) : Prop :=
  a ∈ A \ J ∧ ∀ X, Marg R p n A k J X → a ∈ out p n X (AP R p n A) →
    ∃ Y ∈ H R p n A J X, a ∈ out n p Y (AP (tr R) n p A)

/-- p-centrality: no arc of `J` has both ends in a `J_P`-uncovered p-set. -/
def PCent (J : Finset ι) : Prop :=
  ∀ X, PS R X → out p n X (AP R p n J) = ∅ → ∀ a ∈ J, ¬ (p a ∈ X ∧ n a ∈ X)

end Defs

section Ports

variable {R : V → V → Prop} {p n : ι → V} {A J : Finset ι} {k : ℕ}

theorem mem_H {X Y : Finset V} : Y ∈ H R p n A J X ↔
    MinNPort R p n A Y ∧ Shd R p n A Y X ∧ out n p Y (AP (tr R) n p J) = ∅ := by
  simp [H]

theorem out_empty_set {B : Finset ι} : out p n (∅ : Finset V) B = ∅ := by
  simp [out]

theorem out_union_sub {X Y : Finset V} {B : Finset ι} :
    out p n (X ∪ Y) B ⊆ out p n X B ∪ out p n Y B := by
  intro a ha
  obtain ⟨h1, h2, h3⟩ := mem_out.1 ha
  rcases mem_union.1 h2 with h | h
  · exact mem_union_left _ (mem_out.2 ⟨h1, h, fun h' => h3 (mem_union_left _ h')⟩)
  · exact mem_union_right _ (mem_out.2 ⟨h1, h, fun h' => h3 (mem_union_right _ h')⟩)

/-- An arc of `A` leaving a `J_P`-uncovered set is not in `J`. -/
theorem mem_sdiff_of_unc {O : Finset V} (hOJ : out p n O (AP R p n J) = ∅) {a : ι}
    (ha : a ∈ out p n O (AP R p n A)) : a ∈ A \ J := by
  obtain ⟨h1, h2, h3⟩ := mem_out.1 ha
  obtain ⟨h4, h5, h6⟩ := mem_out.1 h1
  refine mem_sdiff.2 ⟨h4, fun haJ => ?_⟩
  have : a ∈ out p n O (AP R p n J) := mem_out.2 ⟨mem_out.2 ⟨haJ, h5, h6⟩, h2, h3⟩
  rw [hOJ] at this; exact notMem_empty _ this

/-- Cuts of disjoint sourcesets add up. -/
theorem cr_union_disj {X Y : Finset V} (hX : SS R X) (hY : SS R Y) (hXY : Disjoint X Y)
    {B : Finset ι} (hB : ∀ a ∈ B, R (p a) (n a)) : cr p n (X ∪ Y) B = cr p n X B + cr p n Y B := by
  have e : out p n (X ∪ Y) B = out p n X B ∪ out p n Y B := by
    refine Subset.antisymm out_union_sub (union_subset (fun a ha => ?_) (fun a ha => ?_))
    · obtain ⟨h1, h2, h3⟩ := mem_out.1 ha
      refine mem_out.2 ⟨h1, mem_union_left _ h2, fun h => ?_⟩
      rcases mem_union.1 h with h | h
      · exact h3 h
      · exact disjoint_left.1 hXY h2 (hY _ _ (hB a h1) h)
    · obtain ⟨h1, h2, h3⟩ := mem_out.1 ha
      refine mem_out.2 ⟨h1, mem_union_right _ h2, fun h => ?_⟩
      rcases mem_union.1 h with h | h
      · exact disjoint_left.1 hXY (hX _ _ (hB a h1) h) h2
      · exact h3 h
  rw [cr, e, card_union_of_disjoint, cr, cr]
  rw [disjoint_left]; intro a h1 h2
  exact disjoint_left.1 hXY (mem_out.1 h1).2.1 (mem_out.1 h2).2.1

/-- Proposition 6.2. -/
theorem MinNPort.disj {Y Y' : Finset V} (h : MinNPort R p n A Y) (h' : MinNPort R p n A Y')
    (hne : Y ≠ Y') : Disjoint Y Y' := by
  by_contra hd
  have hI : NPort R p n A (Y ∩ Y') := by
    refine ⟨h.1.1.inter h'.1.1, fun a ha => ?_⟩
    obtain ⟨haA, hn, hp⟩ := mem_out.1 ha
    by_cases hY : p a ∈ Y
    · have : p a ∉ Y' := fun h2 => hp (mem_inter.2 ⟨hY, h2⟩)
      exact h'.1.2 (mem_out.2 ⟨haA, (mem_inter.1 hn).2, this⟩)
    · exact h.1.2 (mem_out.2 ⟨haA, (mem_inter.1 hn).1, hY⟩)
  have h0 : (Y ∩ Y').Nonempty := not_disjoint_iff_nonempty_inter.1 hd
  have e1 := h.2.2 _ hI h0 inter_subset_left
  have e2 := h'.2.2 _ hI h0 inter_subset_right
  exact hne (e1.symm.trans e2)

/-- Proposition 6.3. -/
theorem Shd.mono {Y X X' : Finset V} (h : Shd R p n A Y X) (hX' : PS R X') (hXX' : X ⊆ X') :
    Shd R p n A Y X' := by
  intro a ha
  obtain ⟨haN, -, -⟩ := mem_out.1 ha
  obtain ⟨haA, hp, -⟩ := mem_out.1 (h ha)
  obtain ⟨-, hnN, -⟩ := mem_out.1 haN
  exact mem_out.2 ⟨haA, hXX' hp, fun hn' => disjoint_left.1 hX'.2 hn' hnN⟩

/-- Corollary 6.5. -/
theorem H_mono {X X' : Finset V} (hXX' : X ⊆ X') (hX' : PS R X') : H R p n A J X ⊆ H R p n A J X' := by
  intro Y hY
  obtain ⟨h1, h2, h3⟩ := mem_H.1 hY
  exact mem_H.2 ⟨h1, h2.mono hX' hXX', h3⟩

theorem H_anti {J' : Finset ι} {X : Finset V} (hJ : J ⊆ J') : H R p n A J' X ⊆ H R p n A J X := by
  intro Y hY
  obtain ⟨h1, h2, h3⟩ := mem_H.1 hY
  refine mem_H.2 ⟨h1, h2, subset_empty.1 ?_⟩
  rw [← h3]; exact out_mono (out_mono hJ)

theorem H_inter {X X' : Finset V} : H R p n A J X ∩ H R p n A J X' ⊆ H R p n A J (X ∩ X') := by
  intro Y hY
  obtain ⟨h1, h2, h3⟩ := mem_H.1 (mem_inter.1 hY).1
  obtain ⟨-, h2', -⟩ := mem_H.1 (mem_inter.1 hY).2
  refine mem_H.2 ⟨h1, fun a ha => ?_, h3⟩
  obtain ⟨haA, hp, hn⟩ := mem_out.1 (h2 ha)
  obtain ⟨-, hp', -⟩ := mem_out.1 (h2' ha)
  exact mem_out.2 ⟨haA, mem_inter.2 ⟨hp, hp'⟩, fun h => hn (mem_inter.1 h).1⟩

/-- Proposition 6.9. -/
theorem mul_c_le (hk : KJ R p n k A) (hA : ∀ a ∈ A, R (p a) (n a)) {X : Finset V} (hX : PS R X) :
    k * c R X ≤ cr p n X (AP R p n A) := by
  have h1 := sum_cr_le (p := p) (n := n) hX.1 (B := AP R p n A) (fun a ha => hA a (out_subset ha))
  have h2 : (C R X).card • k ≤ ∑ Z ∈ C R X, cr p n Z (AP R p n A) := by
    refine card_nsmul_le_sum _ _ _ fun Z hZ => ?_
    have hZ' := mem_C.1 hZ
    exact hk Z (hX.mono hZ'.2.1.2.1 hZ'.2.1.1) hZ'.1
  rw [smul_eq_mul] at h2
  rw [c, mul_comm]; omega

/-- Proposition 6.11: the empty set is p-feasible. -/
theorem feas_empty (hkP : KJ R p n k A) (hkN : KJ (tr R) n p k A) (hA : ∀ a ∈ A, R (p a) (n a))
    (hk : 1 ≤ k) : PFeas R p n A k ∅ := by
  intro X hX
  rw [sdiff_empty]
  have h1 := mul_c_le hkP hA hX
  have h2 : k * (H R p n A ∅ X).card ≤ cr p n X (AP R p n A) := by
    have hsum : ∑ Y ∈ H R p n A ∅ X, cr n p Y (AP (tr R) n p A) ≤ cr p n X (AP R p n A) := by
      simp only [cr]
      rw [← card_biUnion]
      · refine card_le_card fun a ha => ?_
        obtain ⟨Y, hY, ha⟩ := mem_biUnion.1 ha
        obtain ⟨hmin, hsh, -⟩ := mem_H.1 hY
        obtain ⟨-, hp, hn⟩ := mem_out.1 (hsh ha)
        exact mem_out.2 ⟨hmin.1.2 ha, hp, hn⟩
      · intro Y hY Y' hY' hne
        simp only [Function.onFun]
        rw [disjoint_left]
        intro a h1 h2
        exact disjoint_left.1 ((mem_H.1 hY).1.disj (mem_H.1 hY').1 hne) (mem_out.1 h1).2.1
          (mem_out.1 h2).2.1
    have := card_nsmul_le_sum (H R p n A ∅ X) (fun Y => cr n p Y (AP (tr R) n p A)) k fun Y hY =>
      hkN Y (mem_H.1 hY).1.1.1 (mem_H.1 hY).1.2.1
    rw [smul_eq_mul] at this
    rw [mul_comm]; omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h3 : (m + 1) * ((H R p n A ∅ X).card + m * c R X) ≤ (m + 1) * cr p n X (AP R p n A) := by
    have := Nat.mul_le_mul_left m h1
    nlinarith
  exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos m)

/-- Proposition 6.10. -/
theorem marg_inter_union (hf : PFeas R p n A k J) {X Y : Finset V} (hX : Marg R p n A k J X)
    (hY : Marg R p n A k J Y) : Marg R p n A k J (X ∩ Y) ∧ Marg R p n A k J (X ∪ Y) ∧
      H R p n A J (X ∪ Y) = H R p n A J X ∪ H R p n A J Y := by
  have hI := hX.1.inter hY.1
  have hU := hX.1.union hY.1
  have s1 := cr_submod (p := p) (n := n) X Y (AP R p n (A \ J))
  have f1 := hf _ hI
  have f2 := hf _ hU
  have hc := Nat.mul_le_mul_left (k - 1) (c_supermod _ X Y le_rfl hX.1.1 hY.1.1)
  rw [mul_add, mul_add] at hc
  have hsubI : H R p n A J X ∩ H R p n A J Y ⊆ H R p n A J (X ∩ Y) := H_inter
  have hsubU : H R p n A J X ∪ H R p n A J Y ⊆ H R p n A J (X ∪ Y) :=
    union_subset (H_mono subset_union_left hU) (H_mono subset_union_right hU)
  have e := card_union_add_card_inter (H R p n A J X) (H R p n A J Y)
  have c1 := card_le_card hsubI
  have c2 := card_le_card hsubU
  have m1 := hX.2
  have m2 := hY.2
  refine ⟨⟨hI, by omega⟩, ⟨hU, by omega⟩, (eq_of_subset_of_card_le hsubU (by omega)).symm⟩

/-- Proposition 6.12. -/
theorem feas_insert (hf : PFeas R p n A k J) {a : ι} (hs : PSafe R p n A k J a) :
    PFeas R p n A k (insert a J) := by
  intro X hX
  have hJ := hf X hX
  have hsub : H R p n A (insert a J) X ⊆ H R p n A J X := H_anti (subset_insert a J)
  obtain ⟨haA, haJ⟩ := mem_sdiff.1 hs.1
  have he : A \ insert a J = (A \ J).erase a := by
    ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
  have hout : out p n X (AP R p n (A \ insert a J)) = (out p n X (AP R p n (A \ J))).erase a := by
    rw [he]; simp only [AP, out, filter_erase]
  have hc1 := card_le_card hsub
  by_cases hin : a ∈ out p n X (AP R p n (A \ J))
  · have hc : cr p n X (AP R p n (A \ insert a J)) + 1 = cr p n X (AP R p n (A \ J)) := by
      rw [cr, cr, hout, card_erase_add_one hin]
    by_cases hm : Marg R p n A k J X
    · obtain ⟨Y, hY, haY⟩ := hs.2 X hm (out_mono (out_mono sdiff_subset) hin)
      have hY' : Y ∉ H R p n A (insert a J) X := by
        intro h
        have h3 := (mem_H.1 h).2.2
        have : a ∈ out n p Y (AP (tr R) n p (insert a J)) := by
          obtain ⟨h1, h2, h3⟩ := mem_out.1 haY
          obtain ⟨-, h4, h5⟩ := mem_out.1 h1
          exact mem_out.2 ⟨mem_out.2 ⟨mem_insert_self _ _, h4, h5⟩, h2, h3⟩
        rw [h3] at this; exact notMem_empty _ this
      have hlt := card_lt_card ⟨hsub, fun h => hY' (h hY)⟩
      have := hm.2
      omega
    · have : (H R p n A J X).card + (k - 1) * c R X < cr p n X (AP R p n (A \ J)) :=
        lt_of_le_of_ne hJ fun h => hm ⟨hX, h.symm⟩
      omega
  · have : cr p n X (AP R p n (A \ insert a J)) = cr p n X (AP R p n (A \ J)) := by
      rw [cr, cr, hout, erase_eq_of_notMem hin]
    omega

/-- Proposition 6.13. -/
theorem safe_of_min (hf : PFeas R p n A k J) {O Xs Y : Finset V} {a : ι}
    (hXs : Marg R p n A k J Xs)
    (hmin : ∀ X, Marg R p n A k J X → (X ∩ O).Nonempty → Xs.card ≤ X.card)
    (hY : Y ∈ H R p n A J Xs) (ha : a ∈ out n p Y (AP (tr R) n p A)) (hpO : p a ∈ O)
    (hpX : p a ∈ Xs) : PSafe R p n A k J a := by
  obtain ⟨-, -, hunc⟩ := mem_H.1 hY
  obtain ⟨ha1, hna, hpa⟩ := mem_out.1 ha
  obtain ⟨haA, -, -⟩ := mem_out.1 ha1
  refine ⟨mem_sdiff.2 ⟨haA, fun haJ => ?_⟩, fun X hX haX => ⟨Y, ?_, ha⟩⟩
  · have : a ∈ out n p Y (AP (tr R) n p J) :=
      mem_out.2 ⟨mem_out.2 ⟨haJ, (mem_out.1 ha1).2⟩, hna, hpa⟩
    rw [hunc] at this; exact notMem_empty _ this
  · obtain ⟨hI, -, -⟩ := marg_inter_union hf hX hXs
    have hpXX : p a ∈ X := (mem_out.1 haX).2.1
    have hsub : Xs ⊆ X := by
      have h1 := hmin _ hI ⟨p a, mem_inter.2 ⟨mem_inter.2 ⟨hpXX, hpX⟩, hpO⟩⟩
      have h2 : X ∩ Xs = Xs := eq_of_subset_of_card_le inter_subset_right h1
      rw [← h2]; exact inter_subset_left
    exact H_mono hsub hX.1 hY

end Ports

/- ### Lemmas 6.3 and 6.4 -/

section Safe

variable {R : V → V → Prop} {p n : ι → V} {A J : Finset ι} {k : ℕ}

/-- The constituents of `X` that all meet `O` give at least as many constituents of `O ∩ X`. -/
theorem c_le_inter {X O : Finset V} (hX : SS R X) (hO : SS R O)
    (h : ∀ Z ∈ C R X, (Z ∩ O).Nonempty) : c R X ≤ c R (O ∩ X) := by
  have inj : Set.InjOn (fun Z => O ∩ Z) (C R X) := by
    intro Z hZ Z' hZ' e
    simp only at e
    refine (mem_C.1 hZ).eq_of_meet (mem_C.1 hZ') fun hd => ?_
    obtain ⟨z, hz⟩ := h Z hZ
    have hz' : z ∈ O ∩ Z' := e ▸ mem_inter.2 ⟨(mem_inter.1 hz).2, (mem_inter.1 hz).1⟩
    exact disjoint_left.1 hd (mem_inter.1 hz).1 (mem_inter.1 hz').2
  rw [c, ← card_image_of_injOn inj]
  refine card_le_c (fun W hW => ?_) ?_
  · obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hW
    have hZ' := mem_C.1 hZ
    refine ⟨⟨inter_subset_inter Subset.rfl hZ'.2.1.1, hO.inter hZ'.2.1.2.1, ?_⟩, ?_⟩
    · have : (O ∩ X) \ (O ∩ Z) = O ∩ (X \ Z) := by
        ext v; simp only [mem_sdiff, mem_inter]; tauto
      rw [this]; exact hO.inter hZ'.2.1.2.2
    · obtain ⟨z, hz⟩ := h Z hZ
      exact ⟨z, mem_inter.2 ⟨(mem_inter.1 hz).2, (mem_inter.1 hz).1⟩⟩
  · intro W hW W' hW' hne
    obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hW
    obtain ⟨Z', hZ', rfl⟩ := mem_image.1 hW'
    have : Z ≠ Z' := fun e => hne (e ▸ rfl)
    exact disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right ((mem_C.1 hZ).disj (mem_C.1 hZ') this))

/-- Lemma 6.3: the p-frontier of a nonempty `J_P`-uncovered p-set has an n-safe arc. -/
theorem lemma63 (hkP : KJ R p n k A) (hk : 1 ≤ k) (hJA : J ⊆ A)
    (hfN : PFeas (tr R) n p A k J) {O : Finset V} (hO : PS R O) (hO0 : O.Nonempty)
    (hOJ : out p n O (AP R p n J) = ∅) :
    ∃ a ∈ out p n O (AP R p n A), PSafe (tr R) n p A k J a := by
  have hk0 : 0 < k := by omega
  by_cases hport : out p n O (AP R p n A) ⊆ AP (tr R) n p A
  · -- `O` is a p-port: take a minimal nonempty p-port inside it
    let F := univ.filter fun X : Finset V => NPort (tr R) n p A X ∧ X.Nonempty ∧ X ⊆ O
    obtain ⟨Hm, hHm, hmin⟩ := exists_min_image F card
      ⟨O, mem_filter.2 ⟨mem_univ _, ⟨hO, hport⟩, hO0, Subset.rfl⟩⟩
    obtain ⟨-, hHport, hH0, hHO⟩ := mem_filter.1 hHm
    have hHmin : MinNPort (tr R) n p A Hm := ⟨hHport, hH0, fun X hX hX0 hXH =>
      eq_of_subset_of_card_le hXH (hmin X (mem_filter.2 ⟨mem_univ _, hX, hX0, hXH.trans hHO⟩))⟩
    have h14 : out p n Hm (AP R p n A) ⊆ out p n O (AP R p n A) := by
      intro a ha
      have hN : a ∈ AP (tr R) n p A := hHport.2 ha
      obtain ⟨h1, h2, -⟩ := mem_out.1 ha
      obtain ⟨-, h4, -⟩ := mem_out.1 hN
      exact mem_out.2 ⟨h1, hHO h2, fun h => disjoint_left.1 hO.2 h h4⟩
    have hHJ : out p n Hm (AP R p n J) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha
      obtain ⟨h1, h2, h3⟩ := mem_out.1 ha
      have h5 := h14 (mem_out.2 ⟨out_mono hJA h1, h2, h3⟩)
      have : a ∈ out p n O (AP R p n J) := mem_out.2 ⟨h1, (mem_out.1 h5).2⟩
      rw [hOJ] at this; exact notMem_empty _ this
    have hHout : (out p n Hm (AP R p n A)).Nonempty :=
      card_pos.1 (lt_of_lt_of_le hk0 (hkP Hm hHport.1 hH0))
    -- the marginal n-sets that do not shade `Hm`
    let G := univ.filter fun Y : Finset V => Marg (tr R) n p A k J Y ∧ ¬ Shd (tr R) n p A Hm Y
    have hG : (∅ : Finset V) ∈ G := by
      refine mem_filter.2 ⟨mem_univ _, ⟨PS_empty, ?_⟩, fun h => ?_⟩
      · have hH : H (tr R) n p A J ∅ = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro X hX
          obtain ⟨hXm, hXs, -⟩ := mem_H.1 hX
          obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le hk0 (hkP X hXm.1.1 hXm.2.1))
          have := hXs ha
          rw [out_empty_set] at this; exact notMem_empty _ this
        rw [hH, c_empty, cr, out_empty_set]; simp
      · obtain ⟨a, ha⟩ := hHout
        have := h ha
        rw [out_empty_set] at this; exact notMem_empty _ this
    obtain ⟨Ys, hYs, hmax⟩ := exists_max_image G card ⟨∅, hG⟩
    obtain ⟨-, hYm, hYsh⟩ := mem_filter.1 hYs
    obtain ⟨a, ha, haY⟩ := not_subset.1 hYsh
    refine ⟨a, h14 ha, mem_sdiff_of_unc hOJ (h14 ha), fun Y hY haY' => ⟨Hm, ?_, ha⟩⟩
    obtain ⟨-, -, hHU⟩ := marg_inter_union hfN hY hYm
    have haA : a ∈ A := (mem_out.1 (mem_out.1 ha).1).1
    have hpP : p a ∈ Ps R := (mem_out.1 (mem_out.1 ha).1).2.1
    have hpYs : p a ∉ Ys := fun h => disjoint_left.1 hYm.1.2 h hpP
    have hnYs : n a ∉ Ys := fun h => haY (mem_out.2 ⟨haA, h, hpYs⟩)
    have hnY : n a ∈ Y := (mem_out.1 haY').2.1
    have hlt : Ys.card < (Y ∪ Ys).card :=
      card_lt_card ⟨subset_union_right, fun h => hnYs (h (mem_union_left _ hnY))⟩
    have hsh : Shd (tr R) n p A Hm (Y ∪ Ys) := by
      by_contra hsh
      have := hmax (Y ∪ Ys) (mem_filter.2 ⟨mem_univ _,
        (marg_inter_union hfN hY hYm).2.1, hsh⟩)
      omega
    have hmem : Hm ∈ H (tr R) n p A J (Y ∪ Ys) := mem_H.2 ⟨hHmin, hsh, hHJ⟩
    rw [hHU] at hmem
    rcases mem_union.1 hmem with h | h
    · exact h
    · exact absurd (mem_H.1 h).2.1 hYsh
  · obtain ⟨a, ha, haN⟩ := not_subset.1 hport
    refine ⟨a, ha, mem_sdiff_of_unc hOJ ha, fun Y _ haY => ?_⟩
    exact absurd (mem_out.1 haY).1 haN

/-- Lemma 6.4. -/
theorem lemma64 (hA : ∀ a ∈ A, R (p a) (n a)) (hk : 1 ≤ k) (hkP : KJ R p n k A)
    (hf : PFeas R p n A k J) (hcent : PCent R p n J)
    {O Xs : Finset V} (hO : PS R O) (hOJ : out p n O (AP R p n J) = ∅)
    (hXs : Marg R p n A k J Xs) (hXO : (Xs ∩ O).Nonempty)
    (hmin : ∀ X, Marg R p n A k J X → (X ∩ O).Nonempty → Xs.card ≤ X.card)
    (hno : ∀ a ∈ out p n O (AP R p n A), ¬ (p a ∈ Xs ∧ n a ∈ Xs)) :
    ∃ a, ∃ Y ∈ H R p n A J Xs, a ∈ out n p Y (AP (tr R) n p A) ∧ p a ∈ O ∧ p a ∈ Xs ∧
      PSafe R p n A k J a := by
  -- the constituents of `Xs` that meet `O`, and the rest
  let F := (C R Xs).filter fun Z => (Z ∩ O).Nonempty
  have hF : ∀ Z ∈ F, IsAt R Xs Z ∧ (Z ∩ O).Nonempty := fun Z hZ =>
    ⟨mem_C.1 (mem_filter.1 hZ).1, (mem_filter.1 hZ).2⟩
  let X1 := F.biUnion id
  have hX1sp : Sp R Xs X1 := Sp.biUnion (fun Z hZ => (hF Z hZ).1.2.1) hXs.1.1
  let X2 := Xs \ X1
  have hX1 : PS R X1 := hXs.1.mono hX1sp.2.1 hX1sp.1
  have hX2 : PS R X2 := hXs.1.mono hX1sp.2.2 sdiff_subset
  have hd12 : Disjoint X1 X2 := disjoint_sdiff
  have hsplit : Xs = X1 ∪ X2 := (union_sdiff_of_subset hX1sp.1).symm
  have hOX1 : O ∩ X1 = O ∩ Xs := by
    refine Subset.antisymm (inter_subset_inter Subset.rfl hX1sp.1) fun v hv => ?_
    obtain ⟨hvO, hvX⟩ := mem_inter.1 hv
    obtain ⟨Z, hZ, hvZ⟩ := exists_at_mem hXs.1.1 hvX
    have hZF : Z ∈ F := mem_filter.2 ⟨mem_C.2 hZ, ⟨v, mem_inter.2 ⟨hvZ, hvO⟩⟩⟩
    exact mem_inter.2 ⟨hvO, mem_biUnion.2 ⟨Z, hZF, hvZ⟩⟩
  have hcXs : c R Xs = c R X1 + c R X2 := by
    rw [hsplit]; exact c_union hX1.1 hX2.1 hd12
  have hC1 : ∀ Z ∈ C R X1, (Z ∩ O).Nonempty := by
    intro Z hZ
    have hZs : IsAt R Xs Z := by
      have : Z ∈ C R Xs := by rw [hsplit, C_union hX1.1 hX2.1 hd12]; exact mem_union_left _ hZ
      exact mem_C.1 this
    obtain ⟨z, hz⟩ := (mem_C.1 hZ).1
    obtain ⟨Z0, hZ0, hzZ0⟩ := mem_biUnion.1 ((mem_C.1 hZ).2.1.1 hz)
    have : Z = Z0 := hZs.eq_of_meet (hF Z0 hZ0).1 (not_disjoint_iff.2 ⟨z, hz, hzZ0⟩)
    rw [this]; exact (hF Z0 hZ0).2
  have h16 : c R X1 ≤ c R (O ∩ X1) := c_le_inter hX1.1 hO.1 hC1
  have hX10 : X1.Nonempty := by
    obtain ⟨v, hv⟩ := hXO
    have : v ∈ O ∩ X1 := hOX1 ▸ mem_inter.2 ⟨(mem_inter.1 hv).2, (mem_inter.1 hv).1⟩
    exact ⟨v, (mem_inter.1 this).2⟩
  -- the p-set `W`
  let W := (O ∩ X1) ∪ X2
  have hW : PS R W := (hO.inter hX1).union hX2
  have hdW : Disjoint (O ∩ X1) X2 := disjoint_of_subset_left inter_subset_right hd12
  have hcW : c R W = c R (O ∩ X1) + c R X2 := c_union (hO.1.inter hX1.1) hX2.1 hdW
  have hWXs : W ⊆ Xs := union_subset (inter_subset_right.trans hX1sp.1) sdiff_subset
  have h17 : c R Xs ≤ c R W := by omega
  -- (18)
  have h18 : ∀ {B : Finset ι}, B ⊆ A → out p n W (AP R p n B) ⊆ out p n Xs (AP R p n B) := by
    intro B hB a ha
    obtain ⟨h1, h2, h3⟩ := mem_out.1 ha
    refine mem_out.2 ⟨h1, hWXs h2, fun hn => ?_⟩
    rcases mem_union.1 h2 with h2 | h2
    · have hnO : n a ∉ O := fun hnO =>
        h3 (mem_union_left _ (hOX1 ▸ mem_inter.2 ⟨hnO, hn⟩))
      have hp : p a ∈ O := (mem_inter.1 h2).1
      have hpX : p a ∈ Xs := hX1sp.1 (mem_inter.1 h2).2
      have : a ∈ out p n O (AP R p n A) := mem_out.2 ⟨out_mono hB h1, hp, hnO⟩
      exact hno a this ⟨hpX, hn⟩
    · have hn1 : n a ∈ X1 := by
        by_contra h; exact h3 (mem_union_right _ (mem_sdiff.2 ⟨hn, h⟩))
      have := hX1.1 _ _ (hA a (hB (mem_out.1 h1).1)) hn1
      exact (mem_sdiff.1 h2).2 this
  -- step 3: `W` is marginal
  have mXs := hXs.2
  have fW := hf W hW
  have hcmul := Nat.mul_le_mul_left (k - 1) h17
  have hsub := h18 (sdiff_subset : A \ J ⊆ A)
  have hD := card_sdiff_add_card_eq_card hsub
  have hinj : (H R p n A J Xs \ H R p n A J W).card ≤
      (out p n Xs (AP R p n (A \ J)) \ out p n W (AP R p n (A \ J))).card := by
    have hex : ∀ Y ∈ H R p n A J Xs \ H R p n A J W,
        ∃ a ∈ out n p Y (AP (tr R) n p A), ¬ (p a ∈ W ∧ n a ∉ W) := by
      intro Y hY
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hY
      obtain ⟨hm, -, hu⟩ := mem_H.1 h1
      have : ¬ Shd R p n A Y W := fun hs' => h2 (mem_H.2 ⟨hm, hs', hu⟩)
      obtain ⟨a, ha, haW⟩ := not_subset.1 this
      exact ⟨a, ha, fun h => haW (mem_out.2 ⟨(mem_out.1 (mem_out.1 ha).1).1, h⟩)⟩
    rcases (H R p n A J Xs \ H R p n A J W).eq_empty_or_nonempty with hS | ⟨Y0, hY0⟩
    · rw [hS, card_empty]; exact Nat.zero_le _
    obtain ⟨a0, -⟩ := hex Y0 hY0
    haveI : Nonempty ι := ⟨a0⟩
    choose! g hg1 hg2 using hex
    refine card_le_card_of_injOn g (fun Y hY => ?_) (fun Y hY Y' hY' e => ?_)
    · obtain ⟨h1, -⟩ := mem_sdiff.1 hY
      obtain ⟨hm, hs, hu⟩ := mem_H.1 h1
      have ha := hg1 Y hY
      obtain ⟨haN, hn, hp⟩ := mem_out.1 ha
      obtain ⟨haA, -, -⟩ := mem_out.1 haN
      have haAP := hm.1.2 ha
      have haJ : g Y ∉ J := fun hJ => by
        have : g Y ∈ out n p Y (AP (tr R) n p J) :=
          mem_out.2 ⟨mem_out.2 ⟨hJ, (mem_out.1 haN).2⟩, hn, hp⟩
        rw [hu] at this; exact notMem_empty _ this
      obtain ⟨-, hpX, hnX⟩ := mem_out.1 (hs ha)
      refine mem_sdiff.2 ⟨mem_out.2 ⟨mem_out.2 ⟨mem_sdiff.2 ⟨haA, haJ⟩, (mem_out.1 haAP).2⟩,
        hpX, hnX⟩, fun hW' => ?_⟩
      exact hg2 Y hY ⟨(mem_out.1 hW').2.1, (mem_out.1 hW').2.2⟩
    · by_contra hne
      have h1 := (mem_H.1 (mem_sdiff.1 hY).1).1
      have h2 := (mem_H.1 (mem_sdiff.1 hY').1).1
      have hn' : n (g Y) ∈ Y' := by rw [e]; exact (mem_out.1 (hg1 Y' hY')).2.1
      exact disjoint_left.1 (h1.disj h2 hne) (mem_out.1 (hg1 Y hY)).2.1 hn'
  have hHle := card_le_card_sdiff_add_card (s := H R p n A J Xs) (t := H R p n A J W)
  have fWeq : cr p n W (AP R p n (A \ J)) = (H R p n A J W).card + (k - 1) * c R Xs := by
    simp only [cr] at fW mXs ⊢; omega
  -- step 4: `H_J(W)` has a member that `X2` does not shade
  have h24 : k * c R X1 ≤ cr p n (O ∩ X1) (AP R p n (A \ J)) := by
    have e : out p n (O ∩ X1) (AP R p n A) ⊆ out p n (O ∩ X1) (AP R p n (A \ J)) := by
      intro a ha
      obtain ⟨h1, h2, h3⟩ := mem_out.1 ha
      obtain ⟨h4, h5, h6⟩ := mem_out.1 h1
      refine mem_out.2 ⟨mem_out.2 ⟨mem_sdiff.2 ⟨h4, fun haJ => ?_⟩, h5, h6⟩, h2, h3⟩
      by_cases hnO : n a ∈ O
      · exact hcent O hO hOJ a haJ ⟨(mem_inter.1 h2).1, hnO⟩
      · have : a ∈ out p n O (AP R p n J) :=
          mem_out.2 ⟨mem_out.2 ⟨haJ, h5, h6⟩, (mem_inter.1 h2).1, hnO⟩
        rw [hOJ] at this; exact notMem_empty _ this
    have h1 := mul_c_le hkP hA (hO.inter hX1)
    have h2 := card_le_card e
    have h3 := Nat.mul_le_mul_left k h16
    simp only [cr] at h1 ⊢; omega
  have h25 : cr p n W (AP R p n (A \ J)) =
      cr p n (O ∩ X1) (AP R p n (A \ J)) + cr p n X2 (AP R p n (A \ J)) :=
    cr_union_disj (hO.1.inter hX1.1) hX2.1 hdW fun a ha =>
      hA a (mem_sdiff.1 (out_subset ha)).1
  have fX2 := hf X2 hX2
  have hcpos := c_pos hX1.1 hX10
  have hlt : (H R p n A J X2).card < (H R p n A J W).card := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at fWeq fX2 h24 ⊢
    rw [hcXs, mul_add] at fWeq
    rw [add_mul, one_mul] at h24
    omega
  obtain ⟨Y, hYW, hYX2⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hYm, hYsh, hYu⟩ := mem_H.1 hYW
  have : ¬ Shd R p n A Y X2 := fun h => hYX2 (mem_H.2 ⟨hYm, h, hYu⟩)
  obtain ⟨a, ha, haX2⟩ := not_subset.1 this
  -- step 5
  obtain ⟨haA, hpW, hnW⟩ := mem_out.1 (hYsh ha)
  have hnX2 : n a ∉ X2 := fun h => hnW (mem_union_right _ h)
  have hpX2 : p a ∉ X2 := fun h => haX2 (mem_out.2 ⟨haA, h, hnX2⟩)
  have hpO1 : p a ∈ O ∩ X1 := (mem_union.1 hpW).resolve_right hpX2
  have hpO : p a ∈ O := (mem_inter.1 hpO1).1
  have hpXs : p a ∈ Xs := hX1sp.1 (mem_inter.1 hpO1).2
  have hYXs : Y ∈ H R p n A J Xs := H_mono hWXs hXs.1 hYW
  exact ⟨a, Y, hYXs, ha, hpO, hpXs, safe_of_min hf hXs hmin hYXs ha hpO hpXs⟩

end Safe

/- ### Lemmas 6.2 and 6.1, Theorem 3 -/

section BiJoin

variable {R : V → V → Prop} {p n : ι → V} {A J : Finset ι} {k : ℕ}

variable (R p n) in
/-- The p-outback of `J`: the largest `J_P`-uncovered p-set. -/
def Ob (J : Finset ι) : Finset V :=
  (univ.filter fun X : Finset V => PS R X ∧ out p n X (AP R p n J) = ∅).biUnion id

theorem Ob_PS : PS R (Ob R p n J) := by
  refine ⟨SS.biUnion fun X hX => (mem_filter.1 hX).2.1.1, disjoint_left.2 fun v hv hvN => ?_⟩
  obtain ⟨X, hX, hvX⟩ := mem_biUnion.1 hv
  exact disjoint_left.1 (mem_filter.1 hX).2.1.2 hvX hvN

theorem Ob_max {X : Finset V} (hX : PS R X) (hXJ : out p n X (AP R p n J) = ∅) :
    X ⊆ Ob R p n J := fun v hv =>
  mem_biUnion.2 ⟨X, mem_filter.2 ⟨mem_univ _, hX, hXJ⟩, hv⟩

theorem Ob_unc : out p n (Ob R p n J) (AP R p n J) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨h1, h2, h3⟩ := mem_out.1 ha
  obtain ⟨X, hX, hpX⟩ := mem_biUnion.1 h2
  have hXJ := (mem_filter.1 hX).2.2
  have : a ∈ out p n X (AP R p n J) :=
    mem_out.2 ⟨h1, hpX, fun h => h3 (Ob_max (mem_filter.1 hX).2.1 hXJ h)⟩
  rw [hXJ] at this; exact notMem_empty _ this

/-- Proposition 6.1. -/
theorem cent_insert (hc : PCent R p n J) (hcN : PCent (tr R) n p J) {O : Finset V}
    (hOmax : ∀ X, PS R X → out p n X (AP R p n J) = ∅ → X ⊆ O) {a : ι}
    (ha : a ∈ out p n O (AP R p n A)) :
    PCent R p n (insert a J) ∧ PCent (tr R) n p (insert a J) := by
  obtain ⟨h1, -, hnO⟩ := mem_out.1 ha
  have hpP : p a ∈ Ps R := (mem_out.1 h1).2.1
  constructor
  · intro X hX hXJ b hb
    have hXJ' : out p n X (AP R p n J) = ∅ :=
      subset_empty.1 (hXJ ▸ out_mono (out_mono (subset_insert a J)))
    rcases mem_insert.1 hb with rfl | hb
    · exact fun h => hnO (hOmax X hX hXJ' h.2)
    · exact hc X hX hXJ' b hb
  · intro X hX hXJ b hb
    have hXJ' : out n p X (AP (tr R) n p J) = ∅ :=
      subset_empty.1 (hXJ ▸ out_mono (out_mono (subset_insert a J)))
    rcases mem_insert.1 hb with rfl | hb
    · exact fun h => disjoint_left.1 hX.2 h.2 hpP
    · exact hcN X hX hXJ' b hb

/-- Lemma 6.2: the p-frontier of a nonempty outback has a bi-safe arc. -/
theorem lemma62 (hA : ∀ a ∈ A, R (p a) (n a)) (hk : 1 ≤ k) (hkP : KJ R p n k A)
    (hkN : KJ (tr R) n p k A) (hJA : J ⊆ A) (hf : PFeas R p n A k J)
    (hfN : PFeas (tr R) n p A k J) (hc : PCent R p n J) (hcN : PCent (tr R) n p J)
    {O : Finset V} (hO : PS R O) (hO0 : O.Nonempty) (hOJ : out p n O (AP R p n J) = ∅)
    (hOmax : ∀ X, PS R X → out p n X (AP R p n J) = ∅ → X ⊆ O) :
    ∃ a ∈ out p n O (AP R p n A), PSafe R p n A k J a ∧ PSafe (tr R) n p A k J a := by
  obtain ⟨a0, ha0, hs0⟩ := lemma63 hkP hk hJA hfN hO hO0 hOJ
  by_cases hp0 : PSafe R p n A k J a0
  · exact ⟨a0, ha0, hp0, hs0⟩
  -- some marginal p-set meets `O`
  have hex : ∃ X, Marg R p n A k J X ∧ (X ∩ O).Nonempty := by
    by_contra hno
    refine hp0 ⟨hs0.1, fun X hX haX => absurd ⟨X, hX, ?_⟩ hno⟩
    exact ⟨p a0, mem_inter.2 ⟨(mem_out.1 haX).2.1, (mem_out.1 ha0).2.1⟩⟩
  obtain ⟨X0, hX0, hX0O⟩ := hex
  let F := univ.filter fun X : Finset V => Marg R p n A k J X ∧ (X ∩ O).Nonempty
  obtain ⟨Xs, hXsF, hXmin⟩ := exists_min_image F card ⟨X0, mem_filter.2 ⟨mem_univ _, hX0, hX0O⟩⟩
  obtain ⟨-, hXs, hXsO⟩ := mem_filter.1 hXsF
  have hmin : ∀ X, Marg R p n A k J X → (X ∩ O).Nonempty → Xs.card ≤ X.card :=
    fun X hX hXO => hXmin X (mem_filter.2 ⟨mem_univ _, hX, hXO⟩)
  by_cases hcase : ∃ a ∈ out p n O (AP R p n A), p a ∈ Xs ∧ n a ∈ Xs
  · -- Case 1
    obtain ⟨a1, ha1, hp1, hn1⟩ := hcase
    have hA1 := mem_sdiff_of_unc hOJ ha1
    refine ⟨a1, ha1, ⟨hA1, fun X hX haX => ?_⟩, ⟨hA1, fun Y _ haY => ?_⟩⟩
    · exfalso
      obtain ⟨hI, -, -⟩ := marg_inter_union hf hX hXs
      have hpX : p a1 ∈ X := (mem_out.1 haX).2.1
      have hnX : n a1 ∉ X := (mem_out.1 haX).2.2
      have hlt : (X ∩ Xs).card < Xs.card :=
        card_lt_card ⟨inter_subset_right, fun h => hnX (mem_inter.1 (h hn1)).1⟩
      have := hmin _ hI ⟨p a1, mem_inter.2 ⟨mem_inter.2 ⟨hpX, hp1⟩, (mem_out.1 ha1).2.1⟩⟩
      omega
    · exfalso
      have hnN : n a1 ∈ Ns R := (mem_out.1 (mem_out.1 haY).1).2.1
      exact disjoint_left.1 hXs.1.2 hn1 hnN
  -- Case 2
  push_neg at hcase
  obtain ⟨a2, H, hH, ha2H, hpO2, hpX2, hps2⟩ :=
    lemma64 hA hk hkP hf hc hO hOJ hXs hXsO hmin fun a ha h => hcase a ha h.1 h.2
  obtain ⟨hHm, hHsh, hHJ⟩ := mem_H.1 hH
  have hnN2 : n a2 ∈ Ns R := (mem_out.1 (mem_out.1 ha2H).1).2.1
  have ha2O : a2 ∈ out p n O (AP R p n A) :=
    mem_out.2 ⟨hHm.1.2 ha2H, hpO2, fun h => disjoint_left.1 hO.2 h hnN2⟩
  by_cases hn2 : PSafe (tr R) n p A k J a2
  · exact ⟨a2, ha2O, hps2, hn2⟩
  -- Subcase 2.2
  have hex2 : ∃ Y, Marg (tr R) n p A k J Y ∧ (Y ∩ H).Nonempty := by
    by_contra hno
    refine hn2 ⟨hps2.1, fun Y hY haY => absurd ⟨Y, hY, ?_⟩ hno⟩
    exact ⟨n a2, mem_inter.2 ⟨(mem_out.1 haY).2.1, (mem_out.1 ha2H).2.1⟩⟩
  obtain ⟨Y0, hY0, hY0H⟩ := hex2
  let G := univ.filter fun Y : Finset V => Marg (tr R) n p A k J Y ∧ (Y ∩ H).Nonempty
  obtain ⟨Ys, hYsG, hYmin⟩ := exists_min_image G card ⟨Y0, mem_filter.2 ⟨mem_univ _, hY0, hY0H⟩⟩
  obtain ⟨-, hYs, hYsH⟩ := mem_filter.1 hYsG
  have hminY : ∀ Y, Marg (tr R) n p A k J Y → (Y ∩ H).Nonempty → Ys.card ≤ Y.card :=
    fun Y hY hYH => hYmin Y (mem_filter.2 ⟨mem_univ _, hY, hYH⟩)
  have hnoY : ∀ a ∈ out n p H (AP (tr R) n p A), ¬ (n a ∈ Ys ∧ p a ∈ Ys) := by
    intro a ha h
    have hpP : p a ∈ Ps R := (mem_out.1 (hHm.1.2 ha)).2.1
    exact disjoint_left.1 hYs.1.2 h.2 hpP
  obtain ⟨a3, K, hK, ha3K, hnH3, -, hns3⟩ :=
    lemma64 (R := tr R) (p := n) (n := p) (fun a ha => hA a ha) hk hkN hfN hcN hHm.1.1 hHJ
      hYs hYsH hminY hnoY
  obtain ⟨hKm, -, hKJ⟩ := mem_H.1 hK
  have ha3N : a3 ∈ AP (tr R) n p A := hKm.1.2 ha3K
  have ha3P : a3 ∈ AP R p n A := (mem_out.1 ha3K).1
  have hpP3 : p a3 ∈ Ps R := (mem_out.1 ha3P).2.1
  have hnN3 : n a3 ∈ Ns R := (mem_out.1 ha3N).2.1
  -- (11), (12), (13)
  have h11 : a3 ∈ out n p H (AP (tr R) n p A) :=
    mem_out.2 ⟨ha3N, hnH3, fun h => disjoint_left.1 hHm.1.1.2 h hpP3⟩
  have h12 : p a3 ∈ Xs := (mem_out.1 (hHsh h11)).2.1
  have hKO : K ⊆ O := hOmax K hKm.1.1 hKJ
  have h13 : a3 ∈ out p n O (AP R p n A) :=
    mem_out.2 ⟨ha3P, hKO (mem_out.1 ha3K).2.1, fun h => disjoint_left.1 hO.2 h hnN3⟩
  exact ⟨a3, h13, safe_of_min hf hXs hmin hH h11 (mem_out.1 h13).2.1 h12, hns3⟩

/-- Lemma 6.1: a `k`-bi-join with `k ≥ 1` includes a bi-join whose complement is a
`(k - 1)`-bi-join. -/
theorem lemma61 (hA : ∀ a ∈ A, R (p a) (n a)) (hk : 1 ≤ k) (hkP : KJ R p n k A)
    (hkN : KJ (tr R) n p k A) :
    ∃ J ⊆ A, PJoin R p n J ∧ PJoin (tr R) n p J ∧ KJ R p n (k - 1) (A \ J) ∧
      KJ (tr R) n p (k - 1) (A \ J) := by
  let F := A.powerset.filter fun J => PCent R p n J ∧ PCent (tr R) n p J ∧
    PFeas R p n A k J ∧ PFeas (tr R) n p A k J
  have h0 : (∅ : Finset ι) ∈ F := by
    refine mem_filter.2 ⟨empty_mem_powerset _, fun _ _ _ a ha => absurd ha (notMem_empty _),
      fun _ _ _ a ha => absurd ha (notMem_empty _), feas_empty hkP hkN hA hk,
      feas_empty (R := tr R) (p := n) (n := p) hkN hkP (fun a ha => hA a ha) hk⟩
  obtain ⟨J, hJF, hJmax⟩ := exists_max_image F card ⟨∅, h0⟩
  obtain ⟨hJA, hc, hcN, hf, hfN⟩ := mem_filter.1 hJF
  have hJA' : J ⊆ A := mem_powerset.1 hJA
  have grow : ∀ a, a ∉ J → a ∈ A → PCent R p n (insert a J) → PCent (tr R) n p (insert a J) →
      PFeas R p n A k (insert a J) → PFeas (tr R) n p A k (insert a J) → False := by
    intro a haJ haA h1 h2 h3 h4
    have := hJmax (insert a J) (mem_filter.2 ⟨mem_powerset.2 (insert_subset haA hJA'), h1, h2, h3, h4⟩)
    rw [card_insert_of_notMem haJ] at this
    omega
  have hjP : PJoin R p n J := by
    intro X hX hX0
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hO0 : (Ob R p n J).Nonempty := hX0.mono (Ob_max hX hne)
    obtain ⟨a, ha, hsP, hsN⟩ := lemma62 hA hk hkP hkN hJA' hf hfN hc hcN Ob_PS hO0 Ob_unc
      fun X hX hXJ => Ob_max hX hXJ
    obtain ⟨h1, h2⟩ := cent_insert hc hcN (fun X hX hXJ => Ob_max hX hXJ) ha
    exact grow a (mem_sdiff.1 hsP.1).2 (mem_sdiff.1 hsP.1).1 h1 h2 (feas_insert hf hsP)
      (feas_insert hfN hsN)
  have hjN : PJoin (tr R) n p J := by
    intro X hX hX0
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hO0 : (Ob (tr R) n p J).Nonempty := hX0.mono (Ob_max hX hne)
    obtain ⟨a, ha, hsN, hsP⟩ := lemma62 (R := tr R) (p := n) (n := p) (fun a ha => hA a ha) hk
      hkN hkP hJA' hfN hf hcN hc Ob_PS hO0 Ob_unc fun X hX hXJ => Ob_max hX hXJ
    obtain ⟨h2, h1⟩ := cent_insert (R := tr R) (p := n) (n := p) hcN hc
      (fun X hX hXJ => Ob_max hX hXJ) ha
    exact grow a (mem_sdiff.1 hsP.1).2 (mem_sdiff.1 hsP.1).1 h1 h2 (feas_insert hf hsP)
      (feas_insert hfN hsN)
  refine ⟨J, hJA', hjP, hjN, fun X hX hX0 => ?_, fun X hX hX0 => ?_⟩
  · have := hf X hX
    have := c_pos hX.1 hX0
    have := Nat.mul_le_mul_left (k - 1) this
    omega
  · have := hfN X hX
    have := c_pos hX.1 hX0
    have := Nat.mul_le_mul_left (k - 1) this
    omega

/-- Theorem 3: a `k`-bi-join contains `k` pairwise disjoint bi-joins. -/
theorem bijoin_pack (hR : ∀ a ∈ A, R (p a) (n a)) (hkP : KJ R p n k A) (hkN : KJ (tr R) n p k A) :
    ∃ P : Fin k → Finset ι, (∀ i, P i ⊆ A) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      ∀ i, PJoin R p n (P i) ∧ PJoin (tr R) n p (P i) := by
  induction k generalizing A with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨J, hJA, hjP, hjN, hmP, hmN⟩ := lemma61 hR (by omega) hkP hkN
    simp only [Nat.add_sub_cancel] at hmP hmN
    obtain ⟨P, h1, h2, h3⟩ := ih (fun a ha => hR a (mem_sdiff.1 ha).1) hmP hmN
    have hd : ∀ i, Disjoint J (P i) := fun i => disjoint_of_subset_right (h1 i) disjoint_sdiff
    refine ⟨Fin.cons J P, fun i => ?_, fun i j => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJA
      · simpa using (h1 i).trans sdiff_subset
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa using hd j
      · intro _; simpa using (hd i).symm
      · intro h; simpa using h2 i j fun hh => h (hh ▸ rfl)
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ⟨hjP, hjN⟩
      · simpa using h3 i

end BiJoin

/- ### Joins, coarsenings and source-sink connectivity (Section 6.2) -/

section Joins

variable (R : V → V → Prop) (p n : ι → V)

/-- `B` is a `k`-join: at least `k` arcs of `B` leave every nondegenerate sourceset. -/
def Kj (k : ℕ) (B : Finset ι) : Prop := ∀ X, SS R X → X.Nonempty → X ≠ univ → k ≤ cr p n X B

/-- `J` is a join: some arc of `J` leaves every nondegenerate sourceset. -/
def Jn (J : Finset ι) : Prop := ∀ X, SS R X → X.Nonempty → X ≠ univ → (out p n X J).Nonempty

/-- A `k`-packing of joins inside `A`. -/
def Pack (k : ℕ) (A : Finset ι) : Prop := ∃ P : Fin k → Finset ι, (∀ i, P i ⊆ A) ∧
  (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ ∀ i, Jn R p n (P i)

/-- Source-sink connectivity, in the form of Proposition 5.3: every cut is a p-cut or an
n-cut. -/
def SSC : Prop := ∀ X, SS R X → X.Nonempty → X ≠ univ → Disjoint X (Ns R) ∨ Disjoint Xᶜ (Ps R)

/-- The number of sourcesets. -/
def nss : ℕ := (univ.filter fun X : Finset V => SS R X).card

/-- The relation that also joins any two vertices of `Z`. -/
def co (Z : Finset V) : V → V → Prop := fun u v => R u v ∨ (u ∈ Z ∧ v ∈ Z)

end Joins

section JoinFacts

variable {R R' : V → V → Prop} {p n : ι → V} {A : Finset ι} {k : ℕ}

theorem compl_nonempty_of_ne_univ {X : Finset V} (h : X ≠ univ) : Xᶜ.Nonempty := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ X := by
    by_contra h'; push_neg at h'; exact h (eq_univ_iff_forall.2 h')
  exact ⟨v, mem_compl.2 hv⟩

theorem compl_ne_univ_of_nonempty {X : Finset V} (h : X.Nonempty) : Xᶜ ≠ univ := by
  intro h'
  obtain ⟨v, hv⟩ := h
  have : v ∈ Xᶜ := by rw [h']; exact mem_univ v
  exact mem_compl.1 this hv

theorem out_compl' {X : Finset V} {B : Finset ι} : out n p X B = out p n Xᶜ B := by
  ext a; simp only [mem_out, mem_compl, not_not]; tauto

theorem out_union_right {X : Finset V} {B B' : Finset ι} :
    out p n X (B ∪ B') = out p n X B ∪ out p n X B' := by
  ext a; simp only [mem_out, mem_union]; tauto

theorem Kj.tr {B : Finset ι} (h : Kj R p n k B) : Kj (tr R) n p k B := by
  intro X hX h0 hu
  rw [cr, out_compl']
  exact h Xᶜ (SS_tr.1 hX) (compl_nonempty_of_ne_univ hu) (compl_ne_univ_of_nonempty h0)

theorem Jn.tr {J : Finset ι} (h : Jn R p n J) : Jn (tr R) n p J := by
  intro X hX h0 hu
  rw [out_compl']
  exact h Xᶜ (SS_tr.1 hX) (compl_nonempty_of_ne_univ hu) (compl_ne_univ_of_nonempty h0)

theorem nss_tr : nss (tr R) = nss R := by
  have : (univ.filter fun X : Finset V => SS (tr R) X) =
      (univ.filter fun X : Finset V => SS R X).image compl := by
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨Xᶜ, SS_tr.1 h, compl_compl X⟩
    · rintro ⟨Y, hY, rfl⟩; exact SS_tr'.2 hY
  rw [nss, nss, this, card_image_of_injective _ compl_injective]

theorem nss_congr (h : ∀ X, SS R' X ↔ SS R X) : nss R' = nss R := by
  unfold nss; congr 1; ext X; simp only [mem_filter, mem_univ, true_and, h]

theorem SSC.tr (h : SSC R) : SSC (tr R) := by
  intro X hX h0 hu
  rcases h Xᶜ (SS_tr.1 hX) (compl_nonempty_of_ne_univ hu) (compl_ne_univ_of_nonempty h0) with
    h1 | h1
  · right; exact h1
  · left; rw [compl_compl] at h1; exact h1

/-- Source-sink connectivity survives when the set of sourcesets shrinks. -/
theorem SSC.mono (h : SSC R) (hRR : ∀ X, SS R' X → SS R X) : SSC R' := by
  intro X hX h0 hu
  rcases h X (hRR X hX) h0 hu with h1 | h1
  · left
    rw [disjoint_left]
    intro v hvX hvN
    obtain ⟨T, hT, hvT⟩ := mem_Ps.1 hvN
    have hTX : T ⊆ X := by
      rcases hT.sub_or_disj (SS_tr'.2 hX) with h2 | h2
      · exact absurd hvX (mem_compl.1 (h2 hvT))
      · intro w hw; by_contra hw'; exact disjoint_left.1 h2 hw (mem_compl.2 hw')
    have hT' : SS (SourceSinkWoodall.tr R) T := SS_tr.2 (hRR _ (SS_tr.1 hT.2.1))
    obtain ⟨T0, hT0, hT0T⟩ := exists_src hT' hT.1
    obtain ⟨w, hw⟩ := hT0.1
    exact disjoint_left.1 h1 (hTX (hT0T hw)) (hT0.sub_Ps hw)
  · right
    rw [disjoint_left]
    intro v hvX hvP
    obtain ⟨S, hS, hvS⟩ := mem_Ps.1 hvP
    have hSX : S ⊆ Xᶜ := by
      rcases hS.sub_or_disj hX with h2 | h2
      · exact absurd (h2 hvS) (mem_compl.1 hvX)
      · intro w hw; exact mem_compl.2 fun hw' => disjoint_left.1 h2 hw hw'
    obtain ⟨S0, hS0, hS0S⟩ := exists_src (hRR _ hS.2.1) hS.1
    obtain ⟨w, hw⟩ := hS0.1
    exact disjoint_left.1 h1 (hSX (hS0S hw)) (hS0.sub_Ps hw)

/-- Bi-joins are joins in a source-sink connected instance. -/
theorem Jn_of_bi (hssc : SSC R) {J : Finset ι} (hP : PJoin R p n J) (hN : PJoin (tr R) n p J) :
    Jn R p n J := by
  intro X hX h0 hu
  rcases hssc X hX h0 hu with h | h
  · obtain ⟨a, ha⟩ := hP X ⟨hX, h⟩ h0
    exact ⟨a, out_mono out_subset ha⟩
  · obtain ⟨a, ha⟩ := hN Xᶜ ⟨SS_tr'.2 hX, h⟩ (compl_nonempty_of_ne_univ hu)
    refine ⟨a, ?_⟩
    have := out_mono out_subset ha
    rwa [out_compl] at this

/-- The tail of an arc that leaves a sourceset is not in a sink. -/
theorem notMem_Ns_of_out {X : Finset V} (hX : SS R X) {u v : V} (huv : R u v) (hu : u ∈ X)
    (hv : v ∉ X) : u ∉ Ns R := by
  intro huN
  obtain ⟨T, hT, huT⟩ := mem_Ps.1 huN
  have hvT : v ∈ T := hT.2.1 v u huv huT
  rcases hT.sub_or_disj (SS_tr'.2 hX) with h | h
  · exact mem_compl.1 (h huT) hu
  · exact disjoint_left.1 h hvT (mem_compl.2 hv)

theorem SS_co {Z X : Finset V} : SS (co R Z) X ↔ SS R X ∧ (Disjoint X Z ∨ Z ⊆ X) := by
  constructor
  · intro h
    refine ⟨fun u v huv hv => h u v (Or.inl huv) hv, ?_⟩
    by_cases hd : Disjoint X Z
    · exact Or.inl hd
    · right
      obtain ⟨v, hvX, hvZ⟩ := not_disjoint_iff.1 hd
      exact fun u hu => h u v (Or.inr ⟨hu, hvZ⟩) hvX
  · rintro ⟨h, hZ⟩ u v huv hv
    rcases huv with huv | ⟨hu, hvZ⟩
    · exact h u v huv hv
    · rcases hZ with hZ | hZ
      · exact absurd hvZ (disjoint_left.1 hZ hv)
      · exact hZ hu

theorem out_filter_co {Z X : Finset V} (hZ : Disjoint X Z ∨ Z ⊆ X) {B : Finset ι} :
    out p n X (B.filter fun a => ¬ (p a ∈ Z ∧ n a ∈ Z)) = out p n X B := by
  ext a
  simp only [mem_out, mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun h => ?_⟩, h2, h3⟩
    rcases hZ with hZ | hZ
    · exact disjoint_left.1 hZ h2 h.1
    · exact h3 (hZ h.2)

theorem Kj.co {Z : Finset V} {B : Finset ι} (h : Kj R p n k B) :
    Kj (co R Z) p n k (B.filter fun a => ¬ (p a ∈ Z ∧ n a ∈ Z)) := by
  intro X hX h0 hu
  rw [cr, out_filter_co (SS_co.1 hX).2]
  exact h X (SS_co.1 hX).1 h0 hu

theorem nss_co_lt {Z W : Finset V} (hW : SS R W) (hWZ : (W ∩ Z).Nonempty) (hZW : ¬ Z ⊆ W) :
    nss (co R Z) < nss R := by
  unfold nss
  apply card_lt_card
  refine ⟨fun X hX => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hX ⊢; exact (SS_co.1 hX).1
  · have := h (mem_filter.2 ⟨mem_univ W, hW⟩)
    rcases (SS_co.1 (mem_filter.1 this).2).2 with h1 | h1
    · exact not_disjoint_iff_nonempty_inter.2 hWZ h1
    · exact hZW h1

/-- Lemma 3.1, equality case: in a `k`-packing of joins, a cut with `k` arcs meets each join
in exactly one arc, and every arc of the cut is used. -/
theorem pack_cut {X : Finset V} {B : Finset ι} {P : Fin k → Finset ι}
    (hPB : ∀ i, P i ⊆ B) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP : ∀ i, (out p n X (P i)).Nonempty) (hc : cr p n X B = k) :
    ∃ g : Fin k → ι, (∀ i, out p n X (P i) = {g i}) ∧ ∀ b ∈ out p n X B, ∃ i, g i = b := by
  have hP' : ∀ i, ∃ b, b ∈ out p n X (P i) := fun i => hP i
  choose g hg using hP'
  have hinj : Function.Injective g := by
    intro i j e
    by_contra hne
    have h1 := out_subset (hg i)
    have h2 := out_subset (hg j)
    rw [e] at h1
    exact disjoint_left.1 (hd i j hne) h1 h2
  have hsub : univ.image g ⊆ out p n X B := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := mem_image.1 hb
    exact out_mono (hPB i) (hg i)
  have heq : univ.image g = out p n X B := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    exact hc.le
  refine ⟨g, fun i => ?_, fun b hb => ?_⟩
  · refine eq_singleton_iff_unique_mem.2 ⟨hg i, fun b hb => ?_⟩
    have : b ∈ univ.image g := heq ▸ out_mono (hPB i) hb
    obtain ⟨j, -, rfl⟩ := mem_image.1 this
    by_contra hne
    have hij : j ≠ i := fun h => hne (by rw [h])
    exact disjoint_left.1 (hd j i hij) (out_subset (hg j)) (out_subset hb)
  · rw [← heq] at hb
    obtain ⟨i, -, rfl⟩ := mem_image.1 hb
    exact ⟨i, rfl⟩

/-- Lemma 6.5: split along a nonperipheral tight cut. -/
theorem lemma65 (hA : ∀ a ∈ A, R (p a) (n a)) (hKj : Kj R p n k A) {Xs : Finset V}
    (hXs : SS R Xs) (hX0 : Xs.Nonempty) (hXu : Xs ≠ univ) (hXp : ¬ IsSrc R Xs)
    (hXn : ¬ IsSrc (tr R) Xsᶜ) (hXk : cr p n Xs A = k) (hssc : SSC R)
    (ih : ∀ R' : V → V → Prop, nss R' < nss R → ∀ A' : Finset ι, SSC R' →
      (∀ a ∈ A', R' (p a) (n a)) → Kj R' p n k A' → Pack R' p n k A') :
    Pack R p n k A := by
  have hY0 : Xsᶜ.Nonempty := compl_nonempty_of_ne_univ hXu
  have hlt1 : nss (co R Xs) < nss R := by
    obtain ⟨W, hW, hW0, hWX, hne⟩ : ∃ W, SS R W ∧ W.Nonempty ∧ W ⊆ Xs ∧ W ≠ Xs := by
      by_contra h; push_neg at h
      exact hXp ⟨hX0, hXs, fun W hW hW0 hWX => h W hW hW0 hWX⟩
    refine nss_co_lt hW ?_ fun h => hne (Subset.antisymm hWX h)
    rw [inter_eq_left.2 hWX]; exact hW0
  have hlt2 : nss (co R Xsᶜ) < nss R := by
    obtain ⟨T, hT, hT0, hTY, hne⟩ : ∃ T, SS (tr R) T ∧ T.Nonempty ∧ T ⊆ Xsᶜ ∧ T ≠ Xsᶜ := by
      by_contra h; push_neg at h
      exact hXn ⟨hY0, SS_tr'.2 hXs, fun T hT hT0 hTY => h T hT hT0 hTY⟩
    refine nss_co_lt (W := Tᶜ) (SS_tr.1 hT) ?_ fun h => ?_
    · obtain ⟨y, hyY, hyT⟩ : ∃ y ∈ Xsᶜ, y ∉ T := by
        by_contra h'; push_neg at h'; exact hne (Subset.antisymm hTY h')
      exact ⟨y, mem_inter.2 ⟨mem_compl.2 hyT, hyY⟩⟩
    · obtain ⟨t, ht⟩ := hT0
      exact mem_compl.1 (h (hTY ht)) ht
  have hA1 : ∀ a ∈ A.filter (fun a => ¬ (p a ∈ Xs ∧ n a ∈ Xs)), co R Xs (p a) (n a) :=
    fun a ha => Or.inl (hA a (mem_filter.1 ha).1)
  have hA2 : ∀ a ∈ A.filter (fun a => ¬ (p a ∈ Xsᶜ ∧ n a ∈ Xsᶜ)), co R Xsᶜ (p a) (n a) :=
    fun a ha => Or.inl (hA a (mem_filter.1 ha).1)
  obtain ⟨P1, h1A, h1d, h1j⟩ :=
    ih _ hlt1 _ (hssc.mono fun X h => (SS_co.1 h).1) hA1 hKj.co
  obtain ⟨P2, h2A, h2d, h2j⟩ :=
    ih _ hlt2 _ (hssc.mono fun X h => (SS_co.1 h).1) hA2 hKj.co
  have hXs1 : SS (co R Xs) Xs := SS_co.2 ⟨hXs, Or.inr Subset.rfl⟩
  have hXs2 : SS (co R Xsᶜ) Xs := SS_co.2 ⟨hXs, Or.inl disjoint_compl_right⟩
  have e1 : out p n Xs (A.filter fun a => ¬ (p a ∈ Xs ∧ n a ∈ Xs)) = out p n Xs A :=
    out_filter_co (Or.inr Subset.rfl)
  have e2 : out p n Xs (A.filter fun a => ¬ (p a ∈ Xsᶜ ∧ n a ∈ Xsᶜ)) = out p n Xs A :=
    out_filter_co (Or.inl disjoint_compl_right)
  obtain ⟨g1, hg1, -⟩ := pack_cut h1A h1d (fun i => h1j i Xs hXs1 hX0 hXu)
    (by rw [cr, e1]; exact hXk)
  obtain ⟨g2, hg2, hg2s⟩ := pack_cut h2A h2d (fun i => h2j i Xs hXs2 hX0 hXu)
    (by rw [cr, e2]; exact hXk)
  have hgm1 : ∀ i, g1 i ∈ out p n Xs (P1 i) := fun i => by rw [hg1 i]; exact mem_singleton_self _
  have hm : ∀ i, ∃ j, g2 j = g1 i := by
    intro i
    have h' := out_mono (h1A i) (hgm1 i)
    rw [e1, ← e2] at h'
    exact hg2s _ h'
  choose m hm using hm
  have hg1inj : ∀ i j, g1 i = g1 j → i = j := by
    intro i j e
    by_contra hne
    have a1 := out_subset (hgm1 i)
    have a2 := out_subset (hgm1 j)
    rw [e] at a1
    exact disjoint_left.1 (h1d i j hne) a1 a2
  have hout : ∀ i, out p n Xs (P1 i ∪ P2 (m i)) = {g1 i} := by
    intro i; rw [out_union_right, hg1 i, hg2 (m i), hm i, union_self]
  have hcross : ∀ b, b ∈ A.filter (fun a => ¬ (p a ∈ Xs ∧ n a ∈ Xs)) →
      b ∈ A.filter (fun a => ¬ (p a ∈ Xsᶜ ∧ n a ∈ Xsᶜ)) → b ∈ out p n Xs A := by
    intro b hb1 hb2
    obtain ⟨hbA, hb1⟩ := mem_filter.1 hb1
    obtain ⟨-, hb2⟩ := mem_filter.1 hb2
    by_cases hp : p b ∈ Xs
    · exact mem_out.2 ⟨hbA, hp, fun hn => hb1 ⟨hp, hn⟩⟩
    · have hn : n b ∉ Xs := fun hn => hp (hXs _ _ (hA b hbA) hn)
      exact absurd ⟨mem_compl.2 hp, mem_compl.2 hn⟩ hb2
  refine ⟨fun i => P1 i ∪ P2 (m i), fun i => union_subset ((h1A i).trans (filter_subset _ _))
    ((h2A (m i)).trans (filter_subset _ _)), fun i j hij => ?_, fun i => ?_⟩
  · have hmij : m i ≠ m j := fun h => hij (hg1inj i j (by rw [← hm i, ← hm j, h]))
    rw [disjoint_left]
    intro b hbi hbj
    rcases mem_union.1 hbi with hb | hb <;> rcases mem_union.1 hbj with hb' | hb'
    · exact disjoint_left.1 (h1d i j hij) hb hb'
    · have hbo := hcross b (h1A i hb) (h2A (m j) hb')
      have c1 : b ∈ out p n Xs (P1 i) := mem_out.2 ⟨hb, (mem_out.1 hbo).2⟩
      have c2 : b ∈ out p n Xs (P2 (m j)) := mem_out.2 ⟨hb', (mem_out.1 hbo).2⟩
      rw [hg1 i, mem_singleton] at c1
      rw [hg2 (m j), mem_singleton, hm j] at c2
      exact hij (hg1inj i j (c1.symm.trans c2))
    · have hbo := hcross b (h1A j hb') (h2A (m i) hb)
      have c1 : b ∈ out p n Xs (P1 j) := mem_out.2 ⟨hb', (mem_out.1 hbo).2⟩
      have c2 : b ∈ out p n Xs (P2 (m i)) := mem_out.2 ⟨hb, (mem_out.1 hbo).2⟩
      rw [hg1 j, mem_singleton] at c1
      rw [hg2 (m i), mem_singleton, hm i] at c2
      exact hij (hg1inj i j (c2.symm.trans c1))
    · exact disjoint_left.1 (h2d (m i) (m j) hmij) hb hb'
  · intro X hX h0 hu
    by_cases hs1 : Disjoint X Xs ∨ Xs ⊆ X
    · obtain ⟨b, hb⟩ := h1j i X (SS_co.2 ⟨hX, hs1⟩) h0 hu
      exact ⟨b, out_mono subset_union_left hb⟩
    by_cases hs2 : Disjoint X Xsᶜ ∨ Xsᶜ ⊆ X
    · obtain ⟨b, hb⟩ := h2j (m i) X (SS_co.2 ⟨hX, hs2⟩) h0 hu
      exact ⟨b, out_mono subset_union_right hb⟩
    obtain ⟨hs1a, -⟩ := not_or.1 hs1
    obtain ⟨-, hs2b⟩ := not_or.1 hs2
    have hI : SS (co R Xsᶜ) (X ∩ Xs) :=
      SS_co.2 ⟨hX.inter hXs, Or.inl (disjoint_of_subset_left inter_subset_right disjoint_compl_right)⟩
    have hI0 : (X ∩ Xs).Nonempty := not_disjoint_iff_nonempty_inter.1 hs1a
    have hIu : X ∩ Xs ≠ univ := fun h => hXu (eq_univ_of_forall fun v =>
      (mem_inter.1 (by rw [h]; exact mem_univ v : v ∈ X ∩ Xs)).2)
    have hU : SS (co R Xs) (X ∪ Xs) := SS_co.2 ⟨hX.union hXs, Or.inr subset_union_right⟩
    have hU0 : (X ∪ Xs).Nonempty := hX0.mono subset_union_right
    have hUu : X ∪ Xs ≠ univ := by
      obtain ⟨y, hyY, hyX⟩ := not_subset.1 hs2b
      intro h
      have : y ∈ X ∪ Xs := by rw [h]; exact mem_univ y
      rcases mem_union.1 this with h' | h'
      · exact hyX h'
      · exact mem_compl.1 hyY h'
    obtain ⟨b1, hb1⟩ := h2j (m i) _ hI hI0 hIu
    obtain ⟨b2, hb2⟩ := h1j i _ hU hU0 hUu
    have c1 : 0 < cr p n (X ∩ Xs) (P1 i ∪ P2 (m i)) :=
      card_pos.2 ⟨b1, out_mono subset_union_right hb1⟩
    have c2 : 0 < cr p n (X ∪ Xs) (P1 i ∪ P2 (m i)) :=
      card_pos.2 ⟨b2, out_mono subset_union_left hb2⟩
    have c3 : cr p n Xs (P1 i ∪ P2 (m i)) = 1 := by rw [cr, hout i, card_singleton]
    have c4 := cr_submod (p := p) (n := n) X Xs (P1 i ∪ P2 (m i))
    have : 0 < cr p n X (P1 i ∪ P2 (m i)) := by omega
    exact card_pos.1 this

end JoinFacts

/- ### Lemma 6.6 and Theorem 2 -/

section Shallow

variable {R : V → V → Prop} {p n : ι → V} {A : Finset ι} {k : ℕ}

theorem card_erase2 (s : Finset ι) {d e : ι} (hde : e ≠ d) :
    s.card = ((s.erase d).erase e).card + (if d ∈ s then 1 else 0) + (if e ∈ s then 1 else 0) := by
  by_cases hd : d ∈ s <;> by_cases he : e ∈ s
  · have h1 := card_erase_add_one hd
    have h2 := card_erase_add_one (mem_erase.2 ⟨hde, he⟩)
    rw [if_pos hd, if_pos he]; omega
  · have h1 := card_erase_add_one hd
    rw [erase_eq_of_notMem (fun h => he (mem_of_mem_erase h)), if_pos hd, if_neg he]; omega
  · have h2 := card_erase_add_one he
    rw [erase_eq_of_notMem hd, if_neg hd, if_pos he]; omega
  · rw [erase_eq_of_notMem hd, erase_eq_of_notMem he, if_neg hd, if_neg he]; rfl

/-- Lemma 6.6, for an n-set with fewer than `k` arcs of `A_N`: two arcs are merged into one. -/
theorem lemma66 (hA : ∀ a ∈ A, R (p a) (n a)) (hk : 1 ≤ k) (hKj : Kj R p n k A)
    (hssc : SSC R) (hcrit : ∀ a ∈ A, ¬ Kj R p n k (A.erase a))
    (hsh : ∀ X, SS R X → X.Nonempty → X ≠ univ → ¬ IsSrc R X → ¬ IsSrc (tr R) Xᶜ →
      k < cr p n X A)
    {Y0 : Finset V} (hY0 : PS (tr R) Y0) (hY00 : Y0.Nonempty)
    (hY0k : cr n p Y0 (AP (tr R) n p A) < k)
    (ih : ∀ (R' : V → V → Prop) (n' : ι → V) (A' : Finset ι), nss R' = nss R →
      A'.card < A.card → SSC R' → (∀ a ∈ A', R' (p a) (n' a)) → Kj R' p n' k A' →
      Pack R' p n' k A') :
    Pack R p n k A := by
  obtain ⟨v0, hv0⟩ := hY00
  have : Nonempty V := ⟨v0⟩
  -- a minimal deficient n-set
  let F := univ.filter fun Y : Finset V =>
    PS (tr R) Y ∧ Y.Nonempty ∧ cr n p Y (AP (tr R) n p A) < k
  obtain ⟨Ys, hYsF, hYmin⟩ :=
    exists_min_image F card ⟨Y0, mem_filter.2 ⟨mem_univ _, hY0, ⟨v0, hv0⟩, hY0k⟩⟩
  obtain ⟨-, hYs, hYs0, hYsk⟩ := mem_filter.1 hYsF
  have hYc : SS R Ysᶜ := SS_tr.1 hYs.1
  have hYc0 : Ysᶜ.Nonempty := by
    obtain ⟨v, hv⟩ := Ps_nonempty (R := R)
    exact ⟨v, mem_compl.2 fun h => disjoint_left.1 hYs.2 h hv⟩
  have hYA : k ≤ cr n p Ys A := by
    rw [cr, out_compl']; exact hKj _ hYc hYc0 (compl_ne_univ_of_nonempty hYs0)
  -- the arc `d`
  obtain ⟨d, hdY, hdN⟩ : ∃ d ∈ out n p Ys A, d ∉ AP (tr R) n p A := by
    by_contra h; push_neg at h
    have : out n p Ys A ⊆ out n p Ys (AP (tr R) n p A) :=
      fun d hd => mem_out.2 ⟨h d hd, (mem_out.1 hd).2⟩
    have := card_le_card this
    simp only [cr] at hYA hYsk; omega
  have hdA : d ∈ A := (mem_out.1 hdY).1
  have hnd : n d ∈ Ys := (mem_out.1 hdY).2.1
  -- a tight cut through `d`; it is a source
  obtain ⟨Sd, hSd, hS0, hSu, hSk⟩ :
      ∃ X, SS R X ∧ X.Nonempty ∧ X ≠ univ ∧ cr p n X (A.erase d) < k := by
    by_contra h; push_neg at h; exact hcrit d hdA h
  have hout_erase : ∀ X, out p n X (A.erase d) = (out p n X A).erase d := fun X => by
    ext b; simp only [mem_out, mem_erase]; tauto
  have hSA := hKj Sd hSd hS0 hSu
  have hdS : d ∈ out p n Sd A := by
    by_contra hd
    rw [cr, hout_erase, erase_eq_of_notMem hd] at hSk
    exact absurd hSA (not_le.2 hSk)
  have hpS : p d ∈ Sd := (mem_out.1 hdS).2.1
  have hnS : n d ∉ Sd := (mem_out.1 hdS).2.2
  have hpdN : p d ∉ Ns R := notMem_Ns_of_out hSd (hA d hdA) hpS hnS
  have hSsrc : IsSrc R Sd := by
    by_contra hns
    by_cases hsk : IsSrc (tr R) Sdᶜ
    · exact hdN (mem_out.2 ⟨hdA, hsk.sub_Ps (mem_compl.2 hnS), hpdN⟩)
    · have h1 := hsh Sd hSd hS0 hSu hns hsk
      rw [cr, hout_erase] at hSk
      have h2 := card_erase_add_one hdS
      simp only [cr] at h1; omega
  have hpdP : p d ∈ Ps R := hSsrc.sub_Ps hpS
  have hndN : n d ∉ Ns R := fun h => hdN (mem_out.2 ⟨hdA, h, hpdN⟩)
  -- the ancestors of `n d`
  let Xr := univ.filter fun u => Relation.ReflTransGen R u (n d)
  have hXr : SS R Xr := by
    intro u v huv hv
    simp only [Xr, mem_filter, mem_univ, true_and] at hv ⊢
    exact Relation.ReflTransGen.head huv hv
  have hndXr : n d ∈ Xr := by simp only [Xr, mem_filter, mem_univ, true_and]; exact .refl
  have hY' : PS (tr R) (Ys \ Xr) := by
    refine ⟨?_, disjoint_of_subset_left sdiff_subset hYs.2⟩
    rw [sdiff_eq_inter_compl]
    exact hYs.1.inter (SS_tr'.2 hXr)
  have hY'0 : (Ys \ Xr).Nonempty := by
    obtain ⟨T, hT, hTY⟩ := exists_src hYs.1 hYs0
    obtain ⟨v, hv⟩ := hT.1
    refine ⟨v, mem_sdiff.2 ⟨hTY hv, fun hvX => hndN ?_⟩⟩
    have hr : Relation.ReflTransGen R v (n d) := by simpa [Xr] using hvX
    exact hT.sub_Ps (hT.2.1.rtg hr.swap hv)
  have hY'lt : (Ys \ Xr).card < Ys.card :=
    card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h hnd)).2 hndXr⟩
  have hY'k : k ≤ cr n p (Ys \ Xr) (AP (tr R) n p A) := by
    by_contra h; push_neg at h
    have := hYmin _ (mem_filter.2 ⟨mem_univ _, hY', hY'0, h⟩); omega
  -- the arc `e`
  obtain ⟨e, he1, he2⟩ : ∃ e ∈ out n p (Ys \ Xr) (AP (tr R) n p A),
      e ∉ out n p Ys (AP (tr R) n p A) := by
    by_contra h; push_neg at h
    have := card_le_card (show out n p (Ys \ Xr) (AP (tr R) n p A) ⊆
      out n p Ys (AP (tr R) n p A) from h)
    simp only [cr] at hY'k hYsk; omega
  obtain ⟨heN, hne', hpe'⟩ := mem_out.1 he1
  have hneY : n e ∈ Ys := (mem_sdiff.1 hne').1
  have hpeY : p e ∈ Ys := by by_contra h; exact he2 (mem_out.2 ⟨heN, hneY, h⟩)
  have hpeX : p e ∈ Xr := by by_contra h; exact hpe' (mem_sdiff.2 ⟨hpeY, h⟩)
  obtain ⟨heA, heNN, -⟩ := mem_out.1 heN
  have hed : e ≠ d := fun h => hdN (by rw [← h]; exact heN)
  have hpeP : p e ∉ Ps R := fun h => disjoint_left.1 hYs.2 hpeY h
  -- the new instance: `d` now ends at `n e`, and `e` is dropped
  let R' : V → V → Prop := fun u v => R u v ∨ (u = p d ∧ v = n e)
  let n' : ι → V := Function.update n d (n e)
  have hSSeq : ∀ X, SS R' X ↔ SS R X := by
    intro X
    constructor
    · intro h u v huv hv; exact h u v (Or.inl huv) hv
    · intro h u v huv hv
      rcases (huv : R u v ∨ (u = p d ∧ v = n e)) with huv | ⟨rfl, rfl⟩
      · exact h u v huv hv
      · by_contra hpX
        have hXu : X ≠ univ := fun h' => hpX (by rw [h']; exact mem_univ _)
        rcases hssc X h ⟨_, hv⟩ hXu with h1 | h1
        · exact disjoint_left.1 h1 hv heNN
        · exact disjoint_left.1 h1 (mem_compl.2 hpX) hpdP
  have hA' : ∀ a ∈ A.erase e, R' (p a) (n' a) := by
    intro a ha
    by_cases had : a = d
    · rw [had]; exact Or.inr ⟨rfl, by simp [n']⟩
    · have : n' a = n a := by simp [n', had]
      rw [this]; exact Or.inl (hA a (mem_erase.1 ha).2)
  have hKj' : Kj R' p n' k (A.erase e) := by
    intro X hX h0 hu
    have hXR : SS R X := (hSSeq X).1 hX
    have hold : k ≤ (out p n X A).card := hKj X hXR h0 hu
    show k ≤ (out p n' X (A.erase e)).card
    have hC : ((out p n X A).erase d).erase e = ((out p n' X (A.erase e)).erase d).erase e := by
      ext b
      simp only [mem_erase, mem_out]
      constructor
      · rintro ⟨hbe, hbd, hbA, hp, hn⟩
        exact ⟨hbe, hbd, ⟨hbe, hbA⟩, hp, by simpa [n', hbd] using hn⟩
      · rintro ⟨hbe, hbd, ⟨-, hbA⟩, hp, hn⟩
        exact ⟨hbe, hbd, hbA, hp, by simpa [n', hbd] using hn⟩
    have heL' : e ∉ out p n' X (A.erase e) := fun h => by simp [mem_out] at h
    have h1 := card_erase2 (out p n X A) hed
    have h2 := card_erase2 (out p n' X (A.erase e)) hed
    rw [hC] at h1
    rw [if_neg heL'] at h2
    have hdL : d ∈ out p n X A ↔ p d ∈ X ∧ n d ∉ X := by
      simp only [mem_out]; exact ⟨fun h => h.2, fun h => ⟨hdA, h⟩⟩
    have hdL' : d ∈ out p n' X (A.erase e) ↔ p d ∈ X ∧ n e ∉ X := by
      have : n' d = n e := by simp [n']
      simp only [mem_out, mem_erase, this]
      exact ⟨fun h => h.2, fun h => ⟨⟨fun h' => hed h'.symm, hdA⟩, h⟩⟩
    have heL : e ∈ out p n X A ↔ p e ∈ X ∧ n e ∉ X := by
      simp only [mem_out]; exact ⟨fun h => h.2, fun h => ⟨heA, h⟩⟩
    have hRd := hA d hdA
    have hRe := hA e heA
    by_cases hcase : p e ∈ X ∧ n d ∉ X
    · have hnp : k < (out p n X A).card :=
        hsh X hXR h0 hu (fun hs => hpeP (hs.sub_Ps hcase.1))
          (fun hs => hndN (hs.sub_Ps (mem_compl.2 hcase.2)))
      have f5 : ¬ (d ∈ out p n X A ∧ e ∈ out p n X A ∧ d ∉ out p n' X (A.erase e)) := by
        rintro ⟨a1, a2, a3⟩
        exact a3 (hdL'.2 ⟨(hdL.1 a1).1, (heL.1 a2).2⟩)
      by_cases a1 : d ∈ out p n X A <;> by_cases a2 : e ∈ out p n X A <;>
        by_cases a3 : d ∈ out p n' X (A.erase e) <;>
        simp only [a1, a2, a3, ↓reduceIte] at h1 h2 <;>
        first | omega | exact absurd ⟨a1, a2, a3⟩ f5
    · have g1 : e ∈ out p n X A → d ∉ out p n X A ∧ d ∈ out p n' X (A.erase e) := by
        intro a2
        have a2' := heL.1 a2
        have hndX : n d ∈ X := by by_contra h; exact hcase ⟨a2'.1, h⟩
        exact ⟨fun a1 => (hdL.1 a1).2 hndX, hdL'.2 ⟨hXR _ _ hRd hndX, a2'.2⟩⟩
      have g2 : d ∈ out p n X A → d ∈ out p n' X (A.erase e) := by
        intro a1
        have a1' := hdL.1 a1
        exact hdL'.2 ⟨a1'.1, fun hneX => hcase ⟨hXR _ _ hRe hneX, a1'.2⟩⟩
      by_cases a1 : d ∈ out p n X A <;> by_cases a2 : e ∈ out p n X A <;>
        by_cases a3 : d ∈ out p n' X (A.erase e) <;>
        simp only [a1, a2, a3, ↓reduceIte] at h1 h2 <;>
        first | omega | exact absurd a1 (g1 a2).1 | exact absurd (g1 a2).2 a3 |
          exact absurd (g2 a1) a3
  obtain ⟨P, hPA, hPd, hPj⟩ := ih R' n' (A.erase e) (nss_congr hSSeq)
    (card_erase_lt_of_mem heA) (hssc.mono fun X h => (hSSeq X).1 h) hA' hKj'
  have heP : ∀ i, e ∉ P i := fun i h => notMem_erase e A (hPA i h)
  refine ⟨fun i => if d ∈ P i then insert e (P i) else P i, fun i => ?_, fun i j hij => ?_,
    fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact insert_subset heA ((hPA i).trans (erase_subset _ _))
    · exact (hPA i).trans (erase_subset _ _)
  · have hdis := hPd i j hij
    dsimp only
    split_ifs with h1 h2 h2
    · exact (disjoint_left.1 hdis h1 h2).elim
    · rw [disjoint_insert_left]; exact ⟨heP j, hdis⟩
    · rw [disjoint_insert_right]; exact ⟨heP i, hdis⟩
    · exact hdis
  · intro X hX h0 hu
    dsimp only
    obtain ⟨b, hb⟩ := hPj i X ((hSSeq X).2 hX) h0 hu
    obtain ⟨hbP, hpb, hnb⟩ := mem_out.1 hb
    by_cases hbd : b = d
    · rw [hbd] at hbP hpb hnb
      have hne : n e ∉ X := by simpa [n'] using hnb
      rw [if_pos hbP]
      by_cases hndX : n d ∈ X
      · have hr : Relation.ReflTransGen R (p e) (n d) := by simpa [Xr] using hpeX
        exact ⟨e, mem_out.2 ⟨mem_insert_self _ _, hX.rtg hr hndX, hne⟩⟩
      · exact ⟨d, mem_out.2 ⟨mem_insert_of_mem hbP, hpb, hndX⟩⟩
    · have hnb' : n b ∉ X := by simpa [n', hbd] using hnb
      refine ⟨b, mem_out.2 ⟨?_, hpb, hnb'⟩⟩
      split_ifs
      · exact mem_insert_of_mem hbP
      · exact hbP

/-- Theorem 2, in the abstract setting: by strong induction on the number of sourcesets and
then on the number of active arcs. -/
theorem thm2 (k : ℕ) : ∀ (N M : ℕ) (R : V → V → Prop) (p n : ι → V) (A : Finset ι),
    nss R = N → A.card = M → SSC R → (∀ a ∈ A, R (p a) (n a)) → Kj R p n k A →
      Pack R p n k A := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro R p n A hN hM hssc hA hKj
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  -- a noncritical arc
  by_cases hcrit : ∃ a ∈ A, Kj R p n k (A.erase a)
  · obtain ⟨a, ha, hKa⟩ := hcrit
    obtain ⟨P, h1, h2, h3⟩ := ihM _ (by have := card_erase_lt_of_mem ha; omega) R p n
      (A.erase a) hN rfl hssc (fun b hb => hA b (mem_of_mem_erase hb)) hKa
    exact ⟨P, fun i => (h1 i).trans (erase_subset _ _), h2, h3⟩
  push_neg at hcrit
  -- the separable case
  by_cases hsep : KJ R p n k A ∧ KJ (tr R) n p k A
  · obtain ⟨P, h1, h2, h3⟩ := bijoin_pack hA hsep.1 hsep.2
    exact ⟨P, h1, h2, fun i => Jn_of_bi hssc (h3 i).1 (h3 i).2⟩
  by_cases hsh : ∀ X, SS R X → X.Nonempty → X ≠ univ → ¬ IsSrc R X → ¬ IsSrc (tr R) Xᶜ →
      k < cr p n X A
  · -- the shallow case
    rcases not_and_or.1 hsep with hP | hNn
    · obtain ⟨X, hX, hX0, hXk⟩ : ∃ X, PS R X ∧ X.Nonempty ∧ cr p n X (AP R p n A) < k := by
        by_contra h; push_neg at h; exact hP h
      have hsh' : ∀ X, SS (tr R) X → X.Nonempty → X ≠ univ → ¬ IsSrc (tr R) X →
          ¬ IsSrc (tr (tr R)) Xᶜ → k < cr n p X A := by
        intro X hX h0 hu h1 h2
        rw [cr, out_compl']
        exact hsh Xᶜ (SS_tr.1 hX) (compl_nonempty_of_ne_univ hu) (compl_ne_univ_of_nonempty h0)
          h2 (by rwa [compl_compl])
      have ih' : ∀ (R' : V → V → Prop) (n' : ι → V) (A' : Finset ι), nss R' = nss (tr R) →
          A'.card < A.card → SSC R' → (∀ a ∈ A', R' (n a) (n' a)) → Kj R' n n' k A' →
          Pack R' n n' k A' := by
        intro R' n' A' hR' hc hs hA' hK'
        obtain ⟨P, h1, h2, h3⟩ := ihM _ (by omega) (tr R') n' n A'
          (by rw [nss_tr, hR', nss_tr, hN]) rfl hs.tr (fun a ha => hA' a ha) hK'.tr
        exact ⟨P, h1, h2, fun i => (h3 i).tr⟩
      obtain ⟨P, h1, h2, h3⟩ := lemma66 (R := tr R) (p := n) (n := p) (fun a ha => hA a ha)
        hk hKj.tr hssc.tr (fun a ha h => hcrit a ha h.tr) hsh' hX hX0 hXk ih'
      exact ⟨P, h1, h2, fun i => (h3 i).tr⟩
    · obtain ⟨Y, hY, hY0, hYk⟩ :
          ∃ Y, PS (tr R) Y ∧ Y.Nonempty ∧ cr n p Y (AP (tr R) n p A) < k := by
        by_contra h; push_neg at h; exact hNn h
      exact lemma66 hA hk hKj hssc hcrit hsh hY hY0 hYk
        fun R' n' A' hR' hc hs hA' hK' => ihM _ (by omega) R' p n' A' (hR'.trans hN) rfl hs hA' hK'
  · -- a nonperipheral tight cut
    push_neg at hsh
    obtain ⟨X, hX, h0, hu, hs1, hs2, hle⟩ := hsh
    have := hKj X hX h0 hu
    exact lemma65 hA hKj hX h0 hu hs1 hs2 (by omega) hssc
      fun R' hR' A' hs hA' hK' => ihN _ (by omega) _ R' p n A' rfl rfl hs hA' hK'

end Shallow

/- ### Back to digraphs -/

section Digraphs

variable {R : V → V → Prop}

/-- In an acyclic relation, a vertex of a source has no incoming arc. -/
theorem src_vertex (hacyc : ∀ v, ¬ Relation.TransGen R v v) {S : Finset V} (hS : IsSrc R S)
    {v : V} (hv : v ∈ S) : ∀ u, ¬ R u v := by
  obtain ⟨m, hmS, hmax⟩ := exists_max_image S
    (fun m => (univ.filter fun x => Relation.TransGen R m x).card) ⟨v, hv⟩
  have hm : ∀ u, ¬ R u m := by
    intro u hum
    have huS : u ∈ S := hS.2.1 u m hum hmS
    have h1 := hmax u huS
    have hlt : (univ.filter fun x => Relation.TransGen R m x).card <
        (univ.filter fun x => Relation.TransGen R u x).card := by
      apply card_lt_card
      refine ⟨fun x hx => ?_, fun h => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact Relation.TransGen.head hum hx
      · have : m ∈ univ.filter fun x => Relation.TransGen R m x :=
          h (by simp only [mem_filter, mem_univ, true_and]; exact .single hum)
        simp only [mem_filter, mem_univ, true_and] at this
        exact hacyc m this
    omega
  have hsing : SS R {m} := by
    intro x y hxy hy
    rw [mem_singleton] at hy ⊢
    subst hy
    exact absurd hxy (hm x)
  have := hS.2.2 {m} hsing (singleton_nonempty m) (singleton_subset_iff.2 hmS)
  rw [← this, mem_singleton] at hv
  rw [hv]; exact hm

/-- An acyclic digraph with a path from every source vertex to every sink vertex is source-sink
connected. -/
theorem ssc_of_acyc (hacyc : ∀ v, ¬ Relation.TransGen R v v)
    (hst : ∀ s t, (∀ u, ¬ R u s) → (∀ u, ¬ R t u) → Relation.ReflTransGen R s t) : SSC R := by
  intro X hX h0 hu
  by_contra hc
  rw [not_or, not_disjoint_iff, not_disjoint_iff] at hc
  obtain ⟨⟨t, htX, htN⟩, ⟨s, hsX, hsP⟩⟩ := hc
  obtain ⟨T, hT, htT⟩ := mem_Ps.1 htN
  obtain ⟨S, hS, hsS⟩ := mem_Ps.1 hsP
  have h1 := src_vertex hacyc hS hsS
  have h2 := src_vertex (R := SourceSinkWoodall.tr R) (fun v h => hacyc v h.swap) hT htT
  exact mem_compl.1 hsX (hX.rtg (hst s t h1 h2) htX)

end Digraphs

open WoodallConjecture in
/-- Woodall's conjecture for source-sink connected digraphs [FY87]: if an acyclic digraph has a
path from every source vertex to every sink vertex and every directed cut has at least `k` arcs,
then there are `k` pairwise disjoint dijoins. -/
theorem source_sink_connected {V : Type} [Fintype V]
    (G : Digraph V) (hacyc : ∀ v, ¬ Relation.TransGen G.Adj v v)
    (hst : ∀ s t, (∀ u, ¬ G.Adj u s) → (∀ u, ¬ G.Adj t u) → Relation.ReflTransGen G.Adj s t)
    (k : ℕ) (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J : Fin k → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Function.onFun Disjoint J) := by
  have hssc : SSC G.Adj := ssc_of_acyc hacyc hst
  have hA : ∀ a ∈ (univ.filter fun e : V × V => G.Adj e.1 e.2), G.Adj a.1 a.2 :=
    fun a ha => (mem_filter.1 ha).2
  have hcoe : ∀ X : Finset V, ((out Prod.fst Prod.snd X
      (univ.filter fun e : V × V => G.Adj e.1 e.2) : Finset (V × V)) : Set (V × V)) =
      outArcs G (X : Set V) := by
    intro X; ext e; simp [out, outArcs, and_comm]
  have hKj : Kj G.Adj Prod.fst Prod.snd k (univ.filter fun e : V × V => G.Adj e.1 e.2) := by
    intro X hX h0 hu
    have := h (X : Set V) ⟨by simpa using h0, by rw [Set.nonempty_compl]; simpa using hu,
      fun u v huv hv => hX u v huv hv⟩
    rw [← hcoe, Set.ncard_coe_finset] at this
    exact this
  obtain ⟨P, h1, h2, h3⟩ := thm2 k _ _ G.Adj Prod.fst Prod.snd _ rfl rfl hssc hA hKj
  refine ⟨fun i => (P i : Set (V × V)), fun i => ⟨fun e he => (mem_filter.1 (h1 i he)).2,
    fun X hX => ?_⟩, fun i j hij => Finset.disjoint_coe.2 (h2 i j hij)⟩
  obtain ⟨e, he⟩ := h3 i X.toFinset
    (fun u v huv hv => by simpa using hX.2.2 u v huv (by simpa using hv)) (by simpa using hX.1) (by
    have := Set.nonempty_compl.1 hX.2.1
    intro hh; exact this (by simpa using hh))
  obtain ⟨heP, hp, hn⟩ := mem_out.1 he
  exact ⟨e, mem_coe.2 heP, (mem_filter.1 (h1 i heP)).2, by simpa using hp, by simpa using hn⟩

end

end SourceSinkWoodall

namespace WoodallConjecture

/-- Woodall's conjecture holds for acyclic digraphs in which every source reaches every sink by a
directed path [Sc82], [FY87]. -/
theorem woodall_conjecture.variants.source_sink_connected {V : Type} [Fintype V]
    (G : Digraph V) (hacyc : ∀ v, ¬ Relation.TransGen G.Adj v v)
    (hst : ∀ s t, (∀ u, ¬ G.Adj u s) → (∀ u, ¬ G.Adj t u) → Relation.ReflTransGen G.Adj s t)
    (k : ℕ) (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J : Fin k → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  exact SourceSinkWoodall.source_sink_connected G hacyc hst k h

end WoodallConjecture

end
