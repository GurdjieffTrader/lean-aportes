/- Adapted for LeanAportes: the declarations of `PaperLib.Topology.JordanCurve.PlanarGraph.Basic` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/Topology/JordanCurve/PlanarGraph/Basic.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Path
import LeanAportes.Erdos1208.Vendor.PaperLib.Topology.Path.Arc

set_option maxSynthPendingDepth 3

public section

namespace SimpleGraph

open Complex Function Set

section DefsAndArcs

variable {V : Type*}

/-- A **topological planar drawing** of an undirected simple graph `G` on `V` in `ℂ` consists of an
injective vertex placement `ν : V → ℂ` together with continuous paths `γ h : Path (ν u) (ν v)` for
every oriented adjacency `h : G.Adj u v` such that each `γ h` is injective on `unitInterval` and
reversal-symmetric in trace, no placed vertex lies in any open edge interior `γ h '' Set.Ioo 0 1`,
and distinct unoriented edges `s(u, v) ≠ s(u', v')` have disjoint open interiors. -/
def IsPlanarDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1)

/-- Point-free characterization of `SimpleGraph.IsPlanarDrawing`. -/
@[simp, grind =]
theorem isPlanarDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsPlanarDrawing ν γ ↔
      Injective ν ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
        ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
          s(u, v) ≠ s(u', v') →
            Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1) :=
  Iff.rfl

/-- Vertex placement injectivity in a planar drawing. -/
theorem IsPlanarDrawing.injective_vertex {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    Injective ν := hD.1

/-- Edge-arc injectivity in a planar drawing. -/
theorem IsPlanarDrawing.injective_arc {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) : Injective (γ h) := hD.2.1 h

/-- Reversal symmetry of closed edge-arc traces in a planar drawing. -/
theorem IsPlanarDrawing.range_symm {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) : range (γ h.symm) = range (γ h) := hD.2.2.1 h

/-- Reversal symmetry of open edge-arc interiors in a planar drawing. -/
theorem IsPlanarDrawing.image_Ioo_symm {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) :
    γ h.symm '' Ioo (0 : unitInterval) 1 = γ h '' Ioo (0 : unitInterval) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h.symm),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h), hD.range_symm h,
    pair_comm]

/-- No placed vertex belongs to any open edge interior in a planar drawing. -/
theorem IsPlanarDrawing.vertex_notMem_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) (w : V) : ν w ∉ γ h '' Ioo (0 : unitInterval) 1 := hD.2.2.2.1 h w

/-- Distinct unoriented edges in a planar drawing have disjoint open interiors. -/
theorem IsPlanarDrawing.disjoint_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
    Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1) :=
  hD.2.2.2.2 h h' hne

/-- A simple graph `G` is **topologically planar** when it admits a topological planar drawing in
`ℂ`. -/
def IsTopologicallyPlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), G.IsPlanarDrawing ν γ

/-- Existential characterization of `SimpleGraph.IsTopologicallyPlanar`. -/
@[grind =]
theorem isTopologicallyPlanar_iff {G : SimpleGraph V} :
    G.IsTopologicallyPlanar ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsPlanarDrawing ν γ := Iff.rfl

/-- Every planar drawing witnesses topological planarity. -/
theorem IsPlanarDrawing.isTopologicallyPlanar {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    G.IsTopologicallyPlanar := ⟨ν, γ, hD⟩

private lemma mem_range_edge_breakdown {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) {z : ℂ} (hz : z ∈ range (γ h)) :
    z ∈ γ h '' Ioo (0 : unitInterval) 1 ∨ z = ν u ∨ z = ν v := by
  by_cases hzu : z = ν u
  · exact Or.inr (Or.inl hzu)
  · by_cases hzv : z = ν v
    · exact Or.inr (Or.inr hzv)
    · exact Or.inl ((_root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h)) ▸
        ⟨hz, fun hm ↦ hm.elim hzu hzv⟩)

/-- A placed vertex `ν w` distinct from both endpoints `u` and `v` of an edge `h : G.Adj u v`
cannot lie on the closed edge trace `Set.range (γ h)`. -/
theorem IsPlanarDrawing.vertex_notMem_range {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v w : V} (h : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    ν w ∉ range (γ h) := fun hz ↦
  (mem_range_edge_breakdown hD h hz).elim (hD.vertex_notMem_image_Ioo h w)
    fun heq ↦ heq.elim (fun e ↦ hwu (hD.injective_vertex e)) (fun e ↦ hwv (hD.injective_vertex e))

/-- Any point common to the closed traces of two distinct unoriented edges `s(u, v) ≠ s(u', v')`
in a planar drawing must be a placed endpoint of both edges. -/
theorem IsPlanarDrawing.endpoints_of_mem_inter_range {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v'))
    {z : ℂ} (hz : z ∈ range (γ h)) (hz' : z ∈ range (γ h')) :
    (z = ν u ∨ z = ν v) ∧ (z = ν u' ∨ z = ν v') := by
  rcases mem_range_edge_breakdown hD h hz with hioo | rfl | rfl
  · rcases mem_range_edge_breakdown hD h' hz' with hioo' | rfl | rfl
    · exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo h h' hne) hioo hioo').elim
    · exact (hD.vertex_notMem_image_Ioo h u' hioo).elim
    · exact (hD.vertex_notMem_image_Ioo h v' hioo).elim
  · rcases mem_range_edge_breakdown hD h' hz' with hioo' | heq | heq
    · exact (hD.vertex_notMem_image_Ioo h' u hioo').elim
    · exact ⟨Or.inl rfl, Or.inl heq⟩
    · exact ⟨Or.inl rfl, Or.inr heq⟩
  · rcases mem_range_edge_breakdown hD h' hz' with hioo' | heq | heq
    · exact (hD.vertex_notMem_image_Ioo h' v hioo').elim
    · exact ⟨Or.inr rfl, Or.inl heq⟩
    · exact ⟨Or.inr rfl, Or.inr heq⟩

/-- In a planar drawing, the open interior `γ h '' Set.Ioo 0 1` of an edge is disjoint from the
closed trace `Set.range (γ h')` of every distinct unoriented edge `s(u, v) ≠ s(x, y)`. -/
theorem IsPlanarDrawing.disjoint_image_Ioo_range_of_ne {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v x y : V} (h : G.Adj u v) (h' : G.Adj x y) (hne : s(u, v) ≠ s(x, y)) :
    Disjoint (γ h '' Ioo (0 : unitInterval) 1) (range (γ h')) := by
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rcases mem_range_edge_breakdown hD h' hz2 with h2_ioo | rfl | rfl
  · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo h h' hne) hz1 h2_ioo
  · exact hD.vertex_notMem_image_Ioo h x hz1
  · exact hD.vertex_notMem_image_Ioo h y hz1

/-- Vertex-disjoint edges `{u, v} ∩ {u', v'} = ∅` in a planar drawing have disjoint closed traces
`Set.range (γ h)` and `Set.range (γ h')`. -/
theorem IsPlanarDrawing.disjoint_range_of_disjoint_pair {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v')
    (hdisj : Disjoint ({u, v} : Set V) {u', v'}) :
    Disjoint (range (γ h)) (range (γ h')) := by
  have hne : s(u, v) ≠ s(u', v') := fun heq ↦
    Set.disjoint_left.mp hdisj (mem_insert u {v})
      (by simpa [Sym2.mem_iff] using (heq ▸ Sym2.mem_mk_left u v : u ∈ s(u', v')))
  refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
  obtain ⟨rfl | rfl, heq | heq⟩ := hD.endpoints_of_mem_inter_range h h' hne hz hz'
  · exact Set.disjoint_left.mp hdisj (mem_insert u {v})
      (hD.injective_vertex heq ▸ mem_insert u' {v'})
  · exact Set.disjoint_left.mp hdisj (mem_insert u {v})
      (hD.injective_vertex heq ▸ mem_insert_of_mem u' rfl)
  · exact Set.disjoint_left.mp hdisj (mem_insert_of_mem u rfl)
      (hD.injective_vertex heq ▸ mem_insert u' {v'})
  · exact Set.disjoint_left.mp hdisj (mem_insert_of_mem u rfl)
      (hD.injective_vertex heq ▸ mem_insert_of_mem u' rfl)

private lemma trans_injective_of_inter_eq_singleton {X : Type*} [TopologicalSpace X]
    {x y z : X} {γ₁ : _root_.Path x y} {γ₂ : _root_.Path y z}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hinter : range γ₁ ∩ range γ₂ = {y}) :
    Injective (γ₁.trans γ₂) := by
  intro s t hst
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h := congrArg Subtype.val (hγ₁ hst); exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (s : ℝ), _⟩ = y :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, hst.symm⟩⟩)
    have hs1 : 2 * (s : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have ht0 : 2 * (t : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.symm.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (t : ℝ), _⟩ = y :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, hst⟩⟩)
    have ht1 : 2 * (t : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have hs0 : 2 * (s : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have h := congrArg Subtype.val (hγ₂ hst); exact Subtype.ext (by linarith)

/-- Continuous path in `ℂ` obtained by concatenating the edge arcs `γ` along a combinatorial walk
`p : G.Walk u v`. -/
noncomputable def walkPath {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    ∀ {u v : V}, G.Walk u v → _root_.Path (ν u) (ν v)
  | _, _, .nil => _root_.Path.refl _
  | _, _, .cons h .nil => γ h
  | _, _, .cons h (.cons h' p) => (γ h).trans (walkPath γ (.cons h' p))

/-- The walk path along the trivial walk `SimpleGraph.Walk.nil` at `u` is `Path.refl (ν u)`. -/
@[simp, grind =]
theorem walkPath_nil {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (u : V) :
    walkPath γ (.nil : G.Walk u u) = _root_.Path.refl (ν u) := by rfl

/-- The walk path along a single-edge walk `SimpleGraph.Walk.cons h .nil` is the edge arc
`γ h`. -/
@[simp, grind =]
theorem walkPath_cons_nil {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u v : V} (h : G.Adj u v) :
    walkPath γ (.cons h .nil) = γ h := by rfl

/-- The walk path along a multi-edge walk concatenates the leading edge arc `γ h` with the
remaining walk path. -/
@[simp, grind =]
theorem walkPath_cons_cons {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u v w x : V}
    (h : G.Adj u v) (h' : G.Adj v w) (p : G.Walk w x) :
    walkPath γ (.cons h (.cons h' p)) = (γ h).trans (walkPath γ (.cons h' p)) := by rfl

private lemma mem_range_walkPath_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    ∀ {u v : V} (p : G.Walk u v) {z : ℂ},
      z ∈ range (walkPath γ p) ↔
        z = ν u ∨ ∃ (a b : V) (hab : G.Adj a b), s(a, b) ∈ p.edges ∧ z ∈ range (γ hab)
  | _, _, .nil, _ => by simp
  | u, w, .cons h .nil, z => by
    simp only [walkPath_cons_nil, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun hz ↦ Or.inr ⟨u, w, h, rfl, hz⟩, ?_⟩
    rintro (rfl | ⟨a, b, hab, heq, hz⟩)
    · exact (γ h).source_mem_range
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · rwa [← hD.range_symm h]
  | u, _, .cons (v := w) h (.cons h' q), z => by
    rw [walkPath_cons_cons, _root_.Path.trans_range, mem_union,
      mem_range_walkPath_iff hD (.cons h' q)]
    simp only [Walk.edges_cons, List.mem_cons]
    refine ⟨?_, ?_⟩
    · rintro (hz | rfl | ⟨a, b, hab, he, hz⟩)
      · exact Or.inr ⟨u, w, h, Or.inl rfl, hz⟩
      · exact Or.inr ⟨u, w, h, Or.inl rfl, (γ h).target_mem_range⟩
      · exact Or.inr ⟨a, b, hab, Or.inr he, hz⟩
    · rintro (rfl | ⟨a, b, hab, heq | he, hz⟩)
      · exact Or.inl (γ h).source_mem_range
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hz
        · left; rwa [← hD.range_symm h]
      · exact Or.inr (Or.inr ⟨a, b, hab, he, hz⟩)

/-- Along any simple graph path `p : G.Walk u v` (`hp : p.IsPath`) with distinct endpoints `u ≠ v`
in a planar drawing, the concatenated arc `walkPath γ p` is injective on `unitInterval`. -/
theorem IsPlanarDrawing.injective_walkPath {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → u ≠ v → Injective (walkPath γ p)
  | _, _, .nil, _, huv => (huv rfl).elim
  | _, _, .cons h .nil, _, _ => hD.injective_arc h
  | u, v, .cons (v := w) h (.cons h' q), hp, _ => by
    rw [Walk.cons_isPath_iff] at hp
    rcases hp with ⟨hp', hu_not_mem⟩
    have hwv : w ≠ v := fun hwv_eq ↦ by
      subst hwv_eq; exact ((Walk.cons_isPath_iff h' q).mp hp').2 (Walk.end_mem_support q)
    refine trans_injective_of_inter_eq_singleton (hD.injective_arc h)
      (hD.injective_walkPath hp' hwv) (Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_)
    · rw [mem_range_walkPath_iff hD] at hz2
      rcases hz2 with rfl | ⟨a, b, hab, he, hz_ab⟩
      · exact mem_singleton_iff.mpr rfl
      · have hne_edge : s(u, w) ≠ s(a, b) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu_not_mem ((Walk.cons h' q).fst_mem_support_of_mem_edges he)
          · exact hu_not_mem ((Walk.cons h' q).snd_mem_support_of_mem_edges he)
        obtain ⟨rfl | rfl, heq | heq⟩ :=
          hD.endpoints_of_mem_inter_range h hab hne_edge hz1 hz_ab
        · exact (hu_not_mem
            (hD.injective_vertex heq ▸ (Walk.cons h' q).fst_mem_support_of_mem_edges he)).elim
        · exact (hu_not_mem
            (hD.injective_vertex heq ▸ (Walk.cons h' q).snd_mem_support_of_mem_edges he)).elim
        · exact mem_singleton_iff.mpr rfl
        · exact mem_singleton_iff.mpr rfl
    · rintro _ rfl
      exact ⟨(γ h).target_mem_range, (mem_range_walkPath_iff hD _).mpr (Or.inl rfl)⟩

/-- Open-interior decomposition of `walkPath γ p` for a simple path `p : G.Walk u v` (`u ≠ v`) in a
planar drawing: `z ∈ walkPath γ p '' (0, 1)` iff `z` is an internal vertex `ν x` of `p` or belongs
to the open interior `γ hab '' (0, 1)` of an edge of `p`. -/
theorem IsPlanarDrawing.mem_walkPath_image_Ioo_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) {z : ℂ} :
    z ∈ walkPath γ p '' Ioo (0 : unitInterval) 1 ↔
      (∃ x ∈ p.support, x ≠ u ∧ x ≠ v ∧ z = ν x) ∨
        ∃ (a b : V) (hab : G.Adj a b),
          s(a, b) ∈ p.edges ∧ z ∈ γ hab '' Ioo (0 : unitInterval) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_walkPath hp huv),
    mem_sdiff, mem_range_walkPath_iff hD, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | ⟨a, b, hab, he, hz_ab⟩, hzu, hzv⟩
    · exact (hzu rfl).elim
    · rcases mem_range_edge_breakdown hD hab hz_ab with hioo | rfl | rfl
      · exact Or.inr ⟨a, b, hab, he, hioo⟩
      · exact Or.inl ⟨a, p.fst_mem_support_of_mem_edges he,
          fun hau ↦ hzu (congrArg ν hau), fun hav ↦ hzv (congrArg ν hav), rfl⟩
      · exact Or.inl ⟨b, p.snd_mem_support_of_mem_edges he,
          fun hbu ↦ hzu (congrArg ν hbu), fun hbv ↦ hzv (congrArg ν hbv), rfl⟩
  · rintro (⟨x, hx, hxu, hxv, rfl⟩ | ⟨a, b, hab, he, hioo⟩)
    · refine ⟨?_, hD.injective_vertex.ne hxu, hD.injective_vertex.ne hxv⟩
      cases p with
      | nil => exact (huv rfl).elim
      | cons h q =>
        obtain ⟨e, he, hxe⟩ :=
          (Walk.mem_support_iff_exists_mem_edges_of_not_nil Walk.not_nil_cons).mp hx
        refine Sym2.ind (fun a b he hxe ↦ ?_) e he hxe
        have hab : G.Adj a b := Walk.edges_subset_edgeSet (Walk.cons h q) he
        rcases Sym2.mem_iff.mp hxe with hxa | hxb
        · exact Or.inr ⟨a, b, hab, he, hxa ▸ (γ hab).source_mem_range⟩
        · exact Or.inr ⟨a, b, hab, he, hxb ▸ (γ hab).target_mem_range⟩
    · exact ⟨Or.inr ⟨a, b, hab, he, image_subset_range _ _ hioo⟩,
        fun hzu ↦ hD.vertex_notMem_image_Ioo hab u (hzu ▸ hioo),
        fun hzv ↦ hD.vertex_notMem_image_Ioo hab v (hzv ▸ hioo)⟩

end DefsAndArcs

section Permanence

variable {W V : Type*}

/-- Restricting a planar drawing of `G` to a spanning subgraph `H ≤ G` yields a planar drawing of
`H`. -/
theorem IsPlanarDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    H.IsPlanarDrawing ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc (hle h),
    fun _ _ h ↦ hD.range_symm (hle h),
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (hle h) w,
    fun _ _ _ _ h h' hne ↦ hD.disjoint_image_Ioo (hle h) (hle h') hne⟩

/-- Pulling a planar drawing of `G` back along a subgraph copy `f : Copy H G` yields a planar
drawing of `H`. -/
theorem IsPlanarDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) :
    H.IsPlanarDrawing (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) := by
  refine ⟨hD.injective_vertex.comp f.injective,
    fun _ _ h ↦ hD.injective_arc (f.toHom.map_adj h),
    fun _ _ h ↦ hD.range_symm (f.toHom.map_adj h),
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (f.toHom.map_adj h) (f w), ?_⟩
  intro u v u' v' h h' hne
  refine hD.disjoint_image_Ioo (f.toHom.map_adj h) (f.toHom.map_adj h') fun heq ↦ hne ?_
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [f.injective h1, f.injective h2]
  · rw [f.injective h1, f.injective h2, Sym2.eq_swap]

/-- Topological planarity pulls back along subgraph copies `Copy H G`. -/
theorem Copy.isTopologicallyPlanar {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    (hG : G.IsTopologicallyPlanar) : H.IsTopologicallyPlanar :=
  let ⟨_, _, hD⟩ := hG; ⟨_, _, hD.comap_copy f⟩

/-- Every induced subgraph `G.induce s` of a topologically planar graph `G` is topologically
planar. -/
theorem IsTopologicallyPlanar.induce {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (s : Set V) : (G.induce s).IsTopologicallyPlanar :=
  (Copy.induce G s).isTopologicallyPlanar hG

end Permanence

end SimpleGraph

end
