/- Adapted for LeanAportes: the declarations of `PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/Combinatorics/StructuralDecomposition/CrossingNumber.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import LeanAportes.Erdos1208.Vendor.PaperLib.Topology.Path.Arc

set_option maxSynthPendingDepth 3

@[expose] public section

namespace SimpleGraph

open Complex Function Set
open scoped unitInterval

section GoodDrawings

variable {V W : Type*}

/-- A **good topological drawing** of `G` in `ℂ` consists of an injective placement `ν : V → ℂ`
and injective, reversal-symmetric paths `γ h : Path (ν u) (ν v)` whose open interiors avoid all
placed vertices and are pairwise disjoint across distinct incident edges. -/
def IsGoodDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)

section GoodDrawingAccessors

variable {G : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

/-- Vertex placement injectivity in a good drawing. -/
theorem IsGoodDrawing.injective_vertex (hD : G.IsGoodDrawing ν γ) : Injective ν := hD.1

/-- Edge-arc injectivity in a good drawing. -/
theorem IsGoodDrawing.injective_arc (hD : G.IsGoodDrawing ν γ) {u v : V} (h : G.Adj u v) :
    Injective (γ h) := hD.2.1 h

/-- Reversal symmetry of closed edge-arc traces in a good drawing. -/
theorem IsGoodDrawing.range_symm (hD : G.IsGoodDrawing ν γ) {u v : V} (h : G.Adj u v) :
    range (γ h.symm) = range (γ h) := hD.2.2.1 h

/-- No placed vertex lies in any open edge interior of a good drawing. -/
theorem IsGoodDrawing.vertex_notMem_image_Ioo (hD : G.IsGoodDrawing ν γ) {u v : V}
    (h : G.Adj u v) (w : V) : ν w ∉ γ h '' Ioo (0 : I) 1 := hD.2.2.2.1 h w

/-- Distinct incident edges in a good drawing have disjoint open interiors. -/
theorem IsGoodDrawing.disjoint_image_Ioo_of_incident (hD : G.IsGoodDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v'))
    (hinc : ∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) :
    Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := hD.2.2.2.2 h h' hne hinc

/-- Restricting a good drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsGoodDrawing.mono {H : SimpleGraph V} (hle : H ≤ G) (hD : G.IsGoodDrawing ν γ) :
    H.IsGoodDrawing ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc (hle h), fun _ _ h ↦ hD.range_symm (hle h),
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (hle h) w,
    fun _ _ _ _ h h' hne hinc ↦ hD.disjoint_image_Ioo_of_incident (hle h) (hle h') hne hinc⟩

/-- Pulling a good drawing of `G` back along an injective map `f : W → V`. -/
theorem IsGoodDrawing.comap (hD : G.IsGoodDrawing ν γ) {f : W → V} (hf : Injective f) :
    (G.comap f).IsGoodDrawing (ν ∘ f) (fun _ _ h ↦ γ h) := by
  refine ⟨hD.injective_vertex.comp hf, fun _ _ h ↦ hD.injective_arc h,
    fun _ _ h ↦ hD.range_symm h, fun _ _ h w ↦ hD.vertex_notMem_image_Ioo h (f w), ?_⟩
  intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
  refine hD.disjoint_image_Ioo_of_incident h h' (fun heq ↦ hne ?_)
    ⟨f w, by simpa using Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩,
      by simpa using Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

/-- Restricting a good drawing of `G` to an induced subgraph `G.induce s`. -/
theorem IsGoodDrawing.induce (hD : G.IsGoodDrawing ν γ) (s : Set V) :
    (G.induce s).IsGoodDrawing (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) :=
  hD.comap Subtype.val_injective

end GoodDrawingAccessors

/-- Symmetric crossing relation on unordered pairs of edges of `G` in a drawing `(ν, γ)`. -/
def EdgePairCrosses (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)) : Prop :=
  ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)).Nonempty

/-- In a good drawing of `G`, any two crossing edges have disjoint endpoint sets. -/
theorem IsGoodDrawing.disjoint_of_edgePairCrosses {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {e₁ e₂ : Sym2 V} (hcross : G.EdgePairCrosses ν γ s(e₁, e₂)) (w : V) :
    ¬ (w ∈ e₁ ∧ w ∈ e₂) := by
  rintro ⟨hw₁, hw₂⟩
  obtain ⟨u, v, u', v', h, h', hp, hne, hint⟩ := hcross
  have hinc : ∃ x : V, x ∈ s(u, v) ∧ x ∈ s(u', v') := by
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w, hw₁, hw₂⟩
    · exact ⟨w, hw₂, hw₁⟩
  exact Set.not_nonempty_empty
    (Set.disjoint_iff_inter_eq_empty.mp (hD.disjoint_image_Ioo_of_incident h h' hne hinc) ▸ hint)

/-- In a good drawing of `G`, the union of endpoints of any crossing edge pair has size `4`. -/
theorem IsGoodDrawing.ncard_endpoints_of_edgePairCrosses {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {e₁ e₂ : Sym2 V} (hcross : G.EdgePairCrosses ν γ s(e₁, e₂)) :
    {w : V | w ∈ e₁ ∨ w ∈ e₂}.ncard = 4 := by
  classical
  have hdisj := hD.disjoint_of_edgePairCrosses hcross
  obtain ⟨u, v, u', v', h, h', hp, -, -⟩ := hcross
  have he : e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet := by
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h, h'⟩
    · exact ⟨h', h⟩
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hab : a ≠ b := G.ne_of_adj he.1; have hcd : c ≠ d := G.ne_of_adj he.2
  have hac : a ≠ c := fun e ↦ hdisj a ⟨Sym2.mem_mk_left a b, e ▸ Sym2.mem_mk_left c d⟩
  have had : a ≠ d := fun e ↦ hdisj a ⟨Sym2.mem_mk_left a b, e ▸ Sym2.mem_mk_right c d⟩
  have hbc : b ≠ c := fun e ↦ hdisj b ⟨Sym2.mem_mk_right a b, e ▸ Sym2.mem_mk_left c d⟩
  have hbd : b ≠ d := fun e ↦ hdisj b ⟨Sym2.mem_mk_right a b, e ▸ Sym2.mem_mk_right c d⟩
  have hset : {w : V | w ∈ s(a, b) ∨ w ∈ s(c, d)} = ({a, b, c, d} : Finset V) := by
    ext w; simp [or_assoc]
  rw [hset, Set.ncard_coe_finset]; simp [hab, hac, had, hbc, hbd, hcd]

/-- Number of unordered pairs of distinct edges of `G` whose open interior arcs intersect. -/
noncomputable def pairCrossingCount (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : ℕ :=
  {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p}.ncard

/-- Pairwise disjoint open edge interiors imply `pairCrossingCount = 0`. -/
theorem pairCrossingCount_eq_zero_of_disjoint (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (hdisj : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'), s(u, v) ≠ s(u', v') →
      Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)) :
    G.pairCrossingCount ν γ = 0 := by
  have hempty : {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨u, v, u', v', h, h', -, hne, hint⟩
    exact Set.not_nonempty_empty (Set.disjoint_iff_inter_eq_empty.mp (hdisj h h' hne) ▸ hint)
  rw [pairCrossingCount, hempty, Set.ncard_empty]

/-- On a finite vertex type, `pairCrossingCount = 0` iff distinct edges have disjoint interiors. -/
theorem pairCrossingCount_eq_zero_iff [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    G.pairCrossingCount ν γ = 0 ↔
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'), s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := by
  refine ⟨fun h0 u v u' v' h h' hne ↦ ?_, G.pairCrossingCount_eq_zero_of_disjoint ν γ⟩
  have hempty := (Set.ncard_eq_zero (s := {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p})).mp h0
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hint
  have hmem : s(s(u, v), s(u', v')) ∈ {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p} :=
    ⟨u, v, u', v', h, h', rfl, hne, hint⟩
  rw [hempty] at hmem; exact hmem

/-- On a finite vertex type, a good drawing is planar iff its pair-crossing count is `0`. -/
theorem IsGoodDrawing.isPlanarDrawing_iff_pairCrossingCount_eq_zero [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsGoodDrawing ν γ) :
    G.IsPlanarDrawing ν γ ↔ G.pairCrossingCount ν γ = 0 := by
  rw [pairCrossingCount_eq_zero_iff]
  exact ⟨fun hP _ _ _ _ h h' hne ↦ hP.disjoint_image_Ioo h h' hne, fun hdisj ↦
    isPlanarDrawing_iff.mpr ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc h,
      fun _ _ h ↦ hD.range_symm h, fun _ _ h w ↦ hD.vertex_notMem_image_Ioo h w, hdisj⟩⟩

/-- **Pair-crossing number** $\mathrm{cr}_{\mathrm{pair}}(G) \in \mathbb{N}$ of `G`, defined as the
infimum of `G.pairCrossingCount ν γ` over all good topological drawings `(ν, γ)` in `ℂ`. -/
noncomputable def pairCrossingNumber (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsGoodDrawing ν γ ∧ G.pairCrossingCount ν γ = c}

/-- `G.pairCrossingNumber` is at most `G.pairCrossingCount ν γ` for any good drawing `(ν, γ)`. -/
theorem IsGoodDrawing.pairCrossingNumber_le {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ) :
    G.pairCrossingNumber ≤ G.pairCrossingCount ν γ := Nat.sInf_le ⟨ν, γ, hD, rfl⟩

end GoodDrawings

section UnitCircleDrawings

variable {V : Type*}

/-- Rational stereographic parameterization $t \mapsto \frac{1 - t^2}{1 + t^2} +
\frac{2t}{1 + t^2} i$ of the unit circle $S^1 \subseteq \mathbb{C}$. -/
noncomputable def unitCirclePoint (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩

@[simp, grind =]
theorem unitCirclePoint_re (t : ℝ) : (unitCirclePoint t).re = (1 - t ^ 2) / (1 + t ^ 2) := rfl

@[simp, grind =]
theorem unitCirclePoint_im (t : ℝ) : (unitCirclePoint t).im = 2 * t / (1 + t ^ 2) := rfl

@[simp]
theorem norm_unitCirclePoint (t : ℝ) : ‖unitCirclePoint t‖ = 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : ‖unitCirclePoint t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [unitCirclePoint_re, unitCirclePoint_im]
    field_simp; ring
  nlinarith [norm_nonneg (unitCirclePoint t)]

/-- The stereographic parameterization `SimpleGraph.unitCirclePoint` is injective on `ℝ`. -/
theorem unitCirclePoint_injective : Injective unitCirclePoint := by
  intro s t h
  have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
  simp only [unitCirclePoint_re, unitCirclePoint_im] at h0 h1
  have hs : 0 < 1 + s ^ 2 := by positivity
  have ht : 0 < 1 + t ^ 2 := by positivity
  field_simp at h0 h1
  rcases mul_eq_zero.mp (show (s - t) * (s + t) = 0 by linarith) with hst | hst
  · linarith
  · have : s = -t := by linarith
    subst this; nlinarith

private lemma mem_segment_image_Ioo_iff (p q z : ℂ) :
    z ∈ _root_.Path.segment p q '' Ioo (0 : I) 1 ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q = z :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
      by rw [← h, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, h]⟩⟩

private lemma segment_image_Ioo_symm (p q : ℂ) :
    _root_.Path.segment p q '' Ioo (0 : I) 1 = _root_.Path.segment q p '' Ioo (0 : I) 1 := by
  ext z; simp only [mem_segment_image_Ioo_iff]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩ <;>
    rwa [sub_sub_cancel, add_comm]

private lemma segment_image_Ioo_eq_of_mk_eq {ν : V → ℂ} {u v u' v' : V}
    (heq : s(u, v) = s(u', v')) :
    _root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1 =
      _root_.Path.segment (ν u') (ν v') '' Ioo (0 : I) 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_image_Ioo_symm (ν u) (ν v)

private lemma norm_sq_affine_comb (p q : ℂ) (t : ℝ) :
    ‖(1 - t) • p + t • q‖ ^ 2 =
      (1 - t) * ‖p‖ ^ 2 + t * ‖q‖ ^ 2 - t * (1 - t) * ‖p - q‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_lt_one_of_norm_eq_one_ioo {p q : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(1 - t) • p + t • q‖ < 1 := by
  have hdiff : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hpq)
  have htpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsq : ‖(1 - t) • p + t • q‖ ^ 2 < 1 := by rw [norm_sq_affine_comb, hp, hq]; nlinarith
  nlinarith [norm_nonneg ((1 - t) • p + t • q)]

private lemma mem_pair_of_norm_eq_one_affine_comb {p q r : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hpq : p ≠ q)
    (hr_eq : (1 - t) • p + t • q = r) : r = p ∨ r = q := by
  have hdiff : ‖p - q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
  have hsq : t * (1 - t) * ‖p - q‖ ^ 2 = 0 := by
    have h := norm_sq_affine_comb p q t; rw [hr_eq, hr, hp, hq] at h; linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hdiff) with rfl | h1
  · exact Or.inl (by simpa using hr_eq.symm)
  · exact Or.inr (by simpa [show t = 1 by linarith] using hr_eq.symm)

private lemma disjoint_segment_image_Ioo_incident {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ w, ‖ν w‖ = 1) {v u w : V} (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    Disjoint (_root_.Path.segment (ν v) (ν u) '' Ioo (0 : I) 1)
      (_root_.Path.segment (ν v) (ν w) '' Ioo (0 : I) 1) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  rw [mem_segment_image_Ioo_iff] at hz₁ hz₂
  rcases hz₁ with ⟨s, hs, rfl⟩; rcases hz₂ with ⟨t, ht, heq⟩
  have hsub : s • (ν u - ν v) = t • (ν w - ν v) := by
    have h1 := congrArg (fun x ↦ x - ν v) heq
    calc s • (ν u - ν v) = (1 - s) • ν v + s • ν u - ν v := by module
      _ = (1 - t) • ν v + t • ν w - ν v := h1.symm
      _ = t • (ν w - ν v) := by module
  have hu_eq : (1 - s⁻¹ * t) • ν v + (s⁻¹ * t) • ν w = ν u := by
    have hsmul := congrArg (fun x ↦ s⁻¹ • x) hsub
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs.1), one_smul, smul_smul] at hsmul
    calc (1 - s⁻¹ * t) • ν v + (s⁻¹ * t) • ν w = ν v + (s⁻¹ * t) • (ν w - ν v) := by module
      _ = ν v + (ν u - ν v) := by rw [← hsmul]
      _ = ν u := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine_comb (hnorm v) (hnorm w) (hnorm u) (hν.ne hvw) hu_eq with
    h1 | h2
  · exact hvu (hν h1).symm
  · exact huw (hν h2)

/-- Placing vertices injectively on `S¹ ⊆ ℂ` and drawing edges via `Path.segment` yields a good
topological drawing of `G`. -/
theorem isGoodDrawing_segment_of_norm_eq_one (G : SimpleGraph V) {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ v, ‖ν v‖ = 1) :
    G.IsGoodDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  refine ⟨hν, fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne), ?_, ?_, ?_⟩
  · intro _ _ _; dsimp only; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w hmem
    rcases (mem_segment_image_Ioo_iff (ν u) (ν v) (ν w)).mp hmem with ⟨t, ht, htw⟩
    have hlt := norm_lt_one_of_norm_eq_one_ioo (hnorm u) (hnorm v) (hν.ne h.ne) ht
    rw [htw, hnorm w] at hlt; exact lt_irrefl 1 hlt
  · intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
    obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hw₁; obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hw₂
    rw [segment_image_Ioo_eq_of_mk_eq ha, segment_image_Ioo_eq_of_mk_eq hb]
    have hwa : w ≠ a := fun hEq ↦ by subst hEq; exact h.ne (Sym2.mk_isDiag_iff.mp (by simp [ha]))
    have hwb : w ≠ b := fun hEq ↦ by subst hEq; exact h'.ne (Sym2.mk_isDiag_iff.mp (by simp [hb]))
    exact disjoint_segment_image_Ioo_incident hν hnorm hwa hwb
      fun hEq ↦ hne (ha.trans (hEq ▸ hb.symm))

/-- Every finite simple graph admits a good topological drawing in `ℂ`. -/
theorem exists_isGoodDrawing [Finite V] (G : SimpleGraph V) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsGoodDrawing ν γ := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  refine ⟨fun v ↦ unitCirclePoint (e v : ℕ), fun u v _ ↦ _root_.Path.segment _ _,
    G.isGoodDrawing_segment_of_norm_eq_one ?_ (fun _ ↦ norm_unitCirclePoint _)⟩
  exact fun u v huv ↦ e.injective (Fin.ext (Nat.cast_injective (unitCirclePoint_injective huv)))

/-- Every finite simple graph admits a good drawing attaining its pair-crossing number. -/
theorem exists_isGoodDrawing_pairCrossingCount_eq [Finite V] (G : SimpleGraph V) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsGoodDrawing ν γ ∧ G.pairCrossingCount ν γ = G.pairCrossingNumber := by
  obtain ⟨ν₀, γ₀, hD₀⟩ := G.exists_isGoodDrawing
  have hne : {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsGoodDrawing ν γ ∧ G.pairCrossingCount ν γ = c}.Nonempty := ⟨_, ν₀, γ₀, hD₀, rfl⟩
  exact Nat.sInf_mem hne

end UnitCircleDrawings

section SimpleDrawings

variable {V : Type*}

end SimpleDrawings

section ReductionAndWitnesses

variable {V : Type*}

/-- **Greedy crossing-edge deletion**: given a good drawing `(ν, γ)` of a finite simple graph `G`,
iteratively deleting one edge from each crossing pair produces a topologically planar spanning
subgraph `H ≤ G` with $|E(G)| \le |E(H)| + \mathrm{cr}_{\mathrm{pair}}(\nu, \gamma)$. -/
theorem exists_le_isTopologicallyPlanar_of_isGoodDrawing [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsGoodDrawing ν γ) :
    ∃ H ≤ G, H.IsTopologicallyPlanar ∧
      G.edgeSet.ncard ≤ H.edgeSet.ncard + G.pairCrossingCount ν γ := by
  suffices hind : ∀ c : ℕ, ∀ (G' : SimpleGraph V) (hG' : G' ≤ G),
      G'.pairCrossingCount ν (fun _ _ h ↦ γ (hG' h)) = c →
      ∃ H ≤ G', H.IsTopologicallyPlanar ∧ G'.edgeSet.ncard ≤ H.edgeSet.ncard + c from
    hind (G.pairCrossingCount ν γ) G le_rfl rfl
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro G' hG' hc
    let γ' : ∀ ⦃u v : V⦄, G'.Adj u v → _root_.Path (ν u) (ν v) := fun _ _ h ↦ γ (hG' h)
    have hD' : G'.IsGoodDrawing ν γ' := hD.mono hG'
    by_cases hne : {p : Sym2 (Sym2 V) | G'.EdgePairCrosses ν γ' p}.Nonempty
    · obtain ⟨_, u, v, u', v', h, h', rfl, hne_e, hint⟩ := hne
      let e₁ : Sym2 V := s(u, v)
      let G'' : SimpleGraph V := G'.deleteEdges {e₁}
      have hle'' : G'' ≤ G' := G'.deleteEdges_le {e₁}
      have hG'' : G'' ≤ G := hle''.trans hG'
      have hcross : G'.EdgePairCrosses ν γ' s(e₁, s(u', v')) :=
        ⟨u, v, u', v', h, h', rfl, hne_e, hint⟩
      have hlt : G''.pairCrossingCount ν (fun _ _ h ↦ γ (hG'' h)) < c := by
        rw [← hc]
        refine Set.ncard_lt_ncard ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩ (Set.toFinite _)
        · rcases hp with ⟨a, b, c', d, hab, hcd, rfl, hne_f, hint_f⟩
          exact ⟨a, b, c', d, hle'' hab, hle'' hcd, rfl, hne_f, hint_f⟩
        · obtain ⟨a, b, c', d, hab, hcd, hp, -, -⟩ := hsub hcross
          have he₁'' : e₁ ∈ G''.edgeSet := by
            rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1 ▸ hab
            · exact h1 ▸ hcd
          rw [edgeSet_deleteEdges] at he₁''; exact he₁''.2 rfl
      obtain ⟨H, hHG'', hHplan, hHcard⟩ := ih _ hlt G'' hG'' rfl
      have hdel : G''.edgeSet.ncard + 1 = G'.edgeSet.ncard := by
        rw [edgeSet_deleteEdges]
        exact Set.ncard_sdiff_singleton_add_one (show e₁ ∈ G'.edgeSet from h) (Set.toFinite _)
      exact ⟨H, hHG''.trans hle'', hHplan, by omega⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : G'.pairCrossingCount ν γ' = 0 := by rw [pairCrossingCount, hne, Set.ncard_empty]
      exact ⟨G', le_rfl,
        ((hD'.isPlanarDrawing_iff_pairCrossingCount_eq_zero).mpr h0).isTopologicallyPlanar,
        Nat.le_add_right _ _⟩

/-- Every finite simple graph `G` contains a topologically planar spanning subgraph `H ≤ G` with
$|E(G)| \le |E(H)| + \mathrm{cr}_{\mathrm{pair}}(G)$. -/
theorem exists_le_isTopologicallyPlanar_ncard_edgeSet [Finite V] (G : SimpleGraph V) :
    ∃ H ≤ G, H.IsTopologicallyPlanar ∧
      G.edgeSet.ncard ≤ H.edgeSet.ncard + G.pairCrossingNumber := by
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isGoodDrawing_pairCrossingCount_eq
  rw [← hcount]; exact exists_le_isTopologicallyPlanar_of_isGoodDrawing hD

end ReductionAndWitnesses

section BernoulliHelpers

private lemma sum_powerset_bernoulli_eq_one {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_powerset_insert hx, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun A hA ↦ ?_) ih
    have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
    have hnot : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
    have h2 : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hnot
    have h1 : (insert x s).card - A.card = s.card - A.card + 1 := by
      rw [Finset.card_insert_of_notMem hx]; omega
    have h3 : (insert x s).card - (insert x A).card = s.card - A.card := by
      rw [Finset.card_insert_of_notMem hx, h2]; omega
    rw [h3, h1, h2, pow_add, pow_add]; ring

private lemma sum_powerset_superset_bernoulli {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (T : Finset V) :
    (∑ S ∈ (Finset.univ : Finset V).powerset with T ⊆ S,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) = p ^ T.card := by
  let U : Finset V := Finset.univ \ T
  have hUcard : U.card = Fintype.card V - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hbij : (∑ S ∈ (Finset.univ : Finset V).powerset with T ⊆ S,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)) =
      ∑ A ∈ U.powerset, p ^ T.card * (p ^ A.card * (1 - p) ^ (U.card - A.card)) := by
    refine Finset.sum_bij (fun S _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ S) (subset_refl T))
    · intro S₁ hS₁ S₂ hS₂ heq; rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁.2, heq, Finset.union_sdiff_of_subset hS₂.2]
    · intro A hA
      have hdisj : Disjoint T A :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hA) disjoint_sdiff_self_right
      exact ⟨T ∪ A, by simp, Finset.union_sdiff_cancel_left hdisj⟩
    · intro S hS; rw [Finset.mem_filter] at hS
      have hcard : S.card = T.card + (S \ T).card := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hS.2]
        exact Finset.card_union_of_disjoint disjoint_sdiff_self_right
      have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
      have hsub : Fintype.card V - S.card = U.card - (S \ T).card := by omega
      rw [hsub, hcard, pow_add]; ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_bernoulli_eq_one, mul_one]

private lemma sum_powerset_bernoulli_mul_card_filter {V ι : Type*} [Fintype V] [DecidableEq V]
    (F : Finset ι) (T : ι → Finset V) (k : ℕ) (hk : ∀ i ∈ F, (T i).card = k) (p : ℝ) :
    ∑ S ∈ (Finset.univ : Finset V).powerset,
      p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) *
        ((F.filter fun i ↦ T i ⊆ S).card : ℝ) = p ^ k * (F.card : ℝ) := by
  calc
    ∑ S ∈ (Finset.univ : Finset V).powerset,
        p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) *
          ((F.filter fun i ↦ T i ⊆ S).card : ℝ) =
        ∑ S ∈ (Finset.univ : Finset V).powerset, ∑ i ∈ F,
          if T i ⊆ S then p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    _ = ∑ i ∈ F, ∑ S ∈ (Finset.univ : Finset V).powerset with T i ⊆ S,
          p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ i ∈ F, p ^ k :=
      Finset.sum_congr rfl fun i hi ↦ by rw [sum_powerset_superset_bernoulli, hk i hi]
    _ = p ^ k * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma bernoulli_induce_crossing_le_of_linear {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    (crossFinset : Finset (Sym2 (Sym2 V)))
    (hcross : ∀ q, q ∈ crossFinset ↔ G.EdgePairCrosses ν γ q) (S : Finset V)
    (hlin : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) - 3 * (Nat.card (S : Set V) : ℝ) ≤
      ((G.induce (S : Set V)).pairCrossingNumber : ℝ)) :
    ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
        3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ) ≤
      ((crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card : ℝ) := by
  have hval : Injective (Subtype.val : ↑(S : Set V) → V) := Subtype.val_injective
  have hedge : (G.induce (S : Set V)).edgeSet.ncard =
      (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hval), ← Set.ncard_coe_finset]
    congr 1; ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]
    exact ⟨fun ⟨e', he', hme⟩ ↦ by
      subst hme; induction e' using Sym2.ind with | _ a b =>
      refine ⟨he', fun v hv ↦ ?_⟩
      obtain ⟨x, -, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hv); exact x.2,
      fun ⟨he, hsub⟩ ↦ by
        induction e using Sym2.ind with | _ u v =>
        exact ⟨s(⟨u, hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))⟩,
          ⟨v, hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))⟩), he, rfl⟩⟩
  have hvert : Nat.card (S : Set V) =
      ((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; congr 1; ext v; simp
  have hcr : (G.induce (S : Set V)).pairCrossingCount (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) ≤
      (crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card := by
    have hf := Sym2.map.injective (Sym2.map.injective hval)
    rw [pairCrossingCount, ← Set.ncard_coe_finset]
    refine (Set.ncard_image_of_injective _ hf).symm.trans_le
      (Set.ncard_le_ncard ?_ (Finset.finite_toSet _))
    rintro _ ⟨_, ⟨u, v, u', v', h, h', rfl, hne, hint⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, hcross]
    have hne' : s(u.1, v.1) ≠ s(u'.1, v'.1) := fun heq ↦ hne (by
      rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [Subtype.ext r1, Subtype.ext r2]
      · rw [Subtype.ext r1, Subtype.ext r2, Sym2.eq_swap])
    refine ⟨⟨u.1, v.1, u'.1, v'.1, h, h', by simp, hne', hint⟩, fun w hw ↦ ?_⟩
    simp only [Finset.mem_biUnion, Sym2.mem_toFinset] at hw
    rcases hw with ⟨e, he, hwe⟩
    obtain ⟨_, -, rfl⟩ := Sym2.mem_map.mp he; obtain ⟨x, -, rfl⟩ := Sym2.mem_map.mp hwe; exact x.2
  rw [← hedge, ← hvert]
  exact hlin.trans
    ((Nat.cast_le.mpr (hD.induce (S : Set V)).pairCrossingNumber_le).trans (Nat.cast_le.mpr hcr))

end BernoulliHelpers

section CrossingLemma

variable {V : Type*}

/-- Every finite simple graph `G` with `3 ≤ Nat.card V` satisfies
$|E(G)| + 6 \le \mathrm{cr}_{\mathrm{pair}}(G) + 3 |V|$. -/
theorem ncard_edgeSet_add_six_le_pairCrossingNumber [Finite V] (G : SimpleGraph V)
    (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ G.pairCrossingNumber + 3 * Nat.card V := by
  obtain ⟨H, -, hHplan, hHcard⟩ := G.exists_le_isTopologicallyPlanar_ncard_edgeSet
  have hEuler := hHplan.ncard_edgeSet_add_six_le hV; omega

/-- Every finite simple graph `G` satisfies $|E(G)| \le \mathrm{cr}_{\mathrm{pair}}(G) + 3 |V|$. -/
theorem ncard_edgeSet_le_pairCrossingNumber_add_three_mul [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ G.pairCrossingNumber + 3 * Nat.card V := by
  by_cases hV : 3 ≤ Nat.card V
  · have h6 := ncard_edgeSet_add_six_le_pairCrossingNumber G hV; omega
  · cases nonempty_fintype V; classical
    have hle : G.edgeSet.ncard ≤
        ((Finset.univ : Finset (V × V)).image fun p ↦ s(p.1, p.2)).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun e _ ↦ ?_) (Finset.finite_toSet _)
      induction e using Sym2.ind with | _ u v =>
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)
    have hcard : G.edgeSet.ncard ≤ Nat.card V * Nat.card V :=
      hle.trans (Finset.card_image_le.trans (by simp [Nat.card_eq_fintype_card]))
    have hmul : Nat.card V * Nat.card V ≤ 3 * Nat.card V := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Real-valued linear pair-crossing bound: $|E(G)| - 3 |V| \le \mathrm{cr}_{\mathrm{pair}}(G)$. -/
theorem sub_three_mul_le_pairCrossingNumber [Finite V] (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) - 3 * (Nat.card V : ℝ) ≤ (G.pairCrossingNumber : ℝ) := by
  have hcast : (G.edgeSet.ncard : ℝ) ≤ (G.pairCrossingNumber : ℝ) + 3 * (Nat.card V : ℝ) := by
    exact_mod_cast ncard_edgeSet_le_pairCrossingNumber_add_three_mul G
  linarith

/-- **Bernoulli random-induced-subgraph crossing inequality**: for every finite simple graph `G`
and sampling probability `p ∈ [0, 1]`,
$p^2 |E(G)| - 3 p |V| \le p^4 \mathrm{cr}_{\mathrm{pair}}(G)$. -/
theorem bernoulli_pairCrossingNumber_ineq [Finite V] (G : SimpleGraph V)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p ^ 2 * (G.edgeSet.ncard : ℝ) - 3 * p * (Nat.card V : ℝ) ≤
      p ^ 4 * (G.pairCrossingNumber : ℝ) := by
  cases nonempty_fintype V; classical
  obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isGoodDrawing_pairCrossingCount_eq
  let crossFinset : Finset (Sym2 (Sym2 V)) :=
    (Set.toFinite {q : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ q}).toFinset
  have hcross : ∀ q, q ∈ crossFinset ↔ G.EdgePairCrosses ν γ q := fun q ↦ Set.Finite.mem_toFinset _
  have hcr_card : crossFinset.card = G.pairCrossingNumber :=
    (Set.ncard_coe_finset crossFinset).symm.trans
      ((congrArg Set.ncard (Set.Finite.coe_toFinset _)).trans hcount)
  let w : Finset V → ℝ := fun S ↦ p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)
  have hsum : ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        (((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ)) ≤
      ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        ((crossFinset.filter fun q ↦ q.toFinset.biUnion Sym2.toFinset ⊆ S).card : ℝ) :=
    Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left
      (bernoulli_induce_crossing_le_of_linear hD crossFinset hcross S
        (sub_three_mul_le_pairCrossingNumber (G.induce (S : Set V))))
      (mul_nonneg (pow_nonneg hp₀ S.card) (pow_nonneg (sub_nonneg.mpr hp₁) _))
  have he2 := sum_powerset_bernoulli_mul_card_filter G.edgeFinset Sym2.toFinset 2
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have hset : s(u, v).toFinset = {u, v} := by ext x; simp
      rw [hset, Finset.card_pair (G.ne_of_adj (mem_edgeFinset.mp he))]) p
  have hv1 := sum_powerset_bernoulli_mul_card_filter (Finset.univ : Finset V)
    (fun v ↦ ({v} : Finset V)) 1 (fun _ _ ↦ Finset.card_singleton _) p
  have hq4 := sum_powerset_bernoulli_mul_card_filter crossFinset
    (fun q ↦ q.toFinset.biUnion Sym2.toFinset) 4
    (fun q hq ↦ by
      obtain ⟨u, v, u', v', h, h', rfl, hne, hint⟩ := (hcross q).mp hq
      have hc : G.EdgePairCrosses ν γ s(s(u, v), s(u', v')) := ⟨u, v, u', v', h, h', rfl, hne, hint⟩
      rw [← Set.ncard_coe_finset, ← hD.ncard_endpoints_of_edgePairCrosses hc]
      congr 1; ext x; simp) p
  have hm : G.edgeSet.ncard = G.edgeFinset.card := by rw [← coe_edgeFinset G, Set.ncard_coe_finset]
  have hn : Nat.card V = (Finset.univ : Finset V).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hsub : ∑ S ∈ (Finset.univ : Finset V).powerset, w S *
        (((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) -
          3 * (((Finset.univ : Finset V).filter fun v ↦ ({v} : Finset V) ⊆ S).card : ℝ)) =
      p ^ 2 * (G.edgeSet.ncard : ℝ) - 3 * p * (Nat.card V : ℝ) := by
    rw [pow_one] at hv1
    rw [hm, hn, mul_assoc (3 : ℝ) p, ← he2, ← hv1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by dsimp [w]; ring
  dsimp [w] at hsum hsub; rw [hsub, hq4, hcr_card] at hsum; exact hsum

/-- **Crossing Lemma (integral pair-crossing form)**: if $|E(G)| \ge 4 |V|$ on a finite simple
graph `G`, then $|E(G)|^3 \le 64 \, \mathrm{cr}_{\mathrm{pair}}(G) \, |V|^2$. -/
theorem ncard_edgeSet_pow_three_le_pairCrossingNumber [Finite V] (G : SimpleGraph V)
    (h : 4 * Nat.card V ≤ G.edgeSet.ncard) :
    G.edgeSet.ncard ^ 3 ≤ 64 * G.pairCrossingNumber * Nat.card V ^ 2 := by
  by_cases hn : Nat.card V = 0
  · cases nonempty_fintype V
    have : IsEmpty V := by rwa [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hn
    have hempty : G.edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
    simp [hempty]
  · have hn_pos : (0 : ℝ) < Nat.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hm_ge : 4 * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast h
    have hm_pos : (0 : ℝ) < G.edgeSet.ncard := by linarith
    let p : ℝ := 4 * (Nat.card V : ℝ) / (G.edgeSet.ncard : ℝ)
    have hp_mul : p * (G.edgeSet.ncard : ℝ) = 4 * (Nat.card V : ℝ) :=
      div_mul_cancel₀ _ hm_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right
      (bernoulli_pairCrossingNumber_ineq G (by positivity) ((div_le_one hm_pos).mpr hm_ge))
      (pow_nonneg hm_pos.le 4)
    have hpoly : 4 * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 ≤
        4 * (Nat.card V : ℝ) ^ 2 * (64 * (G.pairCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2) := by
      calc 4 * (Nat.card V : ℝ) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 =
            (4 * (Nat.card V : ℝ)) ^ 2 * (G.edgeSet.ncard : ℝ) ^ 3 -
              3 * (4 * (Nat.card V : ℝ)) * (Nat.card V : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 := by ring
        _ = (p ^ 2 * (G.edgeSet.ncard : ℝ) - 3 * p * (Nat.card V : ℝ)) *
              (G.edgeSet.ncard : ℝ) ^ 4 := by rw [← hp_mul]; ring
        _ ≤ p ^ 4 * (G.pairCrossingNumber : ℝ) * (G.edgeSet.ncard : ℝ) ^ 4 := hmul
        _ = (p * (G.edgeSet.ncard : ℝ)) ^ 4 * (G.pairCrossingNumber : ℝ) := by ring
        _ = 4 * (Nat.card V : ℝ) ^ 2 *
              (64 * (G.pairCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2) := by rw [hp_mul]; ring
    have hreal : (G.edgeSet.ncard : ℝ) ^ 3 ≤
        64 * (G.pairCrossingNumber : ℝ) * (Nat.card V : ℝ) ^ 2 :=
      le_of_mul_le_mul_left hpoly (by positivity)
    exact_mod_cast hreal

end CrossingLemma

end SimpleGraph
