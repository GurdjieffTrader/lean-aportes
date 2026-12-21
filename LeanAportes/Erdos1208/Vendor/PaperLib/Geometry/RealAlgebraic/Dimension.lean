/- Adapted for LeanAportes: the declarations of `PaperLib.Geometry.RealAlgebraic.Dimension` that the proof of
`Erdos1208.erdos_1208.lower_bound_plane` uses, copied from https://github.com/google-deepmind/formal-papers
(commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, file `PaperLib/Geometry/RealAlgebraic/Dimension.lean`) under the Apache License 2.0; the other declarations were removed
and the imports renamed. Module docstrings were removed too. -/
module

public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.CAD.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Projection
import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic
import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Formula
import LeanAportes.Erdos1208.Vendor.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Strata

set_option maxSynthPendingDepth 3

public section

open Function MvPolynomial Set Topology

namespace TauCeti

section BoundaryDimensionDrop

variable {n : ℕ}

/-- Every singleton in `Fin n → ℝ` has semialgebraic dimension `0`. -/
@[simp]
theorem semialgebraicDim_singleton (x : Fin n → ℝ) :
    semialgebraicDim ({x} : Set (Fin n → ℝ)) = 0 := by
  simpa using semialgebraicDim_eq_of_isOpenEmbedding (singleton_nonempty x)
    (Homeomorph.homeomorphOfUnique ({x} : Set (Fin n → ℝ)) (Fin 0 → ℝ)).isOpenEmbedding

/-- Any finite subset of `Fin n → ℝ` has semialgebraic dimension at most `0`. -/
theorem semialgebraicDim_le_zero_of_finite {s : Set (Fin n → ℝ)} (hs : s.Finite) :
    semialgebraicDim s ≤ 0 := by
  have := hs.to_subtype
  rw [show s = ⋃ x : s, ({x.1} : Set (Fin n → ℝ)) by ext; simp,
    semialgebraicDim_iUnion_of_isLocallyClosed fun _ ↦ isClosed_singleton.isLocallyClosed]
  exact iSup_le fun x ↦ (semialgebraicDim_singleton x.1).le

/-- Every nonempty subset of `Fin n → ℝ` has natural-number semialgebraic dimension `d ≤ n`. -/
theorem exists_natCast_eq_semialgebraicDim {s : Set (Fin n → ℝ)} (hne : s.Nonempty) :
    ∃ d ≤ n, semialgebraicDim s = d := by
  have hle := semialgebraicDim_le s
  cases hdim : semialgebraicDim s using WithBot.recBotCoe with
  | bot => exact (semialgebraicDim_eq_bot_iff.not.2 hne.ne_empty hdim).elim
  | coe a =>
    obtain ⟨d, rfl, hdn⟩ := ENat.le_natCast_iff.1 (by exact_mod_cast hdim ▸ hle : a ≤ (n : ℕ∞))
    exact ⟨d, hdn, rfl⟩

/-- A semialgebraic subset of `Fin n → ℝ` is finite if and only if its dimension is at most `0`. -/
theorem IsSemialgebraic.finite_iff_semialgebraicDim_le_zero {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : s.Finite ↔ semialgebraicDim s ≤ 0 := by
  refine ⟨semialgebraicDim_le_zero_of_finite, fun h ↦ ?_⟩
  obtain ⟨𝒞, h𝒞, hsub⟩ := hs.exists_isCAD_subset_or_disjoint
  rw [← h𝒞.sUnion_sep_subset hsub]
  refine (h𝒞.finite.subset (sep_subset _ _)).sUnion fun E hE ↦ ?_
  obtain ⟨d, hdim, f, hf⟩ := h𝒞.exists_semialgebraicDim_eq hE.1
  obtain rfl : d = 0 := by
    exact_mod_cast le_antisymm (hdim ▸ (semialgebraicDim_mono hE.2).trans h) (Nat.cast_nonneg d)
  exact Set.Subsingleton.finite fun x hx y hy ↦
    congrArg Subtype.val (hf.injective (Subsingleton.elim (f ⟨x, hx⟩) (f ⟨y, hy⟩)))

end BoundaryDimensionDrop

section FiberDimensionFormula

variable {n m : ℕ}

private lemma eq_natCast_of_add_one_eq {x : WithBot ℕ∞} {e : ℕ}
    (h : x + 1 = (e : WithBot ℕ∞)) : ∃ d : ℕ, e = d + 1 ∧ x = d := by
  cases x using WithBot.recBotCoe with
  | bot => exact (WithBot.bot_ne_coe (h : (⊥ : WithBot ℕ∞) = (e : WithBot ℕ∞))).elim
  | coe a => cases a using ENat.recTopCoe with
    | top => exact (ENat.top_ne_natCast e (top_add (1 : ℕ∞) ▸ WithBot.coe_inj.1 h)).elim
    | coe d => exact ⟨d, (by exact_mod_cast h : d + 1 = e).symm, rfl⟩

/-- For `d > n`, `{y | semialgebraicDim (s ∩ f ⁻¹' {y}) = d}` is empty. -/
theorem setOf_semialgebraicDim_fiber_eq_empty_of_lt {β : Type*} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → β) {d : ℕ} (hd : n < d) :
    {y : β | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} = ∅ := by
  ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hy
  have hle : (d : WithBot ℕ∞) ≤ n := hy ▸ semialgebraicDim_le (s ∩ f ⁻¹' {y})
  have : d ≤ n := by exact_mod_cast hle
  omega

/-- The image `f '' s` of `s ⊆ Fin n → ℝ` decomposes into fiber-dimension strata for `0 ≤ d ≤ n`. -/
theorem image_eq_biUnion_range_setOf_semialgebraicDim_fiber_eq {β : Type*} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → β) :
    f '' s = ⋃ d ∈ Finset.range (n + 1), {y : β | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} := by
  ext y; simp only [mem_image, mem_iUnion, Finset.mem_range, mem_ofPred_eq]
  refine ⟨fun ⟨x, hxs, hfx⟩ ↦ ?_, fun ⟨d, _, hd⟩ ↦ ?_⟩
  · subst hfx
    obtain ⟨d, hdn, hd⟩ := exists_natCast_eq_semialgebraicDim (s := s ∩ f ⁻¹' {f x}) ⟨x, hxs, rfl⟩
    exact ⟨d, Nat.lt_succ_of_le hdn, hd⟩
  · obtain ⟨x, hxs, hfx⟩ : (s ∩ f ⁻¹' {y}).Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦
      WithBot.bot_ne_coe ((semialgebraicDim_empty (n := n)).symm.trans (h0 ▸ hd))
    exact ⟨x, hxs, hfx⟩

/-- The image `f '' s` of `s ⊆ Fin n → ℝ` equals the union of all natural-number fiber strata. -/
theorem image_eq_iUnion_setOf_semialgebraicDim_fiber_eq {β : Type*} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → β) :
    f '' s = ⋃ d : ℕ, {y : β | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} := by
  rw [image_eq_biUnion_range_setOf_semialgebraicDim_fiber_eq]
  ext y; simp only [mem_iUnion, Finset.mem_range]
  refine ⟨fun ⟨d, _, hy⟩ ↦ ⟨d, hy⟩, fun ⟨d, hy⟩ ↦ ⟨d, ?_, hy⟩⟩
  by_contra! hle
  rw [setOf_semialgebraicDim_fiber_eq_empty_of_lt s f (d := d) (by omega)] at hy; exact hy

private lemma iSup_fiber_eq_sup_range {s : Set (Fin n → ℝ)} (f : (Fin n → ℝ) → Fin m → ℝ) :
    (⨆ d : ℕ, (semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d)) =
      (Finset.range (n + 1)).sup
        (fun d ↦ semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d) := by
  let g (d : ℕ) := semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d
  refine le_antisymm (iSup_le fun d ↦ ?_) (Finset.sup_le fun d _ ↦ le_iSup g d)
  by_cases hd : d < n + 1
  · exact Finset.le_sup (f := g) (Finset.mem_range.2 hd)
  · simp [setOf_semialgebraicDim_fiber_eq_empty_of_lt s f (show n < d by omega)]

private lemma isSemialgebraicOn_comp {σ τ : Type*} [Finite τ] (g : τ → σ) {s : Set (σ → ℝ)}
    (hs : IsSemialgebraic s) : IsSemialgebraicOn (fun x : σ → ℝ ↦ x ∘ g) s := by
  convert isSemialgebraicOn_eval (fun i : τ ↦ X (g i)) hs using 1; funext x i; simp

private lemma isSemialgebraic_singleton_fin {k : ℕ} (y : Fin k → ℝ) :
    IsSemialgebraic ({y} : Set (Fin k → ℝ)) := by
  convert IsSemialgebraic.iInter fun j : Fin k ↦ isSemialgebraic_eval_eq (X j) (C (y j)) using 1
  ext w; simp [funext_iff]

private lemma semialgebraicDim_eq_iSup_of_const_comp {k : ℕ} {U : Set (Fin k → ℝ)}
    (hU : IsSemialgebraic U) (κ : Fin m → Fin k)
    (hconst : ∀ {P : Set (Fin k → ℝ)}, IsSemialgebraic P → ∀ e : ℕ,
      (∀ y ∈ (fun u : Fin k → ℝ ↦ u ∘ κ) '' P,
        semialgebraicDim (P ∩ (fun u : Fin k → ℝ ↦ u ∘ κ) ⁻¹' {y}) = e) →
      semialgebraicDim P = semialgebraicDim ((fun u : Fin k → ℝ ↦ u ∘ κ) '' P) + e) :
    semialgebraicDim U = ⨆ e : ℕ,
      (semialgebraicDim {y : Fin m → ℝ |
        semialgebraicDim (U ∩ (fun u : Fin k → ℝ ↦ u ∘ κ) ⁻¹' {y}) = e} + e) := by
  classical
  let π : (Fin k → ℝ) → Fin m → ℝ := fun u ↦ u ∘ κ
  have hπ_on : IsSemialgebraicOn π U := isSemialgebraicOn_comp κ hU
  let B (e : ℕ) : Set (Fin m → ℝ) := {y | semialgebraicDim (U ∩ π ⁻¹' {y}) = e}
  let P (e : ℕ) : Set (Fin k → ℝ) := U ∩ π ⁻¹' B e
  have hP_semi (e : ℕ) : IsSemialgebraic (P e) :=
    hπ_on.isSemialgebraic_inter_preimage (hπ_on.setOf_semialgebraicDim_fiber_eq e)
  have hU_union : U = ⋃ e ∈ Finset.range (k + 1), P e := by
    ext z; simp only [P, mem_iUnion, Finset.mem_range, mem_inter_iff, mem_preimage]
    refine ⟨fun hz ↦ ?_, fun ⟨_, _, hz, _⟩ ↦ hz⟩
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1
      ((image_eq_biUnion_range_setOf_semialgebraicDim_fiber_eq U π) ▸ mem_image_of_mem π hz)
    exact ⟨e, Finset.mem_range.1 he, hz, hze⟩
  have hP_img (e : ℕ) : π '' P e = B e := by
    ext y; simp only [P, mem_image, mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨_, ⟨_, hy⟩, hzy⟩ ↦ hzy ▸ hy, fun hy ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ : y ∈ π '' U :=
      (image_eq_iUnion_setOf_semialgebraicDim_fiber_eq U π).symm ▸ mem_iUnion.2 ⟨e, hy⟩
    exact ⟨z, ⟨hz, hzy.symm ▸ hy⟩, hzy⟩
  have hsup_union (F : Finset ℕ) :
      semialgebraicDim (⋃ e ∈ F, P e) = F.sup fun e ↦ semialgebraicDim (P e) := by
    induction F using Finset.induction with
    | empty => simp
    | insert a F _ ih =>
      rw [Finset.set_biUnion_insert, Finset.sup_insert]
      exact ((hP_semi a).semialgebraicDim_union (⋃ b ∈ F, P b)).trans (congrArg _ ih)
  rw [iSup_fiber_eq_sup_range π]
  conv_lhs => rw [hU_union, hsup_union]
  refine Finset.sup_congr rfl fun e _ ↦ ?_
  rw [hconst (hP_semi e) e ?_, hP_img]
  rw [hP_img]; intro y hy
  have heq : P e ∩ π ⁻¹' {y} = U ∩ π ⁻¹' {y} := by
    ext z; simp only [P, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨⟨hz, _⟩, hzy⟩ ↦ ⟨hz, hzy⟩, fun ⟨hz, hzy⟩ ↦ ⟨⟨hz, hzy.symm ▸ hy⟩, hzy⟩⟩
  exact heq ▸ hy

private lemma semialgebraicDim_le_of_iSup_fiber_eq {k : ℕ} {U : Set (Fin k → ℝ)}
    {π : (Fin k → ℝ) → Fin m → ℝ} {Y : Set (Fin m → ℝ)} {c : ℕ}
    (hU : semialgebraicDim U =
      ⨆ e : ℕ, (semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (U ∩ π ⁻¹' {y}) = e} + e))
    (hUY : π '' U ⊆ Y) (hbound : ∀ y ∈ π '' U, semialgebraicDim (U ∩ π ⁻¹' {y}) ≤ c) :
    semialgebraicDim U ≤ semialgebraicDim Y + c := by
  rw [hU]; refine iSup_le fun e ↦ ?_
  let Be := {y : Fin m → ℝ | semialgebraicDim (U ∩ π ⁻¹' {y}) = e}
  change semialgebraicDim Be + e ≤ semialgebraicDim Y + c
  rcases Be.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · simp [hemp]
  · have hBeU : Be ⊆ π '' U := fun y hy ↦
      (image_eq_iUnion_setOf_semialgebraicDim_fiber_eq U π).symm ▸ mem_iUnion.2 ⟨e, hy⟩
    exact add_le_add (semialgebraicDim_mono (hBeU.trans hUY))
      ((hy₀ : semialgebraicDim (U ∩ π ⁻¹' {y₀}) = e) ▸ hbound y₀ (hBeU hy₀))

private lemma semialgebraicDim_eq_image_add_of_surjective {k : ℕ} {s : Set (Fin k → ℝ)}
    {ι : Fin m → Fin k} (hsurj : Surjective ι) {d : ℕ}
    (hfib : ∀ y ∈ (fun x : Fin k → ℝ ↦ x ∘ ι) '' s,
      semialgebraicDim (s ∩ (fun x : Fin k → ℝ ↦ x ∘ ι) ⁻¹' {y}) = d) :
    semialgebraicDim s = semialgebraicDim ((fun x : Fin k → ℝ ↦ x ∘ ι) '' s) + d := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
  have hinter : s ∩ (fun x : Fin k → ℝ ↦ x ∘ ι) ⁻¹' {x₀ ∘ ι} = {x₀} := Set.ext fun z ↦
    ⟨fun ⟨_, hz⟩ ↦ mem_singleton_iff.2 ((hsurj.isEmbedding_comp ι).injective hz),
      fun hz ↦ (mem_singleton_iff.1 hz).symm ▸ ⟨hx₀, rfl⟩⟩
  obtain rfl : d = 0 := by
    have h0 : (0 : WithBot ℕ∞) = d := by simpa [hinter] using hfib _ (mem_image_of_mem _ hx₀)
    exact_mod_cast h0.symm
  simp [semialgebraicDim_image_comp_of_surjective hsurj]

private lemma semialgebraicDim_eq_image_add_comp :
    ∀ {n m : ℕ} {s : Set (Fin n → ℝ)}, IsSemialgebraic s → (ι : Fin m → Fin n) → (d : ℕ) →
      (∀ y ∈ (fun x : Fin n → ℝ ↦ x ∘ ι) '' s,
        semialgebraicDim (s ∩ (fun x : Fin n → ℝ ↦ x ∘ ι) ⁻¹' {y}) = d) →
      semialgebraicDim s = semialgebraicDim ((fun x : Fin n → ℝ ↦ x ∘ ι) '' s) + d
  | 0, _, _, _, _, _, hfib => semialgebraicDim_eq_image_add_of_surjective (·.elim0) hfib
  | k + 1, m, s, hs, ι, d, hfib => by
    by_cases hsurj : Surjective ι
    · exact semialgebraicDim_eq_image_add_of_surjective hsurj hfib
    obtain ⟨j₀, hj₀⟩ := not_forall.1 hsurj
    let σ := Equiv.swap (0 : Fin (k + 1)) j₀
    have hne (i : Fin m) : σ (ι i) ≠ 0 := fun h ↦
      hj₀ ⟨i, by simpa [σ, Equiv.swap_apply_eq_iff] using h⟩
    let ι' : Fin m → Fin k := fun i ↦ (σ (ι i)).pred (hne i)
    let S : Set (Fin (k + 1) → ℝ) := (fun x ↦ x ∘ σ) '' s
    have hS : IsSemialgebraic S := hs.image_comp σ
    let π₁ : (Fin (k + 1) → ℝ) → Fin m → ℝ := fun z ↦ Fin.tail z ∘ ι'
    let π₀ : (Fin k → ℝ) → Fin m → ℝ := fun u ↦ u ∘ ι'
    have hcomp (x : Fin (k + 1) → ℝ) : π₁ (x ∘ σ) = x ∘ ι := by funext i; simp [π₁, ι', Fin.tail, σ]
    have hY_eq : π₁ '' S = (fun x : Fin (k + 1) → ℝ ↦ x ∘ ι) '' s := Set.ext fun y ↦
      ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, (hcomp x).symm.trans hy⟩,
        fun ⟨x, hx, hy⟩ ↦ ⟨x ∘ σ, mem_image_of_mem _ hx, (hcomp x).trans hy⟩⟩
    have hS_fib : ∀ y ∈ π₁ '' S, semialgebraicDim (S ∩ π₁ ⁻¹' {y}) = d := fun y hy ↦ by
      have himg : (fun x : Fin (k + 1) → ℝ ↦ x ∘ σ) ''
          (s ∩ (fun x : Fin (k + 1) → ℝ ↦ x ∘ ι) ⁻¹' {y}) = S ∩ π₁ ⁻¹' {y} := by
        ext z; refine ⟨?_, ?_⟩
        · rintro ⟨x, ⟨hxs, hxy⟩, rfl⟩; exact ⟨mem_image_of_mem _ hxs, by rwa [mem_preimage, hcomp]⟩
        · rintro ⟨⟨x, hxs, rfl⟩, hzy⟩; exact ⟨x, ⟨hxs, by rwa [mem_preimage, ← hcomp]⟩, rfl⟩
      rw [← himg, semialgebraicDim_image_comp_of_surjective σ.surjective]
      exact hfib y (hY_eq ▸ hy)
    rw [← semialgebraicDim_image_comp_of_surjective σ.surjective s, ← hY_eq]
    change semialgebraicDim S = semialgebraicDim (π₁ '' S) + d
    let Y := π₁ '' S
    let S' : Set (Fin k → ℝ) := Fin.tail '' S
    have hS' : IsSemialgebraic S' := HasSemialgebraicProjections.isSemialgebraic_image_tail hS
    let I : Set (Fin k → ℝ) := {u : Fin k → ℝ | {t : ℝ | Fin.cons t u ∈ S}.Infinite}
    have hI : IsSemialgebraic I := by
      obtain ⟨𝒞, h𝒞, hadapt⟩ := hS.exists_isCAD_subset_or_disjoint
      dsimp only [I]; rw [h𝒞.setOf_infinite_setOf_cons_mem_eq_biUnion_image_tail hadapt]
      exact IsSemialgebraic.biUnion
        (h𝒞.finite.subset fun E (hE : E ∈ {E ∈ {E ∈ 𝒞 | E ⊆ S} | _}) ↦ hE.1.1) fun E hE ↦
        h𝒞.image_tail.isSemialgebraic (mem_image_of_mem _ hE.1.1)
    have hIS' : I ⊆ S' := fun u hu ↦
      let ⟨t, ht⟩ := hu.nonempty; ⟨Fin.cons t u, ht, Fin.tail_cons (α := fun _ ↦ ℝ) t u⟩
    have hY_S' : π₀ '' S' = Y := (image_comp π₀ Fin.tail S).symm
    have hπ₁_on : IsSemialgebraicOn π₁ S := isSemialgebraicOn_comp (Fin.succ ∘ ι') hS
    have hfib_max : ∀ y ∈ Y, (d : WithBot ℕ∞) =
        max (semialgebraicDim (S' ∩ π₀ ⁻¹' {y})) (semialgebraicDim (I ∩ π₀ ⁻¹' {y}) + 1) := by
      intro y hy
      have hy_semi := hπ₁_on.isSemialgebraic_inter_preimage (isSemialgebraic_singleton_fin y)
      have htail_fib : Fin.tail '' (S ∩ π₁ ⁻¹' {y}) = S' ∩ π₀ ⁻¹' {y} :=
        image_inter_preimage Fin.tail S (π₀ ⁻¹' {y})
      rw [← hS_fib y hy, hy_semi.semialgebraicDim_eq_max_image_tail_infinite_setOf_cons_mem,
        htail_fib]
      refine congrArg (fun Z ↦ max (semialgebraicDim (S' ∩ π₀ ⁻¹' {y})) (semialgebraicDim Z + 1)) ?_
      ext u; by_cases hu : π₀ u = y <;> simp [I, π₁, π₀, hu]
    have ihS' := semialgebraicDim_eq_iSup_of_const_comp hS' ι' fun hP e hPe ↦
      semialgebraicDim_eq_image_add_comp hP ι' e hPe
    have ihI := semialgebraicDim_eq_iSup_of_const_comp hI ι' fun hP e hPe ↦
      semialgebraicDim_eq_image_add_comp hP ι' e hPe
    rw [hS.semialgebraicDim_eq_max_image_tail_infinite_setOf_cons_mem]
    change max (semialgebraicDim S') (semialgebraicDim I + 1) = semialgebraicDim Y + d
    refine le_antisymm (max_le ?_ ?_) ?_
    · exact semialgebraicDim_le_of_iSup_fiber_eq ihS' hY_S'.le fun y hy ↦
        hfib_max y (hY_S' ▸ hy) ▸ le_max_left _ _
    · rcases d with _ | d'
      · have hempI : I = ∅ := eq_empty_iff_forall_notMem.2 fun u hu ↦ by
          have hle := hfib_max (π₀ u) (hY_S' ▸ mem_image_of_mem π₀ (hIS' hu)) ▸
            le_max_right (semialgebraicDim (S' ∩ π₀ ⁻¹' {π₀ u}))
              (semialgebraicDim (I ∩ π₀ ⁻¹' {π₀ u}) + 1)
          obtain ⟨c, _, hc⟩ :=
            exists_natCast_eq_semialgebraicDim (s := I ∩ π₀ ⁻¹' {π₀ u}) ⟨u, hu, rfl⟩
          rw [hc] at hle; have : c + 1 ≤ 0 := by exact_mod_cast hle
          omega
        simp [hempI]
      · rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        refine add_le_add (semialgebraicDim_le_of_iSup_fiber_eq ihI
          ((image_mono hIS').trans hY_S'.le) fun y hy ↦ ?_) le_rfl
        have hle := hfib_max y (hY_S' ▸ image_mono hIS' hy) ▸
          le_max_right (semialgebraicDim (S' ∩ π₀ ⁻¹' {y})) (semialgebraicDim (I ∩ π₀ ⁻¹' {y}) + 1)
        obtain ⟨u, huI, rfl⟩ := hy
        obtain ⟨c, _, hc⟩ :=
          exists_natCast_eq_semialgebraicDim (s := I ∩ π₀ ⁻¹' {π₀ u}) ⟨u, huI, rfl⟩
        rw [hc] at hle ⊢; have : c + 1 ≤ d' + 1 := by exact_mod_cast hle
        exact_mod_cast Nat.le_of_succ_le_succ this
    · rcases d with _ | d'
      · have hYsub : Y ⊆ {y | semialgebraicDim (S' ∩ π₀ ⁻¹' {y}) = (0 : ℕ)} := fun y hy ↦
          (max_choice (semialgebraicDim (S' ∩ π₀ ⁻¹' {y}))
            (semialgebraicDim (I ∩ π₀ ⁻¹' {y}) + 1)).elim
            (fun h1 ↦ h1.symm.trans (hfib_max y hy).symm) fun h2 ↦
              let ⟨_, hd, _⟩ := eq_natCast_of_add_one_eq (h2.symm.trans (hfib_max y hy).symm)
              by omega
        exact (add_le_add (semialgebraicDim_mono hYsub) le_rfl).trans <|
          (ihS'.symm ▸ le_iSup (fun e : ℕ ↦
            semialgebraicDim {y | semialgebraicDim (S' ∩ π₀ ⁻¹' {y}) = e} + e) 0).trans
            (le_max_left _ _)
      · let BS' := {y : Fin m → ℝ | semialgebraicDim (S' ∩ π₀ ⁻¹' {y}) = (d' + 1 : ℕ)}
        let BI := {y : Fin m → ℝ | semialgebraicDim (I ∩ π₀ ⁻¹' {y}) = d'}
        have hBS' := (isSemialgebraicOn_comp ι' hS').setOf_semialgebraicDim_fiber_eq (d' + 1)
        have hYle : semialgebraicDim Y ≤ max (semialgebraicDim BS') (semialgebraicDim BI) :=
          (semialgebraicDim_mono fun y hy ↦
            (max_choice (semialgebraicDim (S' ∩ π₀ ⁻¹' {y}))
              (semialgebraicDim (I ∩ π₀ ⁻¹' {y}) + 1)).elim
              (fun h1 ↦ Or.inl (h1.symm.trans (hfib_max y hy).symm)) fun h2 ↦ by
                obtain ⟨c, hd, hc⟩ := eq_natCast_of_add_one_eq (h2.symm.trans (hfib_max y hy).symm)
                obtain rfl : c = d' := (Nat.succ.inj hd).symm
                exact Or.inr hc)
            |>.trans_eq (hBS'.semialgebraicDim_union BI)
        have h1 : semialgebraicDim BS' + ((d' + 1 : ℕ) : WithBot ℕ∞) ≤ semialgebraicDim S' :=
          ihS'.symm ▸ le_iSup (fun e : ℕ ↦
            semialgebraicDim {y | semialgebraicDim (S' ∩ π₀ ⁻¹' {y}) = e} + e) (d' + 1)
        have h2 : semialgebraicDim BI + ((d' + 1 : ℕ) : WithBot ℕ∞) ≤ semialgebraicDim I + 1 := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ihI]
          exact add_le_add (le_iSup (fun e : ℕ ↦
            semialgebraicDim {y | semialgebraicDim (I ∩ π₀ ⁻¹' {y}) = e} + e) d') le_rfl
        refine (add_le_add hYle le_rfl).trans ?_
        rcases le_total (semialgebraicDim BS') (semialgebraicDim BI) with h | h
        · rw [max_eq_right h]; exact h2.trans (le_max_right _ _)
        · rw [max_eq_left h]; exact h1.trans (le_max_left _ _)

/-- **Stratified fiber-dimension formula for coordinate projections (`iSup` form).** -/
theorem IsSemialgebraic.semialgebraicDim_eq_iSup_fiber_comp {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) (ι : Fin m → Fin n) :
    semialgebraicDim s = ⨆ d : ℕ,
      (semialgebraicDim {y : Fin m → ℝ |
        semialgebraicDim (s ∩ (fun x : Fin n → ℝ ↦ x ∘ ι) ⁻¹' {y}) = d} + d) :=
  semialgebraicDim_eq_iSup_of_const_comp hs ι fun hP e hPe ↦
    semialgebraicDim_eq_image_add_comp hP ι e hPe

end FiberDimensionFormula

section DistanceAndCurveSelection

variable {σ : Type*}

end DistanceAndCurveSelection

end TauCeti
