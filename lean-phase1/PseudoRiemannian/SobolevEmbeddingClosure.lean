/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/


import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.DerivNotation
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.DenseEmbedding
import PseudoRiemannian.SobolevUnweighted
import PseudoRiemannian.SobolevHilbert
import PseudoRiemannian.SobolevEmbeddings

/-!
SobolevEmbeddingClosure.lean — the Sobolev embedding on the jet closure
and the Dirichlet Poincaré inequality.

- Closure embedding (critical exponent): on the topological closure in
  `Hk 3 1 ⊤` of the smooth compact-support jets, there is a continuous
  linear map `T` into `Lp ℝ 6 volume` with `‖T u‖ ≤ C * ‖u‖`, and `T`
  agrees a.e. with the smooth function on every jet.
- Dirichlet Poincaré (closure version): on the `H₀` closure in
  `Hk 3 1 Ω` of the smooth compact-support jets with `tsupport ⊆ Ω`, for
  `Ω` bounded, `‖val₂ u‖ ≤ C * gradNorm u`.

The smooth bound, the jet construction, and the norms are in
`PseudoRiemannian.SobolevEmbeddings`. Every theorem in this file depends
only on the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`; the axiom check is run from `test/AxiomCheck.lean`.
-/

open MeasureTheory Distribution
open TopologicalSpace
open scoped MeasureTheory NNReal ENNReal LineDeriv Topology

noncomputable section

namespace PseudoRiemannian

variable {n : ℕ} {Ω : Opens (E n)}

/-- The `L^6` exponent satisfies `1 ≤ 6`, so `Lp ℝ 6 volume` is a normed
group and the embedding target carries a topology. -/
instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### The Sobolev embedding on the jet closure -/

/-- The submodule spanned by the smooth compact-support jets in `H^1(R^3)`. -/
noncomputable def jetRange : Submodule ℝ (Hk 3 1 ⊤) :=
  LinearMap.range (smoothJetLin (Ω := (⊤ : Opens (E 3))))

/-- The closure of the jet submodule: the domain of the embedding theorem. -/
noncomputable def jetClosure : Submodule ℝ (Hk 3 1 ⊤) :=
  jetRange.topologicalClosure

/-- The kernel of the jet map is contained in the kernel of the `L^6` value
map: a jet that vanishes as an `H^1` element has vanishing function a.e.,
hence vanishing `L^6` representative. -/
theorem ker_smoothJetLin_le_ker_smoothValLin :
    LinearMap.ker (smoothJetLin (Ω := (⊤ : Opens (E 3)))) ≤
      LinearMap.ker smoothValLin := by
  intro f hf
  rw [LinearMap.mem_ker] at hf ⊢
  have hcomp : (smoothJetAmbient (Ω := (⊤ : Opens (E 3))) (f : E 3 → ℝ) f.2.1 f.2.2.1)
      MultiIndex.zero = 0 := by
    have h0 := congrArg (fun u : Hk 3 1 ⊤ =>
      ((u : SobolevAmbient 3 1 2 ⊤ SobolevWeight.one) MultiIndex.zero)) hf
    have h0' : ((smoothJetLin (Ω := (⊤ : Opens (E 3))) f :
        SobolevAmbient 3 1 2 ⊤ SobolevWeight.one) MultiIndex.zero) = 0 := by
      simpa using h0
    exact h0'
  rw [smoothJetAmbient_zero] at hcomp
  have hmem6 : MemLp (f : E 3 → ℝ) 6 (volume : Measure (E 3)) :=
    f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1
  have hae : (f : E 3 → ℝ) =ᵐ[volume] (0 : E 3 → ℝ) := by
    have h1 : (f : E 3 → ℝ) =ᵐ[((SobolevWeight.one (n := 3) (k := 1)
        (Ω := (⊤ : Opens (E 3)))).measure (MultiIndex.zero (n := 3) (k := 1)))]
        (0 : E 3 → ℝ) := by
      have h2 := (memLp_smooth (Ω := (⊤ : Opens (E 3))) (f : E 3 → ℝ) f.2.1 f.2.2.1
        (MultiIndex.zero (n := 3) (k := 1))).coeFn_toLp
      rw [hcomp] at h2
      have h3 : ((0 : Lp ℝ 2 ((SobolevWeight.one (n := 3) (k := 1)
          (Ω := (⊤ : Opens (E 3)))).measure (MultiIndex.zero (n := 3) (k := 1)))) :
        E 3 → ℝ) =ᵐ[((SobolevWeight.one (n := 3) (k := 1)
          (Ω := (⊤ : Opens (E 3)))).measure (MultiIndex.zero (n := 3) (k := 1)))]
          (0 : E 3 → ℝ) := Lp.coeFn_zero _ _ _
      exact h2.symm.trans h3
    have hmeas : ((SobolevWeight.one (n := 3) (k := 1)
        (Ω := (⊤ : Opens (E 3)))).measure (MultiIndex.zero (n := 3) (k := 1))) =
        (volume : Measure (E 3)) := by
      rw [SobolevWeight.measure_one]
      show volume.restrict (Set.univ : Set (E 3)) = volume
      rw [Measure.restrict_univ]
    rwa [hmeas] at h1
  have h1 : (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1).toLp (f : E 3 → ℝ) =
      (MemLp.zero (p := 6) (μ := (volume : Measure (E 3)))).toLp (0 : E 3 → ℝ) := by
    rw [MemLp.toLp_eq_toLp_iff]
    exact hae
  show (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1).toLp (f : E 3 → ℝ) = 0
  exact h1.trans (MemLp.toLp_zero _)

/-- The `L^6` value map on the jet submodule, defined by the first
isomorphism theorem from the kernel inclusion above. -/
noncomputable def smoothValOnRange : ↥jetRange →ₗ[ℝ] Lp ℝ 6 (volume : Measure (E 3)) :=
  ((LinearMap.ker (smoothJetLin (Ω := (⊤ : Opens (E 3))))).liftQ smoothValLin
      ker_smoothJetLin_le_ker_smoothValLin).comp
    (smoothJetLin (Ω := (⊤ : Opens (E 3)))).quotKerEquivRange.symm.toLinearMap

/-- The value map on the jet submodule agrees with the smooth function on
every jet. -/
theorem smoothValOnRange_apply (f : ↥(smoothCcIn (⊤ : Opens (E 3)))) :
    smoothValOnRange ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
      LinearMap.mem_range_self _ f⟩ = smoothValLin f := by
  show ((LinearMap.ker (smoothJetLin (Ω := (⊤ : Opens (E 3))))).liftQ smoothValLin
      ker_smoothJetLin_le_ker_smoothValLin)
      ((smoothJetLin (Ω := (⊤ : Opens (E 3)))).quotKerEquivRange.symm
        ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f, LinearMap.mem_range_self _ f⟩) =
      smoothValLin f
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  exact Submodule.liftQ_apply (LinearMap.ker (smoothJetLin (Ω := (⊤ : Opens (E 3)))))
    smoothValLin f

/-- The value map on the jet submodule is bounded by `embedConst` times the
`H^1` norm. -/
theorem norm_smoothValOnRange_le (u : ↥jetRange) :
    ‖smoothValOnRange u‖ ≤ embedConst * ‖u‖ := by
  obtain ⟨f, hf⟩ := u.2
  have hu : u = ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f, LinearMap.mem_range_self _ f⟩ :=
    Subtype.ext hf.symm
  rw [hu, smoothValOnRange_apply]
  show ‖smoothValLin f‖ ≤ embedConst * ‖smoothJetLin (Ω := (⊤ : Opens (E 3))) f‖
  exact smooth_sobolev_bound f

/-- The inclusion of the jet submodule into its closure has dense range. -/
theorem denseRange_jetRangeInclusion :
    DenseRange (Submodule.inclusion (Submodule.le_topologicalClosure jetRange) :
      ↥jetRange →ₗ[ℝ] ↥jetClosure) := by
  have hle : jetRange ≤ jetClosure := Submodule.le_topologicalClosure jetRange
  rw [DenseRange, dense_iff_closure_eq]
  show closure (Set.range (Submodule.inclusion hle)) = Set.univ
  rw [(Submodule.isEmbedding_subtype jetClosure).closure_eq_preimage_closure_image]
  apply Set.eq_univ_of_forall
  intro x
  show (x : Hk 3 1 ⊤) ∈ closure
    (Subtype.val '' Set.range (Submodule.inclusion hle :
      ↥jetRange →ₗ[ℝ] ↥jetClosure))
  have himage : Subtype.val '' Set.range (Submodule.inclusion hle :
      ↥jetRange →ₗ[ℝ] ↥jetClosure) =
      (jetRange : Set (Hk 3 1 ⊤)) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, ⟨w, hw⟩, rfl⟩
      have hwz : (w : Hk 3 1 ⊤) = z := congrArg Subtype.val hw
      show z ∈ (jetRange : Set (Hk 3 1 ⊤))
      rw [← hwz]
      exact w.2
    · intro hy
      exact ⟨⟨y, hle hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  rw [himage]
  exact x.2

/-- The Sobolev embedding on the jet closure (critical exponent). On the closure in `H^1(R^3)` of
the smooth compact-support jets there is a continuous linear embedding into
`L^6(R^3)` with norm at most `embedConst`, agreeing a.e. with the smooth
function on every jet. -/
theorem sobolev_embedding_closure :
    ∃ (T : ↥jetClosure →L[ℝ] Lp ℝ 6 (volume : Measure (E 3))),
      (∀ u, ‖T u‖ ≤ embedConst * ‖u‖) ∧
      ∀ f : ↥(smoothCcIn (⊤ : Opens (E 3))),
        (T ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
          Submodule.le_topologicalClosure jetRange
            (LinearMap.mem_range_self _ f)⟩ : E 3 → ℝ) =ᵐ[volume] (f : E 3 → ℝ) := by
  classical
  let e : ↥jetRange →ₗ[ℝ] ↥jetClosure :=
    Submodule.inclusion (Submodule.le_topologicalClosure jetRange)
  refine ⟨LinearMap.extendOfNorm smoothValOnRange e, ?_, ?_⟩
  · intro u
    exact LinearMap.norm_extendOfNorm_apply_le denseRange_jetRangeInclusion embedConst
      (fun v => norm_smoothValOnRange_le v) u
  · intro f
    have hT : (LinearMap.extendOfNorm smoothValOnRange e)
        ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
          Submodule.le_topologicalClosure jetRange (LinearMap.mem_range_self _ f)⟩ =
        smoothValOnRange ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
          LinearMap.mem_range_self _ f⟩ := by
      have h := LinearMap.extendOfNorm_eq denseRange_jetRangeInclusion
        ⟨embedConst, fun v => norm_smoothValOnRange_le v⟩
        ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f, LinearMap.mem_range_self _ f⟩
      have he : e ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f, LinearMap.mem_range_self _ f⟩ =
          ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
            Submodule.le_topologicalClosure jetRange (LinearMap.mem_range_self _ f)⟩ := rfl
      rw [← he]
      exact h
    rw [hT, smoothValOnRange_apply]
    exact (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1).coeFn_toLp

/-! ### Dirichlet Poincaré on the `H₀` closure -/

/-- The `H₀` submodule of `H^1(Ω)`: the closure of the smooth
compact-support jets with closed support in `Ω`. -/
noncomputable def hZero (Ω : Opens (E 3)) : Submodule ℝ (Hk 3 1 Ω) :=
  (LinearMap.range (smoothJetLin (Ω := Ω))).topologicalClosure

/-- The Poincaré constant for a bounded domain: the volume factor times the
embedding constant. -/
noncomputable def poincareConst (Ω : Opens (E 3)) : ℝ :=
  ((volume (Ω : Set (E 3))).toReal) ^ ((1 : ℝ) / 3) * embedConst

/-- Dirichlet Poincaré (closure version). On the `H₀` closure in
`H^1(Ω)` of a bounded open set `Ω ⊆ R^3`, the `L^2` norm of the value is at
most `poincareConst Ω` times the gradient norm. -/
theorem poincare_dirichlet (Ω : Opens (E 3)) (hb : Bornology.IsBounded (Ω : Set (E 3))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ↥(hZero Ω), valNorm (u : Hk 3 1 Ω) ≤ C * gradNorm (u : Hk 3 1 Ω) := by
  classical
  refine ⟨poincareConst Ω, by unfold poincareConst embedConst sobolevConst; positivity, ?_⟩
  -- The inequality is a closed condition on `H^1(Ω)`, and it holds on jets.
  have hclosed : IsClosed {u : Hk 3 1 Ω |
      valNorm u ≤ poincareConst Ω * gradNorm u} := by
    apply isClosed_le continuous_valNorm
    exact continuous_const.mul continuous_gradNorm
  have hjet : ∀ f : ↥(smoothCcIn Ω),
      valNorm (smoothJetLin (Ω := Ω) f) ≤
        poincareConst Ω * gradNorm (smoothJetLin (Ω := Ω) f) := by
    intro f
    have hf : ContDiff ℝ ⊤ (f : E 3 → ℝ) := f.2.1
    have hsup : HasCompactSupport (f : E 3 → ℝ) := f.2.2.1
    have hΩ : tsupport (f : E 3 → ℝ) ⊆ (↑Ω : Set (E 3)) := f.2.2.2
    -- `L^2(Ω)` norm of `f` via Hölder against the `L^6` norm on `R^3`.
    have hmem2 : MemLp (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3))) :=
      hf.continuous.memLp_of_hasCompactSupport hsup
    have hmem6Ω : MemLp (f : E 3 → ℝ) 6 (volume.restrict (Ω : Set (E 3))) :=
      hf.continuous.memLp_of_hasCompactSupport hsup
    have hmem6 : MemLp (f : E 3 → ℝ) 6 (volume : Measure (E 3)) :=
      hf.continuous.memLp_of_hasCompactSupport hsup
    have hholder : eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3))) ≤
        eLpNorm (f : E 3 → ℝ) 6 (volume.restrict (Ω : Set (E 3))) *
          (volume (Ω : Set (E 3))) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict (Ω : Set (E 3)))
        (f := (f : E 3 → ℝ)) (by norm_num : (2 : ℝ≥0∞) ≤ 6) (by norm_num : (0 : ℝ≥0∞) < 2)
      rw [Measure.restrict_apply_univ] at h
      exact h
    have hval : valNorm (smoothJetLin (Ω := Ω) f) =
        (eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3)))).toReal := by
      show ‖((smoothJetLin (Ω := Ω) f : SobolevAmbient 3 1 2 Ω SobolevWeight.one)
          MultiIndex.zero)‖ = _
      rw [show ((smoothJetLin (Ω := Ω) f : SobolevAmbient 3 1 2 Ω SobolevWeight.one)
          MultiIndex.zero) = (memLp_smooth (f : E 3 → ℝ) hf hsup MultiIndex.zero).toLp
            (f : E 3 → ℝ) from
        smoothJetAmbient_zero _ hf hsup]
      rw [Lp.norm_def]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_smooth (f : E 3 → ℝ) hf hsup MultiIndex.zero))]
      rw [SobolevWeight.measure_one]
    have h6eq : (eLpNorm (f : E 3 → ℝ) 6 (volume.restrict (Ω : Set (E 3)))).toReal =
        (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal := by
      congr 1
      exact eLpNorm_restrict_eq_of_support_subset
        (hf.continuous.aestronglyMeasurable)
        ((subset_tsupport _).trans hΩ)
    have hfinal : (eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3)))).toReal ≤
        poincareConst Ω * gradNorm (smoothJetLin (Ω := Ω) f) := by
      have h1 : (eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3)))).toReal ≤
          (eLpNorm (f : E 3 → ℝ) 6 (volume.restrict (Ω : Set (E 3)))).toReal *
            ((volume (Ω : Set (E 3))).toReal) ^ ((1 : ℝ) / 3) := by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hmem6Ω.eLpNorm_lt_top.ne
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤
              1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
              hb.measure_lt_top.ne)) hholder
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h
        have hexp : 1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal = (1 : ℝ) / 3 := by
          show (1 : ℝ) / 2 - (1 : ℝ) / 6 = (1 : ℝ) / 3
          norm_num
        rw [hexp] at h
        exact h
      rw [h6eq] at h1
      have h2 : (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal ≤
          embedConst * gradNorm (smoothJetLin (Ω := Ω) f) := by
        have hC : (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal ≤
            sobolevConst * (eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2
              (volume : Measure (E 3))).toReal := by
          have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner
              (volume : Measure (E 3))
              (hf.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)) hsup (p := 2) (p' := 6)
              (by norm_num : (1 : ℝ≥0) ≤ 2) (by norm_num [finrank_euclideanSpace_fin])
              (by norm_num [finrank_euclideanSpace_fin])
          have hfin : eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2 (volume : Measure (E 3)) < ⊤ := by
            refine lt_of_le_of_lt (eLpNorm_fderiv_le hf hsup) ?_
            exact ENNReal.sum_lt_top.mpr (fun i _ =>
              ((lineDeriv_continuous (hf.of_le le_top) _).memLp_of_hasCompactSupport
                (hasCompactSupport_lineDeriv hsup _)).eLpNorm_lt_top)
          have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.ne) hgns
          rw [ENNReal.toReal_mul] at h
          exact h
        calc (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal
            ≤ sobolevConst * (eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2
                (volume : Measure (E 3))).toReal := hC
          _ ≤ sobolevConst * (Real.sqrt 3 * gradNorm (smoothJetLin (Ω := Ω) f)) :=
              mul_le_mul_of_nonneg_left (eLpNorm_fderiv_le_gradNorm f)
                (by unfold sobolevConst; positivity)
          _ = embedConst * gradNorm (smoothJetLin (Ω := Ω) f) := by
              unfold embedConst
              ring
      calc (eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3)))).toReal
          ≤ (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal *
              ((volume (Ω : Set (E 3))).toReal) ^ ((1 : ℝ) / 3) := h1
        _ ≤ (embedConst * gradNorm (smoothJetLin (Ω := Ω) f)) *
              ((volume (Ω : Set (E 3))).toReal) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = poincareConst Ω * gradNorm (smoothJetLin (Ω := Ω) f) := by
            unfold poincareConst
            ring
    rw [hval]
    exact hfinal
  intro u
  have hsub : (LinearMap.range (smoothJetLin (Ω := Ω)) : Set (Hk 3 1 Ω)) ⊆
      {u : Hk 3 1 Ω | valNorm u ≤ poincareConst Ω * gradNorm u} := by
    intro v hv
    obtain ⟨f, rfl⟩ := hv
    exact hjet f
  have hu2 : (u : Hk 3 1 Ω) ∈ closure
      (LinearMap.range (smoothJetLin (Ω := Ω)) : Set (Hk 3 1 Ω)) := by
    have h : (u : Hk 3 1 Ω) ∈ ((hZero Ω : Submodule ℝ (Hk 3 1 Ω)) : Set (Hk 3 1 Ω)) := u.2
    unfold hZero at h
    rwa [Submodule.topologicalClosure_coe] at h
  exact closure_minimal hsub hclosed hu2


end PseudoRiemannian
