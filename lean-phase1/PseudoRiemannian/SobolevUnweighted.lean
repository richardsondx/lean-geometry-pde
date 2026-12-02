/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Distribution.DerivNotation
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.MetricSpace.Bounded
import PseudoRiemannian.SobolevSpace
import PseudoRiemannian.SobolevWeight

/-!
SobolevUnweighted.lean — the unit-weight specialization of the carrier.

`Wkp n k p Ω` is the carrier with `W = SobolevWeight.one`; `Hk n k Ω` is
its `p = 2` case. The unit-weight component measure is propositionally (not
definitionally) the restricted domain measure, so this file exposes the
`LinearIsometryEquiv` between the two `Lp` types; no proof below relies on
`rfl` for that measure equality. The `IsLocalControl` instance for the unit
weight is `localControl_one` in SobolevWeight.lean.
-/

open MeasureTheory
open TopologicalSpace
open scoped MeasureTheory NNReal ENNReal Topology

noncomputable section

namespace PseudoRiemannian

variable {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- The unit-weight carrier at exponent `p`. -/
abbrev Wkp (n k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Type :=
  SobolevSpace n k p Ω SobolevWeight.one

/-- The unit-weight carrier at `p = 2`: the `H^k` space. -/
abbrev Hk (n k : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Type :=
  Wkp n k 2 Ω

/-- The unit-weight component measure is the domain measure. -/
theorem lpOne_measure_eq (α : MultiIndex n k) :
    (SobolevWeight.one (n := n) (k := k) (Ω := Ω)).measure α =
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  SobolevWeight.measure_one α

/-- The `LinearIsometryEquiv` between the unit-weight `Lp` component and the
`Lp` space on the restricted domain measure. -/
noncomputable def lpOneEquiv (𝕜 : Type*) [RCLike 𝕜] (α : MultiIndex n k) :
    Lp 𝕜 p ((SobolevWeight.one (n := n) (k := k) (Ω := Ω)).measure α) ≃L[𝕜]
      Lp 𝕜 p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [lpOne_measure_eq]

/-- The `LinearIsometryEquiv` between the `Lp` space on the top-restricted
measure and the `Lp` space on volume. -/
noncomputable def lpTopEquiv (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 p (volume.restrict (↑(⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))) ≃L[𝕜]
      Lp 𝕜 p (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [show (↑(⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = Set.univ from rfl,
    Measure.restrict_univ]

/-! ### Integration by parts for smooth functions

The bridge from classical derivatives to weak derivatives: for a `C¹`
function `f` and a test function `φ`, integration by parts holds. The proof
differentiates under the integral sign (translation invariance of volume
plus `hasDerivAt_integral_of_dominated_loc_of_deriv_le`); no Fubini
decomposition of the domain is needed. -/

/-- Auxiliary: the derivative of `t ↦ f (x + t • m)` at `t₀` is the line
derivative at `x + t₀ • m`, along a line through a shifted base point. -/
theorem hasDerivAt_line {n : ℕ} {f : E n → ℝ} {x m : E n} {t0 : ℝ}
    (hf : ∀ y, DifferentiableAt ℝ f y) :
    HasDerivAt (fun t => f (x + t • m)) (lineDeriv ℝ f (x + t0 • m) m) t0 := by
  have h1 : HasLineDerivAt ℝ f (lineDeriv ℝ f (x + t0 • m) m) (x + t0 • m) m :=
    (hf (x + t0 • m)).lineDifferentiableAt.hasLineDerivAt
  have h1' : HasDerivAt (fun t : ℝ => f ((x + t0 • m) + t • m))
      (lineDeriv ℝ f (x + t0 • m) m) (0 : ℝ) := h1
  have h1'' : HasDerivAt (fun t : ℝ => f ((x + t0 • m) + t • m))
      (lineDeriv ℝ f (x + t0 • m) m) (t0 - t0) := by
    rw [sub_self]
    exact h1'
  have hsub : HasDerivAt (fun t : ℝ => t - t0) 1 t0 := by
    have h := (hasDerivAt_id t0).sub_const t0
    simp only [id_eq] at h
    exact h
  have h2 : HasDerivAt ((fun t => f ((x + t0 • m) + t • m)) ∘ (fun t : ℝ => t - t0))
      (lineDeriv ℝ f (x + t0 • m) m * 1) t0 :=
    HasDerivAt.comp t0 h1'' hsub
  simp only [Function.comp_def, mul_one] at h2
  have h3 : (fun t => f ((x + t0 • m) + (t - t0) • m)) = fun t => f (x + t • m) := by
    funext t
    congr 1
    rw [sub_smul]
    abel
  rw [h3] at h2
  exact h2

/-- The line derivative of a test function vanishes off its closed support. -/
theorem lineDeriv_eq_zero_of_notMem_tsupport {n : ℕ} {φ : TestFunction (⊤ : Opens (E n)) ℝ ⊤}
    {y m : E n} (hy : y ∉ tsupport φ) :
    lineDeriv ℝ (φ : E n → ℝ) y m = 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := isClosed_closure.isOpen_compl
  have hcont : Continuous (fun t : ℝ => y + t • m) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (y + t • m) ∉ tsupport φ := by
    have htendsto : Filter.Tendsto (fun t : ℝ => y + t • m) (𝓝 (0 : ℝ)) (𝓝 y) := by
      simpa using hcont.tendsto 0
    have h := htendsto.eventually (hopen.mem_nhds hy)
    simpa using h
  have heq : (fun t => (φ : E n → ℝ) (y + t • m)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hev] with t ht
    by_contra hne
    exact ht (subset_closure (Function.mem_support.mpr hne))
  show deriv (fun t => (φ : E n → ℝ) (y + t • m)) (0 : ℝ) = 0
  rw [Filter.EventuallyEq.deriv_eq heq]
  simp

/-- Integration by parts for a test function against a `C^1` function:
`∫ φ * ∂_m f = - ∫ (∂_m φ) * f`. Proved by differentiating under the integral
sign on both sides and using translation invariance of Lebesgue measure. -/
theorem integral_mul_lineDeriv_eq_neg {n : ℕ} {φ : TestFunction (⊤ : Opens (E n)) ℝ ⊤}
    {f : E n → ℝ} {m : E n} (hf : ContDiff ℝ 1 f) :
    ∫ x, (φ : E n → ℝ) x * lineDeriv ℝ f x m
      = -∫ x, lineDeriv ℝ (φ : E n → ℝ) x m * f x := by
  classical
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdiffφ : Differentiable ℝ (φ : E n → ℝ) :=
    (TestFunction.contDiff φ).differentiable (by simp)
  have hcont_f : Continuous (fun y => lineDeriv ℝ f y m) := by
    have hpair : Continuous (fun y : E n => (y, m)) :=
      continuous_id.prodMk continuous_const
    have h := (hf.continuous_fderiv_apply one_ne_zero).comp hpair
    simp only [Function.comp_def] at h
    exact h.congr (fun y => ((hdiff y).lineDeriv_eq_fderiv).symm)
  have hcont_φ : Continuous (fun y => lineDeriv ℝ (φ : E n → ℝ) y m) := by
    have hpair : Continuous (fun y : E n => (y, m)) :=
      continuous_id.prodMk continuous_const
    have h := ((TestFunction.contDiff φ).continuous_fderiv_apply (by simp)).comp hpair
    simp only [Function.comp_def] at h
    exact h.congr (fun y => ((hdiffφ y).lineDeriv_eq_fderiv).symm)
  -- radius bounding the support of φ
  have hcomp : IsCompact (tsupport φ) := TestFunction.hasCompactSupport φ
  obtain ⟨R, hR⟩ := hcomp.exists_bound_of_continuousOn continuous_norm.continuousOn
  have hRbound : ∀ x ∈ tsupport φ, ‖x‖ ≤ R := by
    intro x hx
    have h := hR x hx
    simpa using h
  -- compact balls containing the translated supports
  set K := Metric.closedBall (0 : E n) (R + ‖m‖) with hK_def
  set K₂ := Metric.closedBall (0 : E n) (R + 2 * ‖m‖) with hK₂_def
  have hKcomp : IsCompact K := isCompact_closedBall _ _
  have hK₂comp : IsCompact K₂ := isCompact_closedBall _ _
  -- uniform bounds on the compact sets
  obtain ⟨Mφ, hMφ⟩ := hcomp.exists_bound_of_continuousOn
    ((TestFunction.contDiff φ).continuous.continuousOn)
  obtain ⟨Mgrad, hMgrad⟩ := hKcomp.exists_bound_of_continuousOn hcont_f.continuousOn
  obtain ⟨Mgradφ, hMgradφ⟩ := hK₂comp.exists_bound_of_continuousOn hcont_φ.continuousOn
  obtain ⟨Mf, hMf⟩ := hKcomp.exists_bound_of_continuousOn hf.continuous.continuousOn
  -- dominating functions (indicators of the compact sets)
  set boundA : E n → ℝ := Set.indicator (tsupport φ) (fun _ => Mφ * Mgrad) with hboundA_def
  set boundB : E n → ℝ := Set.indicator K (fun _ => Mgradφ * Mf) with hboundB_def
  have hmeasA : MeasurableSet (tsupport φ) := isClosed_closure.measurableSet
  have hmeasK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hintA : Integrable boundA volume := by
    rw [hboundA_def, integrable_indicator_iff hmeasA]
    exact integrableOn_const (hs := hcomp.measure_lt_top.ne)
  have hintB : Integrable boundB volume := by
    rw [hboundB_def, integrable_indicator_iff hmeasK]
    exact integrableOn_const (hs := hKcomp.measure_lt_top.ne)
  -- membership of the translated points in the balls
  have hmemA : ∀ {x : E n} {t : ℝ}, x ∈ tsupport φ → |t| ≤ 1 → x + t • m ∈ K := by
    intro x t hx ht
    rw [hK_def, Metric.mem_closedBall, dist_zero_right]
    have h2 : |t| * ‖m‖ ≤ 1 * ‖m‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    calc ‖x + t • m‖ ≤ ‖x‖ + ‖t • m‖ := norm_add_le _ _
      _ = ‖x‖ + |t| * ‖m‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R + 1 * ‖m‖ := by linarith [hRbound x hx]
      _ = R + ‖m‖ := by rw [one_mul]
  have hmemB : ∀ {x : E n} {t : ℝ}, x ∈ K → |t| ≤ 1 → x - t • m ∈ K₂ := by
    intro x t hx ht
    rw [hK₂_def, Metric.mem_closedBall, dist_zero_right]
    have hxK : ‖x‖ ≤ R + ‖m‖ := by
      have h := hx
      rwa [hK_def, Metric.mem_closedBall, dist_zero_right] at h
    have h2 : |t| * ‖m‖ ≤ 1 * ‖m‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    calc ‖x - t • m‖ ≤ ‖x‖ + ‖t • m‖ := norm_sub_le _ _
      _ = ‖x‖ + |t| * ‖m‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (R + ‖m‖) + 1 * ‖m‖ := by linarith
      _ = R + 2 * ‖m‖ := by ring
  -- the product φ * f is integrable (compact support)
  have hint0 : Integrable (fun x => (φ : E n → ℝ) x * f x) volume := by
    have hcont : Continuous (fun x => (φ : E n → ℝ) x * f x) :=
      (TestFunction.contDiff φ).continuous.mul hf.continuous
    have h1 : IntegrableOn (fun x => (φ : E n → ℝ) x * f x) (tsupport φ) volume :=
      hcont.continuousOn.integrableOn_compact hcomp
    have hsupp : Function.support (fun x => (φ : E n → ℝ) x * f x) ⊆ tsupport φ := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hne
      apply hx
      have hφ0 : (φ : E n → ℝ) x = 0 := by
        by_contra hne2
        exact hne (subset_closure (Function.mem_support.mpr hne2))
      rw [hφ0, zero_mul]
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp h1
  -- differentiate the A-side under the integral sign
  have hA := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => (φ : E n → ℝ) x * f (x + t • m))
    (F' := fun t x => (φ : E n → ℝ) x * lineDeriv ℝ f (x + t • m) m)
    (bound := boundA)
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (by
      filter_upwards with t
      exact ((TestFunction.contDiff φ).continuous.mul
        (hf.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (by simpa using hint0)
    (by
      have hc : Continuous (fun x => (φ : E n → ℝ) x * lineDeriv ℝ f x m) :=
        (TestFunction.contDiff φ).continuous.mul hcont_f
      have h : AEStronglyMeasurable (fun x => (φ : E n → ℝ) x * lineDeriv ℝ f x m)
          (volume : Measure (E n)) :=
        hc.aestronglyMeasurable
      simpa using h)
    (by
      filter_upwards with x t ht
      by_cases hx : x ∈ tsupport φ
      · have hmem := hmemA hx (abs_le.mpr ⟨ht.1, ht.2⟩)
        have h1 : ‖(φ : E n → ℝ) x‖ ≤ Mφ := hMφ x hx
        have h2 : ‖lineDeriv ℝ f (x + t • m) m‖ ≤ Mgrad := hMgrad _ hmem
        have h3 : boundA x = Mφ * Mgrad := Set.indicator_of_mem hx _
        rw [h3, norm_mul]
        exact mul_le_mul h1 h2 (norm_nonneg _)
          (le_trans (norm_nonneg _) h1)
      · have h3 : boundA x = 0 := Set.indicator_of_notMem hx _
        have h4 : (φ : E n → ℝ) x = 0 := by
          by_contra hne
          exact hx (subset_closure (Function.mem_support.mpr hne))
        rw [h3, h4, zero_mul, norm_zero])
    hintA
    (by
      filter_upwards with x
      intro t ht
      have h := hasDerivAt_line (f := f) (x := x) (m := m) (t0 := t) hdiff
      exact h.const_mul ((φ : E n → ℝ) x))
  -- differentiate the B-side under the integral sign
  have hB := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => (φ : E n → ℝ) (x - t • m) * f x)
    (F' := fun t x => -(lineDeriv ℝ (φ : E n → ℝ) (x - t • m) m) * f x)
    (bound := boundB)
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (by
      filter_upwards with t
      exact (((TestFunction.contDiff φ).continuous.comp
        (continuous_id.sub continuous_const)).mul hf.continuous).aestronglyMeasurable)
    (by simpa using hint0)
    (by
      have hc : Continuous (fun x => -(lineDeriv ℝ (φ : E n → ℝ) x m) * f x) :=
        hcont_φ.neg.mul hf.continuous
      have h : AEStronglyMeasurable (fun x => -(lineDeriv ℝ (φ : E n → ℝ) x m) * f x)
          (volume : Measure (E n)) :=
        hc.aestronglyMeasurable
      simpa using h)
    (by
      filter_upwards with x t ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      by_cases hx : x ∈ K
      · have hmem := hmemB hx ht1
        have h1 : ‖lineDeriv ℝ (φ : E n → ℝ) (x - t • m) m‖ ≤ Mgradφ :=
          hMgradφ _ hmem
        have h2 : ‖f x‖ ≤ Mf := hMf x hx
        have h3 : boundB x = Mgradφ * Mf := Set.indicator_of_mem hx _
        rw [h3, norm_mul, norm_neg]
        exact mul_le_mul h1 h2 (norm_nonneg _)
          (le_trans (norm_nonneg _) h1)
      · have h3 : boundB x = 0 := Set.indicator_of_notMem hx _
        have hnot : (x - t • m) ∉ tsupport φ := by
          intro hy
          have h1 : ‖x - t • m‖ ≤ R := hRbound _ hy
          have h2 : ‖x‖ ≤ R + ‖m‖ := by
            calc ‖x‖ = ‖(x - t • m) + t • m‖ := by rw [sub_add_cancel]
              _ ≤ ‖x - t • m‖ + ‖t • m‖ := norm_add_le _ _
              _ = ‖x - t • m‖ + |t| * ‖m‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ R + 1 * ‖m‖ := by
                have h4 : |t| * ‖m‖ ≤ 1 * ‖m‖ :=
                  mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
                linarith
              _ = R + ‖m‖ := by rw [one_mul]
          exact hx (by rwa [hK_def, Metric.mem_closedBall, dist_zero_right])
        have h5 : lineDeriv ℝ (φ : E n → ℝ) (x - t • m) m = 0 :=
          lineDeriv_eq_zero_of_notMem_tsupport hnot
        rw [h3, h5, neg_zero, zero_mul, norm_zero])
    hintB
    (by
      filter_upwards with x
      intro t ht
      have h1 := hasDerivAt_line (f := (φ : E n → ℝ)) (x := x) (m := -m) (t0 := t)
        hdiffφ
      have hfun : (fun s : ℝ => (φ : E n → ℝ) (x + s • (-m)))
          = fun s : ℝ => (φ : E n → ℝ) (x - s • m) := by
        funext s
        congr 1
        rw [smul_neg, ← sub_eq_add_neg]
      have hder : lineDeriv ℝ (φ : E n → ℝ) (x + t • (-m)) (-m)
          = -lineDeriv ℝ (φ : E n → ℝ) (x - t • m) m := by
        rw [smul_neg, ← sub_eq_add_neg]
        rw [(hdiffφ _).lineDeriv_eq_fderiv, (hdiffφ _).lineDeriv_eq_fderiv, map_neg]
      rw [hfun, hder] at h1
      exact h1.mul_const (f x))
  -- translation invariance: the two sides are the same function of t
  have htrans : ∀ t : ℝ, (∫ x, (φ : E n → ℝ) x * f (x + t • m))
      = ∫ x, (φ : E n → ℝ) (x - t • m) * f x := by
    intro t
    have hmp : MeasurePreserving (fun x : E n => x + t • m) volume volume :=
      ⟨measurable_id.add_const _, map_add_right_eq_self volume _⟩
    have h := hmp.integral_comp (Homeomorph.addRight (t • m)).measurableEmbedding
      (fun y => (φ : E n → ℝ) (y - t • m) * f y)
    simp only [add_sub_cancel_right] at h
    exact h
  have hA' := hA.2
  have hB' := hB.2
  simp only [zero_smul, add_zero, sub_zero] at hA' hB'
  have h2 : HasDerivAt (fun t : ℝ => ∫ x, (φ : E n → ℝ) x * f (x + t • m))
      (∫ x, -(lineDeriv ℝ (φ : E n → ℝ) x m) * f x) (0 : ℝ) := by
    rw [funext htrans]
    exact hB'
  have huniq := hA'.unique h2
  rw [huniq, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => neg_mul _ _)

/-- The measure congruence for the unit weight: `Lp` over the weighted
measure `(SobolevWeight.one).measure α` is the same space as `Lp` over the
restricted volume. The proof goes through `SobolevWeight.measure_one` and
the `withDensity 1` computation, then transport by the measure equality;
it is never proved by `rfl`, because the two measures are equal only by
that computation, not definitionally. -/
noncomputable def lpCongrMeasure {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (α : MultiIndex n k) :
    Lp ℝ p ((SobolevWeight.one (n := n) (k := k) (Ω := Ω)).measure α) ≃ₗᵢ[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have h : (SobolevWeight.one (n := n) (k := k) (Ω := Ω)).measure α =
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    SobolevWeight.measure_one α
  rw [h]
  exact LinearIsometryEquiv.refl ℝ _

/-- W^{1,2} on an open domain in `ℝ³`, unweighted: the bounded-domain case.
Boundedness is a property of the chosen domain, witnessed by the concrete
ball instance below. -/
abbrev W12Domain (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :=
  Hk 3 1 Ω

/-- The unit ball in `ℝ³`, as an open set: the concrete bounded domain. -/
def unitBall3 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem unitBall3_bounded :
    Bornology.IsBounded (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  Metric.isBounded_ball

/-- W^{1,2} on the unit ball in `ℝ³`, unweighted. -/
abbrev W12Ball := W12Domain unitBall3

/-- W^{1,2} on the unit ball is complete: the carrier's completeness,
specialized to the unit weight at `p = 2`. -/
noncomputable instance w12BallCompleteSpace : CompleteSpace W12Ball :=
  inferInstance

/-- W^{1,2} on the unit ball is a closed subspace of the ambient sum: the
carrier's closedness, specialized to the unit weight at `p = 2`. -/
theorem w12Ball_isClosed :
    IsClosed ((sobolevSpace 3 1 2 unitBall3
      (SobolevWeight.one (n := 3) (k := 1) (Ω := unitBall3))) :
      Set (SobolevAmbient 3 1 2 unitBall3
        (SobolevWeight.one (n := 3) (k := 1) (Ω := unitBall3)))) :=
  sobolevSpace_isClosed

end PseudoRiemannian
