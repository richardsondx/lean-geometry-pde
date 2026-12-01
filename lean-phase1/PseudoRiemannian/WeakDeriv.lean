/-
WeakDeriv.lean — weak derivatives on the v02 Sobolev carrier.

For a weight `W : SobolevWeight n k Ω`, a multi-index `α : MultiIndex n k`,
an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)`, and `p : ℝ≥0∞` with `1 ≤ p`,
`HasWeakDerivOn Ω u v m` is the slice's `HasWeakDeriv` with `⊤` replaced by
`Ω`: both functions are locally integrable on `Ω` and the distributional
line derivative of the distribution of `u` equals the distribution of `v`.
The file also builds the pairing of an `Lp` function against a test
function and the weak-defect continuous linear map used to cut out the
Sobolev space as a kernel intersection.
-/
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.DerivNotation
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PseudoRiemannian.MultiIndex
import PseudoRiemannian.SobolevWeight

open MeasureTheory Distribution
open scoped MeasureTheory NNReal ENNReal LineDeriv
open Function Set Filter
open TopologicalSpace

noncomputable section

namespace PseudoRiemannian

variable {n k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
variable {W : SobolevWeight n k Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The model Euclidean space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Weak derivative in direction `m` on `Ω` (distributional definition, as in
the slice, with `⊤` replaced by `Ω`). -/
def HasWeakDerivOn (Ω : Opens (E n)) (u v : E n → ℝ) (m : E n) : Prop :=
  LocallyIntegrableOn u (Ω : Set (E n)) volume ∧
    LocallyIntegrableOn v (Ω : Set (E n)) volume ∧
    ∂_{m} (Distribution.ofFun Ω u volume ⊤) = Distribution.ofFun Ω v volume ⊤

/-- The whole-space weak derivative is the `Ω = ⊤` case. -/
abbrev HasWeakDeriv (u v : E n → ℝ) (m : E n) : Prop :=
  HasWeakDerivOn ⊤ u v m

/-! ### Transfer of a.e. statements between `volume`, `volume.restrict Ω` and `W.measure α` -/

theorem ae_of_ae_measure {α : MultiIndex n k} {s : E n → Prop}
    (h : ∀ᵐ a ∂W.measure α, s a) : ∀ᵐ a ∂(volume.restrict (Ω : Set (E n))), s a := by
  have h2 : ∀ᵐ a ∂(volume.restrict (Ω : Set (E n))), W.w α a ≠ 0 → s a := by
    have h3 : ∀ᵐ a ∂(volume.restrict (Ω : Set (E n))).withDensity (W.w α), s a := h
    exact (ae_withDensity_iff (W.measurable α)).mp h3
  filter_upwards [h2, W.pos_ae α] with a ha hpos
  exact ha (ne_of_gt hpos)

theorem ae_measure_of_ae {α : MultiIndex n k} {s : E n → Prop}
    (h : ∀ᵐ a ∂(volume.restrict (Ω : Set (E n))), s a) : ∀ᵐ a ∂W.measure α, s a := by
  have h2 : ∀ᵐ a ∂(volume.restrict (Ω : Set (E n))), W.w α a ≠ 0 → s a := by
    filter_upwards [h] with a ha hw
    exact ha
  exact (ae_withDensity_iff (W.measurable α)).mpr h2

/-! ### Local integrability of `Lp` functions -/

theorem memLp_locallyIntegrableOn [LocalControl W p] {α : MultiIndex n k}
    (x : Lp ℝ p (W.measure α)) :
    LocallyIntegrableOn (x : E n → ℝ) (Ω : Set (E n)) volume := by
  intro x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  have hK : IsCompact (Metric.closedBall x₀ (r / 2)) := isCompact_closedBall _ _
  have hKΩ : Metric.closedBall x₀ (r / 2) ⊆ (Ω : Set (E n)) :=
    (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hball
  obtain ⟨C, hC⟩ := LocalControl.bound (W := W) (p := p)
    (Metric.closedBall x₀ (r / 2)) hK hKΩ α
  have hfin : eLpNorm (fun a => (x : E n → ℝ) a) 1
      (volume.restrict (Metric.closedBall x₀ (r / 2))) < ⊤ :=
    lt_of_le_of_lt (hC x) (ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr ENNReal.coe_ne_top)
      (lt_top_iff_ne_top.mpr (Lp.memLp x).eLpNorm_ne_top))
  have hint : IntegrableOn (x : E n → ℝ) (Metric.closedBall x₀ (r / 2)) volume := by
    have hmem : MemLp (x : E n → ℝ) 1 (volume.restrict (Metric.closedBall x₀ (r / 2))) :=
      hfin
    have hint' : Integrable (x : E n → ℝ) (volume.restrict (Metric.closedBall x₀ (r / 2))) := by
      rw [memLp_one_iff_integrable] at hmem
      exact hmem
    exact hint'
  refine ⟨Metric.ball x₀ (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)), ?_⟩
  exact hint.mono_set Metric.ball_subset_closedBall

/-! ### The distributional calculus for `HasWeakDerivOn` -/

theorem HasWeakDerivOn.unique {u v w : E n → ℝ} {m : E n}
    (hv : HasWeakDerivOn Ω u v m) (hw : HasWeakDerivOn Ω u w m) :
    v =ᵐ[volume.restrict (Ω : Set (E n))] w := by
  have h : Distribution.ofFun Ω v volume ⊤ = Distribution.ofFun Ω w volume ⊤ := by
    rw [← hv.2.2, ← hw.2.2]
  exact Distribution.ofFun_injective hv.2.1 hw.2.1 h

theorem HasWeakDerivOn.congr_ae {u u' v v' : E n → ℝ} {m : E n}
    (hu : u =ᵐ[volume.restrict (Ω : Set (E n))] u')
    (hv : v =ᵐ[volume.restrict (Ω : Set (E n))] v')
    (h : HasWeakDerivOn Ω u v m) : HasWeakDerivOn Ω u' v' m := by
  refine ⟨LocallyIntegrableOn.congr hu h.1, LocallyIntegrableOn.congr hv h.2.1, ?_⟩
  have e1 : Distribution.ofFun Ω u volume ⊤ = Distribution.ofFun Ω u' volume ⊤ :=
    Distribution.ofFun_congr_ae hu
  have e2 : Distribution.ofFun Ω v volume ⊤ = Distribution.ofFun Ω v' volume ⊤ :=
    Distribution.ofFun_congr_ae hv
  rw [← e1, ← e2, h.2.2]

theorem HasWeakDerivOn.iff_integral {u v : E n → ℝ} {m : E n}
    (hu : LocallyIntegrableOn u (Ω : Set (E n)) volume)
    (hv : LocallyIntegrableOn v (Ω : Set (E n)) volume) :
    HasWeakDerivOn Ω u v m ↔
      ∀ φ : TestFunction Ω ℝ ⊤,
        ∫ x, φ x * v x = -∫ x, lineDeriv ℝ (φ : E n → ℝ) x m * u x := by
  have hpt : ∀ φ : TestFunction Ω ℝ ⊤, ∀ x,
      (-∂_{m} φ) x * u x =
        -(lineDeriv ℝ (φ : E n → ℝ) x m * u x) := by
    intro φ x
    have h1 : (-∂_{m} φ) x = -lineDeriv ℝ (φ : E n → ℝ) x m := by
      rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ)]
      simp [TestFunction.lineDerivCLM_apply]
    rw [h1, neg_mul]
  constructor
  · intro h φ
    have e1 : (∂_{m} (Distribution.ofFun Ω u volume ⊤)) φ =
        (Distribution.ofFun Ω v volume ⊤) φ := by rw [h.2.2]
    rw [Distribution.lineDerivOp_apply_apply, Distribution.ofFun_apply hu,
      Distribution.ofFun_apply hv] at e1
    simp only [smul_eq_mul] at e1
    rw [← e1, integral_congr_ae (Filter.Eventually.of_forall (hpt φ)), integral_neg]
  · intro h
    refine ⟨hu, hv, ?_⟩
    ext φ
    rw [Distribution.lineDerivOp_apply_apply, Distribution.ofFun_apply hu,
      Distribution.ofFun_apply hv]
    simp only [smul_eq_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall (hpt φ)), integral_neg, h φ]

theorem HasWeakDerivOn.zero {m : E n} :
    HasWeakDerivOn Ω (0 : E n → ℝ) 0 m := by
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
  rw [Distribution.ofFun_zero]
  exact LineDeriv.lineDerivOp_zero m

theorem HasWeakDerivOn.add {u u' v v' : E n → ℝ} {m : E n}
    (h : HasWeakDerivOn Ω u v m) (h' : HasWeakDerivOn Ω u' v' m) :
    HasWeakDerivOn Ω (u + u') (v + v') m := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_⟩
  rw [Distribution.ofFun_add h.1 h'.1, Distribution.ofFun_add h.2.1 h'.2.1,
    LineDeriv.lineDerivOp_add, h.2.2, h'.2.2]

theorem HasWeakDerivOn.smul {u v : E n → ℝ} {m : E n} (c : ℝ)
    (h : HasWeakDerivOn Ω u v m) :
    HasWeakDerivOn Ω (c • u) (c • v) m := by
  refine ⟨h.1.smul c, h.2.1.smul c, ?_⟩
  rw [Distribution.ofFun_smul c, Distribution.ofFun_smul c, LineDeriv.lineDerivOp_smul,
    h.2.2]

/-! ### Test functions: bounds and `Lp` representatives -/

/-- A test function is bounded. -/
theorem testFun_bound (φ : TestFunction Ω ℝ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ x‖ ≤ M := by
  by_cases hne : (tsupport φ).Nonempty
  · have hcont : Continuous (fun x => ‖(φ : E n → ℝ) x‖) :=
      continuous_norm.comp (TestFunction.contDiff φ).continuous
    obtain ⟨x₀, -, hxmax⟩ := (TestFunction.hasCompactSupport φ).exists_isMaxOn hne
      hcont.continuousOn
    refine ⟨‖φ x₀‖, norm_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport φ
    · exact hxmax hx
    · have hφx : φ x = 0 := by
        by_contra hne'
        exact hx (subset_closure (Function.mem_support.mpr hne'))
      rw [hφx]
      simp
  · refine ⟨0, le_refl 0, fun x => ?_⟩
    have hφx : φ x = 0 := by
      by_contra hne'
      exact hne ⟨x, subset_closure (Function.mem_support.mpr hne')⟩
    rw [hφx]
    simp

/-- A test function is `MemLp` in every weighted measure. -/
theorem memLp_testFun [LocalControl W p] (α : MultiIndex n k)
    (φ : TestFunction Ω ℝ ⊤) :
    MemLp (φ : E n → ℝ) p (W.measure α) := by
  obtain ⟨M, hM0, hM⟩ := testFun_bound φ
  have hmeas : AEStronglyMeasurable (φ : E n → ℝ) (W.measure α) :=
    (TestFunction.contDiff φ).continuous.aestronglyMeasurable
  by_cases hp : p = ⊤
  · subst hp
    exact memLp_top_of_bound hmeas M (Filter.Eventually.of_forall hM)
  · have hp0 : p ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
      rw [h0] at h1
      exact absurd h1 (by norm_num)
    have hpR : (0 : ℝ) < p.toReal := by
      have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
      have h2 := ENNReal.toReal_mono hp h1
      rw [ENNReal.toReal_one] at h2
      exact lt_of_lt_of_le one_pos h2
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    rw [← lt_top_iff_ne_top]
    have hK : IsCompact (tsupport φ) := TestFunction.hasCompactSupport φ
    have hw_int : IntegrableOn (W.w α) (tsupport φ) (volume.restrict (Ω : Set (E n))) :=
      (W.locallyIntegrable α).integrableOn_isCompact hK
    have hw_fin : (∫⁻ a in tsupport φ, W.w α a ∂(volume.restrict (Ω : Set (E n)))) < ⊤ := by
      have hw_int' : Integrable (W.w α)
          ((volume.restrict (Ω : Set (E n))).restrict (tsupport φ)) := hw_int
      have h1 : (∫⁻ a, ‖W.w α a‖ₑ
          ∂((volume.restrict (Ω : Set (E n))).restrict (tsupport φ))) < ⊤ :=
        hw_int'.hasFiniteIntegral
      have h3 : (fun a => ‖W.w α a‖ₑ) = W.w α := funext fun a => by simp
      rw [h3] at h1
      exact h1
    have hmeas2 : Measurable (fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal) := by
      have hcont : Continuous (fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal) := by
        have heq : (fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal)
            = fun a => (ENNReal.ofReal |φ a|) ^ p.toReal := by
          funext a
          rw [Real.eNorm_eq_ofReal_abs]
        rw [heq]
        exact ENNReal.continuous_rpow_const.comp
          (ENNReal.continuous_ofReal.comp
            (continuous_abs.comp (TestFunction.contDiff φ).continuous))
      exact hcont.measurable
    have hwd : (∫⁻ a, ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal ∂(W.measure α))
        = ∫⁻ a, (W.w α * fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal) a
            ∂(volume.restrict (Ω : Set (E n))) := by
      show (∫⁻ a, ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal
          ∂((volume.restrict (Ω : Set (E n))).withDensity (W.w α))) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (W.measurable α) hmeas2]
    have hφbound : ∀ a, ‖(φ : E n → ℝ) a‖ₑ ≤ ENNReal.ofReal M := by
      intro a
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by rw [← Real.norm_eq_abs]; exact hM a)
    have hbound : ∀ a, (W.w α * fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal) a
        ≤ (ENNReal.ofReal M ^ p.toReal) * W.w α a := by
      intro a
      have h1 : ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal ≤ ENNReal.ofReal M ^ p.toReal :=
        ENNReal.rpow_le_rpow (hφbound a) (by positivity)
      calc (W.w α * fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal) a
          = W.w α a * ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal := rfl
        _ ≤ W.w α a * ENNReal.ofReal M ^ p.toReal :=
          mul_le_mul_of_nonneg_left h1 zero_le
        _ = (ENNReal.ofReal M ^ p.toReal) * W.w α a := mul_comm _ _
    have hsupp : (W.w α * fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal).support ⊆ tsupport φ := by
      intro a ha
      rw [Function.mem_support] at ha
      have h2 : ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal ≠ 0 := by
        intro h0
        apply ha
        show W.w α a * ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal = 0
        rw [h0, mul_zero]
      have h3 : ‖(φ : E n → ℝ) a‖ₑ ≠ 0 := by
        intro h0
        apply h2
        rw [h0]
        exact ENNReal.zero_rpow_of_pos hpR
      have h4 : (φ : E n → ℝ) a ≠ 0 := by
        intro h0
        apply h3
        rw [h0]
        simp
      exact subset_closure (Function.mem_support.mpr h4)
    have hset : (∫⁻ a, (W.w α * fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal) a
          ∂(volume.restrict (Ω : Set (E n))))
        = ∫⁻ a in tsupport φ, (W.w α * fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal) a
            ∂(volume.restrict (Ω : Set (E n))) :=
      (setLIntegral_eq_of_support_subset hsupp).symm
    rw [hwd, hset]
    calc (∫⁻ a in tsupport φ, (W.w α * fun a => ‖(φ : E n → ℝ) a‖ₑ ^ p.toReal) a
            ∂(volume.restrict (Ω : Set (E n))))
        ≤ ∫⁻ a in tsupport φ, (ENNReal.ofReal M ^ p.toReal) * W.w α a
            ∂(volume.restrict (Ω : Set (E n))) :=
          lintegral_mono_ae (Filter.Eventually.of_forall fun a => hbound a)
      _ = (ENNReal.ofReal M ^ p.toReal) *
            ∫⁻ a in tsupport φ, W.w α a ∂(volume.restrict (Ω : Set (E n))) :=
          lintegral_const_mul _ (W.measurable α)
      _ < ⊤ := lt_top_iff_ne_top.mpr
          (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
            (ne_of_lt hw_fin))

/-- The `Lp` representative of a test function. -/
noncomputable def testFunLpOn (α : MultiIndex n k) [LocalControl W p]
    (φ : TestFunction Ω ℝ ⊤) : Lp ℝ p (W.measure α) :=
  (memLp_testFun (W := W) (p := p) α φ).toLp

theorem testFunLpOn_coeFn (α : MultiIndex n k) [LocalControl W p]
    (φ : TestFunction Ω ℝ ⊤) :
    ((testFunLpOn (W := W) (p := p) α φ : Lp ℝ p (W.measure α)) : E n → ℝ)
      =ᵐ[W.measure α] (φ : E n → ℝ) :=
  MemLp.coeFn_toLp (memLp_testFun (W := W) (p := p) α φ)

/-! ### Pairing an `Lp` function against a test function -/

/-- The product of an `Lp` function with a test function is integrable. -/
theorem integrable_mul_testFun [LocalControl W p] {α : MultiIndex n k}
    (x : Lp ℝ p (W.measure α)) (ψ : TestFunction Ω ℝ ⊤) :
    Integrable (fun a => (x : E n → ℝ) a * ψ a) volume := by
  have hx : IntegrableOn (x : E n → ℝ) (tsupport ψ) volume :=
    (memLp_locallyIntegrableOn (W := W) (p := p) x).integrableOn_compact_subset
      ψ.tsupport_subset (TestFunction.hasCompactSupport ψ)
  have hx' : Integrable (x : E n → ℝ) (volume.restrict (tsupport ψ)) := hx
  obtain ⟨M, hM0, hM⟩ := testFun_bound ψ
  have hprod : Integrable (fun a => (x : E n → ℝ) a * ψ a)
      (volume.restrict (tsupport ψ)) :=
    hx'.mul_bdd (TestFunction.contDiff ψ).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => hM a)
  have hsupp : Function.support (fun a => (x : E n → ℝ) a * ψ a) ⊆ tsupport ψ := by
    intro a ha
    rw [Function.mem_support] at ha
    have hψ : ψ a ≠ 0 := by
      by_contra hne
      exact ha (by simp [hne])
    exact subset_closure (Function.mem_support.mpr hψ)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprod

/-- The integral of an `Lp` function against a test function is bounded by a
constant (depending only on the test function) times the `Lp` norm. -/
theorem norm_integral_mul_testFun_le [LocalControl W p] {α : MultiIndex n k}
    (ψ : TestFunction Ω ℝ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Lp ℝ p (W.measure α),
      ‖∫ a, (x : E n → ℝ) a * ψ a‖ ≤ C * ‖x‖ := by
  obtain ⟨M, hM0, hM⟩ := testFun_bound ψ
  obtain ⟨C, hC⟩ := LocalControl.bound (W := W) (p := p) (tsupport ψ)
    (TestFunction.hasCompactSupport ψ)
    ψ.tsupport_subset α
  refine ⟨M * C.toReal, by positivity, fun x => ?_⟩
  have hK : IsCompact (tsupport ψ) := TestFunction.hasCompactSupport ψ
  have hintK : Integrable (x : E n → ℝ) (volume.restrict (tsupport ψ)) :=
    (memLp_locallyIntegrableOn (W := W) (p := p) x).integrableOn_compact_subset
      ψ.tsupport_subset hK
  have h1 : ‖∫ a, (x : E n → ℝ) a * ψ a‖ ≤ ∫ a, ‖(x : E n → ℝ) a * ψ a‖ :=
    norm_integral_le_integral_norm _
  have h2 : (∫ a, ‖(x : E n → ℝ) a * ψ a‖) =
      ∫ a in tsupport ψ, ‖(x : E n → ℝ) a * ψ a‖ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ψ)
      (f := fun a => ‖(x : E n → ℝ) a * ψ a‖) (fun a ha => by
        have hψ : ψ a = 0 := by
          by_contra hne
          exact ha (subset_closure (Function.mem_support.mpr hne))
        simp [hψ])).symm
  have h3 : (∫ a in tsupport ψ, ‖(x : E n → ℝ) a * ψ a‖) ≤
      ∫ a in tsupport ψ, ‖(x : E n → ℝ) a‖ * M := by
    apply setIntegral_mono_on
    · exact (integrable_mul_testFun x ψ).norm.integrableOn
    · exact hintK.norm.mul_const M
    · exact hK.measurableSet
    · intro a _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM a) (norm_nonneg _)
  have h4 : (∫ a in tsupport ψ, ‖(x : E n → ℝ) a‖ * M) =
      (∫ a in tsupport ψ, ‖(x : E n → ℝ) a‖) * M := integral_mul_const _ _
  have h5 : (∫ a in tsupport ψ, ‖(x : E n → ℝ) a‖) =
      (eLpNorm (fun a => (x : E n → ℝ) a) 1 (volume.restrict (tsupport ψ))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun a => norm_nonneg _)
      hintK.norm.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hintK.aestronglyMeasurable]
    congr 1
    apply lintegral_congr_ae
    filter_upwards with a
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  have h6 : (eLpNorm (fun a => (x : E n → ℝ) a) 1 (volume.restrict (tsupport ψ))).toReal ≤
      (C * eLpNorm (fun a => (x : E n → ℝ) a) p (W.measure α)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (Lp.memLp x).eLpNorm_ne_top) (hC x)
  have h7 : (C * eLpNorm (fun a => (x : E n → ℝ) a) p (W.measure α)).toReal =
      C.toReal * ‖x‖ := by
    rw [ENNReal.toReal_mul]
    congr 1
  calc ‖∫ a, (x : E n → ℝ) a * ψ a‖
      ≤ ∫ a, ‖(x : E n → ℝ) a * ψ a‖ := h1
    _ = ∫ a in tsupport ψ, ‖(x : E n → ℝ) a * ψ a‖ := h2
    _ ≤ ∫ a in tsupport ψ, ‖(x : E n → ℝ) a‖ * M := h3
    _ = (eLpNorm (fun a => (x : E n → ℝ) a) 1 (volume.restrict (tsupport ψ))).toReal * M := by
        rw [h4, h5]
    _ ≤ (C * eLpNorm (fun a => (x : E n → ℝ) a) p (W.measure α)).toReal * M :=
        mul_le_mul_of_nonneg_right h6 hM0
    _ = (M * C.toReal) * ‖x‖ := by rw [h7]; ring

/-- The pairing `(x, ψ) ↦ ∫ (x a * ψ a)` as a continuous linear map on `Lp`. -/
noncomputable def testPairing [LocalControl W p] (α : MultiIndex n k)
    (ψ : TestFunction Ω ℝ ⊤) :
    Lp ℝ p (W.measure α) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ a, (x : E n → ℝ) a * ψ a
      map_add' := by
        intro x y
        have hxy : (fun a => ((x + y : Lp ℝ p (W.measure α)) : E n → ℝ) a * ψ a)
            =ᵐ[volume] fun a => ((x : E n → ℝ) a + (y : E n → ℝ) a) * ψ a := by
          have h1 : ∀ᵐ a ∂(volume.restrict (Ω : Set (E n))),
              ((x + y : Lp ℝ p (W.measure α)) : E n → ℝ) a =
                ((x : E n → ℝ) + (y : E n → ℝ)) a := by
            apply ae_of_ae_measure (W := W) (α := α)
            exact MeasureTheory.Lp.coeFn_add x y
          rw [ae_restrict_iff' Ω.isOpen.measurableSet] at h1
          filter_upwards [h1] with a ha
          by_cases haΩ : a ∈ (Ω : Set (E n))
          · rw [ha haΩ, Pi.add_apply]
          · have hψ : ψ a = 0 := by
              by_contra hne
              exact haΩ (ψ.tsupport_subset (subset_closure (Function.mem_support.mpr hne)))
            rw [hψ, mul_zero, mul_zero]
        rw [integral_congr_ae hxy]
        have e : (fun a => ((x : E n → ℝ) a + (y : E n → ℝ) a) * ψ a)
            = (fun a => (x : E n → ℝ) a * ψ a) + (fun a => (y : E n → ℝ) a * ψ a) := by
          funext a
          rw [Pi.add_apply, add_mul]
        rw [e]
        exact integral_add (integrable_mul_testFun x ψ) (integrable_mul_testFun y ψ)
      map_smul' := by
        intro c x
        have hcx : (fun a => ((c • x : Lp ℝ p (W.measure α)) : E n → ℝ) a * ψ a)
            =ᵐ[volume] fun a => (c • (x : E n → ℝ)) a * ψ a := by
          have h1 : ∀ᵐ a ∂(volume.restrict (Ω : Set (E n))),
              ((c • x : Lp ℝ p (W.measure α)) : E n → ℝ) a =
                (c • (x : E n → ℝ)) a := by
            apply ae_of_ae_measure (W := W) (α := α)
            exact MeasureTheory.Lp.coeFn_smul c x
          rw [ae_restrict_iff' Ω.isOpen.measurableSet] at h1
          filter_upwards [h1] with a ha
          by_cases haΩ : a ∈ (Ω : Set (E n))
          · rw [ha haΩ]
          · have hψ : ψ a = 0 := by
              by_contra hne
              exact haΩ (ψ.tsupport_subset (subset_closure (Function.mem_support.mpr hne)))
            rw [hψ, mul_zero, mul_zero]
        rw [integral_congr_ae hcx]
        have e : (fun a => (c • (x : E n → ℝ)) a * ψ a)
            = c • (fun a => (x : E n → ℝ) a * ψ a) := by
          funext a
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [e]
        simp only [smul_eq_mul]
        exact integral_const_mul _ _
    } (Classical.choose (norm_integral_mul_testFun_le (W := W) (p := p) (α := α) ψ))
    (Classical.choose_spec (norm_integral_mul_testFun_le (W := W) (p := p) (α := α) ψ)).2

theorem testPairing_apply [LocalControl W p] (α : MultiIndex n k)
    (ψ : TestFunction Ω ℝ ⊤) (x : Lp ℝ p (W.measure α)) :
    testPairing (W := W) (p := p) α ψ x = ∫ a, (x : E n → ℝ) a * ψ a := by
  simp [testPairing, LinearMap.mkContinuous_apply]

/-- The weak defect: the linear functional measuring failure of the
integration-by-parts identity for the edge `α → α.step i hi` against `φ`. -/
noncomputable def weakDefect [LocalControl W p] (α : MultiIndex n k) (i : Fin n)
    (hi : α.order < k) (φ : TestFunction Ω ℝ ⊤) :
    PiLp p (fun β : MultiIndex n k => Lp ℝ p (W.measure β)) →L[ℝ] ℝ where
  toFun x := testPairing (W := W) (p := p) (α.step i hi) φ (x (α.step i hi)) +
    testPairing (W := W) (p := p) α
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ) (x α)
  map_add' x y := by
    simp only [PiLp.add_apply, map_add]
    ring
  map_smul' c x := by
    simp only [PiLp.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    ring
  cont := by
    exact ((testPairing (W := W) (p := p) (α.step i hi) φ).continuous.comp
      (PiLp.continuous_apply (p := p)
        (β := fun β : MultiIndex n k => Lp ℝ p (W.measure β))
        (i := α.step i hi))).add
      ((testPairing (W := W) (p := p) α
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ)).continuous.comp
        (PiLp.continuous_apply (p := p)
          (β := fun β : MultiIndex n k => Lp ℝ p (W.measure β)) (i := α)))

theorem weakDefect_apply [LocalControl W p] (α : MultiIndex n k) (i : Fin n)
    (hi : α.order < k) (φ : TestFunction Ω ℝ ⊤)
    (x : PiLp p (fun β : MultiIndex n k => Lp ℝ p (W.measure β))) :
    weakDefect (W := W) (p := p) α i hi φ x =
      (∫ a, ((x (α.step i hi) : Lp ℝ p (W.measure (α.step i hi))) : E n → ℝ) a * φ a)
        + (∫ a, ((x α : Lp ℝ p (W.measure α)) : E n → ℝ) a
            * ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
              TestFunction Ω ℝ ⊤) : E n → ℝ) a) := by
  show testPairing (W := W) (p := p) (α.step i hi) φ (x (α.step i hi)) +
      testPairing (W := W) (p := p) α
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ) (x α) = _
  simp only [testPairing_apply]

#print axioms HasWeakDerivOn.unique
#print axioms HasWeakDerivOn.congr_ae
#print axioms HasWeakDerivOn.iff_integral
#print axioms HasWeakDerivOn.zero
#print axioms HasWeakDerivOn.add
#print axioms HasWeakDerivOn.smul
#print axioms testFun_bound
#print axioms memLp_testFun
#print axioms testFunLpOn_coeFn
#print axioms integrable_mul_testFun
#print axioms norm_integral_mul_testFun_le
#print axioms testPairing_apply
#print axioms weakDefect_apply

end PseudoRiemannian
