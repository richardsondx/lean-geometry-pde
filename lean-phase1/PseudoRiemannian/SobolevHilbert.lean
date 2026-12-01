/-
SobolevHilbert.lean — the `p = 2` Hilbert specialization of the carrier.
Run: stage2-mathlib-geometry-phase3-embeddings-01.
Baseline: Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

`SobolevHilbert n k Ω W` is the carrier at `p = 2`. The inner product is
inherited from the ambient `PiLp 2` product, so the norm-squared formula and
the inner-product sum formula follow from `PiLp.norm_eq_of_L2` and
`PiLp.inner_apply`, with each component inner product given by
`L2.inner_def` against its own weighted measure `μ_α`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.PiLp
import PseudoRiemannian.SobolevSpace

open MeasureTheory
open TopologicalSpace
open scoped MeasureTheory NNReal ENNReal InnerProductSpace

noncomputable section

namespace PseudoRiemannian

variable {n k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
variable {W : SobolevWeight n k Ω}

/-- The `p = 2` specialization of the carrier. -/
abbrev SobolevHilbert (n k : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (W : SobolevWeight n k Ω) : Type :=
  SobolevSpace n k 2 Ω W

/-- The `p = 2` carrier is a Hilbert space, by inheritance from `PiLp 2`. -/
noncomputable instance sobolevHilbertInnerProductSpace :
    InnerProductSpace ℝ (SobolevHilbert n k Ω W) :=
  inferInstance

/-- The norm-squared formula at `p = 2`. -/
theorem sobolevHilbert_norm_sq (x : SobolevHilbert n k Ω W) :
    ‖x‖ ^ 2 = ∑ α : MultiIndex n k,
      ‖((x : SobolevAmbient n k 2 Ω W) α : Lp ℝ 2 (W.measure α))‖ ^ 2 := by
  rw [sobolev_norm_eq_of_L2]
  exact (Real.sq_sqrt (Finset.sum_nonneg fun α _ => sq_nonneg _))

/-- The inner product is the sum of the component inner products. -/
theorem sobolevHilbert_inner (x y : SobolevHilbert n k Ω W) :
    ⟪x, y⟫_ℝ = ∑ α : MultiIndex n k,
      ⟪((x : SobolevAmbient n k 2 Ω W) α : Lp ℝ 2 (W.measure α)),
        ((y : SobolevAmbient n k 2 Ω W) α : Lp ℝ 2 (W.measure α))⟫_ℝ :=
  PiLp.inner_apply _ _

/-- Each component inner product is the integral against its own weighted
measure `μ_α` (not against volume). -/
theorem sobolevHilbert_inner_eq_integral (x y : SobolevHilbert n k Ω W) :
    ⟪x, y⟫_ℝ = ∑ α : MultiIndex n k,
      ∫ a, ((y : SobolevAmbient n k 2 Ω W) α : EuclideanSpace ℝ (Fin n) → ℝ) a *
        ((x : SobolevAmbient n k 2 Ω W) α : EuclideanSpace ℝ (Fin n) → ℝ) a
          ∂(W.measure α) := by
  rw [sobolevHilbert_inner]
  apply Finset.sum_congr rfl
  intro α _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with a
  rw [RCLike.inner_apply]
  simp

end PseudoRiemannian

#print axioms PseudoRiemannian.sobolevHilbert_norm_sq
#print axioms PseudoRiemannian.sobolevHilbert_inner
#print axioms PseudoRiemannian.sobolevHilbert_inner_eq_integral
