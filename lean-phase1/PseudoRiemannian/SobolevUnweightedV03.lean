/-
The unweighted case: the carrier with the unit weight, the measure
congruence for `withDensity 1`, and bounded-domain W^{1,2}.
Run: stage2-mathlib-geometry-phase3-weighted-01.
Baseline: Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Design: docs/carrier-design/CarrierDesign-v02.md, CarrierStructure-v02.md.

V03: this file adapts the VM weighted-01 copy (79 lines, hash 47e8b0da...)
to the Mac namespaced chain. V02 was the verbatim copy and failed with
unknown identifiers, because the Mac chain puts `SobolevSpace`,
`sobolevSpace`, `SobolevAmbient`, and `sobolevSpace_isClosed` inside
`namespace PseudoRiemannian`, and Mac `SobolevWeight.one` takes `n`, `k`,
`Ω` as implicit arguments. Changes from V02, three only:
- wrap the declarations in `namespace PseudoRiemannian`;
- pass the unit weight with named arguments;
- print axioms with full names.
No theorem statement and no proof changed.
-/

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.MetricSpace.Bounded
import PseudoRiemannian.SobolevSpace

open MeasureTheory TopologicalSpace
open scoped ENNReal BigOperators

noncomputable section

variable {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace PseudoRiemannian

/-- The unweighted Sobolev space `W^{k,p}(Ω)`: the carrier at the unit
weight. -/
abbrev Wkp (n k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :=
  SobolevSpace n k p Ω (SobolevWeight.one (n := n) (k := k) (Ω := Ω))

/-- The unweighted Sobolev space `H^k(Ω)`: the carrier at `p = 2` and the
unit weight. -/
abbrev Hk (n k : ℕ) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :=
  Wkp n k 2 Ω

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

end

#print axioms PseudoRiemannian.lpCongrMeasure
#print axioms PseudoRiemannian.w12Ball_isClosed
