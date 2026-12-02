/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/

import Mathlib.Topology.Sets.Opens
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import PseudoRiemannian.MultiIndex

/-!
Sobolev weights for the parameterized carrier.

A `SobolevWeight` bundles one density `w α` per multi-index with its four
interface facts: measurability, almost-everywhere positivity, almost-everywhere
finiteness, and local integrability [v02]. Local integrability is load
bearing: it puts every test function inside `Lp ℝ p (W.measure α)`.
`IsLocalControl` is a separate `Prop` class because it depends on `p` while the
weight does not; it bounds unweighted `L¹` norms on compact sets by weighted
`Lp` norms. The unit weight discharges it by the finite-measure comparison
of `Lp` norms.
-/

open MeasureTheory
open scoped ENNReal
open scoped NNReal

variable {n k : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}

/-- The domain measure: volume restricted to `Ω`. -/
noncomputable def domMeasure (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))

/-- A Sobolev weight: one density per multi-index, with measurability,
almost-everywhere positivity and finiteness, and local integrability [v02]. -/
structure SobolevWeight (n k : ℕ) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) where
  w : MultiIndex n k → EuclideanSpace ℝ (Fin n) → ℝ≥0∞
  measurable : ∀ α, Measurable (w α)
  pos_ae : ∀ α, ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
    0 < w α x
  finite_ae : ∀ α, ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
    w α x < ⊤
  locally_integrable : ∀ α,
    LocallyIntegrable (w α) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

namespace SobolevWeight

variable {W : SobolevWeight n k Ω}

/-- The weighted component measure: the domain measure with density `w α`. -/
noncomputable def measure (W : SobolevWeight n k Ω) (α : MultiIndex n k) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).withDensity (W.w α)

/-- The unit weight: every density is `1`. -/
def one : SobolevWeight n k Ω where
  w := fun _ _ => 1
  measurable := fun _ => measurable_const
  pos_ae := fun _ => Filter.Eventually.of_forall fun _ => by simp
  finite_ae := fun _ => Filter.Eventually.of_forall fun _ => by simp
  locally_integrable := fun _ => locallyIntegrable_const_eNorm (by simp : ‖(1 : ℝ≥0∞)‖ₑ ≠ ⊤)

/-- The unit-weight component measure is the domain measure. -/
theorem measure_one (α : MultiIndex n k) :
    (SobolevWeight.one (n := n) (k := k) (Ω := Ω)).measure α =
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  simp [measure, SobolevWeight.one]

end SobolevWeight

/-- Local control: on every compact `K ⊆ Ω`, the unweighted `L¹` norm on `K`
is bounded by a finite constant times the weighted `Lp` norm. This is data of
the carrier, a hypothesis, not a proved lemma here. -/
class IsLocalControl (W : SobolevWeight n k Ω) (p : ℝ≥0∞) : Prop where
  bound : ∀ (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
    K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) → ∀ α : MultiIndex n k,
    ∃ C : ℝ≥0, ∀ f : Lp ℝ p (W.measure α),
      eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) 1 (volume.restrict K) ≤
        C * eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p (W.measure α)

/-- The unit weight satisfies local control, by the finite-measure comparison
of `Lp` norms (`L¹(K) ≤ vol(K)^{1 - 1/p} · Lp(K)`) and monotonicity of the
`Lp` norm under restriction. -/
instance localControl_one {n k : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLocalControl (SobolevWeight.one (n := n) (k := k) (Ω := Ω)) p where
  bound K hK hKΩ α := by
    have hvolK : volume K < ⊤ := hK.measure_lt_top
    refine ⟨(volume K).toNNReal ^ (1 - 1 / p.toReal), fun f => ?_⟩
    have h1p : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hstep1 : eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) 1
        (volume.restrict K) ≤
        eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p (volume.restrict K) *
          (volume.restrict K) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos h1p one_pos
    have hstep2 : eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p
        (volume.restrict K) ≤
        eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hKΩ le_rfl)
    have hmeas : (volume.restrict K) Set.univ = volume K := by
      rw [Measure.restrict_apply_univ]
    rw [hmeas] at hstep1
    have hcoe : ((volume K).toNNReal : ℝ≥0∞) = volume K :=
      ENNReal.coe_toNNReal hvolK.ne
    have h1r : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
    rw [h1r] at hstep1
    simp only [div_one] at hstep1
    calc eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) 1 (volume.restrict K)
        ≤ eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p (volume.restrict K) *
            volume K ^ (1 - 1 / p.toReal) := hstep1
      _ = eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p (volume.restrict K) *
            ((volume K).toNNReal : ℝ≥0∞) ^ (1 - 1 / p.toReal) := by rw [hcoe]
      _ ≤ eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
            ((volume K).toNNReal : ℝ≥0∞) ^ (1 - 1 / p.toReal) := by
          exact mul_le_mul' hstep2 le_rfl
      _ = (↑((volume K).toNNReal ^ (1 - 1 / p.toReal)) : ℝ≥0∞) *
            eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p
              ((SobolevWeight.one (n := n) (k := k) (Ω := Ω)).measure α) := by
          have hr : 0 ≤ 1 - 1 / p.toReal := by
            by_cases hp : p = ⊤
            · simp [hp]
            · have hp' : (1 : ℝ) ≤ p.toReal := by
                simpa using ENNReal.toReal_mono hp h1p
              exact sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hp')).2 hp')
          simp only [SobolevWeight.measure_one, ENNReal.coe_rpow_of_nonneg, hr, mul_comm]
