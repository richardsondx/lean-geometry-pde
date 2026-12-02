/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/

module

public import PseudoRiemannian.Metric
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Analysis.LocallyConvex.Bounded

/-!
# Bundle metrics of general signature

`Bundle.RiemannianMetric` carries a positivity field, so it cannot
hold a metric of indefinite signature. This file adds the general
shape next to it: `Bundle.GeneralMetric` keeps the fiberwise bilinear
form, symmetry, and fiberwise nondegeneracy, and drops positivity.
Every Riemannian metric, continuous or smooth, is a general metric
(`Bundle.RiemannianMetric.toGeneralMetric`,
`Bundle.ContMDiffRiemannianMetric.toGeneralMetric`), and the first
piece of general theory is the fiberwise flat isomorphism
(`Bundle.GeneralMetric.fiberFlatEquiv`), the bundle analogue of
`PseudoRiemannianMetric.flatEquiv`.

For a metric on a single normed space that is the identity on some
basis, the constant family over any base is an actual
`Bundle.RiemannianMetric` on the trivial bundle
(`PseudoRiemannianMetric.toTrivialBundleRiemannianMetric`).
-/

@[expose] public section

open Module

namespace Bundle

/-- A metric of general signature on the fibers of a vector bundle:
a fiberwise bilinear form that is symmetric and nondegenerate.
Unlike `Bundle.RiemannianMetric` there is no positivity field, so
indefinite signatures are allowed. -/
structure GeneralMetric {B : Type*} (E : B → Type*)
    [(b : B) → TopologicalSpace (E b)] [(b : B) → AddCommGroup (E b)]
    [(b : B) → Module ℝ (E b)] where
  /-- The bilinear form along the fibers of the bundle. -/
  inner (b : B) : E b →ₗ[ℝ] E b →ₗ[ℝ] ℝ
  /-- The form is symmetric in its two arguments. -/
  symm (b : B) (v w : E b) : inner b v w = inner b w v
  /-- The form is nondegenerate on each fiber. -/
  nondeg (b : B) : ∀ v, (∀ w, inner b v w = 0) → v = 0

/-- A Riemannian metric is a general metric: positivity gives
fiberwise nondegeneracy. -/
def RiemannianMetric.toGeneralMetric {B : Type*} {E : B → Type*}
    [(b : B) → TopologicalSpace (E b)] [(b : B) → AddCommGroup (E b)]
    [(b : B) → Module ℝ (E b)] (g : RiemannianMetric E) : GeneralMetric E where
  inner b :=
    { toFun := fun v => (g.inner b v).toLinearMap
      map_add' := fun v₁ v₂ => by
        ext w
        simp [map_add]
      map_smul' := fun c v => by
        ext w
        simp [map_smul] }
  symm b v w := g.symm b v w
  nondeg b v hv := by
    by_contra hne
    exact (g.pos b v hne).ne' (hv v)

/-- A smooth Riemannian metric is a general metric. -/
def ContMDiffRiemannianMetric.toGeneralMetric {EB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} {n : WithTop ℕ∞} {B : Type*}
    [TopologicalSpace B] [ChartedSpace HB B] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [(b : B) → TopologicalSpace (E b)] [(b : B) → AddCommGroup (E b)]
    [(b : B) → Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (g : ContMDiffRiemannianMetric IB n F E) : GeneralMetric E :=
  g.toRiemannianMetric.toGeneralMetric

/-- The fiberwise flat isomorphism of a general metric: on a
finite-dimensional fiber, nondegeneracy makes the form's flat map a
linear equivalence onto the dual. -/
noncomputable def GeneralMetric.fiberFlatEquiv {B : Type*} {E : B → Type*}
    [(b : B) → TopologicalSpace (E b)] [(b : B) → AddCommGroup (E b)]
    [(b : B) → Module ℝ (E b)] (g : GeneralMetric E) (b : B)
    [FiniteDimensional ℝ (E b)] : E b ≃ₗ[ℝ] Module.Dual ℝ (E b) :=
  LinearMap.BilinForm.toDual (g.inner b)
    ⟨g.nondeg b, fun v hv => g.nondeg b v (fun w => (g.symm b v w).trans (hv w))⟩

theorem GeneralMetric.fiberFlatEquiv_apply {B : Type*} {E : B → Type*}
    [(b : B) → TopologicalSpace (E b)] [(b : B) → AddCommGroup (E b)]
    [(b : B) → Module ℝ (E b)] (g : GeneralMetric E) (b : B)
    [FiniteDimensional ℝ (E b)] (v w : E b) :
    g.fiberFlatEquiv b v w = g.inner b v w :=
  LinearMap.BilinForm.toDual_def _

end Bundle

namespace PseudoRiemannianMetric

/-- The form of a metric on a normed space, as a continuous bilinear
map. On a finite-dimensional space every bilinear form is
continuous. -/
noncomputable def toContinuousBilinearForm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap (g.form v)
      map_add' := fun v w => by
        ext x
        simp [map_add]
      map_smul' := fun c v => by
        ext x
        simp [map_smul] }

theorem toContinuousBilinearForm_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) (v w : V) :
    g.toContinuousBilinearForm v w = g.form v w :=
  rfl

/-- The diagonal of a metric on a basis where the form is the
identity: a sum of squares of the coordinates. -/
theorem form_self_eq_sum_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : PseudoRiemannianMetric V) (b : Basis ι ℝ V)
    (hdiag : ∀ i j, g.form (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (v : V) :
    g.form v v = ∑ i, (b.repr v i) ^ 2 := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [hdiag, ite_true, pow_two]
    ring
  · intro j _ hji
    simp [hdiag, hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A metric on `V` that is the identity on the basis `b`, seen as the
constant family of inner products on the trivial bundle over any base
`B`, is a `Bundle.RiemannianMetric`. Positivity is the sum-of-squares
identity `form_self_eq_sum_sq`; boundedness is coercivity of a
positive-definite form on a finite-dimensional space. -/
noncomputable def toTrivialBundleRiemannianMetric {B : Type*} [TopologicalSpace B]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (g : PseudoRiemannianMetric V) (b : Basis (Fin n) ℝ V)
    (hdiag : ∀ i j, g.form (b i) (b j) = if i = j then (1 : ℝ) else 0) :
    Bundle.RiemannianMetric (Bundle.Trivial B V) where
  inner _ := g.toContinuousBilinearForm
  symm _ v w := by
    rw [g.toContinuousBilinearForm_apply, g.toContinuousBilinearForm_apply]
    exact g.symm v w
  pos _ v hv := by
    rw [g.toContinuousBilinearForm_apply, g.form_self_eq_sum_sq b hdiag v]
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (by
        have h0 : b.repr v = 0 := Finsupp.ext h
        have := congrArg (b.repr.symm) h0
        simpa using this)
    exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  continuousAt _ := by
    have hcont : Continuous (fun v : V => g.form v v) := by
      have hφ : (fun v : V => g.form v v)
          = fun v => ∑ i, (b.repr v i) ^ 2 :=
        funext fun v => g.form_self_eq_sum_sq b hdiag v
      rw [hφ]
      exact continuous_multiset_sum _ fun i _ =>
        ((b.coord i).continuous_of_finiteDimensional).pow 2
    have hfun : (fun v : V => g.toContinuousBilinearForm v v)
        = (fun v => g.form v v) :=
      funext fun v => g.toContinuousBilinearForm_apply v v
    rw [hfun]
    exact hcont.continuousAt
  isVonNBounded _ := by
    rw [NormedSpace.isVonNBounded_iff]
    rcases subsingleton_or_nontrivial V with hV | hV
    · apply Bornology.IsBounded.subset Bornology.isBounded_singleton
      intro v _
      exact Set.mem_singleton_iff.mpr (Subsingleton.elim v 0)
    · obtain ⟨w, hw⟩ := exists_ne (0 : V)
      set u : V := ‖w‖⁻¹ • w with hu
      have hu_norm : ‖u‖ = 1 := by
        rw [hu, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg w),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hφcont : Continuous (fun v : V => g.form v v) := by
        have hφ : (fun v : V => g.form v v)
            = fun v => ∑ i, (b.repr v i) ^ 2 :=
          funext fun v => g.form_self_eq_sum_sq b hdiag v
        rw [hφ]
        exact continuous_multiset_sum _ fun i _ =>
          ((b.coord i).continuous_of_finiteDimensional).pow 2
      obtain ⟨v₀, hv₀mem, hv₀min⟩ :=
        (isCompact_sphere (0 : V) (1 : ℝ)).exists_isMinOn
          ⟨u, by rwa [Metric.mem_sphere, dist_zero_right]⟩ hφcont.continuousOn
      have hv₀norm : ‖v₀‖ = 1 := by
        rwa [Metric.mem_sphere, dist_zero_right] at hv₀mem
      set m : ℝ := g.form v₀ v₀ with hm
      have hmpos : 0 < m := by
        rw [hm, g.form_self_eq_sum_sq b hdiag v₀]
        apply Finset.sum_pos' (fun i _ => sq_nonneg _)
        obtain ⟨i, hi⟩ : ∃ i, b.repr v₀ i ≠ 0 := by
          by_contra h
          push Not at h
          have hv₀ : v₀ = 0 := by
            have h0 : b.repr v₀ = 0 := Finsupp.ext h
            have := congrArg (b.repr.symm) h0
            simpa using this
          rw [hv₀, norm_zero] at hv₀norm
          exact one_ne_zero hv₀norm.symm
        exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      have hcoer : ∀ v : V, m * ‖v‖ ^ 2 ≤ g.form v v := by
        intro v
        by_cases hv : v = 0
        · simp [hv]
        · have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
              rw [Metric.mem_sphere, dist_zero_right, norm_smul,
                norm_inv, Real.norm_eq_abs,
                abs_of_nonneg (norm_nonneg v),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
          have h1 : m ≤ g.form (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hv₀min hmem
          have h2 : g.form (‖v‖⁻¹ • v) (‖v‖⁻¹ • v)
              = (‖v‖⁻¹) ^ 2 * g.form v v := by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two]
            ring
          rw [h2] at h1
          have hnorm2 : (0:ℝ) < ‖v‖ ^ 2 :=
            sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
          have h3 : m * ‖v‖ ^ 2 ≤ ((‖v‖⁻¹) ^ 2 * g.form v v) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 hnorm2.le
          have h4 : ((‖v‖⁻¹) ^ 2 * g.form v v) * ‖v‖ ^ 2 = g.form v v := by
            have hne : (‖v‖:ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv
            have hrw : ((‖v‖⁻¹) ^ 2 * g.form v v) * ‖v‖ ^ 2
                = ((‖v‖⁻¹) * ‖v‖) ^ 2 * g.form v v := by ring
            rw [hrw, inv_mul_cancel₀ hne, one_pow, one_mul]
          rwa [h4] at h3
      apply Bornology.IsBounded.subset Metric.isBounded_ball
      intro v hv
      simp only [Set.mem_ofPred_eq, g.toContinuousBilinearForm_apply] at hv
      rw [Metric.mem_ball, dist_zero_right]
      by_contra hcon
      push Not at hcon
      have hge : (1:ℝ) ≤ ‖v‖ :=
        le_trans ((le_add_iff_nonneg_left 1).mpr (by positivity : (0:ℝ) ≤ 1 / m)) hcon
      have hsq : (1:ℝ) / m + 1 ≤ ‖v‖ ^ 2 :=
        le_trans hcon (by
          calc ‖v‖ = ‖v‖ * 1 := (mul_one _).symm
            _ ≤ ‖v‖ * ‖v‖ :=
                mul_le_mul_of_nonneg_left hge (norm_nonneg v)
            _ = ‖v‖ ^ 2 := (pow_two _).symm)
      have h5 : m * (1 / m + 1) ≤ m * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hmpos.le
      have h6 : m * (1 / m + 1) = 1 + m := by
        rw [mul_add, mul_one_div_cancel hmpos.ne', mul_one]
      have h7 : (1:ℝ) + m ≤ g.form v v := le_trans (h6 ▸ h5) (hcoer v)
      linarith

end PseudoRiemannianMetric
