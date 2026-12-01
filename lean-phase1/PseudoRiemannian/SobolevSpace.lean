/-
SobolevSpace.lean — the parameterized Sobolev carrier, v02.
Run: stage2-mathlib-geometry-phase3-embeddings-01.
Baseline: Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

`sobolevSpace n k p Ω W` is the submodule of the `PiLp p` product over
`MultiIndex n k` of `Lp ℝ p (W.measure α)` cut out by the edge identities
`HasWeakDerivOn Ω (x α) (x (α.step i h)) (single i 1)`. Its norm is the
inherited `PiLp` norm; it is closed as an intersection of kernels of the
weak-defect functionals (which need `[LocalControl W p]`), hence complete.
No inner product lives here: that is the `p = 2` specialization in
SobolevHilbert.lean.
-/
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding
import PseudoRiemannian.MultiIndex
import PseudoRiemannian.SobolevWeight
import PseudoRiemannian.WeakDeriv

open MeasureTheory Distribution
open TopologicalSpace
open scoped MeasureTheory NNReal ENNReal LineDeriv

noncomputable section

namespace PseudoRiemannian

variable {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
variable {W : SobolevWeight n k Ω}

/-- The ambient product: one `Lp` component per multi-index, on its own
weighted measure. -/
abbrev SobolevAmbient (n k : ℕ) (p : ℝ≥0∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (W : SobolevWeight n k Ω) :=
  PiLp p (fun α : MultiIndex n k => Lp ℝ p (W.measure α))

/-- The carrier: tuples whose components satisfy every edge identity. -/
def sobolevSpace (n k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (W : SobolevWeight n k Ω) :
    Submodule ℝ (SobolevAmbient n k p Ω W) where
  carrier := {x | ∀ (α : MultiIndex n k) (i : Fin n) (h : α.order < k),
    HasWeakDerivOn Ω (x α) (x (α.step i h)) (EuclideanSpace.single i 1)}
  add_mem' := by
    intro x y hx hy α i h
    have hadd := (hx α i h).add (hy α i h)
    apply hadd.congr_ae
    · rw [PiLp.add_apply]
      exact Filter.EventuallyEq.symm (ae_of_ae_measure (W := W) (α := α)
        (MeasureTheory.Lp.coeFn_add (x α) (y α)))
    · rw [PiLp.add_apply]
      exact Filter.EventuallyEq.symm (ae_of_ae_measure (W := W) (α := α.step i h)
        (MeasureTheory.Lp.coeFn_add (x (α.step i h)) (y (α.step i h))))
  zero_mem' := by
    intro α i h
    have h0 := HasWeakDerivOn.zero (Ω := Ω)
      (m := EuclideanSpace.single i (1 : ℝ))
    apply h0.congr_ae
    · rw [PiLp.zero_apply]
      exact Filter.EventuallyEq.symm (ae_of_ae_measure (W := W) (α := α)
        (MeasureTheory.Lp.coeFn_zero ℝ p (W.measure α)))
    · rw [PiLp.zero_apply]
      exact Filter.EventuallyEq.symm (ae_of_ae_measure (W := W) (α := α.step i h)
        (MeasureTheory.Lp.coeFn_zero ℝ p (W.measure (α.step i h))))
  smul_mem' := by
    intro c x hx α i h
    have hs := (hx α i h).smul c
    apply hs.congr_ae
    · rw [PiLp.smul_apply]
      exact Filter.EventuallyEq.symm (ae_of_ae_measure (W := W) (α := α)
        (MeasureTheory.Lp.coeFn_smul c (x α)))
    · rw [PiLp.smul_apply]
      exact Filter.EventuallyEq.symm (ae_of_ae_measure (W := W) (α := α.step i h)
        (MeasureTheory.Lp.coeFn_smul c (x (α.step i h))))

/-- The carrier as a type. -/
abbrev SobolevSpace (n k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (W : SobolevWeight n k Ω) : Type :=
  ↥(sobolevSpace n k p Ω W)

/-! ### Norm formulas -/

/-- The norm formula for finite `p`: a power sum raised to `1 / p`. -/
theorem sobolev_norm_eq (hp : 0 < p.toReal) (x : SobolevSpace n k p Ω W) :
    ‖x‖ = (∑ α : MultiIndex n k,
      ‖((x : SobolevAmbient n k p Ω W) α : Lp ℝ p (W.measure α))‖ ^ p.toReal) ^
        (1 / p.toReal) := by
  have h1 : ‖(x : SobolevAmbient n k p Ω W)‖ =
      (∑ α : MultiIndex n k,
        ‖((x : SobolevAmbient n k p Ω W) α : Lp ℝ p (W.measure α))‖ ^ p.toReal) ^
          (1 / p.toReal) :=
    PiLp.norm_eq_sum hp _
  exact h1

/-- The norm formula for `p = ⊤`: the supremum of the component norms. -/
theorem sobolev_norm_eq_top (x : SobolevSpace n k ⊤ Ω W) :
    ‖x‖ = ⨆ α : MultiIndex n k,
      ‖((x : SobolevAmbient n k ⊤ Ω W) α : Lp ℝ ⊤ (W.measure α))‖ := by
  exact PiLp.norm_eq_ciSup _

/-- The norm formula for `p = 2`: the square root of a sum of squares. -/
theorem sobolev_norm_eq_of_L2 (x : SobolevSpace n k 2 Ω W) :
    ‖x‖ = Real.sqrt (∑ α : MultiIndex n k,
      ‖((x : SobolevAmbient n k 2 Ω W) α : Lp ℝ 2 (W.measure α))‖ ^ 2) := by
  exact PiLp.norm_eq_of_L2 _

/-- The carrier norm is nonnegative. -/
theorem sobolev_norm_nonneg (x : SobolevSpace n k p Ω W) : 0 ≤ ‖x‖ :=
  norm_nonneg x

/-- The carrier norm vanishes only at zero. -/
theorem sobolev_norm_eq_zero (x : SobolevSpace n k p Ω W) : ‖x‖ = 0 ↔ x = 0 :=
  norm_eq_zero

/-- The carrier norm satisfies the triangle inequality. -/
theorem sobolev_norm_add_le (x y : SobolevSpace n k p Ω W) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_add_le x y

/-- The carrier norm is homogeneous. -/
theorem sobolev_norm_smul (c : ℝ) (x : SobolevSpace n k p Ω W) :
    ‖c • x‖ = |c| * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-! ### Closedness and completeness -/

/-- The carrier is closed: it is the intersection of the kernels of the
weak-defect functionals, and each kernel is closed. -/
theorem sobolevSpace_isClosed [LocalControl W p] :
    IsClosed (↑(sobolevSpace n k p Ω W) :
      Set (SobolevAmbient n k p Ω W)) := by
  have hset : ((sobolevSpace n k p Ω W : Submodule ℝ (SobolevAmbient n k p Ω W)) :
        Set (SobolevAmbient n k p Ω W)) =
      ⋂ (α : MultiIndex n k) (i : Fin n) (h : α.order < k)
        (φ : TestFunction Ω ℝ ⊤),
        ((weakDefect (W := W) (p := p) α i h φ).ker :
          Set (SobolevAmbient n k p Ω W)) := by
    ext x
    simp only [Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker]
    constructor
    · intro hx α i h φ
      show weakDefect (W := W) (p := p) α i h φ x = 0
      have hx' := hx α i h
      have hiff := (HasWeakDerivOn.iff_integral
        (memLp_locallyIntegrableOn (W := W) (p := p) (x α))
        (memLp_locallyIntegrableOn (W := W) (p := p) (x (α.step i h)))).mp hx' φ
      rw [weakDefect_apply]
      have hderiv : ∀ a : EuclideanSpace ℝ (Fin n),
          ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
            TestFunction Ω ℝ ⊤) : EuclideanSpace ℝ (Fin n) → ℝ) a =
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a
            (EuclideanSpace.single i 1) := by
        intro a
        simp [TestFunction.lineDerivCLM_apply]
      have e1 : (∫ a, ((x (α.step i h) : Lp ℝ p (W.measure (α.step i h))) :
            EuclideanSpace ℝ (Fin n) → ℝ) a * φ a) =
          ∫ a, φ a * ((x (α.step i h) : Lp ℝ p (W.measure (α.step i h))) :
            EuclideanSpace ℝ (Fin n) → ℝ) a :=
        integral_congr_ae (Filter.Eventually.of_forall fun a => mul_comm _ _)
      have e2 : (∫ a, ((x α : Lp ℝ p (W.measure α)) :
            EuclideanSpace ℝ (Fin n) → ℝ) a *
              ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
                TestFunction Ω ℝ ⊤) : EuclideanSpace ℝ (Fin n) → ℝ) a) =
          ∫ a, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a
              (EuclideanSpace.single i 1) *
            ((x α : Lp ℝ p (W.measure α)) : EuclideanSpace ℝ (Fin n) → ℝ) a := by
        apply integral_congr_ae
        filter_upwards with a
        rw [hderiv a]
        exact mul_comm _ _
      rw [e1, e2, hiff]
      exact neg_add_cancel _
    · intro hm α i h
      apply (HasWeakDerivOn.iff_integral
        (memLp_locallyIntegrableOn (W := W) (p := p) (x α))
        (memLp_locallyIntegrableOn (W := W) (p := p) (x (α.step i h)))).mpr
      intro φ
      have h0 : weakDefect (W := W) (p := p) α i h φ x = 0 := hm α i h φ
      rw [weakDefect_apply] at h0
      have hderiv : ∀ a : EuclideanSpace ℝ (Fin n),
          ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
            TestFunction Ω ℝ ⊤) : EuclideanSpace ℝ (Fin n) → ℝ) a =
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a
            (EuclideanSpace.single i 1) := by
        intro a
        simp [TestFunction.lineDerivCLM_apply]
      have e1 : (∫ a, ((x (α.step i h) : Lp ℝ p (W.measure (α.step i h))) :
            EuclideanSpace ℝ (Fin n) → ℝ) a * φ a) =
          ∫ a, φ a * ((x (α.step i h) : Lp ℝ p (W.measure (α.step i h))) :
            EuclideanSpace ℝ (Fin n) → ℝ) a :=
        integral_congr_ae (Filter.Eventually.of_forall fun a => mul_comm _ _)
      have e2 : (∫ a, ((x α : Lp ℝ p (W.measure α)) :
            EuclideanSpace ℝ (Fin n) → ℝ) a *
              ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
                TestFunction Ω ℝ ⊤) : EuclideanSpace ℝ (Fin n) → ℝ) a) =
          ∫ a, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a
              (EuclideanSpace.single i 1) *
            ((x α : Lp ℝ p (W.measure α)) : EuclideanSpace ℝ (Fin n) → ℝ) a := by
        apply integral_congr_ae
        filter_upwards with a
        rw [hderiv a]
        exact mul_comm _ _
      rw [e1, e2] at h0
      exact eq_neg_of_add_eq_zero_left h0
  rw [hset]
  apply isClosed_iInter
  intro α
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro h
  apply isClosed_iInter
  intro φ
  exact (weakDefect (W := W) (p := p) α i h φ).isClosed_ker

/-- The carrier is complete, because it is a closed subspace of a complete
space. -/
noncomputable instance sobolevCompleteSpace [LocalControl W p] :
    CompleteSpace (SobolevSpace n k p Ω W) :=
  @IsClosed.completeSpace_coe _ _ _ _ sobolevSpace_isClosed

/-- The carrier is complete. -/
theorem sobolevSpace_complete [LocalControl W p] :
    CompleteSpace (SobolevSpace n k p Ω W) :=
  inferInstance

end PseudoRiemannian

#print axioms PseudoRiemannian.sobolev_norm_eq
#print axioms PseudoRiemannian.sobolev_norm_eq_top
#print axioms PseudoRiemannian.sobolev_norm_eq_of_L2
#print axioms PseudoRiemannian.sobolev_norm_nonneg
#print axioms PseudoRiemannian.sobolev_norm_eq_zero
#print axioms PseudoRiemannian.sobolev_norm_add_le
#print axioms PseudoRiemannian.sobolev_norm_smul
#print axioms PseudoRiemannian.sobolevSpace_isClosed
#print axioms PseudoRiemannian.sobolevSpace_complete
