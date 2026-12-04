/-
Steward urgency unit F2: the weak derivative of a constant function is zero.
This is the constant case of the weak derivative in Evans, Partial
Differential Equations (2010), Chapter 5: a constant function on R^n has
weak derivative 0 in every direction. It extends `HasWeakDeriv.zero` in
`PseudoRiemannian/SobolevSlice.lean`, which is the case c = 0, to every
constant c, proved from the distribution definition through the
integration by parts characterization `HasWeakDeriv.iff_integral`.
-/

import PseudoRiemannian.SobolevSlice

open MeasureTheory Distribution
open scoped LineDeriv

variable {n : ℕ}

/-- The integral of the directional derivative of a smooth compactly
supported test function, against a constant, is zero. This is integration
by parts with the constant function as the second factor: its derivative
is zero, so the boundary-free identity leaves zero. -/
theorem integral_lineDeriv_mul_const_eq_zero
    (φ : TestFunction ⊤ ℝ ⊤) (c : ℝ) (m : EuclideanSpace ℝ (Fin n)) :
    ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x m * c = 0 := by
  have hφdiff : ∀ x : EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    fun x => (TestFunction.contDiff φ).differentiable (by norm_num) x
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin n),
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x m = fderiv ℝ
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) x m :=
    fun x => (hφdiff x).lineDeriv_eq_fderiv
  have hcont : Continuous (fun x => fderiv ℝ
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) x m) :=
    ((TestFunction.contDiff φ).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsupp : HasCompactSupport (fun x => fderiv ℝ
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) x m) :=
    (TestFunction.hasCompactSupport φ).fderiv_apply ℝ m
  have hf'g : Integrable (fun x => fderiv ℝ
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) x m * c) volume :=
    (hcont.mul_const c).integrable_of_hasCompactSupport hsupp.mul_right
  have hfg' : Integrable (fun x => (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => c) x m) volume := by
    simp only [fderiv_const_apply, zero_apply, mul_zero]
    exact integrable_zero _ _ _
  have hfg : Integrable (fun x => (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * c) volume :=
    ((TestFunction.continuous φ).mul_const c).integrable_of_hasCompactSupport
      (TestFunction.hasCompactSupport φ).mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun x _ => hφdiff x) (fun x _ => differentiableAt_const c)
  simp only [fderiv_const_apply, zero_apply, mul_zero, integral_zero] at h
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [hderiv x])]
  exact neg_eq_zero.mp h.symm

/-- Weak derivatives of constant functions: for every constant `c` and every
direction `m`, the zero function is the weak derivative of the constant
function `fun _ => c` in direction `m`. Named result: Evans, Partial
Differential Equations, Chapter 5, the weak derivative of a constant
function is zero. -/
theorem HasWeakDeriv.const (c : ℝ) {m : EuclideanSpace ℝ (Fin n)} :
    HasWeakDeriv (fun _ : EuclideanSpace ℝ (Fin n) => c) 0 m := by
  have hu : LocallyIntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => c) ⊤ volume :=
    locallyIntegrableOn_const c
  refine (HasWeakDeriv.iff_integral hu locallyIntegrableOn_zero).mpr ?_
  intro φ
  simp only [mul_zero, integral_zero]
  rw [integral_lineDeriv_mul_const_eq_zero φ c m]
  simp

#print axioms integral_lineDeriv_mul_const_eq_zero
#print axioms HasWeakDeriv.const
