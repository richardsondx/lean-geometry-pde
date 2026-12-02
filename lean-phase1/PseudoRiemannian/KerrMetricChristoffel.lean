/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/


import PseudoRiemannian.LeviCivita
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import PseudoRiemannian.KerrMetricDeriv

/-!
# Kerr metric: closed-form Christoffel values

The value of every closed Christoffel symbol `kerrChristoffelClosed` as an
explicit function of the coordinates, and the first derivatives of the
closed symbols.
-/

open Module Finset
open scoped BigOperators

namespace KerrMetric
/-- The closed symbol `Γ^0_{01}` is `M(Σ - 2r²)(-B + 2Ma²r sin²θ) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_001 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 0 1)
      = fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{10}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_010 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 1 0)
      = fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^0_{01}` in closed form. -/
theorem fderiv_001_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 1 1)
      = ((M * ((-2 * x 1)
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2)
            + (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
              * (-(4 * ((x 1) ^ 2 + a ^ 2) * x 1
                  - 2 * a ^ 2 * (x 1 - M) * (Real.sin (x 2)) ^ 2)
                + 2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2)))
          * ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
          - (M * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2))
            * (6 * x 1 * (sigma a (x 1) (x 2)) ^ 2 * delta M a (x 1)
              + (sigma a (x 1) (x 2)) ^ 3 * (2 * x 1 - 2 * M)))
        / ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_e a (x := x)).const_mul M).mul
        (((hasFDerivAt_b M a (x := x)).neg).add
          (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
            (hasFDerivAt_sin_sq_coord (x := x)))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ Γ^0_{01}` in closed form. -/
theorem fderiv_001_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 2 1)
      = ((M * ((-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2)
            + (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
              * (2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
                * (delta M a (x 1) + 2 * M * x 1))))
          * ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
          - (M * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2))
            * (-6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
              * (sigma a (x 1) (x 2)) ^ 2 * delta M a (x 1)))
        / ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_e a (x := x)).const_mul M).mul
        (((hasFDerivAt_b M a (x := x)).neg).add
          (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
            (hasFDerivAt_sin_sq_coord (x := x)))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t Γ^0_{01} = 0`. -/
theorem fderiv_001_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_e a (x := x)).const_mul M).mul
        (((hasFDerivAt_b M a (x := x)).neg).add
          (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
            (hasFDerivAt_sin_sq_coord (x := x)))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^0_{01} = 0`. -/
theorem fderiv_001_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => (M * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_e a (x := x)).const_mul M).mul
        (((hasFDerivAt_b M a (x := x)).neg).add
          (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
            (hasFDerivAt_sin_sq_coord (x := x)))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The closed symbol `Γ^0_{02}` is `2Ma²r sin θ cos θ (-B + 2Mr(Σ + a² sin²θ)) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_002 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 0 2)
      = fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{20}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_020 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 2 0)
      = fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^0_{02}` in closed form. -/
theorem fderiv_002_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 1 1)
      = (((2 * M * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
          * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
              - a ^ 2 * (delta M a (x 1) * (Real.sin (x 2)) ^ 2))
            + 2 * M * x 1 * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
          + (((2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2))
            * (-(4 * ((x 1) ^ 2 + a ^ 2) * x 1
                - 2 * a ^ 2 * (x 1 - M) * (Real.sin (x 2)) ^ 2)
              + 2 * M * ((sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                + 2 * (x 1) ^ 2)))
          * ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
          - ((((2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2))
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * x 1 * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)))
            * (6 * x 1 * (sigma a (x 1) (x 2)) ^ 2 * delta M a (x 1)
              + (sigma a (x 1) (x 2)) ^ 3 * (2 * x 1 - 2 * M)))
        / ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := ((hasFDerivAt_b M a (x := x)).neg).add
    (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).mul
      (hasFDerivAt_s2 a (x := x)))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul hQ) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ Γ^0_{02}` in closed form. -/
theorem fderiv_002_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 2 1)
      = (((2 * M * a ^ 2 * x 1 * ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2))
          * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
              - a ^ 2 * (delta M a (x 1) * (Real.sin (x 2)) ^ 2))
            + 2 * M * x 1 * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
          + (((2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2))
            * (2 * a ^ 2 * delta M a (x 1) * Real.sin (x 2) * Real.cos (x 2)))
          * ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
          - ((((2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2))
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * x 1 * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)))
            * (-6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
              * (sigma a (x 1) (x 2)) ^ 2 * delta M a (x 1)))
        / ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := ((hasFDerivAt_b M a (x := x)).neg).add
    (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).mul
      (hasFDerivAt_s2 a (x := x)))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul hQ) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t Γ^0_{02} = 0`. -/
theorem fderiv_002_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := ((hasFDerivAt_b M a (x := x)).neg).add
    (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).mul
      (hasFDerivAt_s2 a (x := x)))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul hQ) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^0_{02} = 0`. -/
theorem fderiv_002_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := ((hasFDerivAt_b M a (x := x)).neg).add
    (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).mul
      (hasFDerivAt_s2 a (x := x)))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul hQ) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The closed symbol `Γ^3_{13}` is `((Δ - a² sin²θ)W + 2M²a²r sin²θ(Σ - 2r²)) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_313 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 1 3)
      = fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{31}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_331 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 3 1)
      = fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^3_{13}` in closed form. -/
theorem fderiv_313_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 1 1)
      = (((2 * x 1 - 2 * M)
          * (x 1 * (sigma a (x 1) (x 2)) ^ 2
            + M * a ^ 2 * (Real.sin (x 2)) ^ 2
              * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + (delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
            * ((sigma a (x 1) (x 2)) ^ 2 + 4 * (x 1) ^ 2 * sigma a (x 1) (x 2)
              - 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2)
          + 2 * M ^ 2 * a ^ 2 * (Real.sin (x 2)) ^ 2
            * ((sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) - 2 * (x 1) ^ 2))
          * ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
          - ((delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
            * (x 1 * (sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            + ((2 * M ^ 2 * a ^ 2) * x 1) * (Real.sin (x 2)) ^ 2
              * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            * (6 * x 1 * (sigma a (x 1) (x 2)) ^ 2 * delta M a (x 1)
              + (sigma a (x 1) (x 2)) ^ 3 * (2 * x 1 - 2 * M)))
        / ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_dm M a (x := x)).mul (hasFDerivAt_w M a (x := x))
  have hB := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_e a (x := x))
  have hdiv : HasFDerivAt (fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.add hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ Γ^3_{13}` in closed form. -/
theorem fderiv_313_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 2 1)
      = (((-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
          * (x 1 * (sigma a (x 1) (x 2)) ^ 2
            + M * a ^ 2 * (Real.sin (x 2)) ^ 2
              * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + (delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
            * (-4 * a ^ 2 * x 1 * sigma a (x 1) (x 2) * Real.sin (x 2) * Real.cos (x 2)
              + 2 * M * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
                * ((sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
                  - a ^ 2 * (Real.sin (x 2)) ^ 2))
          + 4 * M ^ 2 * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2)
            * ((sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
              - a ^ 2 * (Real.sin (x 2)) ^ 2))
          * ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
          - ((delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
            * (x 1 * (sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            + ((2 * M ^ 2 * a ^ 2) * x 1) * (Real.sin (x 2)) ^ 2
              * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            * (-6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
              * (sigma a (x 1) (x 2)) ^ 2 * delta M a (x 1)))
        / ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_dm M a (x := x)).mul (hasFDerivAt_w M a (x := x))
  have hB := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_e a (x := x))
  have hdiv : HasFDerivAt (fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.add hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t Γ^3_{13} = 0`. -/
theorem fderiv_313_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_dm M a (x := x)).mul (hasFDerivAt_w M a (x := x))
  have hB := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_e a (x := x))
  have hdiv : HasFDerivAt (fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.add hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^3_{13} = 0`. -/
theorem fderiv_313_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_dm M a (x := x)).mul (hasFDerivAt_w M a (x := x))
  have hB := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_e a (x := x))
  have hdiv : HasFDerivAt (fun y => ((delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.add hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The closed symbol `Γ^3_{23}` is `sin θ cos θ (4M²a²r² sin²θ(Σ + a² sin²θ) + (Δ - a² sin²θ)V) / (Σ³Δ sin²θ)`. -/
theorem kerrChristoffelClosed_fun_323 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 2 3)
      = fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{32}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_332 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 3 2)
      = fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^3_{23}` in closed form. -/
theorem fderiv_323_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 1 1)
      = ((Real.sin (x 2) * Real.cos (x 2)
          * (8 * M ^ 2 * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2
              * ((sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) + (x 1) ^ 2)
            + (2 * x 1 - 2 * M)
              * (((2 * M * a ^ 2 * x 1)
                  * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                  * (Real.sin (x 2)) ^ 2
                  + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
                + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * sigma a (x 1) (x 2))
            + (delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
              * (2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2
                  * ((sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) + 2 * (x 1) ^ 2)
                + 2 * x 1 * sigma a (x 1) (x 2)
                  * (sigma a (x 1) (x 2) + 2 * ((x 1) ^ 2 + a ^ 2))
                + 2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2
                  * (sigma a (x 1) (x 2) + 2 * (x 1) ^ 2))))
          * (((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1)) * (Real.sin (x 2)) ^ 2)
          - (Real.sin (x 2) * Real.cos (x 2))
            * (((4 * M ^ 2 * a ^ 2) * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2
                * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                + (delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
                  * (((2 * M * a ^ 2 * x 1)
                      * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                      * (Real.sin (x 2)) ^ 2
                      + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
                    + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * sigma a (x 1) (x 2)))
              * ((Real.sin (x 2)) ^ 2
                * (6 * x 1 * (sigma a (x 1) (x 2)) ^ 2 * delta M a (x 1)
                  + (sigma a (x 1) (x 2)) ^ 3 * (2 * x 1 - 2 * M)))))
        / (((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1)) * (Real.sin (x 2)) ^ 2) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hU1 := (((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (4 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_s2 a (x := x))
  have hU2 := (hasFDerivAt_dm M a (x := x)).mul (hasFDerivAt_v M a (x := x))
  have hdiv : HasFDerivAt (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
    hasFDerivAt_div ((hasFDerivAt_sin_cos_coord (x := x)).mul (hU1.add hU2))
      (hasFDerivAt_sigmaCubDeltaS2 M a (x := x))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
        (pow_ne_zero 2 hsin))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel, hsin] <;> ring

theorem fderiv_323_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hU1 := (((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (4 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_s2 a (x := x))
  have hU2 := (hasFDerivAt_dm M a (x := x)).mul (hasFDerivAt_v M a (x := x))
  have hdiv : HasFDerivAt (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
    hasFDerivAt_div ((hasFDerivAt_sin_cos_coord (x := x)).mul (hU1.add hU2))
      (hasFDerivAt_sigmaCubDeltaS2 M a (x := x))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
        (pow_ne_zero 2 hsin))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^3_{23} = 0`. -/
theorem fderiv_323_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hU1 := (((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (4 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_s2 a (x := x))
  have hU2 := (hasFDerivAt_dm M a (x := x)).mul (hasFDerivAt_v M a (x := x))
  have hdiv : HasFDerivAt (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
    hasFDerivAt_div ((hasFDerivAt_sin_cos_coord (x := x)).mul (hU1.add hU2))
      (hasFDerivAt_sigmaCubDeltaS2 M a (x := x))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
        (pow_ne_zero 2 hsin))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The closed symbol `Γ^0_{13}` is `Ma sin²θ (B(Σ - 2r²) - 2rW) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_013 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 1 3)
      = fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{31}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_031 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 3 1)
      = fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{23}` is `2Mar sin θ cos θ (B(Σ + a² sin²θ) - V) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_023 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 2 3)
      = fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{32}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_032 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 3 2)
      = fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{01}` is `-Ma(Σ - 2r²)(2Mr + Δ - a² sin²θ) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_301 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 0 1)
      = fun y => ((-M * a * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{10}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_310 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 1 0)
      = fun y => ((-M * a * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{02}` is `-2Mar sin θ cos θ (2Ma²r sin²θ + (Σ + a² sin²θ)(Δ - a² sin²θ)) / (Σ³Δ sin²θ)`. -/
theorem kerrChristoffelClosed_fun_302 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 0 2)
      = fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{20}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_320 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 2 0)
      = fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_t Γ^0_{13} = 0`. -/
theorem fderiv_013_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_sin_sq_coord (x := x)).const_mul (M * a)
  have hB := (hasFDerivAt_b M a (x := x)).mul (hasFDerivAt_e a (x := x))
  have hC := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 : ℝ)).mul
    (hasFDerivAt_w M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.mul (hB.sub hC)) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^0_{13} = 0`. -/
theorem fderiv_013_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_sin_sq_coord (x := x)).const_mul (M * a)
  have hB := (hasFDerivAt_b M a (x := x)).mul (hasFDerivAt_e a (x := x))
  have hC := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 : ℝ)).mul
    (hasFDerivAt_w M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.mul (hB.sub hC)) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_t Γ^0_{23} = 0`. -/
theorem fderiv_023_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := (hasFDerivAt_b M a (x := x)).mul (hasFDerivAt_s2 a (x := x))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul (hQ.sub (hasFDerivAt_v M a (x := x))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^0_{23} = 0`. -/
theorem fderiv_023_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := (hasFDerivAt_b M a (x := x)).mul (hasFDerivAt_s2 a (x := x))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul (hQ.sub (hasFDerivAt_v M a (x := x))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_t Γ^3_{01} = 0`. -/
theorem fderiv_301_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-M * a * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_e a (x := x)).const_mul (-M * a)
  have hB := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).add
    (hasFDerivAt_dm M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((-M * a * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.mul hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^3_{01} = 0`. -/
theorem fderiv_301_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-M * a * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_e a (x := x)).const_mul (-M * a)
  have hB := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).add
    (hasFDerivAt_dm M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((-M * a * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.mul hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_t Γ^3_{02} = 0`. -/
theorem fderiv_302_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (-2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ1 := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))
  have hQ2 := (hasFDerivAt_s2 a (x := x)).mul (hasFDerivAt_dm M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
    hasFDerivAt_div (hP.mul (hQ1.add hQ2)) (hasFDerivAt_sigmaCubDeltaS2 M a (x := x))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
        (pow_ne_zero 2 hsin))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^3_{02} = 0`. -/
theorem fderiv_302_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (-2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ1 := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))
  have hQ2 := (hasFDerivAt_s2 a (x := x)).mul (hasFDerivAt_dm M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
    hasFDerivAt_div (hP.mul (hQ1.add hQ2)) (hasFDerivAt_sigmaCubDeltaS2 M a (x := x))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
        (pow_ne_zero 2 hsin))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The regular exterior chart set is open. -/
theorem isOpen_kerrChart (M a : ℝ) :
    IsOpen {x : Fin 4 → ℝ | IsKerrChartPoint M a x} := by
  rw [show {x : Fin 4 → ℝ | IsKerrChartPoint M a x}
      = {x : Fin 4 → ℝ | rPlus M a < x 1} ∩ {x : Fin 4 → ℝ | Real.sin (x 2) ≠ 0} from
    Set.ofPred_and.symm]
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (continuous_apply 1)
  · have hcont : Continuous (fun x : Fin 4 → ℝ => Real.sin (x 2)) :=
      Real.continuous_sin.comp (continuous_apply 2)
    have hset : {x : Fin 4 → ℝ | Real.sin (x 2) ≠ 0}
        = (fun x : Fin 4 → ℝ => Real.sin (x 2)) ⁻¹' ({0}ᶜ) := by
      ext x
      simp
    rw [hset]
    exact isOpen_compl_singleton.preimage hcont

/-- At a chart point, the derivative of a Koszul symbol equals the
derivative of the matching closed-form symbol, since the two fields agree
on a neighbourhood of the point. -/
theorem fderiv_kerrChristoffel_eq_closed (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) (i k j m : Fin 4) :
    fderiv ℝ (fun y => kerrChristoffel M a y i k j) x (Pi.single m 1)
      = fderiv ℝ (fun y => kerrChristoffelClosed M a y i k j) x (Pi.single m 1) := by
  have heq : (fun y => kerrChristoffel M a y i k j) =ᶠ[nhds x]
      (fun y => kerrChristoffelClosed M a y i k j) := by
    filter_upwards [(isOpen_kerrChart M a).mem_nhds hx] with y hy
    exact (kerrChristoffelClosed_eq M a hM ha hy i k j).symm
  rw [Filter.EventuallyEq.fderiv_eq heq]

/-- The closed symbol `Γ^2_{12}` is `r/Σ`. -/
theorem kerrChristoffelClosed_fun_212 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 1 2)
      = fun y => y 1 / sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed]

/-- The closed symbol `Γ^2_{21}` is `r/Σ`, the same as `Γ^2_{12}`. -/
theorem kerrChristoffelClosed_fun_221 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 2 1)
      = fun y => y 1 / sigma a (y 1) (y 2) := by
  funext y
  rw [kerrChristoffelClosed_symm]
  exact congrFun (kerrChristoffelClosed_fun_212 M a y) y

/-- `∂_θ Γ^3_{23}`, simplified to three terms. -/
theorem fderiv_323_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 2 1)
      = -(1 / (Real.sin (x 2)) ^ 2)
        + (2 * M * (x 1) * a ^ 2 *
            ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2)) /
            (sigma a (x 1) (x 2)) ^ 2
        + (8 * M * (x 1) * a ^ 4 *
            (Real.sin (x 2)) ^ 2 * (Real.cos (x 2)) ^ 2) /
            (sigma a (x 1) (x 2)) ^ 3 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hU1 := (((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (4 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_s2 a (x := x))
  have hU2 := (hasFDerivAt_dm M a (x := x)).mul (hasFDerivAt_v M a (x := x))
  have hdiv : HasFDerivAt (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))) /
        (((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          * delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
    hasFDerivAt_div ((hasFDerivAt_sin_cos_coord (x := x)).mul (hU1.add hU2))
      (hasFDerivAt_sigmaCubDeltaS2 M a (x := x))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
        (pow_ne_zero 2 hsin))
  rw [hdiv.fderiv]
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel, hsin] <;>
    simp only [sigma, delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    ring
/-- The closed symbol `Γ^2_{21}` equals `Γ^2_{12}` as a function. -/
theorem kerrChristoffelClosed_fun_221_eq_212 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 2 1)
      = (fun y => kerrChristoffelClosed M a y 2 1 2) := by
  funext y
  exact kerrChristoffelClosed_symm M a y 2 2 1
/-- The closed symbol `Γ^0_{00}` is zero. -/
theorem kerrChristoffelClosed_fun_000 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 0 0)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{03}` is zero. -/
theorem kerrChristoffelClosed_fun_003 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 0 3)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{11}` is zero. -/
theorem kerrChristoffelClosed_fun_011 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 1 1)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{12}` is zero. -/
theorem kerrChristoffelClosed_fun_012 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 1 2)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{21}` is zero. -/
theorem kerrChristoffelClosed_fun_021 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 2 1)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{22}` is zero. -/
theorem kerrChristoffelClosed_fun_022 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 2 2)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{30}` is zero. -/
theorem kerrChristoffelClosed_fun_030 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 3 0)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{33}` is zero. -/
theorem kerrChristoffelClosed_fun_033 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 3 3)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{01}` is zero. -/
theorem kerrChristoffelClosed_fun_101 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 0 1)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{02}` is zero. -/
theorem kerrChristoffelClosed_fun_102 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 0 2)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{10}` is zero. -/
theorem kerrChristoffelClosed_fun_110 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 1 0)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{13}` is zero. -/
theorem kerrChristoffelClosed_fun_113 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 1 3)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{20}` is zero. -/
theorem kerrChristoffelClosed_fun_120 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 2 0)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{23}` is zero. -/
theorem kerrChristoffelClosed_fun_123 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 2 3)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{31}` is zero. -/
theorem kerrChristoffelClosed_fun_131 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 3 1)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{32}` is zero. -/
theorem kerrChristoffelClosed_fun_132 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 3 2)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{01}` is zero. -/
theorem kerrChristoffelClosed_fun_201 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 0 1)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{02}` is zero. -/
theorem kerrChristoffelClosed_fun_202 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 0 2)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{10}` is zero. -/
theorem kerrChristoffelClosed_fun_210 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 1 0)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{13}` is zero. -/
theorem kerrChristoffelClosed_fun_213 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 1 3)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{20}` is zero. -/
theorem kerrChristoffelClosed_fun_220 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 2 0)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{23}` is zero. -/
theorem kerrChristoffelClosed_fun_223 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 2 3)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{31}` is zero. -/
theorem kerrChristoffelClosed_fun_231 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 3 1)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{32}` is zero. -/
theorem kerrChristoffelClosed_fun_232 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 3 2)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{00}` is zero. -/
theorem kerrChristoffelClosed_fun_300 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 0 0)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{03}` is zero. -/
theorem kerrChristoffelClosed_fun_303 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 0 3)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{11}` is zero. -/
theorem kerrChristoffelClosed_fun_311 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 1 1)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{12}` is zero. -/
theorem kerrChristoffelClosed_fun_312 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 1 2)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{21}` is zero. -/
theorem kerrChristoffelClosed_fun_321 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 2 1)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{22}` is zero. -/
theorem kerrChristoffelClosed_fun_322 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 2 2)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{30}` is zero. -/
theorem kerrChristoffelClosed_fun_330 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 3 0)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{33}` is zero. -/
theorem kerrChristoffelClosed_fun_333 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 3 3)
      = fun _ => 0 := by
  funext y
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{01}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_001 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 0 1
      = (M * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (x 1) * (Real.sin ^ 2) (x 2)))
          + 2 * M * a ^ 2 * x 1 * (Real.sin ^ 2) (x 2)) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_001 M a x) x
/-- The closed symbol `Γ^0_{02}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_002 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 0 2
      = ((((2 * M * a ^ 2) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (x 1) * (Real.sin ^ 2) (x 2)))
          + 2 * M * x 1 * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_002 M a x) x
/-- The closed symbol `Γ^0_{10}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_010 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 1 0
      = (M * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (x 1) * (Real.sin ^ 2) (x 2)))
          + 2 * M * a ^ 2 * x 1 * (Real.sin ^ 2) (x 2)) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_010 M a x) x
/-- The closed symbol `Γ^0_{13}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_013 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 1 3
      = ((M * a * (Real.sin ^ 2) (x 2))
        * ((((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (x 1) * (Real.sin ^ 2) (x 2)))
            * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
          - (2 * x 1) * (x 1 * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_013 M a x) x
/-- The closed symbol `Γ^0_{20}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_020 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 2 0
      = ((((2 * M * a ^ 2) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (x 1) * (Real.sin ^ 2) (x 2)))
          + 2 * M * x 1 * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_020 M a x) x
/-- The closed symbol `Γ^0_{23}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_023 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 2 3
      = ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * ((((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (x 1) * (Real.sin ^ 2) (x 2)))
            * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
          - (((2 * M * a ^ 2 * x 1) * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
              * (Real.sin ^ 2) (x 2)
              + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
            + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * sigma a (x 1) (x 2))) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_023 M a x) x
/-- The closed symbol `Γ^0_{31}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_031 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 3 1
      = ((M * a * (Real.sin ^ 2) (x 2))
        * ((((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (x 1) * (Real.sin ^ 2) (x 2)))
            * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
          - (2 * x 1) * (x 1 * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_031 M a x) x
/-- The closed symbol `Γ^0_{32}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_032 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 3 2
      = ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * ((((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (delta M a (x 1) * (Real.sin ^ 2) (x 2)))
            * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
          - (((2 * M * a ^ 2 * x 1) * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
              * (Real.sin ^ 2) (x 2)
              + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
            + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * sigma a (x 1) (x 2))) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_032 M a x) x
/-- The closed symbol `Γ^1_{00}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_100 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 0 0
      = (-M * delta M a (x 1))
        * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) /
        (sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_100 M a x) x
/-- The closed symbol `Γ^1_{03}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_103 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 0 3
      = ((M * a * delta M a (x 1)) * (Real.sin ^ 2) (x 2))
        * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) /
        (sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_103 M a x) x
/-- The closed symbol `Γ^1_{11}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_111 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 1 1
      = (2 * x 1 * delta M a (x 1)
        - sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) /
        (2 * (sigma a (x 1) (x 2) * delta M a (x 1))) := by
  exact congrFun (kerrChristoffelClosed_fun_111 M a x) x
/-- The closed symbol `Γ^1_{12}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_112 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 1 2
      = -a ^ 2 * (Real.sin (x 2) * Real.cos (x 2)) / sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_112 M a x) x
/-- The closed symbol `Γ^1_{21}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_121 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 2 1
      = -a ^ 2 * (Real.sin (x 2) * Real.cos (x 2)) / sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_121 M a x) x
/-- The closed symbol `Γ^1_{22}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_122 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 2 2
      = -(x 1 * delta M a (x 1)) / sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_122 M a x) x
/-- The closed symbol `Γ^1_{30}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_130 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 3 0
      = ((M * a * delta M a (x 1)) * (Real.sin ^ 2) (x 2))
        * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) /
        (sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_130 M a x) x
/-- The closed symbol `Γ^1_{33}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_133 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 3 3
      = ((-delta M a (x 1)) * (Real.sin ^ 2) (x 2))
        * (x 1 * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
        (sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_133 M a x) x
/-- The closed symbol `Γ^2_{00}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_200 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 0 0
      = (((-2 * M * a ^ 2) * x 1) * Real.sin (x 2)) * Real.cos (x 2) /
        (sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_200 M a x) x
/-- The closed symbol `Γ^2_{03}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_203 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 0 3
      = ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2)) /
        (sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_203 M a x) x
/-- The closed symbol `Γ^2_{11}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_211 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 1 1
      = a ^ 2 * (Real.sin (x 2) * Real.cos (x 2)) /
        (sigma a (x 1) (x 2) * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_211 M a x) x
/-- The closed symbol `Γ^2_{12}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_212 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 1 2
      = x 1 / sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_212 M a x) x
/-- The closed symbol `Γ^2_{21}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_221 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 2 1
      = x 1 / sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_221 M a x) x
/-- The closed symbol `Γ^2_{22}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_222 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 2 2
      = -a ^ 2 * (Real.sin (x 2) * Real.cos (x 2)) / sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_222 M a x) x
/-- The closed symbol `Γ^2_{30}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_230 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 3 0
      = ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2)) /
        (sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_230 M a x) x
/-- The closed symbol `Γ^2_{33}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_233 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 3 3
      = ((-Real.sin (x 2)) * Real.cos (x 2))
        * (((2 * M * a ^ 2 * x 1) * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            * (Real.sin ^ 2) (x 2)
            + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * sigma a (x 1) (x 2)) /
        (sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_233 M a x) x
/-- The closed symbol `Γ^3_{01}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_301 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 0 1
      = ((-M * a * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        * (2 * M * x 1 + (delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2)))) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_301 M a x) x
/-- The closed symbol `Γ^3_{02}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_302 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 0 2
      = ((((-2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (((2 * M * a ^ 2) * x 1) * (Real.sin ^ 2) (x 2)
          + (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            * (delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))) /
        (((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) * (Real.sin ^ 2) (x 2)) := by
  exact congrFun (kerrChristoffelClosed_fun_302 M a x) x
/-- The closed symbol `Γ^3_{10}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_310 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 1 0
      = ((-M * a * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        * (2 * M * x 1 + (delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2)))) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_310 M a x) x
/-- The closed symbol `Γ^3_{13}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_313 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 1 3
      = ((delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))
          * (x 1 * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * x 1) * (Real.sin ^ 2) (x 2)
            * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_313 M a x) x
/-- The closed symbol `Γ^3_{20}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_320 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 2 0
      = ((((-2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (((2 * M * a ^ 2) * x 1) * (Real.sin ^ 2) (x 2)
          + (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            * (delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))) /
        (((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) * (Real.sin ^ 2) (x 2)) := by
  exact congrFun (kerrChristoffelClosed_fun_320 M a x) x
/-- The closed symbol `Γ^3_{23}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_323 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 2 3
      = (Real.sin (x 2) * Real.cos (x 2))
        * ((4 * M ^ 2 * a ^ 2) * (x 1) ^ 2 * (Real.sin ^ 2) (x 2)
            * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            + (delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))
              * (((2 * M * a ^ 2 * x 1) * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
                  * (Real.sin ^ 2) (x 2)
                  + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
                + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * sigma a (x 1) (x 2))) /
        (((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) * (Real.sin ^ 2) (x 2)) := by
  exact congrFun (kerrChristoffelClosed_fun_323 M a x) x
/-- The closed symbol `Γ^3_{31}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_331 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 3 1
      = ((delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))
          * (x 1 * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * x 1) * (Real.sin ^ 2) (x 2)
            * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
        ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_331 M a x) x
/-- The closed symbol `Γ^3_{32}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_332 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 3 2
      = (Real.sin (x 2) * Real.cos (x 2))
        * ((4 * M ^ 2 * a ^ 2) * (x 1) ^ 2 * (Real.sin ^ 2) (x 2)
            * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            + (delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))
              * (((2 * M * a ^ 2 * x 1) * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
                  * (Real.sin ^ 2) (x 2)
                  + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
                + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * sigma a (x 1) (x 2))) /
        (((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) * (Real.sin ^ 2) (x 2)) := by
  exact congrFun (kerrChristoffelClosed_fun_332 M a x) x
/-- The closed symbol `Γ^0_{00}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_000 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 0 0 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{03}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_003 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 0 3 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{11}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_011 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 1 1 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{12}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_012 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 1 2 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{21}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_021 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 2 1 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{22}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_022 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 2 2 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{30}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_030 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 3 0 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^0_{33}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_033 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 3 3 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{01}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_101 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 0 1 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{02}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_102 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 0 2 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{10}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_110 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 1 0 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{13}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_113 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 1 3 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{20}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_120 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 2 0 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{23}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_123 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 2 3 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{31}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_131 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 3 1 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^1_{32}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_132 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 3 2 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{01}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_201 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 0 1 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{02}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_202 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 0 2 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{10}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_210 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 1 0 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{13}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_213 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 1 3 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{20}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_220 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 2 0 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{23}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_223 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 2 3 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{31}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_231 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 3 1 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^2_{32}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_232 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 3 2 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{00}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_300 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 0 0 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{03}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_303 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 0 3 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{11}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_311 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 1 1 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{12}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_312 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 1 2 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{21}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_321 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 2 1 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{22}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_322 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 2 2 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{30}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_330 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 3 0 = 0 := by
  simp [kerrChristoffelClosed]
/-- The closed symbol `Γ^3_{33}` at `x` is zero. -/
theorem kerrChristoffelClosed_val_333 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 3 3 = 0 := by
  simp [kerrChristoffelClosed]


end KerrMetric
