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
import PseudoRiemannian.KerrMetric

/-!
# Kerr metric: closed-form component derivatives

`kerrDeriv`, the closed-form first derivatives `∂_k g_ij` of the Kerr
components, with the directional lemmas that prove them; the closed
Christoffel symbols `kerrChristoffelClosed` and their agreement with the
Koszul-defined `kerrChristoffel`; and the `HasFDerivAt` facts for the
component combinations the Ricci computation uses.
-/

open Module Finset
open scoped BigOperators

namespace KerrMetric

/-- Closed-form first derivatives `∂_k g_ij` of the Kerr components at the
point `x`, as a single function of the three indices. The values are the
ones proved in the directional lemmas; off the supported index patterns
the derivative is zero. -/
noncomputable def kerrDeriv (M a : ℝ) (x : Fin 4 → ℝ) (k i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then
    if k = 1 then (2 * M * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2
    else if k = 2 then (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2))
        / (sigma a (x 1) (x 2)) ^ 2
    else 0
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then
    if k = 1 then (-2 * M * a * (Real.sin (x 2)) ^ 2
        * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) / (sigma a (x 1) (x 2)) ^ 2
    else if k = 2 then (-4 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2)
        * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2
    else 0
  else if i = 1 ∧ j = 1 then
    if k = 1 then (2 * x 1 * delta M a (x 1)
        - sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) / (delta M a (x 1)) ^ 2
    else if k = 2 then (-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
        / delta M a (x 1)
    else 0
  else if i = 2 ∧ j = 2 then
    if k = 1 then 2 * x 1
    else if k = 2 then -2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
    else 0
  else if i = 3 ∧ j = 3 then
    if k = 1 then 2 * x 1 * (Real.sin (x 2)) ^ 2
        + (2 * M * a ^ 2 * (Real.sin (x 2)) ^ 4
          * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2
    else if k = 2 then (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2)
          * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
          * (Real.sin (x 2)) ^ 2) / (sigma a (x 1) (x 2)) ^ 2
        + 2 * Real.sin (x 2) * Real.cos (x 2)
          * ((x 1) ^ 2 + a ^ 2
            + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2
              / sigma a (x 1) (x 2))
    else 0
  else 0

/-- Every first derivative of a Kerr component equals the closed-form
`kerrDeriv` value. One case per index triple; the nonzero cases use the
directional lemmas and the vanishing cases use `fderiv_kerrComponents_eq_zero`. -/
theorem fderiv_kerrComponents (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) (k i j : Fin 4) :
    fderiv ℝ (fun y => kerrComponents M a y i j) x (Pi.single k 1)
      = kerrDeriv M a x k i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [kerrDeriv, fderiv_kerrComponents_eq_zero, hM, ha, hx,
      fderiv_kerrComponents_tt_r, fderiv_kerrComponents_tt_theta,
      fderiv_kerrComponents_tt_t, fderiv_kerrComponents_tt_phi,
      fderiv_kerrComponents_tphi_r, fderiv_kerrComponents_tphi_theta,
      fderiv_kerrComponents_tphi_t, fderiv_kerrComponents_tphi_phi,
      fderiv_kerrComponents_phit_r, fderiv_kerrComponents_phit_theta,
      fderiv_kerrComponents_phit_t, fderiv_kerrComponents_phit_phi,
      fderiv_kerrComponents_rr_r, fderiv_kerrComponents_rr_theta,
      fderiv_kerrComponents_rr_t, fderiv_kerrComponents_rr_phi,
      fderiv_kerrComponents_theta_r, fderiv_kerrComponents_theta_theta,
      fderiv_kerrComponents_theta_t, fderiv_kerrComponents_theta_phi,
      fderiv_kerrComponents_phiphi_r, fderiv_kerrComponents_phiphi_theta,
      fderiv_kerrComponents_phiphi_t, fderiv_kerrComponents_phiphi_phi]

/-- An inverse Kerr component vanishes off the supported index patterns. -/
theorem kerrInverseComponents_eq_zero_of_ne {M a : ℝ} {x : Fin 4 → ℝ} {i j : Fin 4}
    (h : ¬((i = 0 ∧ j = 0) ∨ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) ∨
      (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3))) :
    kerrInverseComponents M a x i j = 0 := by
  unfold kerrInverseComponents
  split_ifs with h1 h2 h3 h4 h5
  · exact absurd (Or.inl h1) h
  · exact absurd (Or.inr (Or.inl h2)) h
  · exact absurd (Or.inr (Or.inr (Or.inl h3))) h
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h4)))) h
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr h5)))) h
  · rfl

/-- Closed-form Kerr Christoffel symbols, obtained by expanding the Koszul
formula with the closed-form first derivatives and inverse components.
Each value is a rational function of `r`, `sin θ`, `cos θ`, `Σ`, `Δ`;
no trigonometric identity or unfolding of `Σ`, `Δ` is used in the
values, so each one is verified against the Koszul definition by clearing
denominators and `ring` alone. The index convention matches
`kerrChristoffel`: `Γ^i_{kj}` with `i` the upper index. -/
noncomputable def kerrChristoffelClosed (M a : ℝ) :
    (Fin 4 → ℝ) → ChristoffelSymbols 4 :=
  fun x i k j =>
    if i = 0 then
      if (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) then
        M * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) *
          (-(((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * delta M a (x 1) *
              (Real.sin (x 2)) ^ 2)
            + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2) /
          ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
      else if (k = 0 ∧ j = 2) ∨ (k = 2 ∧ j = 0) then
        2 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) *
          (-(((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * delta M a (x 1) *
              (Real.sin (x 2)) ^ 2)
            + 2 * M * x 1 * (sigma a (x 1) (x 2) +
              a ^ 2 * (Real.sin (x 2)) ^ 2)) /
          ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
      else if (k = 1 ∧ j = 3) ∨ (k = 3 ∧ j = 1) then
        M * a * (Real.sin (x 2)) ^ 2 *
          ((((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * delta M a (x 1) *
              (Real.sin (x 2)) ^ 2) *
            (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            - 2 * x 1 * (x 1 * (sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2 *
                (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))) /
          ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
      else if (k = 2 ∧ j = 3) ∨ (k = 3 ∧ j = 2) then
        2 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2) *
          ((((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * delta M a (x 1) *
              (Real.sin (x 2)) ^ 2) *
            (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
            - (2 * M * a ^ 2 * x 1 * (sigma a (x 1) (x 2) +
                a ^ 2 * (Real.sin (x 2)) ^ 2) * (Real.sin (x 2)) ^ 2
              + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2)) ^ 2
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 *
                sigma a (x 1) (x 2))) /
          ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
      else 0
    else if i = 3 then
      if (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) then
        -M * a * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) *
          (2 * M * x 1 + delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) /
          ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
      else if (k = 0 ∧ j = 2) ∨ (k = 2 ∧ j = 0) then
        -2 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2) *
          (2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2
            + (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) *
              (delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)) /
          ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1) * (Real.sin (x 2)) ^ 2)
      else if (k = 1 ∧ j = 3) ∨ (k = 3 ∧ j = 1) then
        ((delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) *
          (x 1 * (sigma a (x 1) (x 2)) ^ 2
            + M * a ^ 2 * (Real.sin (x 2)) ^ 2 *
              (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + 2 * M ^ 2 * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 *
            (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
          ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1))
      else if (k = 2 ∧ j = 3) ∨ (k = 3 ∧ j = 2) then
        Real.sin (x 2) * Real.cos (x 2) *
          (4 * M ^ 2 * a ^ 2 * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 *
            (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
            + (delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) *
              (2 * M * a ^ 2 * x 1 * (sigma a (x 1) (x 2) +
                  a ^ 2 * (Real.sin (x 2)) ^ 2) * (Real.sin (x 2)) ^ 2
                + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2)) ^ 2
                + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 *
                  sigma a (x 1) (x 2))) /
          ((sigma a (x 1) (x 2)) ^ 3 * delta M a (x 1) * (Real.sin (x 2)) ^ 2)
      else 0
    else if i = 1 then
      if k = 0 ∧ j = 0 then
        -M * delta M a (x 1) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) /
          (sigma a (x 1) (x 2)) ^ 3
      else if (k = 0 ∧ j = 3) ∨ (k = 3 ∧ j = 0) then
        M * a * delta M a (x 1) * (Real.sin (x 2)) ^ 2 *
          (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) / (sigma a (x 1) (x 2)) ^ 3
      else if k = 1 ∧ j = 1 then
        (2 * x 1 * delta M a (x 1)
          - sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) /
          (2 * sigma a (x 1) (x 2) * delta M a (x 1))
      else if (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1) then
        -a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / sigma a (x 1) (x 2)
      else if k = 2 ∧ j = 2 then
        -x 1 * delta M a (x 1) / sigma a (x 1) (x 2)
      else if k = 3 ∧ j = 3 then
        -delta M a (x 1) * (Real.sin (x 2)) ^ 2 *
          (x 1 * (sigma a (x 1) (x 2)) ^ 2
            + M * a ^ 2 * (Real.sin (x 2)) ^ 2 *
              (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
          (sigma a (x 1) (x 2)) ^ 3
      else 0
    else if i = 2 then
      if k = 0 ∧ j = 0 then
        -2 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) /
          (sigma a (x 1) (x 2)) ^ 3
      else if (k = 0 ∧ j = 3) ∨ (k = 3 ∧ j = 0) then
        2 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2) *
          (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) /
          (sigma a (x 1) (x 2)) ^ 3
      else if k = 1 ∧ j = 1 then
        a ^ 2 * Real.sin (x 2) * Real.cos (x 2) /
          (sigma a (x 1) (x 2) * delta M a (x 1))
      else if (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1) then
        x 1 / sigma a (x 1) (x 2)
      else if k = 2 ∧ j = 2 then
        -a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / sigma a (x 1) (x 2)
      else if k = 3 ∧ j = 3 then
        -Real.sin (x 2) * Real.cos (x 2) *
          (2 * M * a ^ 2 * x 1 * (sigma a (x 1) (x 2) +
              a ^ 2 * (Real.sin (x 2)) ^ 2) * (Real.sin (x 2)) ^ 2
            + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2)) ^ 2
            + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 *
              sigma a (x 1) (x 2)) /
          (sigma a (x 1) (x 2)) ^ 3
      else 0
    else 0

/-- The closed-form symbols equal the Koszul symbols at every chart point.
One case per index triple; each case is the Koszul sum expanded with the
closed-form derivatives and inverse components, then closed by clearing
denominators and `ring`. -/
theorem kerrChristoffelClosed_eq (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) (i k j : Fin 4) :
    kerrChristoffelClosed M a x i k j = kerrChristoffel M a x i k j := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    simp [kerrChristoffelClosed, kerrChristoffel, kerrDeriv, Fin.sum_univ_four,
      fderiv_kerrComponents, hM, ha, hx,
      kerrInverseComponents_tt, kerrInverseComponents_tphi,
      kerrInverseComponents_phit, kerrInverseComponents_phiphi,
      kerrInverseComponents_rr, kerrInverseComponents_theta,
      kerrInverseComponents_eq_zero_of_ne] <;>
    field_simp [hSig, hDel, hsin] <;> ring

/-- `HasFDerivAt` for `sin` of the `θ` coordinate. -/
theorem hasFDerivAt_sin_coord {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => Real.sin (y 2))
      (Real.cos (x 2) • (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x :=
  hasFDerivAt_comp_proj_closed2 (Real.hasDerivAt_sin (x 2))

/-- `HasFDerivAt` for `cos` of the `θ` coordinate. -/
theorem hasFDerivAt_cos_coord {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => Real.cos (y 2))
      ((-Real.sin (x 2)) • (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x :=
  hasFDerivAt_comp_proj_closed2 (Real.hasDerivAt_cos (x 2))

/-- `HasFDerivAt` for `sin θ cos θ`. -/
theorem hasFDerivAt_sin_cos_coord {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => Real.sin (y 2) * Real.cos (y 2))
      ((Real.sin (x 2)) •
          ((-Real.sin (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        + (Real.cos (x 2)) •
          (Real.cos (x 2) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x :=
  (hasFDerivAt_sin_coord (x := x)).mul (hasFDerivAt_cos_coord (x := x))

/-- The closed-form symbols are symmetric in their two lower indices. -/
theorem kerrChristoffelClosed_symm (M a : ℝ) (x : Fin 4 → ℝ) (i k j : Fin 4) :
    kerrChristoffelClosed M a x i k j = kerrChristoffelClosed M a x i j k := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [kerrChristoffelClosed]

/-- `HasFDerivAt` for `Γ^2_{12} = r/Σ`. The derivative CLM is stated in
the form the quotient-rule helper produces. -/
theorem hasFDerivAt_kerrChristoffelClosed_212 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => kerrChristoffelClosed M a y 2 1 2)
      ((x 1) • ((ContinuousLinearMap.toSpanSingleton ℝ
          (-(sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
        (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
          + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
        + (sigma a (x 1) (x 2))⁻¹ •
          ((1 : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv := hasFDerivAt_div (hasFDerivAt_coord (m := 1) (x := x))
    (hasFDerivAt_sigma a (x := x)) hSig
  have hfun : (fun y => kerrChristoffelClosed M a y 2 1 2)
      = fun y => y 1 / sigma a (y 1) (y 2) := by
    funext y
    simp [kerrChristoffelClosed]
  rw [hfun]
  exact hdiv

/-- `∂_r Γ^2_{12} = (Σ - 2r²)/Σ²`. -/
theorem fderiv_kerrChristoffelClosed_212_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrChristoffelClosed M a y 2 1 2) x (Pi.single 1 1)
      = (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrChristoffelClosed_212 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^2_{12} = 2a²r sin θ cos θ/Σ²`. -/
theorem fderiv_kerrChristoffelClosed_212_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrChristoffelClosed M a y 2 1 2) x (Pi.single 2 1)
      = (2 * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrChristoffelClosed_212 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^2_{12} = 0`. -/
theorem fderiv_kerrChristoffelClosed_212_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrChristoffelClosed M a y 2 1 2) x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_kerrChristoffelClosed_212 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^2_{12} = 0`. -/
theorem fderiv_kerrChristoffelClosed_212_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrChristoffelClosed M a y 2 1 2) x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_kerrChristoffelClosed_212 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `-a² sin θ cos θ / Σ`. -/
theorem hasFDerivAt_neg_a2sc_div_sigma (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / sigma a (y 1) (y 2))
      ((-a ^ 2 * (Real.sin (x 2) * Real.cos (x 2))) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-(sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
        + (sigma a (x 1) (x 2))⁻¹ •
          ((-a ^ 2) •
            (Real.sin (x 2) •
              ((-Real.sin (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + Real.cos (x 2) •
                (Real.cos (x 2) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  exact hasFDerivAt_div ((hasFDerivAt_sin_cos_coord (x := x)).const_mul (-a ^ 2))
    (hasFDerivAt_sigma a (x := x)) hSig

/-- `HasFDerivAt` for `a² sin θ cos θ / (ΣΔ)`. -/
theorem hasFDerivAt_a2sc_div_sigmaDelta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (sigma a (y 1) (y 2) * delta M a (y 1)))
      ((a ^ 2 * (Real.sin (x 2) * Real.cos (x 2))) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((sigma a (x 1) (x 2) * delta M a (x 1)) ^ 2)⁻¹)).comp
            (sigma a (x 1) (x 2) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
              + delta M a (x 1) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (sigma a (x 1) (x 2) * delta M a (x 1))⁻¹ •
          ((a ^ 2) •
            (Real.sin (x 2) •
              ((-Real.sin (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + Real.cos (x 2) •
                (Real.cos (x 2) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  exact hasFDerivAt_div ((hasFDerivAt_sin_cos_coord (x := x)).const_mul (a ^ 2))
    ((hasFDerivAt_sigma a (x := x)).mul (hasFDerivAt_delta M a (x := x)))
    (mul_ne_zero hSig hDel)

/-- `HasFDerivAt` for `(2rΔ - Σ(2r-2M)) / (2ΣΔ)`. -/
theorem hasFDerivAt_111 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => (2 * y 1 * delta M a (y 1)
        - sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (sigma a (y 1) (y 2) * delta M a (y 1))))
      ((2 * x 1 * delta M a (x 1)
          - sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((2 * (sigma a (x 1) (x 2) * delta M a (x 1))) ^ 2)⁻¹)).comp
            ((2:ℝ) •
              (sigma a (x 1) (x 2) •
                ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
                + delta M a (x 1) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))
        + (2 * (sigma a (x 1) (x 2) * delta M a (x 1)))⁻¹ •
          ((((2 * x 1) •
                ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
              + delta M a (x 1) •
                ((2:ℝ) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
            - (sigma a (x 1) (x 2) •
                (((2:ℝ) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) - 0)
              + (2 * x 1 - 2 * M) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have h2r := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 : ℝ)
  have h2rD := h2r.mul (hasFDerivAt_delta M a (x := x))
  have h2rM := h2r.sub (hasFDerivAt_const (2 * M) x)
  have hSD := (hasFDerivAt_sigma a (x := x)).mul h2rM
  have hN := h2rD.sub hSD
  have hD := ((hasFDerivAt_sigma a (x := x)).mul (hasFDerivAt_delta M a (x := x))).const_mul (2 : ℝ)
  exact hasFDerivAt_div hN hD (mul_ne_zero two_ne_zero (mul_ne_zero hSig hDel))

/-- `HasFDerivAt` for `-rΔ / Σ`. -/
theorem hasFDerivAt_neg_rDelta_div_sigma (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => -(y 1 * delta M a (y 1)) / sigma a (y 1) (y 2))
      ((-(x 1 * delta M a (x 1))) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-(sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
        + (sigma a (x 1) (x 2))⁻¹ •
          (-(((x 1) •
                ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
              + delta M a (x 1) •
                ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  exact hasFDerivAt_div
    (((hasFDerivAt_coord (m := 1) (x := x)).mul (hasFDerivAt_delta M a (x := x))).neg)
    (hasFDerivAt_sigma a (x := x)) hSig

/-- The closed symbol `Γ^1_{12}` is the rational function `-a² sin θ cos θ / Σ`. -/
theorem kerrChristoffelClosed_fun_112 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 1 2)
      = fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{21}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_121 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 2 1)
      = fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{22}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_222 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 2 2)
      = fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{11}` is `a² sin θ cos θ / (ΣΔ)`. -/
theorem kerrChristoffelClosed_fun_211 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 1 1)
      = fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (sigma a (y 1) (y 2) * delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{11}` is `(2rΔ - Σ(2r-2M)) / (2ΣΔ)`. -/
theorem kerrChristoffelClosed_fun_111 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 1 1)
      = fun y => (2 * y 1 * delta M a (y 1)
        - sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (sigma a (y 1) (y 2) * delta M a (y 1))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{22}` is `-rΔ / Σ`. -/
theorem kerrChristoffelClosed_fun_122 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 2 2)
      = fun y => -(y 1 * delta M a (y 1)) / sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r (-a² sin θ cos θ / Σ) = 2a²r sin θ cos θ / Σ²`. -/
theorem fderiv_neg_a2sc_div_sigma_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / sigma a (y 1) (y 2))
      x (Pi.single 1 1)
      = (2 * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_neg_a2sc_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ (-a² sin θ cos θ / Σ) = (-a²(cos²θ - sin²θ)Σ - 2a⁴ sin²θ cos²θ) / Σ²`. -/
theorem fderiv_neg_a2sc_div_sigma_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / sigma a (y 1) (y 2))
      x (Pi.single 2 1)
      = (-a ^ 2 * ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2)
          * sigma a (x 1) (x 2)
          - 2 * a ^ 4 * (Real.sin (x 2)) ^ 2 * (Real.cos (x 2)) ^ 2)
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_neg_a2sc_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t (-a² sin θ cos θ / Σ) = 0`. -/
theorem fderiv_neg_a2sc_div_sigma_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / sigma a (y 1) (y 2))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_neg_a2sc_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ (-a² sin θ cos θ / Σ) = 0`. -/
theorem fderiv_neg_a2sc_div_sigma_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / sigma a (y 1) (y 2))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_neg_a2sc_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r (a² sin θ cos θ / (ΣΔ)) = -a² sin θ cos θ (2rΔ + Σ(2r-2M)) / (ΣΔ)²`. -/
theorem fderiv_a2sc_div_sigmaDelta_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (sigma a (y 1) (y 2) * delta M a (y 1)))
      x (Pi.single 1 1)
      = (-a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
          * (2 * x 1 * delta M a (x 1) + sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)))
        / (sigma a (x 1) (x 2) * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_a2sc_div_sigmaDelta M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ (a² sin θ cos θ / (ΣΔ)) = a²Δ((cos²θ - sin²θ)Σ + 2a² sin²θ cos²θ) / (ΣΔ)²`. -/
theorem fderiv_a2sc_div_sigmaDelta_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (sigma a (y 1) (y 2) * delta M a (y 1)))
      x (Pi.single 2 1)
      = (a ^ 2 * delta M a (x 1)
          * (((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2)
            * sigma a (x 1) (x 2)
            + 2 * a ^ 2 * (Real.sin (x 2)) ^ 2 * (Real.cos (x 2)) ^ 2))
        / (sigma a (x 1) (x 2) * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_a2sc_div_sigmaDelta M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t (a² sin θ cos θ / (ΣΔ)) = 0`. -/
theorem fderiv_a2sc_div_sigmaDelta_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (sigma a (y 1) (y 2) * delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_a2sc_div_sigmaDelta M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ (a² sin θ cos θ / (ΣΔ)) = 0`. -/
theorem fderiv_a2sc_div_sigmaDelta_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (sigma a (y 1) (y 2) * delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_a2sc_div_sigmaDelta M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^1_{11}` in closed form. -/
theorem fderiv_111_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (2 * y 1 * delta M a (y 1)
        - sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (sigma a (y 1) (y 2) * delta M a (y 1))))
      x (Pi.single 1 1)
      = ((2 * (delta M a (x 1) - sigma a (x 1) (x 2)))
          * (2 * sigma a (x 1) (x 2) * delta M a (x 1))
          - (2 * x 1 * delta M a (x 1) - sigma a (x 1) (x 2) * (2 * x 1 - 2 * M))
            * (2 * (2 * x 1 * delta M a (x 1)
              + sigma a (x 1) (x 2) * (2 * x 1 - 2 * M))))
        / (2 * sigma a (x 1) (x 2) * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_111 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ Γ^1_{11}` in closed form. -/
theorem fderiv_111_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (2 * y 1 * delta M a (y 1)
        - sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (sigma a (y 1) (y 2) * delta M a (y 1))))
      x (Pi.single 2 1)
      = (4 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2) * delta M a (x 1)
          * ((2 * x 1 - 2 * M) * sigma a (x 1) (x 2)
            + (2 * x 1 * delta M a (x 1)
              - sigma a (x 1) (x 2) * (2 * x 1 - 2 * M))))
        / (2 * sigma a (x 1) (x 2) * delta M a (x 1)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_111 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t Γ^1_{11} = 0`. -/
theorem fderiv_111_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (2 * y 1 * delta M a (y 1)
        - sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (sigma a (y 1) (y 2) * delta M a (y 1))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_111 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^1_{11} = 0`. -/
theorem fderiv_111_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (2 * y 1 * delta M a (y 1)
        - sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (sigma a (y 1) (y 2) * delta M a (y 1))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_111 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r (-rΔ / Σ) = (-(Δ + r(2r-2M))Σ + 2r²Δ) / Σ²`. -/
theorem fderiv_neg_rDelta_div_sigma_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -(y 1 * delta M a (y 1)) / sigma a (y 1) (y 2))
      x (Pi.single 1 1)
      = ((-(delta M a (x 1) + x 1 * (2 * x 1 - 2 * M)))
          * sigma a (x 1) (x 2) + 2 * (x 1) ^ 2 * delta M a (x 1))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_neg_rDelta_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ (-rΔ / Σ) = -2a²rΔ sin θ cos θ / Σ²`. -/
theorem fderiv_neg_rDelta_div_sigma_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -(y 1 * delta M a (y 1)) / sigma a (y 1) (y 2))
      x (Pi.single 2 1)
      = (-2 * a ^ 2 * x 1 * delta M a (x 1) * Real.sin (x 2) * Real.cos (x 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_neg_rDelta_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t (-rΔ / Σ) = 0`. -/
theorem fderiv_neg_rDelta_div_sigma_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -(y 1 * delta M a (y 1)) / sigma a (y 1) (y 2))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_neg_rDelta_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ (-rΔ / Σ) = 0`. -/
theorem fderiv_neg_rDelta_div_sigma_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -(y 1 * delta M a (y 1)) / sigma a (y 1) (y 2))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_neg_rDelta_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `Σ²`. -/
theorem hasFDerivAt_sigmaSq (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
      (sigma a (x 1) (x 2) •
          (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        + sigma a (x 1) (x 2) •
          (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))) x :=
  (hasFDerivAt_sigma a (x := x)).mul (hasFDerivAt_sigma a (x := x))

/-- `HasFDerivAt` for `Σ³`, built as `Σ * Σ²`. -/
theorem hasFDerivAt_sigmaCub (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
      (sigma a (x 1) (x 2) •
          (sigma a (x 1) (x 2) •
              (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + sigma a (x 1) (x 2) •
              (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
        + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
          (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))) x :=
  (hasFDerivAt_sigma a (x := x)).mul (hasFDerivAt_sigmaSq a (x := x))

/-- `HasFDerivAt` for `E = Σ - 2r²`. -/
theorem hasFDerivAt_e (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
          + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        - (2:ℝ) • ((2 * x 1) •
          (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x :=
  (hasFDerivAt_sigma a (x := x)).sub
    ((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (2 : ℝ))

/-- `HasFDerivAt` for `Σ + a² sin²θ`. -/
theorem hasFDerivAt_s2 (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
          + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        + (a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x :=
  (hasFDerivAt_sigma a (x := x)).add
    ((hasFDerivAt_sin_sq_coord (x := x)).const_mul (a ^ 2))

/-- `HasFDerivAt` for `A = r² + a²`. -/
theorem hasFDerivAt_a (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => (y 1) ^ 2 + a ^ 2)
      (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0) x :=
  (hasFDerivAt_sq_coord (m := 1) (x := x)).add (hasFDerivAt_const (a ^ 2) x)

/-- `HasFDerivAt` for `-MΔ(Σ - 2r²) / Σ³`. -/
theorem hasFDerivAt_100 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => (-M * delta M a (y 1))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      (((-M * delta M a (x 1))
          * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((sigma a (x 1) (x 2)
                * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) ^ 2)⁻¹)).comp
            (sigma a (x 1) (x 2) •
                (sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                  + sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
              + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (sigma a (x 1) (x 2)
            * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))⁻¹ •
          (((-M * delta M a (x 1)) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                - (2:ℝ) • ((2 * x 1) •
                  (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) •
              ((-M) •
                ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hN := ((hasFDerivAt_delta M a (x := x)).const_mul (-M)).mul (hasFDerivAt_e a (x := x))
  exact hasFDerivAt_div hN (hasFDerivAt_sigmaCub a (x := x))
    (mul_ne_zero hSig (mul_ne_zero hSig hSig))

/-- `HasFDerivAt` for `MaΔ sin²θ (Σ - 2r²) / Σ³`. -/
theorem hasFDerivAt_103 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => ((M * a * delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      ((((M * a * delta M a (x 1)) * (Real.sin (x 2)) ^ 2)
          * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((sigma a (x 1) (x 2)
                * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) ^ 2)⁻¹)).comp
            (sigma a (x 1) (x 2) •
                (sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                  + sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
              + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (sigma a (x 1) (x 2)
            * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))⁻¹ •
          ((((M * a * delta M a (x 1)) * (Real.sin (x 2)) ^ 2) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                - (2:ℝ) • ((2 * x 1) •
                  (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) •
              (((M * a * delta M a (x 1)) •
                  ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                + (Real.sin (x 2)) ^ 2 •
                  (((M * a) •
                      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                        - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0))))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hN := (((hasFDerivAt_delta M a (x := x)).const_mul (M * a)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_e a (x := x))
  exact hasFDerivAt_div hN (hasFDerivAt_sigmaCub a (x := x))
    (mul_ne_zero hSig (mul_ne_zero hSig hSig))

/-- `HasFDerivAt` for `-2Ma²r sin θ cos θ / Σ³`. -/
theorem hasFDerivAt_200 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      (((((-2 * M * a ^ 2) * x 1) * Real.sin (x 2)) * Real.cos (x 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((sigma a (x 1) (x 2)
                * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) ^ 2)⁻¹)).comp
            (sigma a (x 1) (x 2) •
                (sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                  + sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
              + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (sigma a (x 1) (x 2)
            * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))⁻¹ •
          (((((-2 * M * a ^ 2) * x 1) * Real.sin (x 2)) •
              ((-Real.sin (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + Real.cos (x 2) •
              (((-2 * M * a ^ 2 * x 1) •
                  (Real.cos (x 2) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + Real.sin (x 2) •
                  ((-2 * M * a ^ 2) •
                    ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hN := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (-2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  exact hasFDerivAt_div hN (hasFDerivAt_sigmaCub a (x := x))
    (mul_ne_zero hSig (mul_ne_zero hSig hSig))

/-- The closed symbol `Γ^1_{00}` is `-MΔ(Σ - 2r²) / Σ³`. -/
theorem kerrChristoffelClosed_fun_100 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 0 0)
      = fun y => (-M * delta M a (y 1))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{03}` is `MaΔ sin²θ (Σ - 2r²) / Σ³`. -/
theorem kerrChristoffelClosed_fun_103 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 0 3)
      = fun y => ((M * a * delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{30}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_130 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 3 0)
      = fun y => ((M * a * delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{00}` is `-2Ma²r sin θ cos θ / Σ³`. -/
theorem kerrChristoffelClosed_fun_200 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 0 0)
      = fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^1_{00}` in closed form. -/
theorem fderiv_100_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (-M * delta M a (y 1))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((-M * ((2 * x 1 - 2 * M) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
          - 2 * x 1 * delta M a (x 1))) * sigma a (x 1) (x 2)
          - 6 * x 1 * (-M * delta M a (x 1)
            * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_100 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^1_{00}` in closed form. -/
theorem fderiv_100_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (-M * delta M a (y 1))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((2 * M * a ^ 2 * delta M a (x 1) * Real.sin (x 2) * Real.cos (x 2))
          * sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * (-M * delta M a (x 1) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_100 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^1_{00} = 0`. -/
theorem fderiv_100_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (-M * delta M a (y 1))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_100 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^1_{00} = 0`. -/
theorem fderiv_100_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (-M * delta M a (y 1))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_100 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^1_{03}` in closed form. -/
theorem fderiv_103_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((M * a * (Real.sin (x 2)) ^ 2
          * ((2 * x 1 - 2 * M) * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            - 2 * x 1 * delta M a (x 1))) * sigma a (x 1) (x 2)
          - 6 * x 1 * ((M * a * delta M a (x 1) * (Real.sin (x 2)) ^ 2)
            * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_103 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^1_{03}` in closed form. -/
theorem fderiv_103_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((2 * M * a * delta M a (x 1) * Real.sin (x 2) * Real.cos (x 2)
          * ((sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            - a ^ 2 * (Real.sin (x 2)) ^ 2)) * sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * ((M * a * delta M a (x 1) * (Real.sin (x 2)) ^ 2)
              * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_103 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^1_{03} = 0`. -/
theorem fderiv_103_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_103 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^1_{03} = 0`. -/
theorem fderiv_103_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_103 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^2_{00}` in closed form. -/
theorem fderiv_200_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((-2 * M * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
          * sigma a (x 1) (x 2)
          - 6 * x 1 * (((-2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_200 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^2_{00}` in closed form. -/
theorem fderiv_200_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((-2 * M * a ^ 2 * x 1 * ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2))
          * sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * (((-2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_200 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^2_{00} = 0`. -/
theorem fderiv_200_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_200 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^2_{00} = 0`. -/
theorem fderiv_200_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_200 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `W = rΣ² + Ma² sin²θ (Σ - 2r²)`. -/
theorem hasFDerivAt_w (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
        + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
      ((((x 1) •
            (sigma a (x 1) (x 2) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
              + sigma a (x 1) (x 2) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
          + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
            ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        + ((M * a ^ 2 * (Real.sin (x 2)) ^ 2) •
            ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
              - (2:ℝ) • ((2 * x 1) •
                (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
          + (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) •
            ((M * a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))) x := by
  have hr := (hasFDerivAt_coord (m := 1) (x := x)).mul (hasFDerivAt_sigmaSq a (x := x))
  have hm := ((hasFDerivAt_sin_sq_coord (x := x)).const_mul (M * a ^ 2)).mul
    (hasFDerivAt_e a (x := x))
  exact hr.add hm

/-- `HasFDerivAt` for `V = 2Ma²r(Σ + a² sin²θ) sin²θ + (r² + a²)Σ² + 2Ma²r sin²θ Σ`. -/
theorem hasFDerivAt_v (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        ((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          * (Real.sin ^ 2) (y 2)
          + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
        + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2))
      (((((2 * M * a ^ 2 * x 1) * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)) •
              ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (Real.sin (x 2)) ^ 2 •
              (((2 * M * a ^ 2 * x 1) •
                  ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                    + (a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
                + (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) •
                  ((2 * M * a ^ 2) •
                    ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
          + (((x 1) ^ 2 + a ^ 2) •
              (sigma a (x 1) (x 2) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                + sigma a (x 1) (x 2) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
            + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
              (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0)))
        + (((2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2) •
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
          + sigma a (x 1) (x 2) •
            (((2 * M * a ^ 2 * x 1) •
                ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (Real.sin (x 2)) ^ 2 •
                ((2 * M * a ^ 2) •
                  ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))) x := by
  have hS2 := hasFDerivAt_s2 a (x := x)
  have hV1 := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul hS2).mul
    (hasFDerivAt_sin_sq_coord (x := x))
  have hV2 := (hasFDerivAt_a a (x := x)).mul (hasFDerivAt_sigmaSq a (x := x))
  have hV3 := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_sigma a (x := x))
  exact (hV1.add hV2).add hV3

/-- `HasFDerivAt` for `2Mar sin θ cos θ (Σ + a² sin²θ) / Σ³`. -/
theorem hasFDerivAt_203 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      ((((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
          * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((sigma a (x 1) (x 2)
                * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) ^ 2)⁻¹)).comp
            (sigma a (x 1) (x 2) •
                (sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                  + sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
              + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (sigma a (x 1) (x 2)
            * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))⁻¹ •
          ((((2 * M * a * x 1) * Real.sin (x 2)) * Real.cos (x 2)) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                + (a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) •
              ((((2 * M * a * x 1) * Real.sin (x 2)) •
                  ((-Real.sin (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + Real.cos (x 2) •
                  (((2 * M * a * x 1) •
                      (Real.cos (x 2) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + Real.sin (x 2) •
                      ((2 * M * a) •
                        ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hN := ((((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))).mul
    (hasFDerivAt_s2 a (x := x))
  exact hasFDerivAt_div hN (hasFDerivAt_sigmaCub a (x := x))
    (mul_ne_zero hSig (mul_ne_zero hSig hSig))

/-- The closed symbol `Γ^2_{03}` is `2Mar sin θ cos θ (Σ + a² sin²θ) / Σ³`. -/
theorem kerrChristoffelClosed_fun_203 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 0 3)
      = fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{30}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_230 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 3 0)
      = fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{33}` is `-Δ sin²θ W / Σ³`. -/
theorem kerrChristoffelClosed_fun_133 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 3 3)
      = fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{33}` is `-sin θ cos θ V / Σ³`. -/
theorem kerrChristoffelClosed_fun_233 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 3 3)
      = fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^2_{03}` in closed form. -/
theorem fderiv_203_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((2 * M * a * Real.sin (x 2) * Real.cos (x 2)
          * ((sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) + 2 * (x 1) ^ 2))
          * sigma a (x 1) (x 2)
          - 6 * x 1 * ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
            * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_203 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^2_{03}` in closed form. -/
theorem fderiv_203_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((2 * M * a * x 1 * ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2)
          * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
          * sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
              * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_203 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^2_{03} = 0`. -/
theorem fderiv_203_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_203 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^2_{03} = 0`. -/
theorem fderiv_203_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_203 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^1_{33}` in closed form. The chain is built inline so the
derivative map never needs to be written out. -/
theorem fderiv_133_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((-(Real.sin (x 2)) ^ 2
          * ((2 * x 1 - 2 * M)
              * (x 1 * (sigma a (x 1) (x 2)) ^ 2
                + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                  * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            + delta M a (x 1)
              * ((sigma a (x 1) (x 2)) ^ 2 + 4 * (x 1) ^ 2 * sigma a (x 1) (x 2)
                - 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2)))
          * sigma a (x 1) (x 2)
          - 6 * x 1 * ((-delta M a (x 1)) * (Real.sin (x 2)) ^ 2)
            * (x 1 * (sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_delta M a (x := x)).neg.mul (hasFDerivAt_sin_sq_coord (x := x))).mul
        (hasFDerivAt_w M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^1_{33}` in closed form. -/
theorem fderiv_133_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((-delta M a (x 1)
          * (2 * Real.sin (x 2) * Real.cos (x 2)
              * (x 1 * (sigma a (x 1) (x 2)) ^ 2
                + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                  * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            + (Real.sin (x 2)) ^ 2
              * (-4 * a ^ 2 * x 1 * sigma a (x 1) (x 2) * Real.sin (x 2) * Real.cos (x 2)
                + 2 * M * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
                  * ((sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
                    - a ^ 2 * (Real.sin (x 2)) ^ 2))))
          * sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * ((-delta M a (x 1)) * (Real.sin (x 2)) ^ 2)
            * (x 1 * (sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_delta M a (x := x)).neg.mul (hasFDerivAt_sin_sq_coord (x := x))).mul
        (hasFDerivAt_w M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^1_{33} = 0`. -/
theorem fderiv_133_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_delta M a (x := x)).neg.mul (hasFDerivAt_sin_sq_coord (x := x))).mul
        (hasFDerivAt_w M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^1_{33} = 0`. -/
theorem fderiv_133_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_delta M a (x := x)).neg.mul (hasFDerivAt_sin_sq_coord (x := x))).mul
        (hasFDerivAt_w M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^2_{33}` in closed form. -/
theorem fderiv_233_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((-(Real.sin (x 2) * Real.cos (x 2))
          * (2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2
              * ((sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) + 2 * (x 1) ^ 2)
            + 2 * x 1 * sigma a (x 1) (x 2)
              * (sigma a (x 1) (x 2) + 2 * ((x 1) ^ 2 + a ^ 2))
            + 2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2
              * (sigma a (x 1) (x 2) + 2 * (x 1) ^ 2)))
          * sigma a (x 1) (x 2)
          - 6 * x 1 * ((-Real.sin (x 2)) * Real.cos (x 2))
            * (((2 * M * a ^ 2 * x 1)
                * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                * (Real.sin (x 2)) ^ 2
                + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
              + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * sigma a (x 1) (x 2)))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_sin_coord (x := x)).neg.mul (hasFDerivAt_cos_coord (x := x))).mul
        (hasFDerivAt_v M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^2_{33}` in closed form. -/
theorem fderiv_233_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = (((-(((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2))
          * (((2 * M * a ^ 2 * x 1)
              * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
              * (Real.sin (x 2)) ^ 2
              + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
            + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * sigma a (x 1) (x 2))
          - Real.sin (x 2) * Real.cos (x 2)
            * (4 * M * a ^ 2 * x 1
                * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                * Real.sin (x 2) * Real.cos (x 2)
              - 4 * a ^ 2 * ((x 1) ^ 2 + a ^ 2) * sigma a (x 1) (x 2)
                * Real.sin (x 2) * Real.cos (x 2)
              + 4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2)
                * (sigma a (x 1) (x 2) - a ^ 2 * (Real.sin (x 2)) ^ 2)))
          * sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * ((-Real.sin (x 2)) * Real.cos (x 2))
            * (((2 * M * a ^ 2 * x 1)
                * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                * (Real.sin (x 2)) ^ 2
                + ((x 1) ^ 2 + a ^ 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
              + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * sigma a (x 1) (x 2))))
        / (sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_sin_coord (x := x)).neg.mul (hasFDerivAt_cos_coord (x := x))).mul
        (hasFDerivAt_v M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^2_{33} = 0`. -/
theorem fderiv_233_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_sin_coord (x := x)).neg.mul (hasFDerivAt_cos_coord (x := x))).mul
        (hasFDerivAt_v M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^2_{33} = 0`. -/
theorem fderiv_233_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * sigma a (y 1) (y 2)) /
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_sin_coord (x := x)).neg.mul (hasFDerivAt_cos_coord (x := x))).mul
        (hasFDerivAt_v M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `B = (r² + a²)² - a²Δ sin²θ`. -/
theorem hasFDerivAt_b (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => ((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
        - a ^ 2 * (delta M a (y 1) * (Real.sin ^ 2) (y 2)))
      ((((x 1) ^ 2 + a ^ 2) •
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0)
          + ((x 1) ^ 2 + a ^ 2) •
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0))
        - (a ^ 2) •
          (delta M a (x 1) •
              ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (Real.sin (x 2)) ^ 2 •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0))) x :=
  ((hasFDerivAt_a a (x := x)).mul (hasFDerivAt_a a (x := x))).sub
    (((hasFDerivAt_delta M a (x := x)).mul (hasFDerivAt_sin_sq_coord (x := x))).const_mul (a ^ 2))

/-- `HasFDerivAt` for `Δ - a² sin²θ`. -/
theorem hasFDerivAt_dm (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
          - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0
        - (a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x :=
  (hasFDerivAt_delta M a (x := x)).sub
    ((hasFDerivAt_sin_sq_coord (x := x)).const_mul (a ^ 2))

/-- `HasFDerivAt` for `Σ³Δ`. -/
theorem hasFDerivAt_sigmaCubDelta (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        (sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) * delta M a (y 1))
      ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) •
          ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
        + delta M a (x 1) •
          (sigma a (x 1) (x 2) •
              (sigma a (x 1) (x 2) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                + sigma a (x 1) (x 2) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
            + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
              (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))) x :=
  (hasFDerivAt_sigmaCub a (x := x)).mul (hasFDerivAt_delta M a (x := x))

/-- `HasFDerivAt` for `Σ³Δ sin²θ`. -/
theorem hasFDerivAt_sigmaCubDeltaS2 (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        ((sigma a (y 1) (y 2) * (sigma a (y 1) (y 2) * sigma a (y 1) (y 2))) * delta M a (y 1))
          * (Real.sin ^ 2) (y 2))
      (((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)))
          * delta M a (x 1)) •
          ((2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        + (Real.sin (x 2)) ^ 2 •
          ((sigma a (x 1) (x 2) * (sigma a (x 1) (x 2) * sigma a (x 1) (x 2))) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
            + delta M a (x 1) •
              (sigma a (x 1) (x 2) •
                  (sigma a (x 1) (x 2) •
                      (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                        + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                    + sigma a (x 1) (x 2) •
                      (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                        + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
                + (sigma a (x 1) (x 2) * sigma a (x 1) (x 2)) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))) x :=
  (hasFDerivAt_sigmaCubDelta M a (x := x)).mul (hasFDerivAt_sin_sq_coord (x := x))


end KerrMetric
