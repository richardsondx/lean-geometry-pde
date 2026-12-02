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

/-!
# Kerr metric in Boyer-Lindquist coordinates, on a regular chart

The Kerr metric components in Boyer-Lindquist coordinates on the exterior
chart `r > r+`, using the project's own `riemannComponents` /
`ricciComponents` interface from `PseudoRiemannian.LeviCivita`. This file
holds the chart, the components, and the Christoffel symbols:

- `delta` / `sigma` (definitions only; their standalone algebra is inlined
  as `have`s where a chart fact needs it),
- `delta_pos_of_chart`: `Δ > 0` for `r > r+` under `0 < M`, `|a| < M`,
  hence `Δ ≠ 0`,
- `sigma_pos_of_chart`: `Σ > 0` on the chart, hence `Σ ≠ 0`,
- the component lemmas for `kerrComponents` and its symmetry
  `kerrComponents_symm`,
- the closed-form inverse components `kerrInverseComponents`, with the
  diagonal `rr` and `θθ` inverse checks
  (`kerrComponents_mul_inverse_rr`, `kerrComponents_mul_inverse_theta`),
  the `(t, φ)` determinant identity
  (`kerrComponents_mul_sub_sq_tphi`), the full inverse identity
  (`kerrInverse_mul_components`), and metric-compatibility at chart
  points (`kerrChristoffel_metricCompatible`) via the field-valued
  connection `IsMetricCompatibleField`,
- `kerrChristoffel_torsionFree`: the Koszul-defined symbols are symmetric
  in their two lower indices (this uses only symmetry of `g`, not any
  derivative computation).

The component derivative formulas are in
`PseudoRiemannian.KerrMetricDeriv`, the closed-form Christoffel values in
`PseudoRiemannian.KerrMetricChristoffel`, and the Ricci-flat theorem
`kerrRicci_eq_zero` in `PseudoRiemannian.KerrMetricRicciFinal`. Nothing
here proves anything about Kerr stability or horizons as such.

Chart and conventions: coordinates `x 0 = t`, `x 1 = r`, `x 2 = θ`,
`x 3 = φ`; signature `(-, +, +, +)` with coordinate `0` the time
coordinate, as in `PseudoRiemannian.Metric` (Lorentzian `(3, 1)`). The chart is
`IsKerrChartPoint M a x`: `r > r+` (so `Δ > 0`) and `sin θ ≠ 0` (the
standard form `0 < θ < π` implies it by
`Real.sin_pos_of_pos_of_lt_pi`). `Σ > 0` is automatic for `r ≠ 0`; the
ring singularity `Σ = 0` occurs only at `r = 0`, `θ = π / 2`, excluded
by `r > r+ > 0`.
-/

open Module Finset
open scoped BigOperators

namespace KerrMetric

/-- The Kerr `Δ` function: `Δ M a r = r^2 - 2*M*r + a^2`.
Restated from `Kerr.delta` in `KerrStability.lean` (25 Nov 2026). -/
noncomputable def delta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The Kerr `Σ` function: `Σ a r θ = r^2 + a^2 * (cos θ)^2`.
Restated from `Kerr.sigma` in `KerrStability.lean` (25 Nov 2026). -/
noncomputable def sigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2

/-- The outer horizon radius `r+ = M + √(M^2 - a^2)`. -/
noncomputable def rPlus (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- The regular exterior chart: `r > r+` and `sin θ ≠ 0`. -/
def IsKerrChartPoint (M a : ℝ) (x : Fin 4 → ℝ) : Prop :=
  rPlus M a < x 1 ∧ Real.sin (x 2) ≠ 0

/-- The outer horizon radius is positive under subextremality. -/
theorem rPlus_pos {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    0 < rPlus M a := by
  unfold rPlus
  have hd : 0 < M ^ 2 - a ^ 2 := by
    have h1 : -M < a := (abs_lt.mp ha).1
    have h2 : a < M := (abs_lt.mp ha).2
    have h3 : 0 < M - a := sub_pos.mpr h2
    have h4 : 0 < M + a := by linarith
    have h5 : 0 < (M - a) * (M + a) := mul_pos h3 h4
    have h6 : (M - a) * (M + a) = M ^ 2 - a ^ 2 := by ring
    rw [← h6]; exact h5
  have hs : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hd
  linarith

/-- `Δ > 0` for `r > r+` under subextremality. (`0 < M` follows from
`|a| < M` alone, so the `hM` hypothesis is unused here and named `_hM`.) -/
theorem delta_pos_of_chart {M a : ℝ} (_hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    0 < delta M a (x 1) := by
  have hd : 0 < M ^ 2 - a ^ 2 := by
    have h1 : -M < a := (abs_lt.mp ha).1
    have h2 : a < M := (abs_lt.mp ha).2
    have h3 : 0 < M - a := sub_pos.mpr h2
    have h4 : 0 < M + a := by linarith
    have h5 : 0 < (M - a) * (M + a) := mul_pos h3 h4
    have h6 : (M - a) * (M + a) = M ^ 2 - a ^ 2 := by ring
    rw [← h6]; exact h5
  have hsq : (Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 = M ^ 2 - a ^ 2 :=
    Real.sq_sqrt (le_of_lt hd)
  have hfactor : delta M a (x 1) = (x 1 - M) ^ 2 - (M ^ 2 - a ^ 2) := by
    unfold delta; ring
  have hrM : Real.sqrt (M ^ 2 - a ^ 2) < x 1 - M := by
    have h1 := hx.1
    unfold rPlus at h1
    linarith
  have hsum : 0 < x 1 - M + Real.sqrt (M ^ 2 - a ^ 2) := by
    have hnn : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
    linarith
  have hmul : 0 < (x 1 - M - Real.sqrt (M ^ 2 - a ^ 2)) *
      (x 1 - M + Real.sqrt (M ^ 2 - a ^ 2)) :=
    mul_pos (by linarith) hsum
  have hexp : (x 1 - M) ^ 2 - (Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 =
      (x 1 - M - Real.sqrt (M ^ 2 - a ^ 2)) *
        (x 1 - M + Real.sqrt (M ^ 2 - a ^ 2)) := by ring
  rw [hfactor, ← hsq]
  linarith [hmul, hexp]

/-- `Δ ≠ 0` on the chart. -/
theorem delta_ne_zero_of_chart {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    delta M a (x 1) ≠ 0 :=
  ne_of_gt (delta_pos_of_chart hM ha hx)

/-- `Σ > 0` on the chart. -/
theorem sigma_pos_of_chart {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    0 < sigma a (x 1) (x 2) := by
  have hr : x 1 ≠ 0 := by
    have hp : 0 < rPlus M a := rPlus_pos hM ha
    exact ne_of_gt (by linarith [hx.1])
  unfold sigma
  have h1 : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hr
  have h2 : 0 ≤ a ^ 2 * (Real.cos (x 2)) ^ 2 :=
    mul_nonneg (sq_nonneg a) (sq_nonneg _)
  linarith

/-- `Σ ≠ 0` on the chart. -/
theorem sigma_ne_zero_of_chart {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    sigma a (x 1) (x 2) ≠ 0 :=
  ne_of_gt (sigma_pos_of_chart hM ha hx)

/-- Kerr metric components in Boyer-Lindquist coordinates, signature
`(-, +, +, +)`, `x 0 = t`, `x 1 = r`, `x 2 = θ`, `x 3 = φ`:
`g_tt = -(1 - 2*M*r/Σ)`, `g_tφ = g_φt = -2*M*a*r*sin²θ/Σ`,
`g_rr = Σ/Δ`, `g_θθ = Σ`,
`g_φφ = (r² + a² + 2*M*a²*r*sin²θ/Σ) * sin²θ`, all other components `0`. -/
noncomputable def kerrComponents (M a : ℝ) :
    (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  fun x i j =>
    if i = 0 ∧ j = 0 then
      -(1 - 2 * M * x 1 / sigma a (x 1) (x 2))
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then
      -2 * M * a * x 1 * (Real.sin (x 2)) ^ 2 / sigma a (x 1) (x 2)
    else if i = 1 ∧ j = 1 then
      sigma a (x 1) (x 2) / delta M a (x 1)
    else if i = 2 ∧ j = 2 then
      sigma a (x 1) (x 2)
    else if i = 3 ∧ j = 3 then
      ((x 1) ^ 2 + a ^ 2 +
        2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 / sigma a (x 1) (x 2)) *
        (Real.sin (x 2)) ^ 2
    else 0

theorem kerrComponents_tt (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 0 0 =
      -(1 - 2 * M * x 1 / sigma a (x 1) (x 2)) := by
  simp [kerrComponents]

theorem kerrComponents_tphi (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 0 3 =
      -2 * M * a * x 1 * (Real.sin (x 2)) ^ 2 / sigma a (x 1) (x 2) := by
  simp [kerrComponents]

theorem kerrComponents_phit (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 3 0 =
      -2 * M * a * x 1 * (Real.sin (x 2)) ^ 2 / sigma a (x 1) (x 2) := by
  simp [kerrComponents]

theorem kerrComponents_rr (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 1 1 = sigma a (x 1) (x 2) / delta M a (x 1) := by
  simp [kerrComponents]

theorem kerrComponents_theta (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 2 2 = sigma a (x 1) (x 2) := by
  simp [kerrComponents]

theorem kerrComponents_phiphi (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 3 3 =
      ((x 1) ^ 2 + a ^ 2 +
        2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 / sigma a (x 1) (x 2)) *
        (Real.sin (x 2)) ^ 2 := by
  simp [kerrComponents]

/-- The Kerr components are symmetric: `g_ij = g_ji`. -/
theorem kerrComponents_symm (M a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    kerrComponents M a x i j = kerrComponents M a x j i := by
  fin_cases i <;> fin_cases j <;> simp [kerrComponents]

/-- Closed-form inverse Kerr components (standard Boyer-Lindquist inverse):
`g^tt = -((r²+a²)² - a²Δ sin²θ)/(ΣΔ)`,
`g^tφ = g^φt = -2*M*a*r/(ΣΔ)`, `g^rr = Δ/Σ`, `g^θθ = 1/Σ`,
`g^φφ = (Δ - a² sin²θ)/(ΣΔ sin²θ)`, all other components `0`.
Only the `rr` and `θθ` diagonal inverse identities are proved below;
the full `g * g⁻¹ = I` identity is NOT proved in this file. -/
noncomputable def kerrInverseComponents (M a : ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then
      -(((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * delta M a (x 1) *
        (Real.sin (x 2)) ^ 2) / (sigma a (x 1) (x 2) * delta M a (x 1))
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then
      -2 * M * a * x 1 / (sigma a (x 1) (x 2) * delta M a (x 1))
    else if i = 1 ∧ j = 1 then
      delta M a (x 1) / sigma a (x 1) (x 2)
    else if i = 2 ∧ j = 2 then
      1 / sigma a (x 1) (x 2)
    else if i = 3 ∧ j = 3 then
      (delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) /
        (sigma a (x 1) (x 2) * delta M a (x 1) * (Real.sin (x 2)) ^ 2)
    else 0

theorem kerrInverseComponents_rr (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 1 1 =
      delta M a (x 1) / sigma a (x 1) (x 2) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_theta (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 2 2 = 1 / sigma a (x 1) (x 2) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_tt (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 0 0 =
      -(((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * delta M a (x 1) *
        (Real.sin (x 2)) ^ 2) / (sigma a (x 1) (x 2) * delta M a (x 1)) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_tphi (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 0 3 =
      -2 * M * a * x 1 / (sigma a (x 1) (x 2) * delta M a (x 1)) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_phit (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 3 0 =
      -2 * M * a * x 1 / (sigma a (x 1) (x 2) * delta M a (x 1)) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_phiphi (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 3 3 =
      (delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) /
        (sigma a (x 1) (x 2) * delta M a (x 1) * (Real.sin (x 2)) ^ 2) := by
  simp [kerrInverseComponents]

/-- The inverse components are symmetric: `g^ij = g^ji`. -/
theorem kerrInverseComponents_symm (M a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    kerrInverseComponents M a x i j = kerrInverseComponents M a x j i := by
  fin_cases i <;> fin_cases j <;> simp [kerrInverseComponents]

/-- Diagonal `rr` inverse check on the chart: `g_rr * g^rr = 1`. -/
theorem kerrComponents_mul_inverse_rr {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    kerrComponents M a x 1 1 * kerrInverseComponents M a x 1 1 = 1 := by
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [kerrComponents_rr, kerrInverseComponents_rr, div_mul_div_comm,
    mul_comm (sigma a (x 1) (x 2)) (delta M a (x 1))]
  exact div_self (mul_ne_zero hDel hSig)

/-- Diagonal `θθ` inverse check on the chart: `g_θθ * g^θθ = 1`. -/
theorem kerrComponents_mul_inverse_theta {M a : ℝ} (hM : 0 < M)
    (ha : |a| < M) {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    kerrComponents M a x 2 2 * kerrInverseComponents M a x 2 2 = 1 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [kerrComponents_theta, kerrInverseComponents_theta]
  exact mul_one_div_cancel hSig

/-- Kerr Christoffel symbols, defined by the Koszul formula from the metric
components and the inverse components:
`Γ^i_kj = (1/2) Σ_l g^{il} (∂_k g_{lj} + ∂_j g_{lk} - ∂_l g_{kj})`,
with the partial derivatives as `fderiv` in the coordinate directions.
These symbols are DEFINED here. Torsion-freeness (symmetry in `k, j`)
IS proved below, since it follows from symmetry of `g` alone, and
metric-compatibility at chart points is proved below as well
(`kerrChristoffel_metricCompatible`), stated with the field-valued
connection `IsMetricCompatibleField` from
`PseudoRiemannian.LeviCivita`; its proof uses only the Koszul formula
and the full inverse identity, not component derivatives. -/
noncomputable def kerrChristoffel (M a : ℝ) :
    (Fin 4 → ℝ) → ChristoffelSymbols 4 :=
  fun x i k j =>
    (1 / 2) * ∑ l, kerrInverseComponents M a x i l *
      (fderiv ℝ (fun y => kerrComponents M a y l j) x (Pi.single k 1)
        + fderiv ℝ (fun y => kerrComponents M a y l k) x (Pi.single j 1)
        - fderiv ℝ (fun y => kerrComponents M a y k j) x (Pi.single l 1))

/-- The Koszul-defined Kerr symbols are torsion-free: symmetry in the two
lower indices follows from symmetry of the metric components, with no
derivative computation needed. -/
theorem kerrChristoffel_torsionFree (M a : ℝ) (x : Fin 4 → ℝ) :
    IsTorsionFree (kerrChristoffel M a x) := by
  intro i k j
  simp only [kerrChristoffel]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hswap : (fun y => kerrComponents M a y k j) =
      (fun y => kerrComponents M a y j k) := by
    funext y; exact kerrComponents_symm M a y k j
  rw [hswap]
  ring

/-- Ported verbatim from `probe-kerr-fderiv-v5.lean` (replacement checker,
27 Nov 2026, exit 0, clean axioms): the `HasFDerivAt` statement for a
single-variable function of one coordinate, `fun z => F (z m)`, with
derivative `F' • ContinuousLinearMap.proj m`. This is the gate lemma for
every component-derivative formula below; it is ported, not re-litigated. -/
theorem hasFDerivAt_comp_proj_closed2 {F : ℝ → ℝ} {F' : ℝ} {m : Fin 4}
    {x : Fin 4 → ℝ} (hF : HasDerivAt F F' (x m)) :
    HasFDerivAt (fun z : Fin 4 → ℝ => F (z m))
      (F' • (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
  have hproj : HasFDerivAt (fun z : Fin 4 → ℝ => z m)
      (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have h := hF.hasFDerivAt.comp x hproj
  have hcomp : (ContinuousLinearMap.toSpanSingleton ℝ F' ∘SL
      (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ))
      = F' • (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ) := by
    ext z
    simp [mul_comm]
  rw [hcomp] at h
  exact h

/-- Concrete first step, ported from `probe-kerr-fderiv-v5.lean`:
`∂_r (y 1)^2 = 2 * x 1`, hence `∂_r g_θθ = 2 * r` once `g_θθ = Σ` is
unfolded (see `fderiv_kerrComponents_theta_r` below). -/
theorem fderiv_sq_coord_one (x : Fin 4 → ℝ) :
    fderiv ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x (Pi.single 1 1) = 2 * x 1 := by
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => (y 1) ^ 2)
      ((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using (hasDerivAt_pow 2 (x 1))
    exact hasFDerivAt_comp_proj_closed2 hsq
  rw [h.fderiv]
  simp

/-- Inverse-block determinant identity on the chart:
`g_tt * g_φφ - g_tφ^2 = -Δ * sin^2 θ`. With `s = sin^2 θ`,
`R2 = r^2 + a^2`, `Σ = R2 - a^2 * s`, `Δ = r^2 - 2*M*r + a^2`, the
identity reduces to `(Σ - 2*M*r) * R2 + 2*M*a^2*r*s = Δ * Σ`, which
holds by `ring` after unfolding `Σ` and `Δ` and using
`cos^2 θ = 1 - sin^2 θ`. -/
theorem kerrComponents_mul_sub_sq_tphi {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    kerrComponents M a x 0 0 * kerrComponents M a x 3 3
      - (kerrComponents M a x 0 3) ^ 2
      = -delta M a (x 1) * (Real.sin (x 2)) ^ 2 := by
  rw [kerrComponents_tt, kerrComponents_phiphi, kerrComponents_tphi]
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hcos : (Real.cos (x 2)) ^ 2 = 1 - (Real.sin (x 2)) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (x 2)
    linarith
  have hSigEq : sigma a (x 1) (x 2)
      = (x 1) ^ 2 + a ^ 2 * (1 - (Real.sin (x 2)) ^ 2) := by
    unfold sigma; rw [hcos]
  have hDelEq : delta M a (x 1) = (x 1) ^ 2 - 2 * M * (x 1) + a ^ 2 := by
    unfold delta; ring
  have hSig2 : (x 1) ^ 2 + a ^ 2 * (1 - (Real.sin (x 2)) ^ 2) ≠ 0 := by
    rw [← hSigEq]; exact hSig
  rw [hSigEq, hDelEq]
  field_simp [hSig2]
  ring

/-- Full inverse identity on the chart: `g⁻¹ * g = I`, that is
`∑ l, g^il * g_lj = δ^i_j`. The `(t, φ)` block is the hard part and
reduces to the determinant identity above; the other entries are zero
by the component patterns or the diagonal checks. -/
theorem kerrInverse_mul_components {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) (i j : Fin 4) :
    ∑ l, kerrInverseComponents M a x i l * kerrComponents M a x l j
      = if i = j then 1 else 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hcos : (Real.cos (x 2)) ^ 2 = 1 - (Real.sin (x 2)) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (x 2)
    linarith
  have hSigEq : sigma a (x 1) (x 2)
      = (x 1) ^ 2 + a ^ 2 * (1 - (Real.sin (x 2)) ^ 2) := by
    unfold sigma; rw [hcos]
  have hDelEq : delta M a (x 1) = (x 1) ^ 2 - 2 * M * (x 1) + a ^ 2 := by
    unfold delta; ring
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_four] <;>
    simp [kerrComponents, kerrInverseComponents] <;>
    field_simp [hSig, hDel, hsin] <;>
    simp only [hSigEq, hDelEq] <;>
    ring

/-- Koszul compatibility from the inverse identity, in general. If `Γ` is
given at a point `x` by the Koszul formula from a symmetric component
field `g` and a symmetric inverse field `ginv` with
`∑ l, ginv x i l * g x l j = δ^i_j`, then the metric-compatibility
identity `∂_k g_ij = ∑ l, (Γ^l_ki g_lj + Γ^l_kj g_il)` holds at `x`.
No differentiability is used: both sides are built from the same
`fderiv` values, so the proof is finite-sum algebra plus symmetry of
`g`. The two `Γ` sums collapse, one at `m = j` and one at `m = i`,
and the surviving derivative terms pair up by symmetry of `g`. -/
theorem koszul_metricCompatible_of_inverse {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n)
    (x : Fin n → ℝ)
    (hΓ : ∀ i k j, Γ x i k j = (1 / 2) * ∑ l, ginv x i l *
      (fderiv ℝ (fun y => g y l j) x (Pi.single k 1)
        + fderiv ℝ (fun y => g y l k) x (Pi.single j 1)
        - fderiv ℝ (fun y => g y k j) x (Pi.single l 1)))
    (hsymm : ∀ y i j, g y i j = g y j i)
    (hginv_symm : ∀ i j, ginv x i j = ginv x j i)
    (hinv : ∀ i j, ∑ l, ginv x i l * g x l j = if i = j then 1 else 0)
    (i j k : Fin n) :
    fderiv ℝ (fun y => g y i j) x (Pi.single k 1) =
      ∑ l, (Γ x l k i * g x l j + Γ x l k j * g x i l) := by
  have hinv' : ∀ m c : Fin n, (∑ l, ginv x l m * g x l c)
      = if m = c then 1 else 0 := by
    intro m c
    have h1 := hinv m c
    rw [← h1]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hginv_symm l m]
  have key : ∀ a b c : Fin n, ∑ l, Γ x l a b * g x l c =
      (1 / 2) * (fderiv ℝ (fun y => g y c b) x (Pi.single a 1)
        + fderiv ℝ (fun y => g y c a) x (Pi.single b 1)
        - fderiv ℝ (fun y => g y a b) x (Pi.single c 1)) := by
    intro a b c
    have expand : ∀ l : Fin n, Γ x l a b * g x l c =
        (1 / 2) * ∑ m, (ginv x l m * g x l c) *
          (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single m 1)) := by
      intro l
      rw [hΓ l a b, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
    have step2a : (∑ l, (1 / 2) * ∑ m, (ginv x l m * g x l c) *
          (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single m 1)))
        = ∑ l, ∑ m, (1 / 2) * ((ginv x l m * g x l c) *
          (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single m 1))) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
    have step2b : (∑ l, ∑ m, (1 / 2) * ((ginv x l m * g x l c) *
          (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single m 1))))
        = ∑ m, ∑ l, (1 / 2) * ((ginv x l m * g x l c) *
          (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single m 1))) :=
      Finset.sum_comm
    have step2c : (∑ m, ∑ l, (1 / 2) * ((ginv x l m * g x l c) *
          (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single m 1))))
        = (1 / 2) * ∑ m, (∑ l, ginv x l m * g x l c) *
          (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single m 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
    have step3 : (1 / 2) * ∑ m, (∑ l, ginv x l m * g x l c) *
          (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single m 1))
        = (1 / 2) * (fderiv ℝ (fun y => g y c b) x (Pi.single a 1)
          + fderiv ℝ (fun y => g y c a) x (Pi.single b 1)
          - fderiv ℝ (fun y => g y a b) x (Pi.single c 1)) := by
      congr 1
      rw [Finset.sum_eq_single c]
      · rw [hinv' c c]
        simp
      · intro b _ hb
        rw [hinv' b c]
        rw [ite_eq_right hb, zero_mul]
      · simp
    calc ∑ l, Γ x l a b * g x l c
        = ∑ l, (1 / 2) * ∑ m, (ginv x l m * g x l c) *
            (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
              + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
              - fderiv ℝ (fun y => g y a b) x (Pi.single m 1)) :=
          Finset.sum_congr rfl (fun l _ => expand l)
      _ = (1 / 2) * ∑ m, (∑ l, ginv x l m * g x l c) *
            (fderiv ℝ (fun y => g y m b) x (Pi.single a 1)
              + fderiv ℝ (fun y => g y m a) x (Pi.single b 1)
              - fderiv ℝ (fun y => g y a b) x (Pi.single m 1)) := by
          rw [step2a, step2b, step2c]
      _ = (1 / 2) * (fderiv ℝ (fun y => g y c b) x (Pi.single a 1)
            + fderiv ℝ (fun y => g y c a) x (Pi.single b 1)
            - fderiv ℝ (fun y => g y a b) x (Pi.single c 1)) :=
          step3
  have hsplit : (∑ l, (Γ x l k i * g x l j + Γ x l k j * g x i l))
      = (∑ l, Γ x l k i * g x l j) + (∑ l, Γ x l k j * g x i l) :=
    Finset.sum_add_distrib
  have hswap2 : (∑ l, Γ x l k j * g x i l)
      = ∑ l, Γ x l k j * g x l i := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hsymm x i l]
  rw [hsplit, hswap2, key k i j, key k j i]
  have s1 : (fun y => g y j i) = (fun y => g y i j) := by
    funext y; exact hsymm y j i
  have s2 : (fun y => g y j k) = (fun y => g y k j) := by
    funext y; exact hsymm y j k
  have s3 : (fun y => g y k i) = (fun y => g y i k) := by
    funext y; exact hsymm y k i
  rw [s1, s2, s3]
  ring

/-- Metric compatibility for Kerr at every chart point, stated with the
field-valued connection `kerrChristoffel M a` (that is, the body of
`IsMetricCompatibleField 4 (kerrComponents M a) (kerrChristoffel M a)`
at the point `x`). The unqualified all-points form is false off-chart,
since the inverse components break where `Σ = 0` or `Δ = 0`, so the
chart hypothesis is part of the statement. Proof: the general Koszul
lemma above, with the full inverse identity. -/
theorem kerrChristoffel_metricCompatible {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) (i j k : Fin 4) :
    fderiv ℝ (fun y => kerrComponents M a y i j) x (Pi.single k 1) =
      ∑ l, (kerrChristoffel M a x l k i * kerrComponents M a x l j
        + kerrChristoffel M a x l k j * kerrComponents M a x i l) :=
  koszul_metricCompatible_of_inverse (kerrComponents M a)
    (kerrInverseComponents M a) (kerrChristoffel M a) x
    (fun i k j => rfl)
    (fun y i j => kerrComponents_symm M a y i j)
    (fun i j => kerrInverseComponents_symm M a x i j)
    (fun i j => kerrInverse_mul_components hM ha hx i j)
    i j k

/-- General `fderiv` value for a single-variable function of one
coordinate, in a coordinate direction: the derivative is `F'` in the
matching direction and `0` otherwise. -/
theorem fderiv_comp_proj_apply {F : ℝ → ℝ} {F' : ℝ} {m : Fin 4}
    {x : Fin 4 → ℝ} (hF : HasDerivAt F F' (x m)) (k : Fin 4) :
    fderiv ℝ (fun z : Fin 4 → ℝ => F (z m)) x (Pi.single k 1)
      = F' * (if m = k then (1 : ℝ) else 0) := by
  rw [(hasFDerivAt_comp_proj_closed2 hF).fderiv]
  simp [Pi.single_apply]

/-- `∂_r g_θθ = 2 * r`, since `g_θθ = Σ = r^2 + a^2 cos^2 θ` and only
the `r^2` term varies in the `r` direction. -/
theorem fderiv_kerrComponents_theta_r (M a : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (fun y => kerrComponents M a y 2 2) x (Pi.single 1 1)
      = 2 * x 1 := by
  have hfun : (fun y => kerrComponents M a y 2 2)
      = (fun y => (y 1) ^ 2) + (fun z => a ^ 2 * (Real.cos ^ 2) (z 2)) := by
    funext y
    simp only [kerrComponents_theta, sigma, Pi.add_apply, Pi.pow_apply]
  rw [hfun]
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => (y 1) ^ 2)
      ((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using (hasDerivAt_pow 2 (x 1))
    exact hasFDerivAt_comp_proj_closed2 hsq
  have h2 := hasFDerivAt_comp_proj_closed2
    (((Real.hasDerivAt_cos (x 2)).pow 2).const_mul (a ^ 2))
  rw [(h1.add h2).fderiv]
  simp

/-- `∂_θ g_θθ = -2 * a^2 * sin θ * cos θ`, since only the
`a^2 cos^2 θ` term varies in the `θ` direction. -/
theorem fderiv_kerrComponents_theta_theta (M a : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (fun y => kerrComponents M a y 2 2) x (Pi.single 2 1)
      = -2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2) := by
  have hfun : (fun y => kerrComponents M a y 2 2)
      = (fun y => (y 1) ^ 2) + (fun z => a ^ 2 * (Real.cos ^ 2) (z 2)) := by
    funext y
    simp only [kerrComponents_theta, sigma, Pi.add_apply, Pi.pow_apply]
  rw [hfun]
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => (y 1) ^ 2)
      ((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using (hasDerivAt_pow 2 (x 1))
    exact hasFDerivAt_comp_proj_closed2 hsq
  have hc : HasDerivAt (fun t : ℝ => a ^ 2 * (Real.cos ^ 2) t)
      (-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have hmul := ((Real.hasDerivAt_cos (x 2)).pow 2).const_mul (a ^ 2)
    convert hmul using 1
    ring
  have h2 := hasFDerivAt_comp_proj_closed2 hc
  rw [(h1.add h2).fderiv]
  simp

/-- FDeriv quotient rule, proved from `.mul` and composition with the
one-dimensional inverse. There is no `HasFDerivAt.div` in Mathlib
v4.36.0, so this helper is proved once and reused for every Kerr
component that is a quotient. The derivative CLM is stated in the form
the proof produces. -/
theorem hasFDerivAt_div {f g : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {x : Fin 4 → ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      (f x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g')
        + ((fun y : ℝ => y⁻¹) ∘ g) x • f') x := by
  have hinv1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(g x ^ 2)⁻¹) (g x) :=
    hasDerivAt_inv hx
  have hinv2 : HasFDerivAt (fun y : ℝ => y⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)) (g x) :=
    hinv1.hasFDerivAt
  have hinv : HasFDerivAt ((fun y : ℝ => y⁻¹) ∘ g)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g') x :=
    HasFDerivAt.comp x hinv2 hg
  have hmul := hf.mul hinv
  have hfun : (fun y => f y / g y) = f * ((fun y : ℝ => y⁻¹) ∘ g) := by
    funext y
    simp [Pi.mul_apply, div_eq_mul_inv]
  rw [hfun]
  exact hmul

/-- `HasFDerivAt` for a squared coordinate. -/
theorem hasFDerivAt_sq_coord {m : Fin 4} {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => (y m) ^ 2)
      ((2 * x m) • (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x m) (x m) := by
    simpa using (hasDerivAt_pow 2 (x m))
  exact hasFDerivAt_comp_proj_closed2 hsq

/-- `HasFDerivAt` for a single coordinate. -/
theorem hasFDerivAt_coord {m : Fin 4} {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => y m)
      ((1 : ℝ) • (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 (x m) := by
    simpa using (hasDerivAt_pow 1 (x m))
  exact hasFDerivAt_comp_proj_closed2 hid

/-- `HasFDerivAt` for `sin^2` of the `θ` coordinate. -/
theorem hasFDerivAt_sin_sq_coord {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => (Real.sin ^ 2) (y 2))
      ((2 * Real.sin (x 2) * Real.cos (x 2)) •
        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
  have hs : HasDerivAt (Real.sin ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have h := (Real.hasDerivAt_sin (x 2)).pow 2
    convert h using 1
    ring
  exact hasFDerivAt_comp_proj_closed2 hs

/-- `HasFDerivAt` for `cos^2` of the `θ` coordinate. -/
theorem hasFDerivAt_cos_sq_coord {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => (Real.cos ^ 2) (y 2))
      ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
  have hc : HasDerivAt (Real.cos ^ 2)
      (-2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have h := (Real.hasDerivAt_cos (x 2)).pow 2
    convert h using 1
    ring
  exact hasFDerivAt_comp_proj_closed2 hc

/-- `HasFDerivAt` for `Σ` as a function of the point. The derivative CLM
is stated in the form the `.add` combination produces. -/
theorem hasFDerivAt_sigma (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => sigma a (y 1) (y 2))
      (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x := by
  have h1 := hasFDerivAt_sq_coord (m := 1) (x := x)
  have h2 := (hasFDerivAt_cos_sq_coord (x := x)).const_mul (a ^ 2)
  have hfun : (fun y : Fin 4 → ℝ => sigma a (y 1) (y 2))
      = (fun y => (y 1) ^ 2) + (fun y => a ^ 2 * (Real.cos ^ 2) (y 2)) := by
    funext y
    simp only [sigma, Pi.add_apply, Pi.pow_apply]
  rw [hfun]
  exact h1.add h2

/-- `HasFDerivAt` for `Δ` as a function of the point. The derivative CLM
is stated in the form the `.sub` / `.add` combination produces. -/
theorem hasFDerivAt_delta (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => delta M a (y 1))
      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        - (2 * M) • ((1 : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        + 0) x := by
  have h1 := hasFDerivAt_sq_coord (m := 1) (x := x)
  have h2 := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)
  have h3 : HasFDerivAt (fun _ : Fin 4 → ℝ => a ^ 2)
      (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const (a ^ 2) x
  have hfun : (fun y : Fin 4 → ℝ => delta M a (y 1))
      = ((fun y => (y 1) ^ 2) - (fun y => 2 * M * y 1)) + (fun _ => a ^ 2) := by
    funext y
    simp only [delta, Pi.sub_apply, Pi.add_apply]
  rw [hfun]
  exact (h1.sub h2).add h3

/-- `HasFDerivAt` for `g_rr = Σ / Δ`. The derivative CLM is stated in
the form the quotient-rule helper produces. -/
theorem hasFDerivAt_kerrComponents_rr (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => kerrComponents M a y 1 1)
      (sigma a (x 1) (x 2) • ((ContinuousLinearMap.toSpanSingleton ℝ
          (-(delta M a (x 1) ^ 2)⁻¹)).comp
          ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            - (2 * M) • ((1 : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + 0))
        + (delta M a (x 1))⁻¹ •
          (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))) x := by
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv := hasFDerivAt_div (hasFDerivAt_sigma a (x := x))
    (hasFDerivAt_delta M a (x := x)) hDel
  have hfun : (fun y => kerrComponents M a y 1 1)
      = fun y => sigma a (y 1) (y 2) / delta M a (y 1) := by
    funext y
    simp [kerrComponents_rr]
  rw [hfun]
  exact hdiv

/-- `∂_r g_rr = (2r Δ - Σ (2r - 2M)) / Δ^2`. -/
theorem fderiv_kerrComponents_rr_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 1 1) x (Pi.single 1 1)
      = (2 * x 1 * delta M a (x 1)
        - sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) / (delta M a (x 1)) ^ 2 := by
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_rr M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hDel] <;> ring

/-- `∂_θ g_rr = (-2 a^2 sin θ cos θ) / Δ`, since `Δ` does not depend
on `θ`. -/
theorem fderiv_kerrComponents_rr_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 1 1) x (Pi.single 2 1)
      = (-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)) / delta M a (x 1) := by
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_rr M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hDel] <;> ring

/-- `∂_t g_rr = 0`. -/
theorem fderiv_kerrComponents_rr_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 1 1) x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_kerrComponents_rr M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ g_rr = 0`. -/
theorem fderiv_kerrComponents_rr_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 1 1) x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_kerrComponents_rr M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `g_tt = -(1 - 2Mr/Σ)`. The derivative CLM is
stated in the form the `.sub` / `.neg` combination produces. -/
theorem hasFDerivAt_kerrComponents_tt (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => kerrComponents M a y 0 0)
      (-(0 - ((2 * M * x 1) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-(sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
          + (sigma a (x 1) (x 2))⁻¹ •
            ((2 * M) • ((1 : ℝ) •
              (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hnum := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)
  have hdiv := hasFDerivAt_div hnum (hasFDerivAt_sigma a (x := x)) hSig
  have hsub := (hasFDerivAt_const (1 : ℝ) x).sub hdiv
  have hneg := hsub.neg
  have hfun : (fun y => kerrComponents M a y 0 0)
      = -((fun _ => (1 : ℝ)) - (fun y => 2 * M * y 1 / sigma a (y 1) (y 2))) := by
    funext y
    simp [kerrComponents_tt, Pi.neg_apply, Pi.sub_apply]
  rw [hfun]
  exact hneg

/-- `∂_r g_tt = 2M(Σ - 2r²)/Σ²`. -/
theorem fderiv_kerrComponents_tt_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 0) x (Pi.single 1 1)
      = (2 * M * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_tt M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ g_tt = 4Ma²r sin θ cos θ / Σ²`. -/
theorem fderiv_kerrComponents_tt_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 0) x (Pi.single 2 1)
      = (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_tt M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t g_tt = 0`. -/
theorem fderiv_kerrComponents_tt_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 0) x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_kerrComponents_tt M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ g_tt = 0`. -/
theorem fderiv_kerrComponents_tt_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 0) x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_kerrComponents_tt M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `g_tφ = -2Mar sin²θ / Σ`. The derivative CLM is
stated in the form the quotient-rule helper produces. -/
theorem hasFDerivAt_kerrComponents_tphi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => kerrComponents M a y 0 3)
      (((-2 * M * a * x 1) * (Real.sin ^ 2) (x 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-(sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
          + (sigma a (x 1) (x 2))⁻¹ •
            (((-2 * M * a * x 1) •
                ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
              + ((Real.sin ^ 2) (x 2)) • ((-2 * M * a) • ((1 : ℝ) •
                (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (-2 * M * a)
  have hB := hasFDerivAt_sin_sq_coord (x := x)
  have hnum := hA.mul hB
  have hdiv := hasFDerivAt_div hnum (hasFDerivAt_sigma a (x := x)) hSig
  have hfun : (fun y : Fin 4 → ℝ => kerrComponents M a y 0 3)
      = fun y : Fin 4 → ℝ => ((fun y : Fin 4 → ℝ => -2 * M * a * y 1) *
          (fun y : Fin 4 → ℝ => (Real.sin ^ 2) (y 2))) y
          / sigma a (y 1) (y 2) := by
    funext y
    simp [kerrComponents_tphi, Pi.mul_apply, Pi.pow_apply]
  rw [hfun]
  exact hdiv

/-- `∂_r g_tφ = -2Ma sin²θ (Σ - 2r²)/Σ²`. -/
theorem fderiv_kerrComponents_tphi_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 3) x (Pi.single 1 1)
      = (-2 * M * a * (Real.sin (x 2)) ^ 2
          * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_tphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ g_tφ = -4Mar sin θ cos θ (Σ + a² sin²θ)/Σ²`. -/
theorem fderiv_kerrComponents_tphi_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 3) x (Pi.single 2 1)
      = (-4 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2)
          * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_tphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t g_tφ = 0`. -/
theorem fderiv_kerrComponents_tphi_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 3) x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_kerrComponents_tphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ g_tφ = 0`. -/
theorem fderiv_kerrComponents_tphi_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 3) x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_kerrComponents_tphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `g_φφ = (r² + a² + 2Ma²r sin²θ/Σ) sin²θ`. The
derivative CLM is stated in the form the `.add` / `.mul` / quotient-rule
combination produces. -/
theorem hasFDerivAt_kerrComponents_phiphi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => kerrComponents M a y 3 3)
      ((((x 1) ^ 2 + a ^ 2) +
          (2 * M * a ^ 2 * x 1 * (Real.sin ^ 2) (x 2))
            / sigma a (x 1) (x 2)) •
          ((2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        + (Real.sin ^ 2) (x 2) •
          ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0)
            + (((2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2)) •
                ((ContinuousLinearMap.toSpanSingleton ℝ
                    (-(sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
                  (((2 * x 1) •
                    (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
                + (sigma a (x 1) (x 2))⁻¹ •
                  (((2 * M * a ^ 2 * x 1) •
                      ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                    + ((Real.sin ^ 2) (x 2)) • ((2 * M * a ^ 2) • ((1 : ℝ) •
                      (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))) x := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hR2 := (hasFDerivAt_sq_coord (m := 1) (x := x)).add
    (hasFDerivAt_const (a ^ 2) x)
  have hC := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)
  have hnum2 := hC.mul (hasFDerivAt_sin_sq_coord (x := x))
  have hterm := hasFDerivAt_div hnum2 (hasFDerivAt_sigma a (x := x)) hSig
  have hB := hR2.add hterm
  have hphi := hB.mul (hasFDerivAt_sin_sq_coord (x := x))
  have hfun : (fun y : Fin 4 → ℝ => kerrComponents M a y 3 3)
      = fun y : Fin 4 → ℝ => ((y 1) ^ 2 + a ^ 2 +
          2 * M * a ^ 2 * y 1 * (Real.sin (y 2)) ^ 2 / sigma a (y 1) (y 2)) *
        (Real.sin (y 2)) ^ 2 := by
    funext y
    simp only [kerrComponents_phiphi]
  rw [hfun]
  exact hphi

/-- `∂_r g_φφ = 2r sin²θ + 2Ma² sin⁴θ (Σ - 2r²)/Σ²`. -/
theorem fderiv_kerrComponents_phiphi_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 3) x (Pi.single 1 1)
      = 2 * x 1 * (Real.sin (x 2)) ^ 2
        + (2 * M * a ^ 2 * (Real.sin (x 2)) ^ 4
          * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_phiphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ g_φφ = 4Ma²r sin θ cos θ (Σ + a² sin²θ) sin²θ/Σ²
+ 2 sin θ cos θ (r² + a² + 2Ma²r sin²θ/Σ)`. -/
theorem fderiv_kerrComponents_phiphi_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 3) x (Pi.single 2 1)
      = (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2)
          * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
          * (Real.sin (x 2)) ^ 2) / (sigma a (x 1) (x 2)) ^ 2
        + 2 * Real.sin (x 2) * Real.cos (x 2)
          * ((x 1) ^ 2 + a ^ 2
            + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2
              / sigma a (x 1) (x 2)) := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_phiphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t g_φφ = 0`. -/
theorem fderiv_kerrComponents_phiphi_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 3) x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_kerrComponents_phiphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ g_φφ = 0`. -/
theorem fderiv_kerrComponents_phiphi_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 3) x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_kerrComponents_phiphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_t g_θθ = 0`. -/
theorem fderiv_kerrComponents_theta_t (M a : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (fun y => kerrComponents M a y 2 2) x (Pi.single 0 1) = 0 := by
  have hfun : (fun y => kerrComponents M a y 2 2)
      = (fun y => (y 1) ^ 2) + (fun z => a ^ 2 * (Real.cos ^ 2) (z 2)) := by
    funext y
    simp only [kerrComponents_theta, sigma, Pi.add_apply, Pi.pow_apply]
  rw [hfun]
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => (y 1) ^ 2)
      ((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using (hasDerivAt_pow 2 (x 1))
    exact hasFDerivAt_comp_proj_closed2 hsq
  have h2 := hasFDerivAt_comp_proj_closed2
    (((Real.hasDerivAt_cos (x 2)).pow 2).const_mul (a ^ 2))
  rw [(h1.add h2).fderiv]
  simp

/-- `∂_φ g_θθ = 0`. -/
theorem fderiv_kerrComponents_theta_phi (M a : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (fun y => kerrComponents M a y 2 2) x (Pi.single 3 1) = 0 := by
  have hfun : (fun y => kerrComponents M a y 2 2)
      = (fun y => (y 1) ^ 2) + (fun z => a ^ 2 * (Real.cos ^ 2) (z 2)) := by
    funext y
    simp only [kerrComponents_theta, sigma, Pi.add_apply, Pi.pow_apply]
  rw [hfun]
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => (y 1) ^ 2)
      ((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using (hasDerivAt_pow 2 (x 1))
    exact hasFDerivAt_comp_proj_closed2 hsq
  have h2 := hasFDerivAt_comp_proj_closed2
    (((Real.hasDerivAt_cos (x 2)).pow 2).const_mul (a ^ 2))
  rw [(h1.add h2).fderiv]
  simp

/-- `∂_r g_φt = ∂_r g_tφ`, by symmetry of the components. -/
theorem fderiv_kerrComponents_phit_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 0) x (Pi.single 1 1)
      = (-2 * M * a * (Real.sin (x 2)) ^ 2
          * (sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have h : (fun y => kerrComponents M a y 3 0)
      = (fun y => kerrComponents M a y 0 3) := by
    funext y
    exact kerrComponents_symm M a y 3 0
  rw [h]
  exact fderiv_kerrComponents_tphi_r M a hM ha hx

/-- `∂_θ g_φt = ∂_θ g_tφ`, by symmetry of the components. -/
theorem fderiv_kerrComponents_phit_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 0) x (Pi.single 2 1)
      = (-4 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2)
          * (sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (sigma a (x 1) (x 2)) ^ 2 := by
  have h : (fun y => kerrComponents M a y 3 0)
      = (fun y => kerrComponents M a y 0 3) := by
    funext y
    exact kerrComponents_symm M a y 3 0
  rw [h]
  exact fderiv_kerrComponents_tphi_theta M a hM ha hx

/-- `∂_t g_φt = 0`, by symmetry of the components. -/
theorem fderiv_kerrComponents_phit_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 0) x (Pi.single 0 1) = 0 := by
  have h : (fun y => kerrComponents M a y 3 0)
      = (fun y => kerrComponents M a y 0 3) := by
    funext y
    exact kerrComponents_symm M a y 3 0
  rw [h]
  exact fderiv_kerrComponents_tphi_t M a hM ha hx

/-- `∂_φ g_φt = 0`, by symmetry of the components. -/
theorem fderiv_kerrComponents_phit_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 0) x (Pi.single 3 1) = 0 := by
  have h : (fun y => kerrComponents M a y 3 0)
      = (fun y => kerrComponents M a y 0 3) := by
    funext y
    exact kerrComponents_symm M a y 3 0
  rw [h]
  exact fderiv_kerrComponents_tphi_phi M a hM ha hx

/-- A Kerr component vanishes off the supported index patterns. -/
theorem kerrComponents_eq_zero_of_ne {M a : ℝ} {x : Fin 4 → ℝ} {i j : Fin 4}
    (h : ¬((i = 0 ∧ j = 0) ∨ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) ∨
      (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3))) :
    kerrComponents M a x i j = 0 := by
  unfold kerrComponents
  split_ifs with h1 h2 h3 h4 h5
  · exact absurd (Or.inl h1) h
  · exact absurd (Or.inr (Or.inl h2)) h
  · exact absurd (Or.inr (Or.inr (Or.inl h3))) h
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h4)))) h
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr h5)))) h
  · rfl

/-- The derivative of a vanishing Kerr component is zero. -/
theorem fderiv_kerrComponents_eq_zero (M a : ℝ) {x : Fin 4 → ℝ} {i j : Fin 4}
    (k : Fin 4)
    (h : ¬((i = 0 ∧ j = 0) ∨ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) ∨
      (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3))) :
    fderiv ℝ (fun y => kerrComponents M a y i j) x (Pi.single k 1) = 0 := by
  have hfun : (fun y => kerrComponents M a y i j)
      = Function.const (Fin 4 → ℝ) 0 := by
    funext y
    exact kerrComponents_eq_zero_of_ne h
  rw [hfun, fderiv_const]
  simp

end KerrMetric
