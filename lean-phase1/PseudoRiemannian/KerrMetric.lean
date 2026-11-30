/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Kerr metric in Boyer-Lindquist coordinates, on a regular chart

What is proved here: the Kerr metric components in Boyer-Lindquist coordinates
on the exterior chart `r > r+`, using the project's own
`riemannComponents` / `ricciComponents` interface from
`PseudoRiemannian.LeviCivita` (the symbols are defined, see below):
- `Delta` / `Sigma` restated (definitions only; the eight Delta/Sigma theorems
  of `~/workspace/kerr-stability-lean/KerrStability.lean`, proved 25 Nov 2026
  — `delta_factor`, `discriminant_pos`, `delta_at_add_sqrt`,
  `delta_at_sub_sqrt`, `horizon_roots`, `sigma_pos`, `sigma_pos_at_horizon`,
  `delta_div_sigma_at_horizon` — are cited, not re-proved as standalone
  theorems; the short algebra they use is inlined as `have`s where a chart
  fact needs it),
- `delta_pos_of_chart`: `Δ > 0` for `r > r+` under `0 < M`, `|a| < M`,
- `sigma_pos_of_chart`: `Σ > 0` on the chart, hence `Δ ≠ 0`, `Σ ≠ 0`,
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

Novelty tier: Tier 2, incremental API. This is new formalisation, not a
research result.

Environment note: the Mathlib v4.36.0 build in this project's `.lake` was
only partly present (4483 of 8712 oleans; the `lake exe cache get` download
was interrupted). `Real.sin` and `Real.cos` are defined in
`Mathlib.Analysis.Complex.Trigonometric`, whose transitive closure is
complete here, and `Real.hasDerivAt_sin` / `Real.hasDerivAt_cos` are in
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv`, whose closure was
completed by a sibling track's `lake build` during this run, so the
components below are stated in the standard form with `Real.sin` /
`Real.cos`. Two things remain in the still-missing
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` olean (first missing
module there: `Mathlib.Algebra.Field.NegOnePow`): the definition of
`Real.pi` itself, and `Real.sin_pos_of_pos_of_lt_pi`. So the chart's
`θ`-condition is stated in its operative form `Real.sin (x 2) ≠ 0` rather
than `0 < θ < π`; the standard geometric form implies it by that lemma
once the Basic olean is present. `Real.sqrt` is defined in
`Mathlib.Analysis.Real.Sqrt`, whose closure is complete here.

What is NOT proved here: `Ric = 0` for Kerr (the Ricci-flat check, see
below), and anything about Kerr stability, horizons as such, or the
Einstein equations. The symbols are DEFINED by the Koszul formula from
the metric components and the inverse components; metric-compatibility
at chart points IS proved below (`kerrChristoffel_metricCompatible`),
from the full inverse identity and the Koszul formula alone, with no
component-derivative computation. The `fderiv` lemma
`hasFDerivAt_comp_proj_closed2` and the first component-derivative
formulas (`fderiv_kerrComponents_theta_r`,
`fderiv_kerrComponents_theta_theta`) are proved as the start of the
Ricci computation, which is still open.

The Ricci-flat attempt: `ricciComponents 4 (kerrChristoffel M a) x j l = 0`
did NOT land in this run. Its first step needs the `fderiv`
(partial-derivative) formulas for the metric components; the attempt and
the first missing lemma are recorded in the generator log
`~/workspace/handover-mathlib-geometry-2026-11-26/generator-log-kerr-metric.md`.
No statement was weakened to make anything pass: there is no `Ric = 0`
theorem in this file, no evaluation at a single point with symbols set to
zero, and no dropped `ΓΓ` terms.

Lean 4.36.0, Mathlib v4.36.0.

Chart and conventions: coordinates `x 0 = t`, `x 1 = r`, `x 2 = θ`,
`x 3 = φ`; signature `(-, +, +, +)`, coordinate `0` timelike, as in
`PseudoRiemannian.Metric` (Lorentzian `(3, 1)`). The chart is
`IsKerrChartPoint M a x`: `r > r+` (so `Δ > 0`) and `sin θ ≠ 0` (the
standard form is `0 < θ < π`, see the environment note). `Σ > 0` is
automatic for `r ≠ 0`; the ring singularity `Σ = 0` occurs only at
`r = 0`, `θ = π / 2`, excluded by `r > r+ > 0`.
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

open Module Finset
open scoped BigOperators

namespace KerrMetric

/-- The Kerr `Δ` function: `Δ M a r = r^2 - 2*M*r + a^2`.
Restated from `Kerr.Delta` in `KerrStability.lean` (25 Nov 2026). -/
noncomputable def Delta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The Kerr `Σ` function: `Σ a r θ = r^2 + a^2 * (cos θ)^2`.
Restated from `Kerr.Sigma` in `KerrStability.lean` (25 Nov 2026). -/
noncomputable def Sigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2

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
    0 < Delta M a (x 1) := by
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
  have hfactor : Delta M a (x 1) = (x 1 - M) ^ 2 - (M ^ 2 - a ^ 2) := by
    unfold Delta; ring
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
    Delta M a (x 1) ≠ 0 :=
  ne_of_gt (delta_pos_of_chart hM ha hx)

/-- `Σ > 0` on the chart. -/
theorem sigma_pos_of_chart {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    0 < Sigma a (x 1) (x 2) := by
  have hr : x 1 ≠ 0 := by
    have hp : 0 < rPlus M a := rPlus_pos hM ha
    exact ne_of_gt (by linarith [hx.1])
  unfold Sigma
  have h1 : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hr
  have h2 : 0 ≤ a ^ 2 * (Real.cos (x 2)) ^ 2 :=
    mul_nonneg (sq_nonneg a) (sq_nonneg _)
  linarith

/-- `Σ ≠ 0` on the chart. -/
theorem sigma_ne_zero_of_chart {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    Sigma a (x 1) (x 2) ≠ 0 :=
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
      -(1 - 2 * M * x 1 / Sigma a (x 1) (x 2))
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then
      -2 * M * a * x 1 * (Real.sin (x 2)) ^ 2 / Sigma a (x 1) (x 2)
    else if i = 1 ∧ j = 1 then
      Sigma a (x 1) (x 2) / Delta M a (x 1)
    else if i = 2 ∧ j = 2 then
      Sigma a (x 1) (x 2)
    else if i = 3 ∧ j = 3 then
      ((x 1) ^ 2 + a ^ 2 +
        2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 / Sigma a (x 1) (x 2)) *
        (Real.sin (x 2)) ^ 2
    else 0

theorem kerrComponents_tt (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 0 0 =
      -(1 - 2 * M * x 1 / Sigma a (x 1) (x 2)) := by
  simp [kerrComponents]

theorem kerrComponents_tphi (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 0 3 =
      -2 * M * a * x 1 * (Real.sin (x 2)) ^ 2 / Sigma a (x 1) (x 2) := by
  simp [kerrComponents]

theorem kerrComponents_phit (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 3 0 =
      -2 * M * a * x 1 * (Real.sin (x 2)) ^ 2 / Sigma a (x 1) (x 2) := by
  simp [kerrComponents]

theorem kerrComponents_rr (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 1 1 = Sigma a (x 1) (x 2) / Delta M a (x 1) := by
  simp [kerrComponents]

theorem kerrComponents_theta (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 2 2 = Sigma a (x 1) (x 2) := by
  simp [kerrComponents]

theorem kerrComponents_phiphi (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrComponents M a x 3 3 =
      ((x 1) ^ 2 + a ^ 2 +
        2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 / Sigma a (x 1) (x 2)) *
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
      -(((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Delta M a (x 1) *
        (Real.sin (x 2)) ^ 2) / (Sigma a (x 1) (x 2) * Delta M a (x 1))
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then
      -2 * M * a * x 1 / (Sigma a (x 1) (x 2) * Delta M a (x 1))
    else if i = 1 ∧ j = 1 then
      Delta M a (x 1) / Sigma a (x 1) (x 2)
    else if i = 2 ∧ j = 2 then
      1 / Sigma a (x 1) (x 2)
    else if i = 3 ∧ j = 3 then
      (Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) /
        (Sigma a (x 1) (x 2) * Delta M a (x 1) * (Real.sin (x 2)) ^ 2)
    else 0

theorem kerrInverseComponents_rr (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 1 1 =
      Delta M a (x 1) / Sigma a (x 1) (x 2) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_theta (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 2 2 = 1 / Sigma a (x 1) (x 2) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_tt (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 0 0 =
      -(((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Delta M a (x 1) *
        (Real.sin (x 2)) ^ 2) / (Sigma a (x 1) (x 2) * Delta M a (x 1)) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_tphi (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 0 3 =
      -2 * M * a * x 1 / (Sigma a (x 1) (x 2) * Delta M a (x 1)) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_phit (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 3 0 =
      -2 * M * a * x 1 / (Sigma a (x 1) (x 2) * Delta M a (x 1)) := by
  simp [kerrInverseComponents]

theorem kerrInverseComponents_phiphi (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrInverseComponents M a x 3 3 =
      (Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) /
        (Sigma a (x 1) (x 2) * Delta M a (x 1) * (Real.sin (x 2)) ^ 2) := by
  simp [kerrInverseComponents]

/-- The inverse components are symmetric: `g^ij = g^ji`. -/
theorem kerrInverseComponents_symm (M a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    kerrInverseComponents M a x i j = kerrInverseComponents M a x j i := by
  fin_cases i <;> fin_cases j <;> simp [kerrInverseComponents]

/-- Diagonal `rr` inverse check on the chart: `g_rr * g^rr = 1`. -/
theorem kerrComponents_mul_inverse_rr {M a : ℝ} (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    kerrComponents M a x 1 1 * kerrInverseComponents M a x 1 1 = 1 := by
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [kerrComponents_rr, kerrInverseComponents_rr, div_mul_div_comm,
    mul_comm (Sigma a (x 1) (x 2)) (Delta M a (x 1))]
  exact div_self (mul_ne_zero hDel hSig)

/-- Diagonal `θθ` inverse check on the chart: `g_θθ * g^θθ = 1`. -/
theorem kerrComponents_mul_inverse_theta {M a : ℝ} (hM : 0 < M)
    (ha : |a| < M) {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    kerrComponents M a x 2 2 * kerrInverseComponents M a x 2 2 = 1 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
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
      = -Delta M a (x 1) * (Real.sin (x 2)) ^ 2 := by
  rw [kerrComponents_tt, kerrComponents_phiphi, kerrComponents_tphi]
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hcos : (Real.cos (x 2)) ^ 2 = 1 - (Real.sin (x 2)) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (x 2)
    linarith
  have hSigEq : Sigma a (x 1) (x 2)
      = (x 1) ^ 2 + a ^ 2 * (1 - (Real.sin (x 2)) ^ 2) := by
    unfold Sigma; rw [hcos]
  have hDelEq : Delta M a (x 1) = (x 1) ^ 2 - 2 * M * (x 1) + a ^ 2 := by
    unfold Delta; ring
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
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hcos : (Real.cos (x 2)) ^ 2 = 1 - (Real.sin (x 2)) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (x 2)
    linarith
  have hSigEq : Sigma a (x 1) (x 2)
      = (x 1) ^ 2 + a ^ 2 * (1 - (Real.sin (x 2)) ^ 2) := by
    unfold Sigma; rw [hcos]
  have hDelEq : Delta M a (x 1) = (x 1) ^ 2 - 2 * M * (x 1) + a ^ 2 := by
    unfold Delta; ring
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
        rw [if_neg hb, zero_mul]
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
    simp only [kerrComponents_theta, Sigma, Pi.add_apply, Pi.pow_apply]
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
    simp only [kerrComponents_theta, Sigma, Pi.add_apply, Pi.pow_apply]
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
    HasFDerivAt (fun y : Fin 4 → ℝ => Sigma a (y 1) (y 2))
      (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x := by
  have h1 := hasFDerivAt_sq_coord (m := 1) (x := x)
  have h2 := (hasFDerivAt_cos_sq_coord (x := x)).const_mul (a ^ 2)
  have hfun : (fun y : Fin 4 → ℝ => Sigma a (y 1) (y 2))
      = (fun y => (y 1) ^ 2) + (fun y => a ^ 2 * (Real.cos ^ 2) (y 2)) := by
    funext y
    simp only [Sigma, Pi.add_apply, Pi.pow_apply]
  rw [hfun]
  exact h1.add h2

/-- `HasFDerivAt` for `Δ` as a function of the point. The derivative CLM
is stated in the form the `.sub` / `.add` combination produces. -/
theorem hasFDerivAt_delta (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => Delta M a (y 1))
      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        - (2 * M) • ((1 : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        + 0) x := by
  have h1 := hasFDerivAt_sq_coord (m := 1) (x := x)
  have h2 := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)
  have h3 : HasFDerivAt (fun _ : Fin 4 → ℝ => a ^ 2)
      (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const (a ^ 2) x
  have hfun : (fun y : Fin 4 → ℝ => Delta M a (y 1))
      = ((fun y => (y 1) ^ 2) - (fun y => 2 * M * y 1)) + (fun _ => a ^ 2) := by
    funext y
    simp only [Delta, Pi.sub_apply, Pi.add_apply]
  rw [hfun]
  exact (h1.sub h2).add h3

/-- `HasFDerivAt` for `g_rr = Σ / Δ`. The derivative CLM is stated in
the form the quotient-rule helper produces. -/
theorem hasFDerivAt_kerrComponents_rr (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => kerrComponents M a y 1 1)
      (Sigma a (x 1) (x 2) • ((ContinuousLinearMap.toSpanSingleton ℝ
          (-(Delta M a (x 1) ^ 2)⁻¹)).comp
          ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            - (2 * M) • ((1 : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + 0))
        + (Delta M a (x 1))⁻¹ •
          (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))) x := by
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv := hasFDerivAt_div (hasFDerivAt_sigma a (x := x))
    (hasFDerivAt_delta M a (x := x)) hDel
  have hfun : (fun y => kerrComponents M a y 1 1)
      = fun y => Sigma a (y 1) (y 2) / Delta M a (y 1) := by
    funext y
    simp [kerrComponents_rr]
  rw [hfun]
  exact hdiv

/-- `∂_r g_rr = (2r Δ - Σ (2r - 2M)) / Δ^2`. -/
theorem fderiv_kerrComponents_rr_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 1 1) x (Pi.single 1 1)
      = (2 * x 1 * Delta M a (x 1)
        - Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) / (Delta M a (x 1)) ^ 2 := by
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_rr M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hDel] <;> ring

/-- `∂_θ g_rr = (-2 a^2 sin θ cos θ) / Δ`, since `Δ` does not depend
on `θ`. -/
theorem fderiv_kerrComponents_rr_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 1 1) x (Pi.single 2 1)
      = (-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)) / Delta M a (x 1) := by
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
              (-(Sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
          + (Sigma a (x 1) (x 2))⁻¹ •
            ((2 * M) • ((1 : ℝ) •
              (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hnum := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)
  have hdiv := hasFDerivAt_div hnum (hasFDerivAt_sigma a (x := x)) hSig
  have hsub := (hasFDerivAt_const (1 : ℝ) x).sub hdiv
  have hneg := hsub.neg
  have hfun : (fun y => kerrComponents M a y 0 0)
      = -((fun _ => (1 : ℝ)) - (fun y => 2 * M * y 1 / Sigma a (y 1) (y 2))) := by
    funext y
    simp [kerrComponents_tt, Pi.neg_apply, Pi.sub_apply]
  rw [hfun]
  exact hneg

/-- `∂_r g_tt = 2M(Σ - 2r²)/Σ²`. -/
theorem fderiv_kerrComponents_tt_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 0) x (Pi.single 1 1)
      = (2 * M * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_tt M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ g_tt = 4Ma²r sin θ cos θ / Σ²`. -/
theorem fderiv_kerrComponents_tt_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 0) x (Pi.single 2 1)
      = (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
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
              (-(Sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
          + (Sigma a (x 1) (x 2))⁻¹ •
            (((-2 * M * a * x 1) •
                ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
              + ((Real.sin ^ 2) (x 2)) • ((-2 * M * a) • ((1 : ℝ) •
                (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (-2 * M * a)
  have hB := hasFDerivAt_sin_sq_coord (x := x)
  have hnum := hA.mul hB
  have hdiv := hasFDerivAt_div hnum (hasFDerivAt_sigma a (x := x)) hSig
  have hfun : (fun y : Fin 4 → ℝ => kerrComponents M a y 0 3)
      = fun y : Fin 4 → ℝ => ((fun y : Fin 4 → ℝ => -2 * M * a * y 1) *
          (fun y : Fin 4 → ℝ => (Real.sin ^ 2) (y 2))) y
          / Sigma a (y 1) (y 2) := by
    funext y
    simp [kerrComponents_tphi, Pi.mul_apply, Pi.pow_apply]
  rw [hfun]
  exact hdiv

/-- `∂_r g_tφ = -2Ma sin²θ (Σ - 2r²)/Σ²`. -/
theorem fderiv_kerrComponents_tphi_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 3) x (Pi.single 1 1)
      = (-2 * M * a * (Real.sin (x 2)) ^ 2
          * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_tphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ g_tφ = -4Mar sin θ cos θ (Σ + a² sin²θ)/Σ²`. -/
theorem fderiv_kerrComponents_tphi_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 0 3) x (Pi.single 2 1)
      = (-4 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2)
          * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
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
            / Sigma a (x 1) (x 2)) •
          ((2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        + (Real.sin ^ 2) (x 2) •
          ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0)
            + (((2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2)) •
                ((ContinuousLinearMap.toSpanSingleton ℝ
                    (-(Sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
                  (((2 * x 1) •
                    (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
                + (Sigma a (x 1) (x 2))⁻¹ •
                  (((2 * M * a ^ 2 * x 1) •
                      ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                    + ((Real.sin ^ 2) (x 2)) • ((2 * M * a ^ 2) • ((1 : ℝ) •
                      (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hR2 := (hasFDerivAt_sq_coord (m := 1) (x := x)).add
    (hasFDerivAt_const (a ^ 2) x)
  have hC := (hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)
  have hnum2 := hC.mul (hasFDerivAt_sin_sq_coord (x := x))
  have hterm := hasFDerivAt_div hnum2 (hasFDerivAt_sigma a (x := x)) hSig
  have hB := hR2.add hterm
  have hphi := hB.mul (hasFDerivAt_sin_sq_coord (x := x))
  have hfun : (fun y : Fin 4 → ℝ => kerrComponents M a y 3 3)
      = fun y : Fin 4 → ℝ => ((y 1) ^ 2 + a ^ 2 +
          2 * M * a ^ 2 * y 1 * (Real.sin (y 2)) ^ 2 / Sigma a (y 1) (y 2)) *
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
          * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrComponents_phiphi M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ g_φφ = 4Ma²r sin θ cos θ (Σ + a² sin²θ) sin²θ/Σ²
+ 2 sin θ cos θ (r² + a² + 2Ma²r sin²θ/Σ)`. -/
theorem fderiv_kerrComponents_phiphi_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrComponents M a y 3 3) x (Pi.single 2 1)
      = (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2)
          * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
          * (Real.sin (x 2)) ^ 2) / (Sigma a (x 1) (x 2)) ^ 2
        + 2 * Real.sin (x 2) * Real.cos (x 2)
          * ((x 1) ^ 2 + a ^ 2
            + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2
              / Sigma a (x 1) (x 2)) := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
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
    simp only [kerrComponents_theta, Sigma, Pi.add_apply, Pi.pow_apply]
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
    simp only [kerrComponents_theta, Sigma, Pi.add_apply, Pi.pow_apply]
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
          * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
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
          * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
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

/-- A Kerr component vanishes off the five nonzero index patterns. -/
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

/-- Closed-form first derivatives `∂_k g_ij` of the Kerr components at the
point `x`, as a single function of the three indices. The values are the
ones proved in the directional lemmas; off the five nonzero index patterns
the derivative is zero. -/
noncomputable def kerrDeriv (M a : ℝ) (x : Fin 4 → ℝ) (k i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then
    if k = 1 then (2 * M * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2
    else if k = 2 then (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2))
        / (Sigma a (x 1) (x 2)) ^ 2
    else 0
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then
    if k = 1 then (-2 * M * a * (Real.sin (x 2)) ^ 2
        * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) / (Sigma a (x 1) (x 2)) ^ 2
    else if k = 2 then (-4 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2)
        * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2
    else 0
  else if i = 1 ∧ j = 1 then
    if k = 1 then (2 * x 1 * Delta M a (x 1)
        - Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) / (Delta M a (x 1)) ^ 2
    else if k = 2 then (-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
        / Delta M a (x 1)
    else 0
  else if i = 2 ∧ j = 2 then
    if k = 1 then 2 * x 1
    else if k = 2 then -2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
    else 0
  else if i = 3 ∧ j = 3 then
    if k = 1 then 2 * x 1 * (Real.sin (x 2)) ^ 2
        + (2 * M * a ^ 2 * (Real.sin (x 2)) ^ 4
          * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 2
    else if k = 2 then (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2)
          * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
          * (Real.sin (x 2)) ^ 2) / (Sigma a (x 1) (x 2)) ^ 2
        + 2 * Real.sin (x 2) * Real.cos (x 2)
          * ((x 1) ^ 2 + a ^ 2
            + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2
              / Sigma a (x 1) (x 2))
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

/-- An inverse Kerr component vanishes off the five nonzero index patterns. -/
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
        M * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) *
          (-(((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Delta M a (x 1) *
              (Real.sin (x 2)) ^ 2)
            + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2) /
          ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
      else if (k = 0 ∧ j = 2) ∨ (k = 2 ∧ j = 0) then
        2 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) *
          (-(((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Delta M a (x 1) *
              (Real.sin (x 2)) ^ 2)
            + 2 * M * x 1 * (Sigma a (x 1) (x 2) +
              a ^ 2 * (Real.sin (x 2)) ^ 2)) /
          ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
      else if (k = 1 ∧ j = 3) ∨ (k = 3 ∧ j = 1) then
        M * a * (Real.sin (x 2)) ^ 2 *
          ((((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Delta M a (x 1) *
              (Real.sin (x 2)) ^ 2) *
            (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            - 2 * x 1 * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2 *
                (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))) /
          ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
      else if (k = 2 ∧ j = 3) ∨ (k = 3 ∧ j = 2) then
        2 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2) *
          ((((x 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Delta M a (x 1) *
              (Real.sin (x 2)) ^ 2) *
            (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
            - (2 * M * a ^ 2 * x 1 * (Sigma a (x 1) (x 2) +
                a ^ 2 * (Real.sin (x 2)) ^ 2) * (Real.sin (x 2)) ^ 2
              + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2)) ^ 2
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 *
                Sigma a (x 1) (x 2))) /
          ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
      else 0
    else if i = 3 then
      if (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) then
        -M * a * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) *
          (2 * M * x 1 + Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) /
          ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
      else if (k = 0 ∧ j = 2) ∨ (k = 2 ∧ j = 0) then
        -2 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2) *
          (2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2
            + (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) *
              (Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)) /
          ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1) * (Real.sin (x 2)) ^ 2)
      else if (k = 1 ∧ j = 3) ∨ (k = 3 ∧ j = 1) then
        ((Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) *
          (x 1 * (Sigma a (x 1) (x 2)) ^ 2
            + M * a ^ 2 * (Real.sin (x 2)) ^ 2 *
              (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + 2 * M ^ 2 * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 *
            (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
          ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
      else if (k = 2 ∧ j = 3) ∨ (k = 3 ∧ j = 2) then
        Real.sin (x 2) * Real.cos (x 2) *
          (4 * M ^ 2 * a ^ 2 * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 *
            (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
            + (Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2) *
              (2 * M * a ^ 2 * x 1 * (Sigma a (x 1) (x 2) +
                  a ^ 2 * (Real.sin (x 2)) ^ 2) * (Real.sin (x 2)) ^ 2
                + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2)) ^ 2
                + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 *
                  Sigma a (x 1) (x 2))) /
          ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1) * (Real.sin (x 2)) ^ 2)
      else 0
    else if i = 1 then
      if k = 0 ∧ j = 0 then
        -M * Delta M a (x 1) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) /
          (Sigma a (x 1) (x 2)) ^ 3
      else if (k = 0 ∧ j = 3) ∨ (k = 3 ∧ j = 0) then
        M * a * Delta M a (x 1) * (Real.sin (x 2)) ^ 2 *
          (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) / (Sigma a (x 1) (x 2)) ^ 3
      else if k = 1 ∧ j = 1 then
        (2 * x 1 * Delta M a (x 1)
          - Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) /
          (2 * Sigma a (x 1) (x 2) * Delta M a (x 1))
      else if (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1) then
        -a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / Sigma a (x 1) (x 2)
      else if k = 2 ∧ j = 2 then
        -x 1 * Delta M a (x 1) / Sigma a (x 1) (x 2)
      else if k = 3 ∧ j = 3 then
        -Delta M a (x 1) * (Real.sin (x 2)) ^ 2 *
          (x 1 * (Sigma a (x 1) (x 2)) ^ 2
            + M * a ^ 2 * (Real.sin (x 2)) ^ 2 *
              (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
          (Sigma a (x 1) (x 2)) ^ 3
      else 0
    else if i = 2 then
      if k = 0 ∧ j = 0 then
        -2 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) /
          (Sigma a (x 1) (x 2)) ^ 3
      else if (k = 0 ∧ j = 3) ∨ (k = 3 ∧ j = 0) then
        2 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2) *
          (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) /
          (Sigma a (x 1) (x 2)) ^ 3
      else if k = 1 ∧ j = 1 then
        a ^ 2 * Real.sin (x 2) * Real.cos (x 2) /
          (Sigma a (x 1) (x 2) * Delta M a (x 1))
      else if (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1) then
        x 1 / Sigma a (x 1) (x 2)
      else if k = 2 ∧ j = 2 then
        -a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / Sigma a (x 1) (x 2)
      else if k = 3 ∧ j = 3 then
        -Real.sin (x 2) * Real.cos (x 2) *
          (2 * M * a ^ 2 * x 1 * (Sigma a (x 1) (x 2) +
              a ^ 2 * (Real.sin (x 2)) ^ 2) * (Real.sin (x 2)) ^ 2
            + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2)) ^ 2
            + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2 *
              Sigma a (x 1) (x 2)) /
          (Sigma a (x 1) (x 2)) ^ 3
      else 0
    else 0

/-- The closed-form symbols equal the Koszul symbols at every chart point.
One case per index triple; each case is the Koszul sum expanded with the
closed-form derivatives and inverse components, then closed by clearing
denominators and `ring`. -/
theorem kerrChristoffelClosed_eq (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) (i k j : Fin 4) :
    kerrChristoffelClosed M a x i k j = kerrChristoffel M a x i k j := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
          (-(Sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
        (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
          + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
        + (Sigma a (x 1) (x 2))⁻¹ •
          ((1 : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv := hasFDerivAt_div (hasFDerivAt_coord (m := 1) (x := x))
    (hasFDerivAt_sigma a (x := x)) hSig
  have hfun : (fun y => kerrChristoffelClosed M a y 2 1 2)
      = fun y => y 1 / Sigma a (y 1) (y 2) := by
    funext y
    simp [kerrChristoffelClosed]
  rw [hfun]
  exact hdiv

/-- `∂_r Γ^2_{12} = (Σ - 2r²)/Σ²`. -/
theorem fderiv_kerrChristoffelClosed_212_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrChristoffelClosed M a y 2 1 2) x (Pi.single 1 1)
      = (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_kerrChristoffelClosed_212 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^2_{12} = 2a²r sin θ cos θ/Σ²`. -/
theorem fderiv_kerrChristoffelClosed_212_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => kerrChristoffelClosed M a y 2 1 2) x (Pi.single 2 1)
      = (2 * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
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
    HasFDerivAt (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / Sigma a (y 1) (y 2))
      ((-a ^ 2 * (Real.sin (x 2) * Real.cos (x 2))) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-(Sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
        + (Sigma a (x 1) (x 2))⁻¹ •
          ((-a ^ 2) •
            (Real.sin (x 2) •
              ((-Real.sin (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + Real.cos (x 2) •
                (Real.cos (x 2) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  exact hasFDerivAt_div ((hasFDerivAt_sin_cos_coord (x := x)).const_mul (-a ^ 2))
    (hasFDerivAt_sigma a (x := x)) hSig

/-- `HasFDerivAt` for `a² sin θ cos θ / (ΣΔ)`. -/
theorem hasFDerivAt_a2sc_div_sigmaDelta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (Sigma a (y 1) (y 2) * Delta M a (y 1)))
      ((a ^ 2 * (Real.sin (x 2) * Real.cos (x 2))) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((Sigma a (x 1) (x 2) * Delta M a (x 1)) ^ 2)⁻¹)).comp
            (Sigma a (x 1) (x 2) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
              + Delta M a (x 1) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (Sigma a (x 1) (x 2) * Delta M a (x 1))⁻¹ •
          ((a ^ 2) •
            (Real.sin (x 2) •
              ((-Real.sin (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + Real.cos (x 2) •
                (Real.cos (x 2) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  exact hasFDerivAt_div ((hasFDerivAt_sin_cos_coord (x := x)).const_mul (a ^ 2))
    ((hasFDerivAt_sigma a (x := x)).mul (hasFDerivAt_delta M a (x := x)))
    (mul_ne_zero hSig hDel)

/-- `HasFDerivAt` for `(2rΔ - Σ(2r-2M)) / (2ΣΔ)`. -/
theorem hasFDerivAt_111 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => (2 * y 1 * Delta M a (y 1)
        - Sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (Sigma a (y 1) (y 2) * Delta M a (y 1))))
      ((2 * x 1 * Delta M a (x 1)
          - Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((2 * (Sigma a (x 1) (x 2) * Delta M a (x 1))) ^ 2)⁻¹)).comp
            ((2:ℝ) •
              (Sigma a (x 1) (x 2) •
                ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
                + Delta M a (x 1) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))
        + (2 * (Sigma a (x 1) (x 2) * Delta M a (x 1)))⁻¹ •
          ((((2 * x 1) •
                ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
              + Delta M a (x 1) •
                ((2:ℝ) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
            - (Sigma a (x 1) (x 2) •
                (((2:ℝ) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) - 0)
              + (2 * x 1 - 2 * M) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    HasFDerivAt (fun y => -(y 1 * Delta M a (y 1)) / Sigma a (y 1) (y 2))
      ((-(x 1 * Delta M a (x 1))) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-(Sigma a (x 1) (x 2) ^ 2)⁻¹)).comp
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
        + (Sigma a (x 1) (x 2))⁻¹ •
          (-(((x 1) •
                ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
              + Delta M a (x 1) •
                ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  exact hasFDerivAt_div
    (((hasFDerivAt_coord (m := 1) (x := x)).mul (hasFDerivAt_delta M a (x := x))).neg)
    (hasFDerivAt_sigma a (x := x)) hSig

/-- The closed symbol `Γ^1_{12}` is the rational function `-a² sin θ cos θ / Σ`. -/
theorem kerrChristoffelClosed_fun_112 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 1 2)
      = fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / Sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{21}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_121 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 2 1)
      = fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / Sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{22}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_222 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 2 2)
      = fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / Sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{11}` is `a² sin θ cos θ / (ΣΔ)`. -/
theorem kerrChristoffelClosed_fun_211 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 1 1)
      = fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (Sigma a (y 1) (y 2) * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{11}` is `(2rΔ - Σ(2r-2M)) / (2ΣΔ)`. -/
theorem kerrChristoffelClosed_fun_111 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 1 1)
      = fun y => (2 * y 1 * Delta M a (y 1)
        - Sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (Sigma a (y 1) (y 2) * Delta M a (y 1))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{22}` is `-rΔ / Σ`. -/
theorem kerrChristoffelClosed_fun_122 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 2 2)
      = fun y => -(y 1 * Delta M a (y 1)) / Sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r (-a² sin θ cos θ / Σ) = 2a²r sin θ cos θ / Σ²`. -/
theorem fderiv_neg_a2sc_div_sigma_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / Sigma a (y 1) (y 2))
      x (Pi.single 1 1)
      = (2 * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_neg_a2sc_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ (-a² sin θ cos θ / Σ) = (-a²(cos²θ - sin²θ)Σ - 2a⁴ sin²θ cos²θ) / Σ²`. -/
theorem fderiv_neg_a2sc_div_sigma_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / Sigma a (y 1) (y 2))
      x (Pi.single 2 1)
      = (-a ^ 2 * ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2)
          * Sigma a (x 1) (x 2)
          - 2 * a ^ 4 * (Real.sin (x 2)) ^ 2 * (Real.cos (x 2)) ^ 2)
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_neg_a2sc_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t (-a² sin θ cos θ / Σ) = 0`. -/
theorem fderiv_neg_a2sc_div_sigma_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / Sigma a (y 1) (y 2))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_neg_a2sc_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ (-a² sin θ cos θ / Σ) = 0`. -/
theorem fderiv_neg_a2sc_div_sigma_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) / Sigma a (y 1) (y 2))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_neg_a2sc_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r (a² sin θ cos θ / (ΣΔ)) = -a² sin θ cos θ (2rΔ + Σ(2r-2M)) / (ΣΔ)²`. -/
theorem fderiv_a2sc_div_sigmaDelta_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (Sigma a (y 1) (y 2) * Delta M a (y 1)))
      x (Pi.single 1 1)
      = (-a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
          * (2 * x 1 * Delta M a (x 1) + Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)))
        / (Sigma a (x 1) (x 2) * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_a2sc_div_sigmaDelta M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ (a² sin θ cos θ / (ΣΔ)) = a²Δ((cos²θ - sin²θ)Σ + 2a² sin²θ cos²θ) / (ΣΔ)²`. -/
theorem fderiv_a2sc_div_sigmaDelta_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (Sigma a (y 1) (y 2) * Delta M a (y 1)))
      x (Pi.single 2 1)
      = (a ^ 2 * Delta M a (x 1)
          * (((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2)
            * Sigma a (x 1) (x 2)
            + 2 * a ^ 2 * (Real.sin (x 2)) ^ 2 * (Real.cos (x 2)) ^ 2))
        / (Sigma a (x 1) (x 2) * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_a2sc_div_sigmaDelta M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t (a² sin θ cos θ / (ΣΔ)) = 0`. -/
theorem fderiv_a2sc_div_sigmaDelta_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (Sigma a (y 1) (y 2) * Delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_a2sc_div_sigmaDelta M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ (a² sin θ cos θ / (ΣΔ)) = 0`. -/
theorem fderiv_a2sc_div_sigmaDelta_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => a ^ 2 * (Real.sin (y 2) * Real.cos (y 2)) /
        (Sigma a (y 1) (y 2) * Delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_a2sc_div_sigmaDelta M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^1_{11}` in closed form. -/
theorem fderiv_111_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (2 * y 1 * Delta M a (y 1)
        - Sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (Sigma a (y 1) (y 2) * Delta M a (y 1))))
      x (Pi.single 1 1)
      = ((2 * (Delta M a (x 1) - Sigma a (x 1) (x 2)))
          * (2 * Sigma a (x 1) (x 2) * Delta M a (x 1))
          - (2 * x 1 * Delta M a (x 1) - Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M))
            * (2 * (2 * x 1 * Delta M a (x 1)
              + Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M))))
        / (2 * Sigma a (x 1) (x 2) * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_111 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ Γ^1_{11}` in closed form. -/
theorem fderiv_111_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (2 * y 1 * Delta M a (y 1)
        - Sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (Sigma a (y 1) (y 2) * Delta M a (y 1))))
      x (Pi.single 2 1)
      = (4 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2) * Delta M a (x 1)
          * ((2 * x 1 - 2 * M) * Sigma a (x 1) (x 2)
            + (2 * x 1 * Delta M a (x 1)
              - Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M))))
        / (2 * Sigma a (x 1) (x 2) * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_111 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t Γ^1_{11} = 0`. -/
theorem fderiv_111_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (2 * y 1 * Delta M a (y 1)
        - Sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (Sigma a (y 1) (y 2) * Delta M a (y 1))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_111 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^1_{11} = 0`. -/
theorem fderiv_111_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (2 * y 1 * Delta M a (y 1)
        - Sigma a (y 1) (y 2) * (2 * y 1 - 2 * M)) /
        (2 * (Sigma a (y 1) (y 2) * Delta M a (y 1))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_111 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r (-rΔ / Σ) = (-(Δ + r(2r-2M))Σ + 2r²Δ) / Σ²`. -/
theorem fderiv_neg_rDelta_div_sigma_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -(y 1 * Delta M a (y 1)) / Sigma a (y 1) (y 2))
      x (Pi.single 1 1)
      = ((-(Delta M a (x 1) + x 1 * (2 * x 1 - 2 * M)))
          * Sigma a (x 1) (x 2) + 2 * (x 1) ^ 2 * Delta M a (x 1))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_neg_rDelta_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ (-rΔ / Σ) = -2a²rΔ sin θ cos θ / Σ²`. -/
theorem fderiv_neg_rDelta_div_sigma_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -(y 1 * Delta M a (y 1)) / Sigma a (y 1) (y 2))
      x (Pi.single 2 1)
      = (-2 * a ^ 2 * x 1 * Delta M a (x 1) * Real.sin (x 2) * Real.cos (x 2))
        / (Sigma a (x 1) (x 2)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_neg_rDelta_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t (-rΔ / Σ) = 0`. -/
theorem fderiv_neg_rDelta_div_sigma_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -(y 1 * Delta M a (y 1)) / Sigma a (y 1) (y 2))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_neg_rDelta_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ (-rΔ / Σ) = 0`. -/
theorem fderiv_neg_rDelta_div_sigma_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => -(y 1 * Delta M a (y 1)) / Sigma a (y 1) (y 2))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_neg_rDelta_div_sigma M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `Σ²`. -/
theorem hasFDerivAt_sigmaSq (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
      (Sigma a (x 1) (x 2) •
          (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        + Sigma a (x 1) (x 2) •
          (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))) x :=
  (hasFDerivAt_sigma a (x := x)).mul (hasFDerivAt_sigma a (x := x))

/-- `HasFDerivAt` for `Σ³`, built as `Σ * Σ²`. -/
theorem hasFDerivAt_sigmaCub (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
      (Sigma a (x 1) (x 2) •
          (Sigma a (x 1) (x 2) •
              (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + Sigma a (x 1) (x 2) •
              (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
        + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
          (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))) x :=
  (hasFDerivAt_sigma a (x := x)).mul (hasFDerivAt_sigmaSq a (x := x))

/-- `HasFDerivAt` for `E = Σ - 2r²`. -/
theorem hasFDerivAt_E (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
          + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        - (2:ℝ) • ((2 * x 1) •
          (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x :=
  (hasFDerivAt_sigma a (x := x)).sub
    ((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (2 : ℝ))

/-- `HasFDerivAt` for `Σ + a² sin²θ`. -/
theorem hasFDerivAt_S2 (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
          + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        + (a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x :=
  (hasFDerivAt_sigma a (x := x)).add
    ((hasFDerivAt_sin_sq_coord (x := x)).const_mul (a ^ 2))

/-- `HasFDerivAt` for `A = r² + a²`. -/
theorem hasFDerivAt_A (a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => (y 1) ^ 2 + a ^ 2)
      (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0) x :=
  (hasFDerivAt_sq_coord (m := 1) (x := x)).add (hasFDerivAt_const (a ^ 2) x)

/-- `HasFDerivAt` for `-MΔ(Σ - 2r²) / Σ³`. -/
theorem hasFDerivAt_100 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => (-M * Delta M a (y 1))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      (((-M * Delta M a (x 1))
          * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((Sigma a (x 1) (x 2)
                * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) ^ 2)⁻¹)).comp
            (Sigma a (x 1) (x 2) •
                (Sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                  + Sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
              + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (Sigma a (x 1) (x 2)
            * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))⁻¹ •
          (((-M * Delta M a (x 1)) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                - (2:ℝ) • ((2 * x 1) •
                  (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) •
              ((-M) •
                ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hN := ((hasFDerivAt_delta M a (x := x)).const_mul (-M)).mul (hasFDerivAt_E a (x := x))
  exact hasFDerivAt_div hN (hasFDerivAt_sigmaCub a (x := x))
    (mul_ne_zero hSig (mul_ne_zero hSig hSig))

/-- `HasFDerivAt` for `MaΔ sin²θ (Σ - 2r²) / Σ³`. -/
theorem hasFDerivAt_103 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => ((M * a * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      ((((M * a * Delta M a (x 1)) * (Real.sin (x 2)) ^ 2)
          * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((Sigma a (x 1) (x 2)
                * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) ^ 2)⁻¹)).comp
            (Sigma a (x 1) (x 2) •
                (Sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                  + Sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
              + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (Sigma a (x 1) (x 2)
            * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))⁻¹ •
          ((((M * a * Delta M a (x 1)) * (Real.sin (x 2)) ^ 2) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                - (2:ℝ) • ((2 * x 1) •
                  (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) •
              (((M * a * Delta M a (x 1)) •
                  ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                + (Real.sin (x 2)) ^ 2 •
                  (((M * a) •
                      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                        - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0))))))) x := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hN := (((hasFDerivAt_delta M a (x := x)).const_mul (M * a)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_E a (x := x))
  exact hasFDerivAt_div hN (hasFDerivAt_sigmaCub a (x := x))
    (mul_ne_zero hSig (mul_ne_zero hSig hSig))

/-- `HasFDerivAt` for `-2Ma²r sin θ cos θ / Σ³`. -/
theorem hasFDerivAt_200 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      (((((-2 * M * a ^ 2) * x 1) * Real.sin (x 2)) * Real.cos (x 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((Sigma a (x 1) (x 2)
                * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) ^ 2)⁻¹)).comp
            (Sigma a (x 1) (x 2) •
                (Sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                  + Sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
              + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (Sigma a (x 1) (x 2)
            * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))⁻¹ •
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
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hN := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (-2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  exact hasFDerivAt_div hN (hasFDerivAt_sigmaCub a (x := x))
    (mul_ne_zero hSig (mul_ne_zero hSig hSig))

/-- The closed symbol `Γ^1_{00}` is `-MΔ(Σ - 2r²) / Σ³`. -/
theorem kerrChristoffelClosed_fun_100 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 0 0)
      = fun y => (-M * Delta M a (y 1))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{03}` is `MaΔ sin²θ (Σ - 2r²) / Σ³`. -/
theorem kerrChristoffelClosed_fun_103 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 0 3)
      = fun y => ((M * a * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{30}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_130 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 3 0)
      = fun y => ((M * a * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{00}` is `-2Ma²r sin θ cos θ / Σ³`. -/
theorem kerrChristoffelClosed_fun_200 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 0 0)
      = fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^1_{00}` in closed form. -/
theorem fderiv_100_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (-M * Delta M a (y 1))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((-M * ((2 * x 1 - 2 * M) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
          - 2 * x 1 * Delta M a (x 1))) * Sigma a (x 1) (x 2)
          - 6 * x 1 * (-M * Delta M a (x 1)
            * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_100 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^1_{00}` in closed form. -/
theorem fderiv_100_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (-M * Delta M a (y 1))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((2 * M * a ^ 2 * Delta M a (x 1) * Real.sin (x 2) * Real.cos (x 2))
          * Sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * (-M * Delta M a (x 1) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_100 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^1_{00} = 0`. -/
theorem fderiv_100_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (-M * Delta M a (y 1))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_100 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^1_{00} = 0`. -/
theorem fderiv_100_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (-M * Delta M a (y 1))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_100 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^1_{03}` in closed form. -/
theorem fderiv_103_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((M * a * (Real.sin (x 2)) ^ 2
          * ((2 * x 1 - 2 * M) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            - 2 * x 1 * Delta M a (x 1))) * Sigma a (x 1) (x 2)
          - 6 * x 1 * ((M * a * Delta M a (x 1) * (Real.sin (x 2)) ^ 2)
            * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_103 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^1_{03}` in closed form. -/
theorem fderiv_103_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((2 * M * a * Delta M a (x 1) * Real.sin (x 2) * Real.cos (x 2)
          * ((Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            - a ^ 2 * (Real.sin (x 2)) ^ 2)) * Sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * ((M * a * Delta M a (x 1) * (Real.sin (x 2)) ^ 2)
              * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_103 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^1_{03} = 0`. -/
theorem fderiv_103_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_103 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^1_{03} = 0`. -/
theorem fderiv_103_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_103 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^2_{00}` in closed form. -/
theorem fderiv_200_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((-2 * M * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
          * Sigma a (x 1) (x 2)
          - 6 * x 1 * (((-2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_200 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^2_{00}` in closed form. -/
theorem fderiv_200_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((-2 * M * a ^ 2 * x 1 * ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2))
          * Sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * (((-2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_200 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^2_{00} = 0`. -/
theorem fderiv_200_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_200 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^2_{00} = 0`. -/
theorem fderiv_200_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (((-2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_200 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `W = rΣ² + Ma² sin²θ (Σ - 2r²)`. -/
theorem hasFDerivAt_W (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
        + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
      ((((x 1) •
            (Sigma a (x 1) (x 2) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
              + Sigma a (x 1) (x 2) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
          + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
            ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
        + ((M * a ^ 2 * (Real.sin (x 2)) ^ 2) •
            ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
              - (2:ℝ) • ((2 * x 1) •
                (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
          + (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) •
            ((M * a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
              (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))) x := by
  have hr := (hasFDerivAt_coord (m := 1) (x := x)).mul (hasFDerivAt_sigmaSq a (x := x))
  have hm := ((hasFDerivAt_sin_sq_coord (x := x)).const_mul (M * a ^ 2)).mul
    (hasFDerivAt_E a (x := x))
  exact hr.add hm

/-- `HasFDerivAt` for `V = 2Ma²r(Σ + a² sin²θ) sin²θ + (r² + a²)Σ² + 2Ma²r sin²θ Σ`. -/
theorem hasFDerivAt_V (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        ((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          * (Real.sin ^ 2) (y 2)
          + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
        + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))
      (((((2 * M * a ^ 2 * x 1) * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)) •
              ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (Real.sin (x 2)) ^ 2 •
              (((2 * M * a ^ 2 * x 1) •
                  ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                    + (a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
                + (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) •
                  ((2 * M * a ^ 2) •
                    ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
          + (((x 1) ^ 2 + a ^ 2) •
              (Sigma a (x 1) (x 2) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                + Sigma a (x 1) (x 2) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
            + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
              (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0)))
        + (((2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2) •
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
          + Sigma a (x 1) (x 2) •
            (((2 * M * a ^ 2 * x 1) •
                ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
              + (Real.sin (x 2)) ^ 2 •
                ((2 * M * a ^ 2) •
                  ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))))))) x := by
  have hS2 := hasFDerivAt_S2 a (x := x)
  have hV1 := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul hS2).mul
    (hasFDerivAt_sin_sq_coord (x := x))
  have hV2 := (hasFDerivAt_A a (x := x)).mul (hasFDerivAt_sigmaSq a (x := x))
  have hV3 := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_sigma a (x := x))
  exact (hV1.add hV2).add hV3

/-- `HasFDerivAt` for `2Mar sin θ cos θ (Σ + a² sin²θ) / Σ³`. -/
theorem hasFDerivAt_203 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    HasFDerivAt (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      ((((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
          * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ
              (-((Sigma a (x 1) (x 2)
                * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) ^ 2)⁻¹)).comp
            (Sigma a (x 1) (x 2) •
                (Sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                  + Sigma a (x 1) (x 2) •
                    (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                      + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
              + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
                (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))
        + (Sigma a (x 1) (x 2)
            * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))⁻¹ •
          ((((2 * M * a * x 1) * Real.sin (x 2)) * Real.cos (x 2)) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                  + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                    (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                + (a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
            + (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) •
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
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hN := ((((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))).mul
    (hasFDerivAt_S2 a (x := x))
  exact hasFDerivAt_div hN (hasFDerivAt_sigmaCub a (x := x))
    (mul_ne_zero hSig (mul_ne_zero hSig hSig))

/-- The closed symbol `Γ^2_{03}` is `2Mar sin θ cos θ (Σ + a² sin²θ) / Σ³`. -/
theorem kerrChristoffelClosed_fun_203 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 0 3)
      = fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{30}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_230 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 3 0)
      = fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^1_{33}` is `-Δ sin²θ W / Σ³`. -/
theorem kerrChristoffelClosed_fun_133 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 1 3 3)
      = fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^2_{33}` is `-sin θ cos θ V / Σ³`. -/
theorem kerrChristoffelClosed_fun_233 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 3 3)
      = fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^2_{03}` in closed form. -/
theorem fderiv_203_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((2 * M * a * Real.sin (x 2) * Real.cos (x 2)
          * ((Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) + 2 * (x 1) ^ 2))
          * Sigma a (x 1) (x 2)
          - 6 * x 1 * ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
            * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_203 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^2_{03}` in closed form. -/
theorem fderiv_203_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((2 * M * a * x 1 * ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2)
          * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
          * Sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
              * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  rw [(hasFDerivAt_203 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^2_{03} = 0`. -/
theorem fderiv_203_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  rw [(hasFDerivAt_203 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^2_{03} = 0`. -/
theorem fderiv_203_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  rw [(hasFDerivAt_203 M a hM ha hx).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^1_{33}` in closed form. The chain is built inline so the
derivative map never needs to be written out. -/
theorem fderiv_133_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((-(Real.sin (x 2)) ^ 2
          * ((2 * x 1 - 2 * M)
              * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
                + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                  * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            + Delta M a (x 1)
              * ((Sigma a (x 1) (x 2)) ^ 2 + 4 * (x 1) ^ 2 * Sigma a (x 1) (x 2)
                - 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2)))
          * Sigma a (x 1) (x 2)
          - 6 * x 1 * ((-Delta M a (x 1)) * (Real.sin (x 2)) ^ 2)
            * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_delta M a (x := x)).neg.mul (hasFDerivAt_sin_sq_coord (x := x))).mul
        (hasFDerivAt_W M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^1_{33}` in closed form. -/
theorem fderiv_133_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = ((-Delta M a (x 1)
          * (2 * Real.sin (x 2) * Real.cos (x 2)
              * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
                + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                  * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            + (Real.sin (x 2)) ^ 2
              * (-4 * a ^ 2 * x 1 * Sigma a (x 1) (x 2) * Real.sin (x 2) * Real.cos (x 2)
                + 2 * M * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
                  * ((Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
                    - a ^ 2 * (Real.sin (x 2)) ^ 2))))
          * Sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * ((-Delta M a (x 1)) * (Real.sin (x 2)) ^ 2)
            * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_delta M a (x := x)).neg.mul (hasFDerivAt_sin_sq_coord (x := x))).mul
        (hasFDerivAt_W M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^1_{33} = 0`. -/
theorem fderiv_133_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_delta M a (x := x)).neg.mul (hasFDerivAt_sin_sq_coord (x := x))).mul
        (hasFDerivAt_W M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^1_{33} = 0`. -/
theorem fderiv_133_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Delta M a (y 1)) * (Real.sin ^ 2) (y 2))
        * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_delta M a (x := x)).neg.mul (hasFDerivAt_sin_sq_coord (x := x))).mul
        (hasFDerivAt_W M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_r Γ^2_{33}` in closed form. -/
theorem fderiv_233_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 1 1)
      = ((-(Real.sin (x 2) * Real.cos (x 2))
          * (2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2
              * ((Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) + 2 * (x 1) ^ 2)
            + 2 * x 1 * Sigma a (x 1) (x 2)
              * (Sigma a (x 1) (x 2) + 2 * ((x 1) ^ 2 + a ^ 2))
            + 2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2
              * (Sigma a (x 1) (x 2) + 2 * (x 1) ^ 2)))
          * Sigma a (x 1) (x 2)
          - 6 * x 1 * ((-Real.sin (x 2)) * Real.cos (x 2))
            * (((2 * M * a ^ 2 * x 1)
                * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                * (Real.sin (x 2)) ^ 2
                + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
              + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * Sigma a (x 1) (x 2)))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_sin_coord (x := x)).neg.mul (hasFDerivAt_cos_coord (x := x))).mul
        (hasFDerivAt_V M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_θ Γ^2_{33}` in closed form. -/
theorem fderiv_233_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 2 1)
      = (((-(((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2))
          * (((2 * M * a ^ 2 * x 1)
              * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
              * (Real.sin (x 2)) ^ 2
              + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
            + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * Sigma a (x 1) (x 2))
          - Real.sin (x 2) * Real.cos (x 2)
            * (4 * M * a ^ 2 * x 1
                * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                * Real.sin (x 2) * Real.cos (x 2)
              - 4 * a ^ 2 * ((x 1) ^ 2 + a ^ 2) * Sigma a (x 1) (x 2)
                * Real.sin (x 2) * Real.cos (x 2)
              + 4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2)
                * (Sigma a (x 1) (x 2) - a ^ 2 * (Real.sin (x 2)) ^ 2)))
          * Sigma a (x 1) (x 2)
          + 6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
            * ((-Real.sin (x 2)) * Real.cos (x 2))
            * (((2 * M * a ^ 2 * x 1)
                * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                * (Real.sin (x 2)) ^ 2
                + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
              + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * Sigma a (x 1) (x 2))))
        / (Sigma a (x 1) (x 2)) ^ 4 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_sin_coord (x := x)).neg.mul (hasFDerivAt_cos_coord (x := x))).mul
        (hasFDerivAt_V M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig] <;> ring

/-- `∂_t Γ^2_{33} = 0`. -/
theorem fderiv_233_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_sin_coord (x := x)).neg.mul (hasFDerivAt_cos_coord (x := x))).mul
        (hasFDerivAt_V M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^2_{33} = 0`. -/
theorem fderiv_233_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => ((-Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Real.sin ^ 2) (y 2)
            + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2)) /
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_sin_coord (x := x)).neg.mul (hasFDerivAt_cos_coord (x := x))).mul
        (hasFDerivAt_V M a (x := x)))
      (hasFDerivAt_sigmaCub a (x := x))
      (mul_ne_zero hSig (mul_ne_zero hSig hSig))
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `HasFDerivAt` for `B = (r² + a²)² - a²Δ sin²θ`. -/
theorem hasFDerivAt_B (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => ((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
        - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
      ((((x 1) ^ 2 + a ^ 2) •
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0)
          + ((x 1) ^ 2 + a ^ 2) •
            (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ)) + 0))
        - (a ^ 2) •
          (Delta M a (x 1) •
              ((2 * Real.sin (x 2) * Real.cos (x 2)) •
                (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            + (Real.sin (x 2)) ^ 2 •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0))) x :=
  ((hasFDerivAt_A a (x := x)).mul (hasFDerivAt_A a (x := x))).sub
    (((hasFDerivAt_delta M a (x := x)).mul (hasFDerivAt_sin_sq_coord (x := x))).const_mul (a ^ 2))

/-- `HasFDerivAt` for `Δ - a² sin²θ`. -/
theorem hasFDerivAt_Dm (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ => Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
      ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
          - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0
        - (a ^ 2) • ((2 * Real.sin (x 2) * Real.cos (x 2)) •
          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))) x :=
  (hasFDerivAt_delta M a (x := x)).sub
    ((hasFDerivAt_sin_sq_coord (x := x)).const_mul (a ^ 2))

/-- `HasFDerivAt` for `Σ³Δ`. -/
theorem hasFDerivAt_sigmaCubDelta (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        (Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) * Delta M a (y 1))
      ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) •
          ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
            - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
        + Delta M a (x 1) •
          (Sigma a (x 1) (x 2) •
              (Sigma a (x 1) (x 2) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                + Sigma a (x 1) (x 2) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
            + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
              (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                  (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))) x :=
  (hasFDerivAt_sigmaCub a (x := x)).mul (hasFDerivAt_delta M a (x := x))

/-- `HasFDerivAt` for `Σ³Δ sin²θ`. -/
theorem hasFDerivAt_sigmaCubDeltaS2 (M a : ℝ) {x : Fin 4 → ℝ} :
    HasFDerivAt (fun y : Fin 4 → ℝ =>
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))) * Delta M a (y 1))
          * (Real.sin ^ 2) (y 2))
      (((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) •
          ((2 * Real.sin (x 2) * Real.cos (x 2)) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))
        + (Real.sin (x 2)) ^ 2 •
          ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) •
              ((((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                - (2 * M) • ((1:ℝ) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))) + 0)
            + Delta M a (x 1) •
              (Sigma a (x 1) (x 2) •
                  (Sigma a (x 1) (x 2) •
                      (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                        + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))
                    + Sigma a (x 1) (x 2) •
                      (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                        + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                          (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ))))
                + (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)) •
                  (((2 * x 1) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ))
                    + (a ^ 2) • ((-2 * Real.sin (x 2) * Real.cos (x 2)) •
                      (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)))))) x :=
  (hasFDerivAt_sigmaCubDelta M a (x := x)).mul (hasFDerivAt_sin_sq_coord (x := x))

/-- The closed symbol `Γ^0_{01}` is `M(Σ - 2r²)(-B + 2Ma²r sin²θ) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_001 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 0 1)
      = fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{10}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_010 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 1 0)
      = fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^0_{01}` in closed form. -/
theorem fderiv_001_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 1 1)
      = ((M * ((-2 * x 1)
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (Delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2)
            + (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
              * (-(4 * ((x 1) ^ 2 + a ^ 2) * x 1
                  - 2 * a ^ 2 * (x 1 - M) * (Real.sin (x 2)) ^ 2)
                + 2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2)))
          * ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
          - (M * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (Delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2))
            * (6 * x 1 * (Sigma a (x 1) (x 2)) ^ 2 * Delta M a (x 1)
              + (Sigma a (x 1) (x 2)) ^ 3 * (2 * x 1 - 2 * M)))
        / ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_E a (x := x)).const_mul M).mul
        (((hasFDerivAt_B M a (x := x)).neg).add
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
    fderiv ℝ (fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 2 1)
      = ((M * ((-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (Delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2)
            + (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
              * (2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
                * (Delta M a (x 1) + 2 * M * x 1))))
          * ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
          - (M * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (Delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2))
            * (-6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
              * (Sigma a (x 1) (x 2)) ^ 2 * Delta M a (x 1)))
        / ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_E a (x := x)).const_mul M).mul
        (((hasFDerivAt_B M a (x := x)).neg).add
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
    fderiv ℝ (fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_E a (x := x)).const_mul M).mul
        (((hasFDerivAt_B M a (x := x)).neg).add
          (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
            (hasFDerivAt_sin_sq_coord (x := x)))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^0_{01} = 0`. -/
theorem fderiv_001_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hdiv : HasFDerivAt (fun y => (M * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * a ^ 2 * y 1 * (Real.sin ^ 2) (y 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div
      (((hasFDerivAt_E a (x := x)).const_mul M).mul
        (((hasFDerivAt_B M a (x := x)).neg).add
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
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{20}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_020 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 2 0)
      = fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^0_{02}` in closed form. -/
theorem fderiv_002_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 1 1)
      = (((2 * M * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
          * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
              - a ^ 2 * (Delta M a (x 1) * (Real.sin (x 2)) ^ 2))
            + 2 * M * x 1 * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
          + (((2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2))
            * (-(4 * ((x 1) ^ 2 + a ^ 2) * x 1
                - 2 * a ^ 2 * (x 1 - M) * (Real.sin (x 2)) ^ 2)
              + 2 * M * ((Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                + 2 * (x 1) ^ 2)))
          * ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
          - ((((2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2))
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (Delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * x 1 * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)))
            * (6 * x 1 * (Sigma a (x 1) (x 2)) ^ 2 * Delta M a (x 1)
              + (Sigma a (x 1) (x 2)) ^ 3 * (2 * x 1 - 2 * M)))
        / ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := ((hasFDerivAt_B M a (x := x)).neg).add
    (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).mul
      (hasFDerivAt_S2 a (x := x)))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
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
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 2 1)
      = (((2 * M * a ^ 2 * x 1 * ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2))
          * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
              - a ^ 2 * (Delta M a (x 1) * (Real.sin (x 2)) ^ 2))
            + 2 * M * x 1 * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2))
          + (((2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2))
            * (2 * a ^ 2 * Delta M a (x 1) * Real.sin (x 2) * Real.cos (x 2)))
          * ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
          - ((((2 * M * a ^ 2) * x 1 * Real.sin (x 2)) * Real.cos (x 2))
            * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
                - a ^ 2 * (Delta M a (x 1) * (Real.sin (x 2)) ^ 2))
              + 2 * M * x 1 * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)))
            * (-6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
              * (Sigma a (x 1) (x 2)) ^ 2 * Delta M a (x 1)))
        / ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := ((hasFDerivAt_B M a (x := x)).neg).add
    (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).mul
      (hasFDerivAt_S2 a (x := x)))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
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
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := ((hasFDerivAt_B M a (x := x)).neg).add
    (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).mul
      (hasFDerivAt_S2 a (x := x)))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul hQ) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^0_{02} = 0`. -/
theorem fderiv_002_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := ((hasFDerivAt_B M a (x := x)).neg).add
    (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).mul
      (hasFDerivAt_S2 a (x := x)))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a ^ 2) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (-(((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
          + 2 * M * y 1 * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul hQ) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The closed symbol `Γ^3_{13}` is `((Δ - a² sin²θ)W + 2M²a²r sin²θ(Σ - 2r²)) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_313 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 1 3)
      = fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{31}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_331 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 3 1)
      = fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^3_{13}` in closed form. -/
theorem fderiv_313_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 1 1)
      = (((2 * x 1 - 2 * M)
          * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
            + M * a ^ 2 * (Real.sin (x 2)) ^ 2
              * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + (Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
            * ((Sigma a (x 1) (x 2)) ^ 2 + 4 * (x 1) ^ 2 * Sigma a (x 1) (x 2)
              - 2 * M * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2)
          + 2 * M ^ 2 * a ^ 2 * (Real.sin (x 2)) ^ 2
            * ((Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) - 2 * (x 1) ^ 2))
          * ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
          - ((Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
            * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            + ((2 * M ^ 2 * a ^ 2) * x 1) * (Real.sin (x 2)) ^ 2
              * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            * (6 * x 1 * (Sigma a (x 1) (x 2)) ^ 2 * Delta M a (x 1)
              + (Sigma a (x 1) (x 2)) ^ 3 * (2 * x 1 - 2 * M)))
        / ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_Dm M a (x := x)).mul (hasFDerivAt_W M a (x := x))
  have hB := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_E a (x := x))
  have hdiv : HasFDerivAt (fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.add hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_θ Γ^3_{13}` in closed form. -/
theorem fderiv_313_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 2 1)
      = (((-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2))
          * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
            + M * a ^ 2 * (Real.sin (x 2)) ^ 2
              * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + (Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
            * (-4 * a ^ 2 * x 1 * Sigma a (x 1) (x 2) * Real.sin (x 2) * Real.cos (x 2)
              + 2 * M * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
                * ((Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
                  - a ^ 2 * (Real.sin (x 2)) ^ 2))
          + 4 * M ^ 2 * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2)
            * ((Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
              - a ^ 2 * (Real.sin (x 2)) ^ 2))
          * ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1))
          - ((Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
            * (x 1 * (Sigma a (x 1) (x 2)) ^ 2
              + M * a ^ 2 * (Real.sin (x 2)) ^ 2
                * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            + ((2 * M ^ 2 * a ^ 2) * x 1) * (Real.sin (x 2)) ^ 2
              * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
            * (-6 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)
              * (Sigma a (x 1) (x 2)) ^ 2 * Delta M a (x 1)))
        / ((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1)) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_Dm M a (x := x)).mul (hasFDerivAt_W M a (x := x))
  have hB := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_E a (x := x))
  have hdiv : HasFDerivAt (fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.add hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply] <;>
    field_simp [hSig, hDel] <;> ring

/-- `∂_t Γ^3_{13} = 0`. -/
theorem fderiv_313_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_Dm M a (x := x)).mul (hasFDerivAt_W M a (x := x))
  have hB := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_E a (x := x))
  have hdiv : HasFDerivAt (fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.add hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^3_{13} = 0`. -/
theorem fderiv_313_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_Dm M a (x := x)).mul (hasFDerivAt_W M a (x := x))
  have hB := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_E a (x := x))
  have hdiv : HasFDerivAt (fun y => ((Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
          * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.add hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- The closed symbol `Γ^3_{23}` is `sin θ cos θ (4M²a²r² sin²θ(Σ + a² sin²θ) + (Δ - a² sin²θ)V) / (Σ³Δ sin²θ)`. -/
theorem kerrChristoffelClosed_fun_323 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 2 3)
      = fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{32}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_332 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 3 2)
      = fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_r Γ^3_{23}` in closed form. -/
theorem fderiv_323_r (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 1 1)
      = ((Real.sin (x 2) * Real.cos (x 2)
          * (8 * M ^ 2 * a ^ 2 * x 1 * (Real.sin (x 2)) ^ 2
              * ((Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) + (x 1) ^ 2)
            + (2 * x 1 - 2 * M)
              * (((2 * M * a ^ 2 * x 1)
                  * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                  * (Real.sin (x 2)) ^ 2
                  + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
                + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * Sigma a (x 1) (x 2))
            + (Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
              * (2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2
                  * ((Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2) + 2 * (x 1) ^ 2)
                + 2 * x 1 * Sigma a (x 1) (x 2)
                  * (Sigma a (x 1) (x 2) + 2 * ((x 1) ^ 2 + a ^ 2))
                + 2 * M * a ^ 2 * (Real.sin (x 2)) ^ 2
                  * (Sigma a (x 1) (x 2) + 2 * (x 1) ^ 2))))
          * (((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1)) * (Real.sin (x 2)) ^ 2)
          - (Real.sin (x 2) * Real.cos (x 2))
            * (((4 * M ^ 2 * a ^ 2) * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2
                * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                + (Delta M a (x 1) - a ^ 2 * (Real.sin (x 2)) ^ 2)
                  * (((2 * M * a ^ 2 * x 1)
                      * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin (x 2)) ^ 2)
                      * (Real.sin (x 2)) ^ 2
                      + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
                    + (2 * M * a ^ 2 * x 1) * (Real.sin (x 2)) ^ 2 * Sigma a (x 1) (x 2)))
              * ((Real.sin (x 2)) ^ 2
                * (6 * x 1 * (Sigma a (x 1) (x 2)) ^ 2 * Delta M a (x 1)
                  + (Sigma a (x 1) (x 2)) ^ 3 * (2 * x 1 - 2 * M)))))
        / (((Sigma a (x 1) (x 2)) ^ 3 * Delta M a (x 1)) * (Real.sin (x 2)) ^ 2) ^ 2 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hU1 := (((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (4 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_S2 a (x := x))
  have hU2 := (hasFDerivAt_Dm M a (x := x)).mul (hasFDerivAt_V M a (x := x))
  have hdiv : HasFDerivAt (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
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
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hU1 := (((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (4 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_S2 a (x := x))
  have hU2 := (hasFDerivAt_Dm M a (x := x)).mul (hasFDerivAt_V M a (x := x))
  have hdiv : HasFDerivAt (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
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
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hU1 := (((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (4 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_S2 a (x := x))
  have hU2 := (hasFDerivAt_Dm M a (x := x)).mul (hasFDerivAt_V M a (x := x))
  have hdiv : HasFDerivAt (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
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
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{31}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_031 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 3 1)
      = fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{23}` is `2Mar sin θ cos θ (B(Σ + a² sin²θ) - V) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_023 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 2 3)
      = fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^0_{32}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_032 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 0 3 2)
      = fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{01}` is `-Ma(Σ - 2r²)(2Mr + Δ - a² sin²θ) / (Σ³Δ)`. -/
theorem kerrChristoffelClosed_fun_301 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 0 1)
      = fun y => ((-M * a * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{10}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_310 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 1 0)
      = fun y => ((-M * a * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{02}` is `-2Mar sin θ cos θ (2Ma²r sin²θ + (Σ + a² sin²θ)(Δ - a² sin²θ)) / (Σ³Δ sin²θ)`. -/
theorem kerrChristoffelClosed_fun_302 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 0 2)
      = fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- The closed symbol `Γ^3_{20}` is the same rational function. -/
theorem kerrChristoffelClosed_fun_320 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 3 2 0)
      = fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)) := by
  funext y
  simp [kerrChristoffelClosed] <;> ring

/-- `∂_t Γ^0_{13} = 0`. -/
theorem fderiv_013_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_sin_sq_coord (x := x)).const_mul (M * a)
  have hB := (hasFDerivAt_B M a (x := x)).mul (hasFDerivAt_E a (x := x))
  have hC := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 : ℝ)).mul
    (hasFDerivAt_W M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.mul (hB.sub hC)) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^0_{13} = 0`. -/
theorem fderiv_013_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_sin_sq_coord (x := x)).const_mul (M * a)
  have hB := (hasFDerivAt_B M a (x := x)).mul (hasFDerivAt_E a (x := x))
  have hC := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 : ℝ)).mul
    (hasFDerivAt_W M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((M * a * (Real.sin ^ 2) (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)
          - (2 * y 1) * (y 1 * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (y 2)) * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.mul (hB.sub hC)) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_t Γ^0_{23} = 0`. -/
theorem fderiv_023_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := (hasFDerivAt_B M a (x := x)).mul (hasFDerivAt_S2 a (x := x))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul (hQ.sub (hasFDerivAt_V M a (x := x))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^0_{23} = 0`. -/
theorem fderiv_023_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ := (hasFDerivAt_B M a (x := x)).mul (hasFDerivAt_S2 a (x := x))
  have hdiv : HasFDerivAt (fun y => ((((2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * ((((y 1) ^ 2 + a ^ 2) * ((y 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (y 1) * (Real.sin ^ 2) (y 2)))
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
          - (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
              * (Real.sin ^ 2) (y 2)
              + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
            + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hP.mul (hQ.sub (hasFDerivAt_V M a (x := x))))
      (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_t Γ^3_{01} = 0`. -/
theorem fderiv_301_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-M * a * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_E a (x := x)).const_mul (-M * a)
  have hB := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).add
    (hasFDerivAt_Dm M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((-M * a * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.mul hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_φ Γ^3_{01} = 0`. -/
theorem fderiv_301_phi (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((-M * a * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hA := (hasFDerivAt_E a (x := x)).const_mul (-M * a)
  have hB := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M)).add
    (hasFDerivAt_Dm M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((-M * a * (Sigma a (y 1) (y 2) - 2 * (y 1) ^ 2))
        * (2 * M * y 1 + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2)))) /
        ((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1))) _ x :=
    hasFDerivAt_div (hA.mul hB) (hasFDerivAt_sigmaCubDelta M a (x := x))
      (mul_ne_zero (mul_ne_zero hSig (mul_ne_zero hSig hSig)) hDel)
  rw [hdiv.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- `∂_t Γ^3_{02} = 0`. -/
theorem fderiv_302_t (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 0 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (-2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ1 := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))
  have hQ2 := (hasFDerivAt_S2 a (x := x)).mul (hasFDerivAt_Dm M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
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
          + (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 3 1) = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hP := (((hasFDerivAt_coord (m := 1) (x := x)).const_mul (-2 * M * a)).mul
    (hasFDerivAt_sin_coord (x := x))).mul (hasFDerivAt_cos_coord (x := x))
  have hQ1 := ((hasFDerivAt_coord (m := 1) (x := x)).const_mul (2 * M * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))
  have hQ2 := (hasFDerivAt_S2 a (x := x)).mul (hasFDerivAt_Dm M a (x := x))
  have hdiv : HasFDerivAt (fun y => ((((-2 * M * a) * y 1) * Real.sin (y 2)) * Real.cos (y 2))
        * (((2 * M * a ^ 2) * y 1) * (Real.sin ^ 2) (y 2)
          + (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            * (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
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
    Set.setOf_and.symm]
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
      = fun y => y 1 / Sigma a (y 1) (y 2) := by
  funext y
  simp [kerrChristoffelClosed]

/-- The closed symbol `Γ^2_{21}` is `r/Σ`, the same as `Γ^2_{12}`. -/
theorem kerrChristoffelClosed_fun_221 (M a : ℝ) (x : Fin 4 → ℝ) :
    (fun y => kerrChristoffelClosed M a y 2 2 1)
      = fun y => y 1 / Sigma a (y 1) (y 2) := by
  funext y
  rw [kerrChristoffelClosed_symm]
  exact congrFun (kerrChristoffelClosed_fun_212 M a y) y

/-- `∂_θ Γ^3_{23}`, simplified to three terms. -/
theorem fderiv_323_theta (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    fderiv ℝ (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2)))
      x (Pi.single 2 1)
      = -(1 / (Real.sin (x 2)) ^ 2)
        + (2 * M * (x 1) * a ^ 2 *
            ((Real.cos (x 2)) ^ 2 - (Real.sin (x 2)) ^ 2)) /
            (Sigma a (x 1) (x 2)) ^ 2
        + (8 * M * (x 1) * a ^ 4 *
            (Real.sin (x 2)) ^ 2 * (Real.cos (x 2)) ^ 2) /
            (Sigma a (x 1) (x 2)) ^ 3 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hU1 := (((hasFDerivAt_sq_coord (m := 1) (x := x)).const_mul (4 * M ^ 2 * a ^ 2)).mul
    (hasFDerivAt_sin_sq_coord (x := x))).mul (hasFDerivAt_S2 a (x := x))
  have hU2 := (hasFDerivAt_Dm M a (x := x)).mul (hasFDerivAt_V M a (x := x))
  have hdiv : HasFDerivAt (fun y => (Real.sin (y 2) * Real.cos (y 2))
        * ((4 * M ^ 2 * a ^ 2) * (y 1) ^ 2 * (Real.sin ^ 2) (y 2)
            * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
            + (Delta M a (y 1) - a ^ 2 * (Real.sin ^ 2) (y 2))
              * (((2 * M * a ^ 2 * y 1) * (Sigma a (y 1) (y 2) + a ^ 2 * (Real.sin ^ 2) (y 2))
                  * (Real.sin ^ 2) (y 2)
                  + ((y 1) ^ 2 + a ^ 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
                + (2 * M * a ^ 2 * y 1) * (Real.sin ^ 2) (y 2) * Sigma a (y 1) (y 2))) /
        (((Sigma a (y 1) (y 2) * (Sigma a (y 1) (y 2) * Sigma a (y 1) (y 2)))
          * Delta M a (y 1)) * (Real.sin ^ 2) (y 2))) _ x :=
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
    simp only [Sigma, Delta, Real.cos_sq] <;>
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
      = (M * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (x 1) * (Real.sin ^ 2) (x 2)))
          + 2 * M * a ^ 2 * x 1 * (Real.sin ^ 2) (x 2)) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_001 M a x) x
/-- The closed symbol `Γ^0_{02}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_002 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 0 2
      = ((((2 * M * a ^ 2) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (x 1) * (Real.sin ^ 2) (x 2)))
          + 2 * M * x 1 * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_002 M a x) x
/-- The closed symbol `Γ^0_{10}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_010 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 1 0
      = (M * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (x 1) * (Real.sin ^ 2) (x 2)))
          + 2 * M * a ^ 2 * x 1 * (Real.sin ^ 2) (x 2)) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_010 M a x) x
/-- The closed symbol `Γ^0_{13}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_013 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 1 3
      = ((M * a * (Real.sin ^ 2) (x 2))
        * ((((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (x 1) * (Real.sin ^ 2) (x 2)))
            * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
          - (2 * x 1) * (x 1 * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_013 M a x) x
/-- The closed symbol `Γ^0_{20}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_020 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 2 0
      = ((((2 * M * a ^ 2) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (-(((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (x 1) * (Real.sin ^ 2) (x 2)))
          + 2 * M * x 1 * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_020 M a x) x
/-- The closed symbol `Γ^0_{23}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_023 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 2 3
      = ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * ((((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (x 1) * (Real.sin ^ 2) (x 2)))
            * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
          - (((2 * M * a ^ 2 * x 1) * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
              * (Real.sin ^ 2) (x 2)
              + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
            + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * Sigma a (x 1) (x 2))) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_023 M a x) x
/-- The closed symbol `Γ^0_{31}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_031 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 3 1
      = ((M * a * (Real.sin ^ 2) (x 2))
        * ((((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (x 1) * (Real.sin ^ 2) (x 2)))
            * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)
          - (2 * x 1) * (x 1 * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)))) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_031 M a x) x
/-- The closed symbol `Γ^0_{32}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_032 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 0 3 2
      = ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * ((((x 1) ^ 2 + a ^ 2) * ((x 1) ^ 2 + a ^ 2)
            - a ^ 2 * (Delta M a (x 1) * (Real.sin ^ 2) (x 2)))
            * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
          - (((2 * M * a ^ 2 * x 1) * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
              * (Real.sin ^ 2) (x 2)
              + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
            + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * Sigma a (x 1) (x 2))) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_032 M a x) x
/-- The closed symbol `Γ^1_{00}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_100 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 0 0
      = (-M * Delta M a (x 1))
        * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) /
        (Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_100 M a x) x
/-- The closed symbol `Γ^1_{03}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_103 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 0 3
      = ((M * a * Delta M a (x 1)) * (Real.sin ^ 2) (x 2))
        * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) /
        (Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_103 M a x) x
/-- The closed symbol `Γ^1_{11}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_111 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 1 1
      = (2 * x 1 * Delta M a (x 1)
        - Sigma a (x 1) (x 2) * (2 * x 1 - 2 * M)) /
        (2 * (Sigma a (x 1) (x 2) * Delta M a (x 1))) := by
  exact congrFun (kerrChristoffelClosed_fun_111 M a x) x
/-- The closed symbol `Γ^1_{12}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_112 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 1 2
      = -a ^ 2 * (Real.sin (x 2) * Real.cos (x 2)) / Sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_112 M a x) x
/-- The closed symbol `Γ^1_{21}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_121 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 2 1
      = -a ^ 2 * (Real.sin (x 2) * Real.cos (x 2)) / Sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_121 M a x) x
/-- The closed symbol `Γ^1_{22}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_122 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 2 2
      = -(x 1 * Delta M a (x 1)) / Sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_122 M a x) x
/-- The closed symbol `Γ^1_{30}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_130 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 3 0
      = ((M * a * Delta M a (x 1)) * (Real.sin ^ 2) (x 2))
        * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2) /
        (Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_130 M a x) x
/-- The closed symbol `Γ^1_{33}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_133 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 1 3 3
      = ((-Delta M a (x 1)) * (Real.sin ^ 2) (x 2))
        * (x 1 * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))
          + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
        (Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_133 M a x) x
/-- The closed symbol `Γ^2_{00}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_200 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 0 0
      = (((-2 * M * a ^ 2) * x 1) * Real.sin (x 2)) * Real.cos (x 2) /
        (Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_200 M a x) x
/-- The closed symbol `Γ^2_{03}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_203 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 0 3
      = ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2)) /
        (Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_203 M a x) x
/-- The closed symbol `Γ^2_{11}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_211 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 1 1
      = a ^ 2 * (Real.sin (x 2) * Real.cos (x 2)) /
        (Sigma a (x 1) (x 2) * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_211 M a x) x
/-- The closed symbol `Γ^2_{12}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_212 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 1 2
      = x 1 / Sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_212 M a x) x
/-- The closed symbol `Γ^2_{21}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_221 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 2 1
      = x 1 / Sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_221 M a x) x
/-- The closed symbol `Γ^2_{22}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_222 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 2 2
      = -a ^ 2 * (Real.sin (x 2) * Real.cos (x 2)) / Sigma a (x 1) (x 2) := by
  exact congrFun (kerrChristoffelClosed_fun_222 M a x) x
/-- The closed symbol `Γ^2_{30}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_230 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 3 0
      = ((((2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2)) /
        (Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_230 M a x) x
/-- The closed symbol `Γ^2_{33}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_233 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 2 3 3
      = ((-Real.sin (x 2)) * Real.cos (x 2))
        * (((2 * M * a ^ 2 * x 1) * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            * (Real.sin ^ 2) (x 2)
            + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * Sigma a (x 1) (x 2)) /
        (Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))) := by
  exact congrFun (kerrChristoffelClosed_fun_233 M a x) x
/-- The closed symbol `Γ^3_{01}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_301 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 0 1
      = ((-M * a * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        * (2 * M * x 1 + (Delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2)))) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_301 M a x) x
/-- The closed symbol `Γ^3_{02}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_302 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 0 2
      = ((((-2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (((2 * M * a ^ 2) * x 1) * (Real.sin ^ 2) (x 2)
          + (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            * (Delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))) /
        (((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) * (Real.sin ^ 2) (x 2)) := by
  exact congrFun (kerrChristoffelClosed_fun_302 M a x) x
/-- The closed symbol `Γ^3_{10}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_310 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 1 0
      = ((-M * a * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
        * (2 * M * x 1 + (Delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2)))) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_310 M a x) x
/-- The closed symbol `Γ^3_{13}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_313 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 1 3
      = ((Delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))
          * (x 1 * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * x 1) * (Real.sin ^ 2) (x 2)
            * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_313 M a x) x
/-- The closed symbol `Γ^3_{20}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_320 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 2 0
      = ((((-2 * M * a) * x 1) * Real.sin (x 2)) * Real.cos (x 2))
        * (((2 * M * a ^ 2) * x 1) * (Real.sin ^ 2) (x 2)
          + (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            * (Delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))) /
        (((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) * (Real.sin ^ 2) (x 2)) := by
  exact congrFun (kerrChristoffelClosed_fun_320 M a x) x
/-- The closed symbol `Γ^3_{23}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_323 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 2 3
      = (Real.sin (x 2) * Real.cos (x 2))
        * ((4 * M ^ 2 * a ^ 2) * (x 1) ^ 2 * (Real.sin ^ 2) (x 2)
            * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            + (Delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))
              * (((2 * M * a ^ 2 * x 1) * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
                  * (Real.sin ^ 2) (x 2)
                  + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
                + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * Sigma a (x 1) (x 2))) /
        (((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) * (Real.sin ^ 2) (x 2)) := by
  exact congrFun (kerrChristoffelClosed_fun_323 M a x) x
/-- The closed symbol `Γ^3_{31}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_331 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 3 1
      = ((Delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))
          * (x 1 * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2))
            + (M * a ^ 2 * (Real.sin ^ 2) (x 2)) * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2))
          + ((2 * M ^ 2 * a ^ 2) * x 1) * (Real.sin ^ 2) (x 2)
            * (Sigma a (x 1) (x 2) - 2 * (x 1) ^ 2)) /
        ((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) := by
  exact congrFun (kerrChristoffelClosed_fun_331 M a x) x
/-- The closed symbol `Γ^3_{32}` at `x` equals its closed form. -/
theorem kerrChristoffelClosed_val_332 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrChristoffelClosed M a x 3 3 2
      = (Real.sin (x 2) * Real.cos (x 2))
        * ((4 * M ^ 2 * a ^ 2) * (x 1) ^ 2 * (Real.sin ^ 2) (x 2)
            * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
            + (Delta M a (x 1) - a ^ 2 * (Real.sin ^ 2) (x 2))
              * (((2 * M * a ^ 2 * x 1) * (Sigma a (x 1) (x 2) + a ^ 2 * (Real.sin ^ 2) (x 2))
                  * (Real.sin ^ 2) (x 2)
                  + ((x 1) ^ 2 + a ^ 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
                + (2 * M * a ^ 2 * x 1) * (Real.sin ^ 2) (x 2) * Sigma a (x 1) (x 2))) /
        (((Sigma a (x 1) (x 2) * (Sigma a (x 1) (x 2) * Sigma a (x 1) (x 2)))
          * Delta M a (x 1)) * (Real.sin ^ 2) (x 2)) := by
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

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (0, 0). -/
theorem kerrRicci_eq_zero_00 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 0 0 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals simp only [fderiv_100_r M a hM ha hx, fderiv_200_theta M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq, Pi.pow_apply] <;>
    simp only [hc2, hc2'] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (0, 1). -/
theorem kerrRicci_eq_zero_01 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 0 1 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (0, 2). -/
theorem kerrRicci_eq_zero_02 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 0 2 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (0, 3). -/
theorem kerrRicci_eq_zero_03 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 0 3 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (1, 0). -/
theorem kerrRicci_eq_zero_10 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 1 0 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- `Ric = 0`, component (1, 1). -/
theorem kerrRicci_eq_zero_11 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 1 1 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_001_r M a hM ha hx, fderiv_111_r M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx, fderiv_313_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_r M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (1, 2). -/
theorem kerrRicci_eq_zero_12 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 1 2 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (1, 3). -/
theorem kerrRicci_eq_zero_13 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 1 3 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (2, 0). -/
theorem kerrRicci_eq_zero_20 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 2 0 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (2, 1). -/
theorem kerrRicci_eq_zero_21 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 2 1 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (2, 2). -/
theorem kerrRicci_eq_zero_22 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 2 2 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (2, 3). -/
theorem kerrRicci_eq_zero_23 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 2 3 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (3, 0). -/
theorem kerrRicci_eq_zero_30 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 3 0 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (3, 1). -/
theorem kerrRicci_eq_zero_31 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 3 1 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (3, 2). -/
theorem kerrRicci_eq_zero_32 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 3 2 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- `Ric = 0`, component (3, 3). -/
theorem kerrRicci_eq_zero_33 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 3 3 = 0 := by
  have hSig : Sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : Delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2
  have hc2 (u : ℝ) : Real.cos (u * 2) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_two, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq u]
  have hc2' (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [mul_comm 2 u]
    exact hc2 u
  simp only [ricciComponents, riemannComponents, Fin.sum_univ_four]
  all_goals try simp only [fderiv_kerrChristoffel_eq_closed M a hM ha hx,
    ← kerrChristoffelClosed_eq M a hM ha hx]
  all_goals try simp only [fderiv_kerrChristoffelClosed_212_r,
    fderiv_kerrChristoffelClosed_212_theta, fderiv_kerrChristoffelClosed_212_t,
    fderiv_kerrChristoffelClosed_212_phi, kerrChristoffelClosed_fun_221_eq_212]
  all_goals try simp only [
    kerrChristoffelClosed_fun_001, kerrChristoffelClosed_fun_010, kerrChristoffelClosed_fun_002, kerrChristoffelClosed_fun_020,
    kerrChristoffelClosed_fun_013, kerrChristoffelClosed_fun_031, kerrChristoffelClosed_fun_023, kerrChristoffelClosed_fun_032,
    kerrChristoffelClosed_fun_100, kerrChristoffelClosed_fun_103, kerrChristoffelClosed_fun_130, kerrChristoffelClosed_fun_111,
    kerrChristoffelClosed_fun_112, kerrChristoffelClosed_fun_121, kerrChristoffelClosed_fun_122, kerrChristoffelClosed_fun_133,
    kerrChristoffelClosed_fun_200, kerrChristoffelClosed_fun_203, kerrChristoffelClosed_fun_230, kerrChristoffelClosed_fun_211,
    kerrChristoffelClosed_fun_222, kerrChristoffelClosed_fun_233, kerrChristoffelClosed_fun_301, kerrChristoffelClosed_fun_310,
    kerrChristoffelClosed_fun_302, kerrChristoffelClosed_fun_320, kerrChristoffelClosed_fun_313, kerrChristoffelClosed_fun_331,
    kerrChristoffelClosed_fun_323, kerrChristoffelClosed_fun_332, kerrChristoffelClosed_fun_000, kerrChristoffelClosed_fun_003,
    kerrChristoffelClosed_fun_011, kerrChristoffelClosed_fun_012, kerrChristoffelClosed_fun_021, kerrChristoffelClosed_fun_022,
    kerrChristoffelClosed_fun_030, kerrChristoffelClosed_fun_033, kerrChristoffelClosed_fun_101, kerrChristoffelClosed_fun_102,
    kerrChristoffelClosed_fun_110, kerrChristoffelClosed_fun_113, kerrChristoffelClosed_fun_120, kerrChristoffelClosed_fun_123,
    kerrChristoffelClosed_fun_131, kerrChristoffelClosed_fun_132, kerrChristoffelClosed_fun_201, kerrChristoffelClosed_fun_202,
    kerrChristoffelClosed_fun_210, kerrChristoffelClosed_fun_213, kerrChristoffelClosed_fun_220, kerrChristoffelClosed_fun_223,
    kerrChristoffelClosed_fun_231, kerrChristoffelClosed_fun_232, kerrChristoffelClosed_fun_300, kerrChristoffelClosed_fun_303,
    kerrChristoffelClosed_fun_311, kerrChristoffelClosed_fun_312, kerrChristoffelClosed_fun_321, kerrChristoffelClosed_fun_322,
    kerrChristoffelClosed_fun_330, kerrChristoffelClosed_fun_333, kerrChristoffelClosed_val_001, kerrChristoffelClosed_val_002,
    kerrChristoffelClosed_val_010, kerrChristoffelClosed_val_013, kerrChristoffelClosed_val_020, kerrChristoffelClosed_val_023,
    kerrChristoffelClosed_val_031, kerrChristoffelClosed_val_032, kerrChristoffelClosed_val_100, kerrChristoffelClosed_val_103,
    kerrChristoffelClosed_val_111, kerrChristoffelClosed_val_112, kerrChristoffelClosed_val_121, kerrChristoffelClosed_val_122,
    kerrChristoffelClosed_val_130, kerrChristoffelClosed_val_133, kerrChristoffelClosed_val_200, kerrChristoffelClosed_val_203,
    kerrChristoffelClosed_val_211, kerrChristoffelClosed_val_212, kerrChristoffelClosed_val_221, kerrChristoffelClosed_val_222,
    kerrChristoffelClosed_val_230, kerrChristoffelClosed_val_233, kerrChristoffelClosed_val_301, kerrChristoffelClosed_val_302,
    kerrChristoffelClosed_val_310, kerrChristoffelClosed_val_313, kerrChristoffelClosed_val_320, kerrChristoffelClosed_val_323,
    kerrChristoffelClosed_val_331, kerrChristoffelClosed_val_332, kerrChristoffelClosed_val_000, kerrChristoffelClosed_val_003,
    kerrChristoffelClosed_val_011, kerrChristoffelClosed_val_012, kerrChristoffelClosed_val_021, kerrChristoffelClosed_val_022,
    kerrChristoffelClosed_val_030, kerrChristoffelClosed_val_033, kerrChristoffelClosed_val_101, kerrChristoffelClosed_val_102,
    kerrChristoffelClosed_val_110, kerrChristoffelClosed_val_113, kerrChristoffelClosed_val_120, kerrChristoffelClosed_val_123,
    kerrChristoffelClosed_val_131, kerrChristoffelClosed_val_132, kerrChristoffelClosed_val_201, kerrChristoffelClosed_val_202,
    kerrChristoffelClosed_val_210, kerrChristoffelClosed_val_213, kerrChristoffelClosed_val_220, kerrChristoffelClosed_val_223,
    kerrChristoffelClosed_val_231, kerrChristoffelClosed_val_232, kerrChristoffelClosed_val_300, kerrChristoffelClosed_val_303,
    kerrChristoffelClosed_val_311, kerrChristoffelClosed_val_312, kerrChristoffelClosed_val_321, kerrChristoffelClosed_val_322,
    kerrChristoffelClosed_val_330, kerrChristoffelClosed_val_333
  ]
  all_goals try simp only [
    fderiv_neg_a2sc_div_sigma_r, fderiv_neg_a2sc_div_sigma_theta, fderiv_neg_a2sc_div_sigma_t, fderiv_neg_a2sc_div_sigma_phi,
    fderiv_a2sc_div_sigmaDelta_r, fderiv_a2sc_div_sigmaDelta_theta, fderiv_a2sc_div_sigmaDelta_t, fderiv_a2sc_div_sigmaDelta_phi,
    fderiv_111_r, fderiv_111_theta, fderiv_111_t, fderiv_111_phi,
    fderiv_neg_rDelta_div_sigma_r, fderiv_neg_rDelta_div_sigma_theta, fderiv_neg_rDelta_div_sigma_t, fderiv_neg_rDelta_div_sigma_phi,
    fderiv_100_r, fderiv_100_theta, fderiv_100_t, fderiv_100_phi,
    fderiv_103_r, fderiv_103_theta, fderiv_103_t, fderiv_103_phi,
    fderiv_200_r, fderiv_200_theta, fderiv_200_t, fderiv_200_phi,
    fderiv_203_r, fderiv_203_theta, fderiv_203_t, fderiv_203_phi,
    fderiv_133_r, fderiv_133_theta, fderiv_133_t, fderiv_133_phi,
    fderiv_233_r, fderiv_233_theta, fderiv_233_t, fderiv_233_phi,
    fderiv_001_r, fderiv_001_theta, fderiv_001_t, fderiv_001_phi,
    fderiv_002_r, fderiv_002_theta, fderiv_002_t, fderiv_002_phi,
    fderiv_313_r, fderiv_313_theta, fderiv_313_t, fderiv_313_phi,
    fderiv_323_r, fderiv_323_theta, fderiv_323_t, fderiv_323_phi,
    fderiv_013_t, fderiv_013_phi, fderiv_023_t, fderiv_023_phi,
    fderiv_301_t, fderiv_301_phi, fderiv_302_t, fderiv_302_phi,
    fderiv_const_apply, ContinuousLinearMap.zero_apply
  ]
  all_goals try simp only [← kerrChristoffelClosed_fun_212 M a x]
  all_goals simp only [fderiv_neg_a2sc_div_sigma_r M a hM ha hx, fderiv_neg_a2sc_div_sigma_theta M a hM ha hx,
    fderiv_neg_a2sc_div_sigma_t M a hM ha hx, fderiv_neg_a2sc_div_sigma_phi M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_r M a hM ha hx, fderiv_a2sc_div_sigmaDelta_theta M a hM ha hx,
    fderiv_a2sc_div_sigmaDelta_t M a hM ha hx, fderiv_a2sc_div_sigmaDelta_phi M a hM ha hx,
    fderiv_111_r M a hM ha hx, fderiv_111_theta M a hM ha hx, fderiv_111_t M a hM ha hx,
    fderiv_111_phi M a hM ha hx, fderiv_neg_rDelta_div_sigma_r M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_theta M a hM ha hx, fderiv_neg_rDelta_div_sigma_t M a hM ha hx,
    fderiv_neg_rDelta_div_sigma_phi M a hM ha hx, fderiv_100_r M a hM ha hx, fderiv_100_theta M a hM ha hx,
    fderiv_100_t M a hM ha hx, fderiv_100_phi M a hM ha hx, fderiv_103_r M a hM ha hx,
    fderiv_103_theta M a hM ha hx, fderiv_103_t M a hM ha hx, fderiv_103_phi M a hM ha hx,
    fderiv_200_r M a hM ha hx, fderiv_200_theta M a hM ha hx, fderiv_200_t M a hM ha hx,
    fderiv_200_phi M a hM ha hx, fderiv_203_r M a hM ha hx, fderiv_203_theta M a hM ha hx,
    fderiv_203_t M a hM ha hx, fderiv_203_phi M a hM ha hx, fderiv_133_r M a hM ha hx,
    fderiv_133_theta M a hM ha hx, fderiv_133_t M a hM ha hx, fderiv_133_phi M a hM ha hx,
    fderiv_233_r M a hM ha hx, fderiv_233_theta M a hM ha hx, fderiv_233_t M a hM ha hx,
    fderiv_233_phi M a hM ha hx, fderiv_001_r M a hM ha hx, fderiv_001_theta M a hM ha hx,
    fderiv_001_t M a hM ha hx, fderiv_001_phi M a hM ha hx, fderiv_002_r M a hM ha hx,
    fderiv_002_theta M a hM ha hx, fderiv_002_t M a hM ha hx, fderiv_002_phi M a hM ha hx,
    fderiv_313_r M a hM ha hx, fderiv_313_theta M a hM ha hx, fderiv_313_t M a hM ha hx,
    fderiv_313_phi M a hM ha hx, fderiv_323_r M a hM ha hx, fderiv_323_theta M a hM ha hx,
    fderiv_323_t M a hM ha hx, fderiv_323_phi M a hM ha hx, fderiv_013_t M a hM ha hx,
    fderiv_013_phi M a hM ha hx, fderiv_023_t M a hM ha hx, fderiv_023_phi M a hM ha hx,
    fderiv_301_t M a hM ha hx, fderiv_301_phi M a hM ha hx, fderiv_302_t M a hM ha hx,
    fderiv_302_phi M a hM ha hx, fderiv_kerrChristoffelClosed_212_r M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_theta M a hM ha hx, fderiv_kerrChristoffelClosed_212_t M a hM ha hx,
    fderiv_kerrChristoffelClosed_212_phi M a hM ha hx]
  all_goals field_simp [hSig, hDel, hsin] <;>
    simp only [Sigma, Delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

/-- `Ric = 0` for the Kerr metric on the chart: every Ricci component
vanishes. The Koszul field is switched to the closed form on a neighbourhood,
each derivative is replaced by its closed-form value, and each component
closes by clearing denominators and `ring` after unfolding `Σ` and `Δ`. -/
theorem kerrRicci_eq_zero (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) (j l : Fin 4) :
    ricciComponents 4 (kerrChristoffel M a) x j l = 0 := by
  fin_cases j <;> fin_cases l
  · exact kerrRicci_eq_zero_00 M a hM ha hx
  · exact kerrRicci_eq_zero_01 M a hM ha hx
  · exact kerrRicci_eq_zero_02 M a hM ha hx
  · exact kerrRicci_eq_zero_03 M a hM ha hx
  · exact kerrRicci_eq_zero_10 M a hM ha hx
  · exact kerrRicci_eq_zero_11 M a hM ha hx
  · exact kerrRicci_eq_zero_12 M a hM ha hx
  · exact kerrRicci_eq_zero_13 M a hM ha hx
  · exact kerrRicci_eq_zero_20 M a hM ha hx
  · exact kerrRicci_eq_zero_21 M a hM ha hx
  · exact kerrRicci_eq_zero_22 M a hM ha hx
  · exact kerrRicci_eq_zero_23 M a hM ha hx
  · exact kerrRicci_eq_zero_30 M a hM ha hx
  · exact kerrRicci_eq_zero_31 M a hM ha hx
  · exact kerrRicci_eq_zero_32 M a hM ha hx
  · exact kerrRicci_eq_zero_33 M a hM ha hx

end KerrMetric

#print axioms KerrMetric.rPlus_pos
#print axioms KerrMetric.delta_pos_of_chart
#print axioms KerrMetric.delta_ne_zero_of_chart
#print axioms KerrMetric.sigma_pos_of_chart
#print axioms KerrMetric.sigma_ne_zero_of_chart
#print axioms KerrMetric.kerrComponents_tt
#print axioms KerrMetric.kerrComponents_tphi
#print axioms KerrMetric.kerrComponents_phit
#print axioms KerrMetric.kerrComponents_rr
#print axioms KerrMetric.kerrComponents_theta
#print axioms KerrMetric.kerrComponents_phiphi
#print axioms KerrMetric.kerrComponents_symm
#print axioms KerrMetric.kerrInverseComponents_rr
#print axioms KerrMetric.kerrInverseComponents_theta
#print axioms KerrMetric.kerrInverseComponents_tt
#print axioms KerrMetric.kerrInverseComponents_tphi
#print axioms KerrMetric.kerrInverseComponents_phit
#print axioms KerrMetric.kerrInverseComponents_phiphi
#print axioms KerrMetric.kerrInverseComponents_symm
#print axioms KerrMetric.kerrComponents_mul_inverse_rr
#print axioms KerrMetric.kerrComponents_mul_inverse_theta
#print axioms KerrMetric.kerrChristoffel_torsionFree
#print axioms KerrMetric.hasFDerivAt_comp_proj_closed2
#print axioms KerrMetric.fderiv_sq_coord_one
#print axioms KerrMetric.kerrComponents_mul_sub_sq_tphi
#print axioms KerrMetric.kerrInverse_mul_components
#print axioms KerrMetric.koszul_metricCompatible_of_inverse
#print axioms KerrMetric.kerrChristoffel_metricCompatible
#print axioms KerrMetric.fderiv_comp_proj_apply
#print axioms KerrMetric.fderiv_kerrComponents_theta_r
#print axioms KerrMetric.fderiv_kerrComponents_theta_theta
#print axioms KerrMetric.hasFDerivAt_div
#print axioms KerrMetric.hasFDerivAt_sq_coord
#print axioms KerrMetric.hasFDerivAt_coord
#print axioms KerrMetric.hasFDerivAt_sin_sq_coord
#print axioms KerrMetric.hasFDerivAt_cos_sq_coord
#print axioms KerrMetric.hasFDerivAt_sigma
#print axioms KerrMetric.hasFDerivAt_delta
#print axioms KerrMetric.hasFDerivAt_kerrComponents_rr
#print axioms KerrMetric.fderiv_kerrComponents_rr_r
#print axioms KerrMetric.fderiv_kerrComponents_rr_theta
#print axioms KerrMetric.fderiv_kerrComponents_rr_t
#print axioms KerrMetric.fderiv_kerrComponents_rr_phi
#print axioms KerrMetric.hasFDerivAt_kerrComponents_tt
#print axioms KerrMetric.fderiv_kerrComponents_tt_r
#print axioms KerrMetric.fderiv_kerrComponents_tt_theta
#print axioms KerrMetric.fderiv_kerrComponents_tt_t
#print axioms KerrMetric.fderiv_kerrComponents_tt_phi
#print axioms KerrMetric.hasFDerivAt_kerrComponents_tphi
#print axioms KerrMetric.fderiv_kerrComponents_tphi_r
#print axioms KerrMetric.fderiv_kerrComponents_tphi_theta
#print axioms KerrMetric.fderiv_kerrComponents_tphi_t
#print axioms KerrMetric.fderiv_kerrComponents_tphi_phi
#print axioms KerrMetric.hasFDerivAt_kerrComponents_phiphi
#print axioms KerrMetric.fderiv_kerrComponents_phiphi_r
#print axioms KerrMetric.fderiv_kerrComponents_phiphi_theta
#print axioms KerrMetric.fderiv_kerrComponents_phiphi_t
#print axioms KerrMetric.fderiv_kerrComponents_phiphi_phi
#print axioms KerrMetric.fderiv_kerrComponents_theta_t
#print axioms KerrMetric.fderiv_kerrComponents_theta_phi
#print axioms KerrMetric.fderiv_kerrComponents_phit_r
#print axioms KerrMetric.fderiv_kerrComponents_phit_theta
#print axioms KerrMetric.fderiv_kerrComponents_phit_t
#print axioms KerrMetric.fderiv_kerrComponents_phit_phi
#print axioms KerrMetric.kerrComponents_eq_zero_of_ne
#print axioms KerrMetric.fderiv_kerrComponents_eq_zero
#print axioms KerrMetric.fderiv_kerrComponents
#print axioms KerrMetric.kerrInverseComponents_eq_zero_of_ne
#print axioms KerrMetric.kerrChristoffelClosed_eq
#print axioms KerrMetric.hasFDerivAt_sin_coord
#print axioms KerrMetric.hasFDerivAt_cos_coord
#print axioms KerrMetric.hasFDerivAt_sin_cos_coord
#print axioms KerrMetric.kerrChristoffelClosed_symm
#print axioms KerrMetric.hasFDerivAt_kerrChristoffelClosed_212
#print axioms KerrMetric.fderiv_kerrChristoffelClosed_212_r
#print axioms KerrMetric.fderiv_kerrChristoffelClosed_212_theta
#print axioms KerrMetric.fderiv_kerrChristoffelClosed_212_t
#print axioms KerrMetric.fderiv_kerrChristoffelClosed_212_phi
#print axioms KerrMetric.hasFDerivAt_neg_a2sc_div_sigma
#print axioms KerrMetric.hasFDerivAt_a2sc_div_sigmaDelta
#print axioms KerrMetric.hasFDerivAt_111
#print axioms KerrMetric.hasFDerivAt_neg_rDelta_div_sigma
#print axioms KerrMetric.kerrChristoffelClosed_fun_112
#print axioms KerrMetric.kerrChristoffelClosed_fun_121
#print axioms KerrMetric.kerrChristoffelClosed_fun_222
#print axioms KerrMetric.kerrChristoffelClosed_fun_211
#print axioms KerrMetric.kerrChristoffelClosed_fun_111
#print axioms KerrMetric.kerrChristoffelClosed_fun_122
#print axioms KerrMetric.fderiv_neg_a2sc_div_sigma_r
#print axioms KerrMetric.fderiv_neg_a2sc_div_sigma_theta
#print axioms KerrMetric.fderiv_neg_a2sc_div_sigma_t
#print axioms KerrMetric.fderiv_neg_a2sc_div_sigma_phi
#print axioms KerrMetric.fderiv_a2sc_div_sigmaDelta_r
#print axioms KerrMetric.fderiv_a2sc_div_sigmaDelta_theta
#print axioms KerrMetric.fderiv_a2sc_div_sigmaDelta_t
#print axioms KerrMetric.fderiv_a2sc_div_sigmaDelta_phi
#print axioms KerrMetric.fderiv_111_r
#print axioms KerrMetric.fderiv_111_theta
#print axioms KerrMetric.fderiv_111_t
#print axioms KerrMetric.fderiv_111_phi
#print axioms KerrMetric.fderiv_neg_rDelta_div_sigma_r
#print axioms KerrMetric.fderiv_neg_rDelta_div_sigma_theta
#print axioms KerrMetric.fderiv_neg_rDelta_div_sigma_t
#print axioms KerrMetric.fderiv_neg_rDelta_div_sigma_phi
#print axioms KerrMetric.hasFDerivAt_sigmaSq
#print axioms KerrMetric.hasFDerivAt_sigmaCub
#print axioms KerrMetric.hasFDerivAt_E
#print axioms KerrMetric.hasFDerivAt_S2
#print axioms KerrMetric.hasFDerivAt_A
#print axioms KerrMetric.hasFDerivAt_100
#print axioms KerrMetric.hasFDerivAt_103
#print axioms KerrMetric.hasFDerivAt_200
#print axioms KerrMetric.kerrChristoffelClosed_fun_100
#print axioms KerrMetric.kerrChristoffelClosed_fun_103
#print axioms KerrMetric.kerrChristoffelClosed_fun_130
#print axioms KerrMetric.kerrChristoffelClosed_fun_200
#print axioms KerrMetric.fderiv_100_r
#print axioms KerrMetric.fderiv_100_theta
#print axioms KerrMetric.fderiv_100_t
#print axioms KerrMetric.fderiv_100_phi
#print axioms KerrMetric.fderiv_103_r
#print axioms KerrMetric.fderiv_103_theta
#print axioms KerrMetric.fderiv_103_t
#print axioms KerrMetric.fderiv_103_phi
#print axioms KerrMetric.fderiv_200_r
#print axioms KerrMetric.fderiv_200_theta
#print axioms KerrMetric.fderiv_200_t
#print axioms KerrMetric.fderiv_200_phi
#print axioms KerrMetric.hasFDerivAt_W
#print axioms KerrMetric.hasFDerivAt_V
#print axioms KerrMetric.hasFDerivAt_203
#print axioms KerrMetric.kerrChristoffelClosed_fun_203
#print axioms KerrMetric.kerrChristoffelClosed_fun_230
#print axioms KerrMetric.kerrChristoffelClosed_fun_133
#print axioms KerrMetric.kerrChristoffelClosed_fun_233
#print axioms KerrMetric.fderiv_203_r
#print axioms KerrMetric.fderiv_203_theta
#print axioms KerrMetric.fderiv_203_t
#print axioms KerrMetric.fderiv_203_phi
#print axioms KerrMetric.fderiv_133_r
#print axioms KerrMetric.fderiv_133_theta
#print axioms KerrMetric.fderiv_133_t
#print axioms KerrMetric.fderiv_133_phi
#print axioms KerrMetric.fderiv_233_r
#print axioms KerrMetric.fderiv_233_theta
#print axioms KerrMetric.fderiv_233_t
#print axioms KerrMetric.fderiv_233_phi
#print axioms KerrMetric.hasFDerivAt_B
#print axioms KerrMetric.hasFDerivAt_Dm
#print axioms KerrMetric.hasFDerivAt_sigmaCubDelta
#print axioms KerrMetric.hasFDerivAt_sigmaCubDeltaS2
#print axioms KerrMetric.kerrChristoffelClosed_fun_001
#print axioms KerrMetric.kerrChristoffelClosed_fun_010
#print axioms KerrMetric.fderiv_001_r
#print axioms KerrMetric.fderiv_001_theta
#print axioms KerrMetric.fderiv_001_t
#print axioms KerrMetric.fderiv_001_phi
#print axioms KerrMetric.kerrChristoffelClosed_fun_002
#print axioms KerrMetric.kerrChristoffelClosed_fun_020
#print axioms KerrMetric.fderiv_002_r
#print axioms KerrMetric.fderiv_002_theta
#print axioms KerrMetric.fderiv_002_t
#print axioms KerrMetric.fderiv_002_phi
#print axioms KerrMetric.kerrChristoffelClosed_fun_313
#print axioms KerrMetric.kerrChristoffelClosed_fun_331
#print axioms KerrMetric.fderiv_313_r
#print axioms KerrMetric.fderiv_313_theta
#print axioms KerrMetric.fderiv_313_t
#print axioms KerrMetric.fderiv_313_phi
#print axioms KerrMetric.kerrChristoffelClosed_fun_323
#print axioms KerrMetric.kerrChristoffelClosed_fun_332
#print axioms KerrMetric.fderiv_323_r
#print axioms KerrMetric.fderiv_323_t
#print axioms KerrMetric.fderiv_323_phi
#print axioms KerrMetric.kerrChristoffelClosed_fun_013
#print axioms KerrMetric.kerrChristoffelClosed_fun_031
#print axioms KerrMetric.kerrChristoffelClosed_fun_023
#print axioms KerrMetric.kerrChristoffelClosed_fun_032
#print axioms KerrMetric.kerrChristoffelClosed_fun_301
#print axioms KerrMetric.kerrChristoffelClosed_fun_310
#print axioms KerrMetric.kerrChristoffelClosed_fun_302
#print axioms KerrMetric.kerrChristoffelClosed_fun_320
#print axioms KerrMetric.fderiv_013_t
#print axioms KerrMetric.fderiv_013_phi
#print axioms KerrMetric.fderiv_023_t
#print axioms KerrMetric.fderiv_023_phi
#print axioms KerrMetric.fderiv_301_t
#print axioms KerrMetric.fderiv_301_phi
#print axioms KerrMetric.fderiv_302_t
#print axioms KerrMetric.fderiv_302_phi
#print axioms KerrMetric.isOpen_kerrChart
#print axioms KerrMetric.fderiv_kerrChristoffel_eq_closed
#print axioms KerrMetric.kerrChristoffelClosed_fun_212
#print axioms KerrMetric.kerrChristoffelClosed_fun_221
#print axioms KerrMetric.fderiv_323_theta
#print axioms KerrMetric.kerrChristoffelClosed_fun_221_eq_212
#print axioms KerrMetric.kerrChristoffelClosed_fun_000
#print axioms KerrMetric.kerrChristoffelClosed_fun_003
#print axioms KerrMetric.kerrChristoffelClosed_fun_011
#print axioms KerrMetric.kerrChristoffelClosed_fun_012
#print axioms KerrMetric.kerrChristoffelClosed_fun_021
#print axioms KerrMetric.kerrChristoffelClosed_fun_022
#print axioms KerrMetric.kerrChristoffelClosed_fun_030
#print axioms KerrMetric.kerrChristoffelClosed_fun_033
#print axioms KerrMetric.kerrChristoffelClosed_fun_101
#print axioms KerrMetric.kerrChristoffelClosed_fun_102
#print axioms KerrMetric.kerrChristoffelClosed_fun_110
#print axioms KerrMetric.kerrChristoffelClosed_fun_113
#print axioms KerrMetric.kerrChristoffelClosed_fun_120
#print axioms KerrMetric.kerrChristoffelClosed_fun_123
#print axioms KerrMetric.kerrChristoffelClosed_fun_131
#print axioms KerrMetric.kerrChristoffelClosed_fun_132
#print axioms KerrMetric.kerrChristoffelClosed_fun_201
#print axioms KerrMetric.kerrChristoffelClosed_fun_202
#print axioms KerrMetric.kerrChristoffelClosed_fun_210
#print axioms KerrMetric.kerrChristoffelClosed_fun_213
#print axioms KerrMetric.kerrChristoffelClosed_fun_220
#print axioms KerrMetric.kerrChristoffelClosed_fun_223
#print axioms KerrMetric.kerrChristoffelClosed_fun_231
#print axioms KerrMetric.kerrChristoffelClosed_fun_232
#print axioms KerrMetric.kerrChristoffelClosed_fun_300
#print axioms KerrMetric.kerrChristoffelClosed_fun_303
#print axioms KerrMetric.kerrChristoffelClosed_fun_311
#print axioms KerrMetric.kerrChristoffelClosed_fun_312
#print axioms KerrMetric.kerrChristoffelClosed_fun_321
#print axioms KerrMetric.kerrChristoffelClosed_fun_322
#print axioms KerrMetric.kerrChristoffelClosed_fun_330
#print axioms KerrMetric.kerrChristoffelClosed_fun_333
#print axioms KerrMetric.kerrChristoffelClosed_val_001
#print axioms KerrMetric.kerrChristoffelClosed_val_002
#print axioms KerrMetric.kerrChristoffelClosed_val_010
#print axioms KerrMetric.kerrChristoffelClosed_val_013
#print axioms KerrMetric.kerrChristoffelClosed_val_020
#print axioms KerrMetric.kerrChristoffelClosed_val_023
#print axioms KerrMetric.kerrChristoffelClosed_val_031
#print axioms KerrMetric.kerrChristoffelClosed_val_032
#print axioms KerrMetric.kerrChristoffelClosed_val_100
#print axioms KerrMetric.kerrChristoffelClosed_val_103
#print axioms KerrMetric.kerrChristoffelClosed_val_111
#print axioms KerrMetric.kerrChristoffelClosed_val_112
#print axioms KerrMetric.kerrChristoffelClosed_val_121
#print axioms KerrMetric.kerrChristoffelClosed_val_122
#print axioms KerrMetric.kerrChristoffelClosed_val_130
#print axioms KerrMetric.kerrChristoffelClosed_val_133
#print axioms KerrMetric.kerrChristoffelClosed_val_200
#print axioms KerrMetric.kerrChristoffelClosed_val_203
#print axioms KerrMetric.kerrChristoffelClosed_val_211
#print axioms KerrMetric.kerrChristoffelClosed_val_212
#print axioms KerrMetric.kerrChristoffelClosed_val_221
#print axioms KerrMetric.kerrChristoffelClosed_val_222
#print axioms KerrMetric.kerrChristoffelClosed_val_230
#print axioms KerrMetric.kerrChristoffelClosed_val_233
#print axioms KerrMetric.kerrChristoffelClosed_val_301
#print axioms KerrMetric.kerrChristoffelClosed_val_302
#print axioms KerrMetric.kerrChristoffelClosed_val_310
#print axioms KerrMetric.kerrChristoffelClosed_val_313
#print axioms KerrMetric.kerrChristoffelClosed_val_320
#print axioms KerrMetric.kerrChristoffelClosed_val_323
#print axioms KerrMetric.kerrChristoffelClosed_val_331
#print axioms KerrMetric.kerrChristoffelClosed_val_332
#print axioms KerrMetric.kerrChristoffelClosed_val_000
#print axioms KerrMetric.kerrChristoffelClosed_val_003
#print axioms KerrMetric.kerrChristoffelClosed_val_011
#print axioms KerrMetric.kerrChristoffelClosed_val_012
#print axioms KerrMetric.kerrChristoffelClosed_val_021
#print axioms KerrMetric.kerrChristoffelClosed_val_022
#print axioms KerrMetric.kerrChristoffelClosed_val_030
#print axioms KerrMetric.kerrChristoffelClosed_val_033
#print axioms KerrMetric.kerrChristoffelClosed_val_101
#print axioms KerrMetric.kerrChristoffelClosed_val_102
#print axioms KerrMetric.kerrChristoffelClosed_val_110
#print axioms KerrMetric.kerrChristoffelClosed_val_113
#print axioms KerrMetric.kerrChristoffelClosed_val_120
#print axioms KerrMetric.kerrChristoffelClosed_val_123
#print axioms KerrMetric.kerrChristoffelClosed_val_131
#print axioms KerrMetric.kerrChristoffelClosed_val_132
#print axioms KerrMetric.kerrChristoffelClosed_val_201
#print axioms KerrMetric.kerrChristoffelClosed_val_202
#print axioms KerrMetric.kerrChristoffelClosed_val_210
#print axioms KerrMetric.kerrChristoffelClosed_val_213
#print axioms KerrMetric.kerrChristoffelClosed_val_220
#print axioms KerrMetric.kerrChristoffelClosed_val_223
#print axioms KerrMetric.kerrChristoffelClosed_val_231
#print axioms KerrMetric.kerrChristoffelClosed_val_232
#print axioms KerrMetric.kerrChristoffelClosed_val_300
#print axioms KerrMetric.kerrChristoffelClosed_val_303
#print axioms KerrMetric.kerrChristoffelClosed_val_311
#print axioms KerrMetric.kerrChristoffelClosed_val_312
#print axioms KerrMetric.kerrChristoffelClosed_val_321
#print axioms KerrMetric.kerrChristoffelClosed_val_322
#print axioms KerrMetric.kerrChristoffelClosed_val_330
#print axioms KerrMetric.kerrChristoffelClosed_val_333
#print axioms KerrMetric.kerrRicci_eq_zero_00
#print axioms KerrMetric.kerrRicci_eq_zero_01
#print axioms KerrMetric.kerrRicci_eq_zero_02
#print axioms KerrMetric.kerrRicci_eq_zero_03
#print axioms KerrMetric.kerrRicci_eq_zero_10
#print axioms KerrMetric.kerrRicci_eq_zero_11
#print axioms KerrMetric.kerrRicci_eq_zero_12
#print axioms KerrMetric.kerrRicci_eq_zero_13
#print axioms KerrMetric.kerrRicci_eq_zero_20
#print axioms KerrMetric.kerrRicci_eq_zero_21
#print axioms KerrMetric.kerrRicci_eq_zero_22
#print axioms KerrMetric.kerrRicci_eq_zero_23
#print axioms KerrMetric.kerrRicci_eq_zero_30
#print axioms KerrMetric.kerrRicci_eq_zero_31
#print axioms KerrMetric.kerrRicci_eq_zero_32
#print axioms KerrMetric.kerrRicci_eq_zero_33
#print axioms KerrMetric.kerrRicci_eq_zero
