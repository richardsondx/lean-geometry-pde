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
import PseudoRiemannian.KerrMetricRicci

/-!
# Kerr metric: Ricci-flat, components (2, 0) to (3, 3), and the theorem

`kerrRicci_eq_zero_20` through `kerrRicci_eq_zero_33`, and the assembled
theorem `kerrRicci_eq_zero`: the Kerr metric is Ricci-flat on the chart.
-/

open Module Finset
open scoped BigOperators

namespace KerrMetric
set_option maxHeartbeats 1000000 in
-- The declaration below expands a large component expression and needs the extra heartbeats to elaborate.
set_option maxRecDepth 2048 in
/-- The `(2, 0)` component of the Kerr Ricci tensor vanishes. -/
theorem kerrRicci_eq_zero_20 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 2 0 = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    fderiv_const_apply, zero_apply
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
    simp only [sigma, delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
-- The declaration below expands a large component expression and needs the extra heartbeats to elaborate.
set_option maxRecDepth 2048 in
/-- The `(2, 1)` component of the Kerr Ricci tensor vanishes. -/
theorem kerrRicci_eq_zero_21 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 2 1 = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    fderiv_const_apply, zero_apply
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
    simp only [sigma, delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
-- The declaration below expands a large component expression and needs the extra heartbeats to elaborate.
set_option maxRecDepth 2048 in
/-- The `(2, 2)` component of the Kerr Ricci tensor vanishes. -/
theorem kerrRicci_eq_zero_22 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 2 2 = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    fderiv_const_apply, zero_apply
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
    simp only [sigma, delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
-- The declaration below expands a large component expression and needs the extra heartbeats to elaborate.
set_option maxRecDepth 2048 in
/-- The `(2, 3)` component of the Kerr Ricci tensor vanishes. -/
theorem kerrRicci_eq_zero_23 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 2 3 = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    fderiv_const_apply, zero_apply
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
    simp only [sigma, delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
-- The declaration below expands a large component expression and needs the extra heartbeats to elaborate.
set_option maxRecDepth 2048 in
/-- The `(3, 0)` component of the Kerr Ricci tensor vanishes. -/
theorem kerrRicci_eq_zero_30 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 3 0 = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    fderiv_const_apply, zero_apply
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
    simp only [sigma, delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
-- The declaration below expands a large component expression and needs the extra heartbeats to elaborate.
set_option maxRecDepth 2048 in
/-- The `(3, 1)` component of the Kerr Ricci tensor vanishes. -/
theorem kerrRicci_eq_zero_31 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 3 1 = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    fderiv_const_apply, zero_apply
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
    simp only [sigma, delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
-- The declaration below expands a large component expression and needs the extra heartbeats to elaborate.
set_option maxRecDepth 2048 in
/-- The `(3, 2)` component of the Kerr Ricci tensor vanishes. -/
theorem kerrRicci_eq_zero_32 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 3 2 = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    fderiv_const_apply, zero_apply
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
    simp only [sigma, delta, Real.cos_sq] <;>
    simp only [hc2, hc2'] <;>
    simp only [Pi.pow_apply] <;>
    ring

set_option maxHeartbeats 1000000 in
-- The declaration below expands a large component expression and needs the extra heartbeats to elaborate.
set_option maxRecDepth 2048 in
/-- The `(3, 3)` component of the Kerr Ricci tensor vanishes. -/
theorem kerrRicci_eq_zero_33 (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    {x : Fin 4 → ℝ} (hx : IsKerrChartPoint M a x) :
    ricciComponents 4 (kerrChristoffel M a) x 3 3 = 0 := by
  have hSig : sigma a (x 1) (x 2) ≠ 0 := sigma_ne_zero_of_chart hM ha hx
  have hDel : delta M a (x 1) ≠ 0 := delta_ne_zero_of_chart hM ha hx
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
    fderiv_const_apply, zero_apply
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
    simp only [sigma, delta, Real.cos_sq] <;>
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
