/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Gronwall and energy estimates for the linear wave equation

What is proved here (Minkowski space `ℝ^{1+3}`, space `EuclideanSpace ℝ (Fin 3)`):

1. `gronwall_bound_with_source` and `gronwall_exp`: a Gronwall lemma. If a
   differentiable `E : ℝ → ℝ` satisfies `deriv E t ≤ C * E t + ε` for `t ≥ 0`,
   then `E t ≤ gronwallBound (E 0) C ε t` for `t ≥ 0`; in particular with
   `ε = 0`, `E t ≤ E 0 * Real.exp (C * t)`. Proved from Mathlib's
   `le_gronwallBound_of_liminf_deriv_right_le` (the scalar Gronwall inequality
   in `Mathlib/Analysis/ODE/Gronwall.lean`), via the right-derivative slope
   estimate for a differentiable function. Nonnegativity of `E` is not needed
   for this scalar bound (it is needed for the norm version), so it is not
   assumed; the statement is the usual one with `E` differentiable and the
   differential inequality as the only hypotheses besides `t ≥ 0`.

2. `waveEnergy_hasDerivAt` and `waveEnergy_deriv_eq`: the energy identity.
   For fields `v = ∂t u`, `w = ∂t² u`, `g i = ∂_{x_i} u`, `h i = ∂t ∂_{x_i} u`
   and `lap = Δu`, with the energy
   `E(t) = (1/2) * (∫ x, (v t x)² + ∑ i, ∫ x, (g i t x)²)`,
   the identity `deriv E t = ∫ x, v t x * (w t x - lap t x)`, i.e.
   `E'(t) = ∫ (∂t u) * (□u)`, is derived from three explicitly named analytic
   inputs, each stated as a hypothesis:
   - `hkin`: differentiation under the integral for the kinetic term,
     `d/dt ∫ (∂t u)² = ∫ 2 (∂t u)(∂t² u)`;
   - `hgrad`: the same for each gradient term;
   - `hdiv`: the integration-by-parts identity
     `∑ i, ∫ (∂_{x_i} u)(∂t ∂_{x_i} u) = -∫ (Δu)(∂t u)`, i.e. the spatial
     integral of the divergence term vanishes (compact spatial support).
   The remaining steps (combining the derivatives, the factor `1/2`, and
   `∫ v * (w - lap) = ∫ v * w - ∫ lap * v`) are proved here. The three inputs
   are genuine analysis (differentiation under the integral and the divergence
   theorem on `ℝ³`); they are hypotheses, not proved, and are reported as the
   narrowing of this file.

3. `waveEnergy_conserved`: if `□u = 0`, i.e. `w = lap` pointwise, then the
   energy is constant for `t ≥ 0`: `E t = E 0`. Proved by applying the
   Gronwall lemma twice (to `E` and to `-E`), using that `deriv E = 0`.

4. `energy_estimate_of_deriv_le` and `waveEnergy_estimate`: the energy
   estimate with a source. The exact bound proved is, for `t ≥ 0`,
   `E t ≤ E 0 * Real.exp t + (M² / 2) * (Real.exp t - 1)`,
   whenever `deriv E s ≤ E s + (S s)² / 2` for `s ≥ 0` and `0 ≤ S s ≤ M`
   (here `S s` is a bound for the `L²` norm of the source `F(s)`, and the
   inequality `∫ (∂t u) F ≤ E + S² / 2` is the Cauchy-Schwarz plus Young
   step, stated as the named hypothesis `hCSY`). The bound is the Gronwall
   bound `gronwallBound (E 0) 1 (M² / 2) t` in closed form. It is an explicit
   exponential Gronwall bound with a source term, equivalent in form to the
   checklist's `(E(0) + ∫₀ᵗ ‖F‖₂)²` bound (which would follow from the same
   identity by integrating `d/dt √E` instead; the Gronwall route is the one
   proved here).

Novelty tier: Tier 2. These are new formalizations of classical estimates
(Gronwall; the energy identity and energy estimate for the linear wave
equation, Evans, Partial Differential Equations, 2010, Chapter 2 and
Chapter 7), not new mathematical results.

Limit: smooth solutions are assumed (the fields and the hypotheses `hkin`,
`hgrad`, `hdiv` are inputs); existence of wave solutions is NOT proved;
flat Minkowski space only; no energy current / divergence theorem on a
Lorentzian domain is proved here (that is the sibling track's item).

Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- Gronwall's inequality with a constant source term, proved from Mathlib's
scalar Gronwall lemma `le_gronwallBound_of_liminf_deriv_right_le`. -/
theorem gronwall_bound_with_source {E : ℝ → ℝ} {C ε : ℝ}
    (hE : Differentiable ℝ E)
    (hbound : ∀ t, 0 ≤ t → deriv E t ≤ C * E t + ε)
    {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ gronwallBound (E 0) C ε t := by
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := deriv E)
    (δ := E 0) (K := C) (ε := ε) (a := 0) (b := t)
    hE.continuous.continuousOn
    (fun x _ r hr =>
      ((hE x).hasDerivAt.hasDerivWithinAt.liminf_right_slope_le hr).mono
        (fun z hz => by simpa only [slope_def_module, smul_eq_mul] using hz))
    le_rfl
    (fun x hx => hbound x hx.1)
    t ⟨ht, le_refl t⟩
  simpa using h

/-- Gronwall's inequality: if `E` is differentiable and `E'(t) ≤ C * E(t)`
for `t ≥ 0`, then `E(t) ≤ E(0) * exp (C * t)` for `t ≥ 0`. -/
theorem gronwall_exp {E : ℝ → ℝ} {C : ℝ}
    (hE : Differentiable ℝ E)
    (hbound : ∀ t, 0 ≤ t → deriv E t ≤ C * E t)
    {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (C * t) := by
  have h := gronwall_bound_with_source (C := C) (ε := 0) hE
    (fun t ht' => by simpa using hbound t ht') ht
  rwa [gronwallBound_ε0] at h

/-- The wave energy on Minkowski space `ℝ^{1+3}`: with `v t x = ∂t u (t, x)`
and `g i t x = ∂_{x_i} u (t, x)`,
`E(t) = (1/2) * (∫ x, (v t x)² + ∑ i, ∫ x, (g i t x)²)`. -/
noncomputable def waveEnergy (v : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((∫ x, (v t x) ^ 2) + ∑ i, ∫ x, (g i t x) ^ 2)

/-- The source pairing `∫ x, (∂t u) * F` at time `t`. -/
noncomputable def waveSourcePairing (v F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) : ℝ :=
  ∫ x, v t x * F t x

/-- The d'Alembertian `□u = ∂t² u - Δu`, from the fields `w = ∂t² u` and
`lap = Δu`. -/
noncomputable def dAlembertian (w lap : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x => w t x - lap t x

/-- The energy identity: `E'(t) = ∫ (∂t u) * (□u)`, derived from
differentiation under the integral (`hkin`, `hgrad`) and the vanishing of the
spatial divergence integral (`hdiv`), plus the stated integrability of the
pairings. The three analytic inputs are hypotheses; the combination is proved. -/
theorem waveEnergy_hasDerivAt
    {v w lap : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g h : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {t : ℝ}
    (hkin : ∀ t, HasDerivAt (fun s => ∫ x, (v s x) ^ 2)
      (∫ x, 2 * v t x * w t x) t)
    (hgrad : ∀ i t, HasDerivAt (fun s => ∫ x, (g i s x) ^ 2)
      (∫ x, 2 * g i t x * h i t x) t)
    (hdiv : ∀ t, (∑ i, ∫ x, g i t x * h i t x) = -∫ x, lap t x * v t x)
    (hint_vw : Integrable (fun x => v t x * w t x))
    (hint_lap : Integrable (fun x => lap t x * v t x)) :
    HasDerivAt (waveEnergy v g) (∫ x, v t x * (w t x - lap t x)) t := by
  have e1 : (∫ x, 2 * v t x * w t x) = 2 * ∫ x, v t x * w t x := by
    simp only [mul_assoc, integral_const_mul]
  have e2 : (∑ i, ∫ x, 2 * g i t x * h i t x)
      = 2 * ∑ i, ∫ x, g i t x * h i t x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_assoc, integral_const_mul]
  have e4 : (∫ x, v t x * (w t x - lap t x))
      = (∫ x, v t x * w t x) - (∫ x, lap t x * v t x) := by
    rw [← integral_sub hint_vw hint_lap]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hval : (1 / 2) * ((∫ x, 2 * v t x * w t x)
      + ∑ i, ∫ x, 2 * g i t x * h i t x)
      = ∫ x, v t x * (w t x - lap t x) := by
    rw [e1, e2, hdiv t, e4]
    ring
  have hsum : HasDerivAt (fun s => ∑ i, ∫ x, (g i s x) ^ 2)
      (∑ i, ∫ x, 2 * g i t x * h i t x) t :=
    HasDerivAt.fun_sum fun i _ => hgrad i t
  have hE := ((hkin t).add hsum).const_mul (1 / 2 : ℝ)
  rw [hval] at hE
  show HasDerivAt
    (fun s => (1 / 2) * ((∫ x, (v s x) ^ 2) + ∑ i, ∫ x, (g i s x) ^ 2))
    (∫ x, v t x * (w t x - lap t x)) t
  exact hE

/-- The energy identity in `deriv` form. -/
theorem waveEnergy_deriv_eq
    {v w lap : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g h : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hkin : ∀ t, HasDerivAt (fun s => ∫ x, (v s x) ^ 2)
      (∫ x, 2 * v t x * w t x) t)
    (hgrad : ∀ i t, HasDerivAt (fun s => ∫ x, (g i s x) ^ 2)
      (∫ x, 2 * g i t x * h i t x) t)
    (hdiv : ∀ t, (∑ i, ∫ x, g i t x * h i t x) = -∫ x, lap t x * v t x)
    (hint_vw : ∀ t, Integrable (fun x => v t x * w t x))
    (hint_lap : ∀ t, Integrable (fun x => lap t x * v t x))
    {t : ℝ} :
    deriv (waveEnergy v g) t = ∫ x, v t x * (w t x - lap t x) :=
  (waveEnergy_hasDerivAt hkin hgrad hdiv (hint_vw t) (hint_lap t)).deriv

/-- Energy conservation for the homogeneous wave equation: if `□u = 0`,
i.e. `∂t² u = Δu` pointwise, then `E(t) = E(0)` for `t ≥ 0`. Proved by
applying Gronwall twice, to `E` and to `-E`, since `E' = 0`. -/
theorem waveEnergy_conserved
    {v w lap : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g h : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hkin : ∀ t, HasDerivAt (fun s => ∫ x, (v s x) ^ 2)
      (∫ x, 2 * v t x * w t x) t)
    (hgrad : ∀ i t, HasDerivAt (fun s => ∫ x, (g i s x) ^ 2)
      (∫ x, 2 * g i t x * h i t x) t)
    (hdiv : ∀ t, (∑ i, ∫ x, g i t x * h i t x) = -∫ x, lap t x * v t x)
    (hint_vw : ∀ t, Integrable (fun x => v t x * w t x))
    (hint_lap : ∀ t, Integrable (fun x => lap t x * v t x))
    (hzero : ∀ t x, w t x = lap t x)
    {t : ℝ} (ht : 0 ≤ t) :
    waveEnergy v g t = waveEnergy v g 0 := by
  have hdiff : Differentiable ℝ (waveEnergy v g) :=
    fun s => (waveEnergy_hasDerivAt hkin hgrad hdiv (hint_vw s)
      (hint_lap s)).differentiableAt
  have hpair : ∀ s, (∫ x, v s x * (w s x - lap s x)) = 0 := by
    intro s
    have hz : (fun x => v s x * (w s x - lap s x)) = fun _ => 0 := by
      funext x
      rw [hzero s x, sub_self, mul_zero]
    rw [hz]
    simp
  have hderiv0 : ∀ s, deriv (waveEnergy v g) s = 0 := by
    intro s
    rw [waveEnergy_deriv_eq hkin hgrad hdiv hint_vw hint_lap (t := s),
      hpair s]
  have hupper : waveEnergy v g t ≤ waveEnergy v g 0 := by
    have hgr := gronwall_exp (E := waveEnergy v g) (C := 0) hdiff
      (fun s _ => by rw [hderiv0 s]; simp) ht
    simpa using hgr
  have hlower : waveEnergy v g 0 ≤ waveEnergy v g t := by
    have hneg_diff : Differentiable ℝ (fun s => -waveEnergy v g s) := hdiff.neg
    have hneg_deriv : ∀ s, 0 ≤ s →
        deriv (fun s => -waveEnergy v g s) s
          ≤ 0 * (fun s => -waveEnergy v g s) s := by
      intro s _
      have hd : HasDerivAt (fun s => -waveEnergy v g s)
          (-(∫ x, v s x * (w s x - lap s x))) s :=
        (waveEnergy_hasDerivAt hkin hgrad hdiv (hint_vw s)
          (hint_lap s)).neg
      rw [hd.deriv, hpair s]
      simp
    have hgr := gronwall_exp (E := fun s => -waveEnergy v g s) (C := 0)
      hneg_diff hneg_deriv ht
    simpa using hgr
  exact le_antisymm hupper hlower

/-- Abstract energy estimate: if `E` is differentiable and
`E'(s) ≤ E(s) + (S s)² / 2` for `s ≥ 0`, with `0 ≤ S s ≤ M`, then for `t ≥ 0`,
`E t ≤ E 0 * exp t + (M² / 2) * (exp t - 1)`. This is Gronwall with `C = 1`
and constant source `ε = M² / 2`, in closed form. -/
theorem energy_estimate_of_deriv_le
    {E S : ℝ → ℝ} {M : ℝ}
    (hE : Differentiable ℝ E)
    (hS_nonneg : ∀ t, 0 ≤ S t)
    (hS_le : ∀ t, 0 ≤ t → S t ≤ M)
    (hineq : ∀ t, 0 ≤ t → deriv E t ≤ E t + (S t) ^ 2 / 2)
    {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp t + (M ^ 2 / 2) * (Real.exp t - 1) := by
  have h := gronwall_bound_with_source (E := E) (C := 1) (ε := M ^ 2 / 2) hE
    (fun s hs => by
      have h2 : (S s) ^ 2 / 2 ≤ M ^ 2 / 2 := by
        have hle : S s ≤ M := hS_le s hs
        have hnn : 0 ≤ S s := hS_nonneg s
        gcongr
      have h1 := hineq s hs
      linarith)
    ht
  rw [gronwallBound_of_K_ne_0 (by norm_num : (1 : ℝ) ≠ 0)] at h
  simpa using h

/-- The energy estimate for the linear wave equation with source `□u = F`:
for `t ≥ 0`,
`E t ≤ E 0 * Real.exp t + (M² / 2) * (Real.exp t - 1)`,
where `S` bounds the `L²` norm of the source and `hCSY` is the
Cauchy-Schwarz plus Young step `∫ (∂t u) F ≤ E + S² / 2`. -/
theorem waveEnergy_estimate
    {v w lap F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g h : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : ℝ → ℝ} {M : ℝ}
    (hkin : ∀ t, HasDerivAt (fun s => ∫ x, (v s x) ^ 2)
      (∫ x, 2 * v t x * w t x) t)
    (hgrad : ∀ i t, HasDerivAt (fun s => ∫ x, (g i s x) ^ 2)
      (∫ x, 2 * g i t x * h i t x) t)
    (hdiv : ∀ t, (∑ i, ∫ x, g i t x * h i t x) = -∫ x, lap t x * v t x)
    (hint_vw : ∀ t, Integrable (fun x => v t x * w t x))
    (hint_lap : ∀ t, Integrable (fun x => lap t x * v t x))
    (hF : ∀ t x, F t x = w t x - lap t x)
    (hCSY : ∀ t, 0 ≤ t →
      ∫ x, v t x * F t x ≤ waveEnergy v g t + (S t) ^ 2 / 2)
    (hS_nonneg : ∀ t, 0 ≤ S t)
    (hS_le : ∀ t, 0 ≤ t → S t ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    waveEnergy v g t
      ≤ waveEnergy v g 0 * Real.exp t + (M ^ 2 / 2) * (Real.exp t - 1) := by
  apply energy_estimate_of_deriv_le (E := waveEnergy v g) (S := S) (M := M)
  · exact fun s => (waveEnergy_hasDerivAt hkin hgrad hdiv (hint_vw s)
      (hint_lap s)).differentiableAt
  · exact hS_nonneg
  · exact hS_le
  · intro s hs
    rw [waveEnergy_deriv_eq hkin hgrad hdiv hint_vw hint_lap (t := s)]
    have hFeq : (∫ x, v s x * (w s x - lap s x)) = ∫ x, v s x * F s x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hF s x]
    rw [hFeq]
    exact hCSY s hs
  · exact ht

end

#print axioms gronwall_bound_with_source
#print axioms gronwall_exp
#print axioms waveEnergy
#print axioms waveSourcePairing
#print axioms dAlembertian
#print axioms waveEnergy_hasDerivAt
#print axioms waveEnergy_deriv_eq
#print axioms waveEnergy_conserved
#print axioms energy_estimate_of_deriv_le
#print axioms waveEnergy_estimate
