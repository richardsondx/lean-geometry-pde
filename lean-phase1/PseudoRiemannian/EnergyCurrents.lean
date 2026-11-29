/-
Energy currents and the divergence identity for the wave equation on flat
Minkowski space `ℝ × EuclideanSpace ℝ (Fin 3)`.

Exact statements proved in this file:
- `divergence_identity`: for a `C^2` scalar field `U`, the pointwise identity
  `∂t J⁰ + div J = (∂t U) (□U)`, where `J⁰ = (1/2)((∂t U)^2 + |∇U|^2)` is the
  energy density, `Jⁱ = -(∂t U)(∂i U)` is the energy current, and
  `□U = ∂t^2 U - ΔU` is the wave operator. The proof is real calculus: the
  product rule for the derivatives of `J⁰` and `Jⁱ`, plus symmetry of the
  second derivative (`ContDiffAt.isSymmSndFDerivAt`) for the mixed partials
  `∂t ∂i U = ∂i ∂t U`.
- `integral_deriv_eq_zero_of_compactSupport`: the integral over `ℝ` of the
  derivative of a `C^1` compactly supported function is zero, proved from the
  half-line fundamental theorem of calculus in Mathlib.
- `integral_div_current_eq_zero`: for a `C^2` field with uniform compact
  spatial support, the spatial integral of `div J` vanishes. The proof is
  Fubini: transfer the integral from `EuclideanSpace` to the product
  `ℝ × (Fin 2 → ℝ)` at each coordinate, and use the one-dimensional lemma on
  each slice.
- `integral_identity`: hence, for such fields, `∫ ∂t J⁰ = ∫ (∂t U)(□U)` at
  every time.
- `energy_nonneg`: the energy `E(t) = ∫ J⁰` is nonnegative.
- `energy_eq_zero`: if `E(t) = 0` then `∂t U = 0` and `∇U = 0` almost
  everywhere (in the spatial variable) at that time.

Novelty tier: Tier 2. These are new formalizations of known classical analysis
(the energy identity for the wave equation, Evans, Partial Differential
Equations, 2010, Chapter 2 and Chapter 7). They are the first verified step of
Phase 3, "Energy currents and divergence theorem on Lorentzian domains", not
the phase.

Limit: flat Minkowski space only, smooth (`C^2`) fields with uniform compact
spatial support only. There is no general Lorentzian manifold here, no
divergence theorem on a curved spacetime, and no `W^{1,2}` energy estimate:
the finished `W^{1,2}` slice in `PseudoRiemannian/SobolevSlice.lean` is cited
by name only and is not used, since smooth fields suffice for this file.
Differentiating the energy in time (which would need differentiating under
the integral sign) is not attempted; the integral identity is a fixed-time
spatial identity.

Lean integrity audit: zero placeholders, no axiom beyond propext,
Classical.choice, Quot.sound. Every new theorem and definition below carries
a `#print axioms` line, and the outputs are recorded in the report.
-/

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Lp.PiLp

open MeasureTheory
open Filter
open scoped Topology ContDiff

noncomputable section

/-- Spatial slice: Euclidean 3-space. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- A point of Minkowski space, as a pair (time, space). -/
abbrev Spacetime := ℝ × EuclideanSpace ℝ (Fin 3)

/-- The unit time direction in Minkowski space. -/
def timeDir : Spacetime := (1, 0)

/-- The `i`-th unit spatial direction in Minkowski space. -/
def spaceDir (i : Fin 3) : Spacetime := (0, EuclideanSpace.single i 1)

/-- Time derivative `∂t U`, as the spacetime derivative in the time direction. -/
noncomputable def dtU (U : Spacetime → ℝ) (p : Spacetime) : ℝ := fderiv ℝ U p timeDir

/-- Spatial derivative `∂i U`, as the spacetime derivative in the `i`-th
spatial direction. -/
noncomputable def dU (U : Spacetime → ℝ) (i : Fin 3) (p : Spacetime) : ℝ :=
  fderiv ℝ U p (spaceDir i)

/-- Energy density `J⁰ = (1/2)((∂t U)^2 + |∇U|^2)`. -/
noncomputable def energyDensity (U : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  (1 / 2) * ((dtU U p) ^ 2 + ∑ i : Fin 3, (dU U i p) ^ 2)

/-- Energy current `Jⁱ = -(∂t U)(∂i U)`. -/
noncomputable def energyCurrent (U : Spacetime → ℝ) (i : Fin 3) (p : Spacetime) : ℝ :=
  -(dtU U p * dU U i p)

/-- Wave operator `□U = ∂t^2 U - ΔU`, with `ΔU = ∑ i, ∂i^2 U`. -/
noncomputable def waveOp (U : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  fderiv ℝ (fun q => dtU U q) p timeDir
    - ∑ i : Fin 3, fderiv ℝ (fun q => dU U i q) p (spaceDir i)

/-- Spatial divergence `div J = ∑ i, ∂i Jⁱ`. -/
noncomputable def divCurrent (U : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun q => energyCurrent U i q) p (spaceDir i)

/-- Time derivative `∂t J⁰` of the energy density. -/
noncomputable def dtEnergyDensity (U : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  fderiv ℝ (fun q => energyDensity U q) p timeDir

/-- Energy `E(t) = ∫ J⁰(t, x) dx` at time `t`. -/
noncomputable def energy (U : Spacetime → ℝ) (t : ℝ) : ℝ :=
  ∫ x, energyDensity U (t, x)

/-- Uniform compact spatial support: one compact set `K` contains the spatial
support of `U` at every time. -/
def UniformlyCompactlySupported (U : Spacetime → ℝ) : Prop :=
  ∃ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K ∧ ∀ t x, x ∉ K → U (t, x) = 0

section Derivatives

variable {U : Spacetime → ℝ}

/-- The bundled derivative of a `C^2` field is `C^1`. -/
lemma contDiff_one_fderiv (hU : ContDiff ℝ 2 U) : ContDiff ℝ 1 (fderiv ℝ U) := by
  have h : ContDiff ℝ ((1 : ℕ∞ω) + 1) U := hU
  exact (contDiff_succ_iff_fderiv.mp h).2.2

/-- The time derivative of a `C^2` field is `C^1`. -/
lemma contDiff_one_dtU (hU : ContDiff ℝ 2 U) : ContDiff ℝ 1 (fun q => dtU U q) :=
  (contDiff_one_fderiv hU).clm_apply contDiff_const

/-- Each spatial derivative of a `C^2` field is `C^1`. -/
lemma contDiff_one_dU (hU : ContDiff ℝ 2 U) (i : Fin 3) :
    ContDiff ℝ 1 (fun q => dU U i q) :=
  (contDiff_one_fderiv hU).clm_apply contDiff_const

/-- Each energy current component of a `C^2` field is `C^1`. -/
lemma contDiff_one_energyCurrent (hU : ContDiff ℝ 2 U) (i : Fin 3) :
    ContDiff ℝ 1 (fun q => energyCurrent U i q) :=
  ((contDiff_one_dtU hU).mul (contDiff_one_dU hU i)).neg

/-- The energy density of a `C^2` field is `C^1`. -/
lemma contDiff_one_energyDensity (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (fun q => energyDensity U q) := by
  unfold energyDensity
  apply ContDiff.mul contDiff_const
  apply ContDiff.add
  · exact (contDiff_one_dtU hU).pow 2
  · apply ContDiff.sum
    intro i _
    exact (contDiff_one_dU hU i).pow 2

/-- The time derivative is differentiable at every point. -/
lemma differentiableAt_dtU (hU : ContDiff ℝ 2 U) (p : Spacetime) :
    DifferentiableAt ℝ (fun q => dtU U q) p :=
  (contDiff_one_dtU hU).differentiable one_ne_zero p

/-- Each spatial derivative is differentiable at every point. -/
lemma differentiableAt_dU (hU : ContDiff ℝ 2 U) (p : Spacetime) (i : Fin 3) :
    DifferentiableAt ℝ (fun q => dU U i q) p :=
  (contDiff_one_dU hU i).differentiable one_ne_zero p

/-- The derivative of `∂t U`, applied to a direction `v`, is the second
derivative of `U` in the directions `(v, timeDir)`. -/
lemma fderiv_dtU_apply (hU : ContDiff ℝ 2 U) (p v : Spacetime) :
    fderiv ℝ (fun q => dtU U q) p v = fderiv ℝ (fderiv ℝ U) p v timeDir := by
  have hFc : DifferentiableAt ℝ (fderiv ℝ U) p :=
    (contDiff_one_fderiv hU).differentiable one_ne_zero p
  have h := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ U) (u := fun _ => timeDir) (x := p)
    hFc (differentiableAt_const timeDir)
  have h2 := congrArg (fun L : Spacetime →L[ℝ] ℝ => L v) h
  have hconst : fderiv ℝ (fun _ : Spacetime => timeDir) p = 0 := fderiv_const_apply timeDir
  rw [hconst] at h2
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.add_apply, zero_add] at h2
  exact h2

/-- The derivative of `∂i U`, applied to a direction `v`, is the second
derivative of `U` in the directions `(v, spaceDir i)`. -/
lemma fderiv_dU_apply (hU : ContDiff ℝ 2 U) (p v : Spacetime) (i : Fin 3) :
    fderiv ℝ (fun q => dU U i q) p v = fderiv ℝ (fderiv ℝ U) p v (spaceDir i) := by
  have hFc : DifferentiableAt ℝ (fderiv ℝ U) p :=
    (contDiff_one_fderiv hU).differentiable one_ne_zero p
  have h := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ U) (u := fun _ => spaceDir i) (x := p)
    hFc (differentiableAt_const (spaceDir i))
  have h2 := congrArg (fun L : Spacetime →L[ℝ] ℝ => L v) h
  have hconst : fderiv ℝ (fun _ : Spacetime => spaceDir i) p = 0 :=
    fderiv_const_apply (spaceDir i)
  rw [hconst] at h2
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.add_apply, zero_add] at h2
  exact h2

/-- Mixed partials commute for a `C^2` field: `∂t ∂i U = ∂i ∂t U`. This is
symmetry of the second derivative, `ContDiffAt.isSymmSndFDerivAt`. -/
lemma mixed_partial_eq (hU : ContDiff ℝ 2 U) (p : Spacetime) (i : Fin 3) :
    fderiv ℝ (fun q => dU U i q) p timeDir = fderiv ℝ (fun q => dtU U q) p (spaceDir i) := by
  rw [fderiv_dU_apply hU p timeDir i, fderiv_dtU_apply hU p (spaceDir i)]
  have hsymm : IsSymmSndFDerivAt ℝ U p :=
    hU.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hsymm timeDir (spaceDir i)

end Derivatives

section PointwiseIdentity

variable {U : Spacetime → ℝ}

/-- The pointwise divergence identity for the energy current:
`∂t J⁰ + div J = (∂t U)(□U)`. -/
theorem divergence_identity (hU : ContDiff ℝ 2 U) (p : Spacetime) :
    dtEnergyDensity U p + divCurrent U p = dtU U p * waveOp U p := by
  have hAd : DifferentiableAt ℝ (fun q => dtU U q) p := differentiableAt_dtU hU p
  have hBd : ∀ i, DifferentiableAt ℝ (fun q => dU U i q) p :=
    fun i => differentiableAt_dU hU p i
  -- The wave operator, written with second derivatives.
  have hwave : waveOp U p = fderiv ℝ (fderiv ℝ U) p timeDir timeDir
      - ∑ i, fderiv ℝ (fderiv ℝ U) p (spaceDir i) (spaceDir i) := by
    unfold waveOp
    rw [fderiv_dtU_apply hU p timeDir]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact fderiv_dU_apply hU p (spaceDir i) i
  -- The time derivative of the energy density.
  have hdtJ0 : dtEnergyDensity U p = dtU U p * fderiv ℝ (fderiv ℝ U) p timeDir timeDir
      + ∑ i, dU U i p * fderiv ℝ (fderiv ℝ U) p timeDir (spaceDir i) := by
    have hpow : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => (dU U i q) ^ 2) p := by
      intro i
      exact (hBd i).pow 2
    have hAd2 : DifferentiableAt ℝ (fun q => (dtU U q) ^ 2) p := hAd.pow 2
    have hBd2 : DifferentiableAt ℝ (fun q => ∑ i, (dU U i q) ^ 2) p := by
      apply DifferentiableAt.fun_sum
      intro i _
      exact hpow i
    have hdiff1 : DifferentiableAt ℝ
        (fun q => (dtU U q) ^ 2 + ∑ i, (dU U i q) ^ 2) p :=
      hAd2.add hBd2
    have hf1 : fderiv ℝ (fun q => (dtU U q) ^ 2 + ∑ i, (dU U i q) ^ 2) p =
        (2 * dtU U p) • fderiv ℝ (fun q => dtU U q) p
          + ∑ i, (2 * dU U i p) • fderiv ℝ (fun q => dU U i q) p := by
      rw [show (fun q => (dtU U q) ^ 2 + ∑ i, (dU U i q) ^ 2)
            = (fun q => (dtU U q) ^ 2) + (fun q => ∑ i, (dU U i q) ^ 2) from rfl,
        fderiv_add hAd2 hBd2,
        fderiv_fun_pow 2 hAd, fderiv_fun_sum (u := Finset.univ) (fun i _ => hpow i)]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro i _
        rw [fderiv_fun_pow 2 (hBd i)]
        simp
    have hf0 : fderiv ℝ (fun q => energyDensity U q) p =
        (1 / 2 : ℝ) • ((2 * dtU U p) • fderiv ℝ (fun q => dtU U q) p
          + ∑ i, (2 * dU U i p) • fderiv ℝ (fun q => dU U i q) p) := by
      have h := fderiv_const_mul (𝕜 := ℝ)
        (a := fun q => (dtU U q) ^ 2 + ∑ i, (dU U i q) ^ 2) hdiff1 (1 / 2 : ℝ)
      rw [hf1] at h
      exact h
    have happ := congrArg (fun L : Spacetime →L[ℝ] ℝ => L timeDir) hf0
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul] at happ
    rw [fderiv_dtU_apply hU p timeDir] at happ
    simp only [fderiv_dU_apply hU] at happ
    -- `happ` is now the desired equation up to the factor `1/2`.
    rw [show dtEnergyDensity U p = fderiv ℝ (fun q => energyDensity U q) p timeDir from rfl]
    rw [happ]
    have hsum : (∑ i, (2 * dU U i p) * fderiv ℝ (fderiv ℝ U) p timeDir (spaceDir i))
        = 2 * ∑ i, dU U i p * fderiv ℝ (fderiv ℝ U) p timeDir (spaceDir i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring
  -- The divergence of the current.
  have hdiv : divCurrent U p =
      -(∑ i, dU U i p * fderiv ℝ (fderiv ℝ U) p (spaceDir i) timeDir)
        - dtU U p * (∑ i, fderiv ℝ (fderiv ℝ U) p (spaceDir i) (spaceDir i)) := by
    have hJi : ∀ i, fderiv ℝ (fun q => energyCurrent U i q) p =
        -(dtU U p • fderiv ℝ (fun q => dU U i q) p
          + dU U i p • fderiv ℝ (fun q => dtU U q) p) := by
      intro i
      have h1 : fderiv ℝ (fun q => -(dtU U q * dU U i q)) p =
          -fderiv ℝ (fun q => dtU U q * dU U i q) p :=
        fderiv_neg
      have h2 := fderiv_fun_mul hAd (hBd i)
      rw [show (fun q => energyCurrent U i q) = fun q => -(dtU U q * dU U i q) from rfl,
        h1, h2]
    have hterm : ∀ i, fderiv ℝ (fun q => energyCurrent U i q) p (spaceDir i) =
        -(dtU U p * fderiv ℝ (fderiv ℝ U) p (spaceDir i) (spaceDir i)
          + dU U i p * fderiv ℝ (fderiv ℝ U) p (spaceDir i) timeDir) := by
      intro i
      have h := congrArg (fun L : Spacetime →L[ℝ] ℝ => L (spaceDir i)) (hJi i)
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul] at h
      rw [fderiv_dU_apply hU p (spaceDir i) i, fderiv_dtU_apply hU p (spaceDir i)] at h
      exact h
    unfold divCurrent
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- Assemble: the mixed terms cancel by symmetry of the second derivative.
  have hsym : ∀ i, fderiv ℝ (fderiv ℝ U) p timeDir (spaceDir i)
      = fderiv ℝ (fderiv ℝ U) p (spaceDir i) timeDir := by
    intro i
    rw [← fderiv_dU_apply hU p timeDir i, ← fderiv_dtU_apply hU p (spaceDir i)]
    exact mixed_partial_eq hU p i
  rw [hdtJ0, hdiv, hwave]
  have hsum : ∑ i, dU U i p * fderiv ℝ (fderiv ℝ U) p timeDir (spaceDir i)
      = ∑ i, dU U i p * fderiv ℝ (fderiv ℝ U) p (spaceDir i) timeDir :=
    Finset.sum_congr rfl fun i _ => by rw [hsym i]
  rw [hsum]
  ring

end PointwiseIdentity

section Support

variable {U : Spacetime → ℝ}

/-- A field that is zero on a neighbourhood has zero derivative there. -/
lemma fderiv_eq_zero_of_eventuallyEq_zero {q : Spacetime}
    (h : U =ᶠ[𝓝 q] (0 : Spacetime → ℝ)) : fderiv ℝ U q = 0 := by
  rw [h.fderiv_eq]
  simp

/-- Outside the uniform support set, the field is zero on a whole neighbourhood
of the point. -/
lemma eventuallyEq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) :
    U =ᶠ[𝓝 ((t, x) : Spacetime)] (0 : Spacetime → ℝ) := by
  have hopen : IsOpen (Prod.snd ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage (continuous_snd : Continuous (Prod.snd : Spacetime → EuclideanSpace ℝ (Fin 3)))
  filter_upwards [hopen.mem_nhds (show (t, x) ∈ Prod.snd ⁻¹' Kᶜ from hx)] with q hq
  exact hU0 q.1 q.2 hq

/-- The time derivative vanishes outside the support set. -/
lemma dtU_eq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) : dtU U (t, x) = 0 := by
  have h : fderiv ℝ U (t, x) = 0 := fderiv_eq_zero_of_eventuallyEq_zero
    (eventuallyEq_zero_of_not_mem (t := t) hK hU0 hx)
  show fderiv ℝ U (t, x) timeDir = 0
  rw [h]
  rfl

/-- Each spatial derivative vanishes outside the support set. -/
lemma dU_eq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) (i : Fin 3) :
    dU U i (t, x) = 0 := by
  have h : fderiv ℝ U (t, x) = 0 := fderiv_eq_zero_of_eventuallyEq_zero
    (eventuallyEq_zero_of_not_mem (t := t) hK hU0 hx)
  show fderiv ℝ U (t, x) (spaceDir i) = 0
  rw [h]
  rfl

/-- The energy density vanishes outside the support set. -/
lemma energyDensity_eq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) :
    energyDensity U (t, x) = 0 := by
  unfold energyDensity
  rw [dtU_eq_zero_of_not_mem hK hU0 hx]
  simp [dU_eq_zero_of_not_mem hK hU0 hx]

/-- The derivative of the time derivative vanishes outside the support set. -/
lemma fderiv_dtU_eq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) :
    fderiv ℝ (fun q => dtU U q) (t, x) = 0 := by
  have hopen : IsOpen (Prod.snd ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage (continuous_snd : Continuous (Prod.snd : Spacetime → EuclideanSpace ℝ (Fin 3)))
  have hev : (fun q => dtU U q) =ᶠ[𝓝 ((t, x) : Spacetime)] (0 : Spacetime → ℝ) := by
    filter_upwards [hopen.mem_nhds (show (t, x) ∈ Prod.snd ⁻¹' Kᶜ from hx)] with q hq
    exact dtU_eq_zero_of_not_mem hK hU0 hq
  rw [hev.fderiv_eq]
  simp

/-- The derivative of each spatial derivative vanishes outside the support set. -/
lemma fderiv_dU_eq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) (i : Fin 3) :
    fderiv ℝ (fun q => dU U i q) (t, x) = 0 := by
  have hopen : IsOpen (Prod.snd ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage (continuous_snd : Continuous (Prod.snd : Spacetime → EuclideanSpace ℝ (Fin 3)))
  have hev : (fun q => dU U i q) =ᶠ[𝓝 ((t, x) : Spacetime)] (0 : Spacetime → ℝ) := by
    filter_upwards [hopen.mem_nhds (show (t, x) ∈ Prod.snd ⁻¹' Kᶜ from hx)] with q hq
    exact dU_eq_zero_of_not_mem hK hU0 hq i
  rw [hev.fderiv_eq]
  simp

/-- The wave operator vanishes outside the support set. -/
lemma waveOp_eq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) : waveOp U (t, x) = 0 := by
  unfold waveOp
  rw [fderiv_dtU_eq_zero_of_not_mem hK hU0 hx]
  simp [fderiv_dU_eq_zero_of_not_mem hK hU0 hx]

/-- The time derivative of the energy density vanishes outside the support set. -/
lemma dtEnergyDensity_eq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) :
    dtEnergyDensity U (t, x) = 0 := by
  have hopen : IsOpen (Prod.snd ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage (continuous_snd : Continuous (Prod.snd : Spacetime → EuclideanSpace ℝ (Fin 3)))
  have hev : (fun q => energyDensity U q) =ᶠ[𝓝 ((t, x) : Spacetime)] (0 : Spacetime → ℝ) := by
    filter_upwards [hopen.mem_nhds (show (t, x) ∈ Prod.snd ⁻¹' Kᶜ from hx)] with q hq
    exact energyDensity_eq_zero_of_not_mem hK hU0 hq
  have h : fderiv ℝ (fun q => energyDensity U q) (t, x) =
      fderiv ℝ (0 : Spacetime → ℝ) (t, x) := hev.fderiv_eq
  have h0 : fderiv ℝ (0 : Spacetime → ℝ) (t, x) = 0 := by simp
  show fderiv ℝ (fun q => energyDensity U q) (t, x) timeDir = 0
  rw [h, h0]
  exact ContinuousLinearMap.zero_apply _

/-- The divergence of the current vanishes outside the support set. -/
lemma divCurrent_eq_zero_of_not_mem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hU0 : ∀ t x, x ∉ K → U (t, x) = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) : divCurrent U (t, x) = 0 := by
  have hopen : IsOpen (Prod.snd ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage (continuous_snd : Continuous (Prod.snd : Spacetime → EuclideanSpace ℝ (Fin 3)))
  have hev : ∀ i : Fin 3, (fun q => energyCurrent U i q) =ᶠ[𝓝 ((t, x) : Spacetime)]
      (0 : Spacetime → ℝ) := by
    intro i
    filter_upwards [hopen.mem_nhds (show (t, x) ∈ Prod.snd ⁻¹' Kᶜ from hx)] with q hq
    unfold energyCurrent
    rw [dtU_eq_zero_of_not_mem hK hU0 hq]
    simp
  unfold divCurrent
  apply Finset.sum_eq_zero
  intro i _
  have h : fderiv ℝ (fun q => energyCurrent U i q) (t, x) =
      fderiv ℝ (0 : Spacetime → ℝ) (t, x) := (hev i).fderiv_eq
  have h0 : fderiv ℝ (0 : Spacetime → ℝ) (t, x) = 0 := by simp
  show fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i) = 0
  rw [h, h0]
  exact ContinuousLinearMap.zero_apply _

/-- Compact support from a support inclusion into a compact set. -/
lemma hasCompactSupport_of_support_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → ℝ} {K : Set X} (hK : IsCompact K)
    (h : Function.support f ⊆ K) : HasCompactSupport f :=
  hK.of_isClosed_subset (isClosed_tsupport f) (closure_minimal h hK.isClosed)

/-- The energy density slice at a fixed time has compact support. -/
lemma hasCompactSupport_energyDensity_slice (hK : UniformlyCompactlySupported U) (t : ℝ) :
    HasCompactSupport fun x => energyDensity U (t, x) := by
  obtain ⟨K, hKc, hU0⟩ := hK
  apply hasCompactSupport_of_support_subset hKc
  intro x hx
  by_contra hxK
  exact hx (energyDensity_eq_zero_of_not_mem hKc hU0 hxK)

/-- The time derivative of the energy density, as a spatial slice, has compact
support. -/
lemma hasCompactSupport_dtEnergyDensity_slice (hK : UniformlyCompactlySupported U) (t : ℝ) :
    HasCompactSupport fun x => dtEnergyDensity U (t, x) := by
  obtain ⟨K, hKc, hU0⟩ := hK
  apply hasCompactSupport_of_support_subset hKc
  intro x hx
  by_contra hxK
  exact hx (dtEnergyDensity_eq_zero_of_not_mem hKc hU0 hxK)

/-- The divergence of the current, as a spatial slice, has compact support. -/
lemma hasCompactSupport_divCurrent_slice (hK : UniformlyCompactlySupported U) (t : ℝ) :
    HasCompactSupport fun x => divCurrent U (t, x) := by
  obtain ⟨K, hKc, hU0⟩ := hK
  apply hasCompactSupport_of_support_subset hKc
  intro x hx
  by_contra hxK
  exact hx (divCurrent_eq_zero_of_not_mem hKc hU0 hxK)

/-- The product `(∂t U)(□U)`, as a spatial slice, has compact support. -/
lemma hasCompactSupport_mul_dtU_waveOp_slice (hK : UniformlyCompactlySupported U) (t : ℝ) :
    HasCompactSupport fun x => dtU U (t, x) * waveOp U (t, x) := by
  obtain ⟨K, hKc, hU0⟩ := hK
  apply hasCompactSupport_of_support_subset hKc
  intro x hx
  by_contra hxK
  exact hx (by
    show dtU U (t, x) * waveOp U (t, x) = 0
    rw [dtU_eq_zero_of_not_mem hKc hU0 hxK]
    simp)

/-- The divergence summand for coordinate `i`, as a spatial slice, has compact
support. -/
lemma hasCompactSupport_divSummand_slice (hK : UniformlyCompactlySupported U) (t : ℝ)
    (i : Fin 3) :
    HasCompactSupport fun x =>
      fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i) := by
  obtain ⟨K, hKc, hU0⟩ := hK
  apply hasCompactSupport_of_support_subset hKc
  intro x hx
  by_contra hxK
  exact hx (by
    have hopen : IsOpen (Prod.snd ⁻¹' Kᶜ) :=
      hKc.isClosed.isOpen_compl.preimage (continuous_snd : Continuous (Prod.snd : Spacetime → EuclideanSpace ℝ (Fin 3)))
    have hev : (fun q => energyCurrent U i q) =ᶠ[𝓝 ((t, x) : Spacetime)] (0 : Spacetime → ℝ) := by
      filter_upwards [hopen.mem_nhds (show (t, x) ∈ Prod.snd ⁻¹' Kᶜ from hxK)] with q hq
      unfold energyCurrent
      rw [dtU_eq_zero_of_not_mem hKc hU0 hq]
      simp
    have h : fderiv ℝ (fun q => energyCurrent U i q) (t, x) =
        fderiv ℝ (0 : Spacetime → ℝ) (t, x) := hev.fderiv_eq
    have h0 : fderiv ℝ (0 : Spacetime → ℝ) (t, x) = 0 := by simp
    show fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i) = 0
    rw [h, h0]
    exact ContinuousLinearMap.zero_apply _)

end Support

section Continuity

variable {U : Spacetime → ℝ}

/-- The time derivative is continuous. -/
lemma continuous_dtU (hU : ContDiff ℝ 2 U) : Continuous fun q => dtU U q :=
  (contDiff_one_dtU hU).continuous

/-- Each spatial derivative is continuous. -/
lemma continuous_dU (hU : ContDiff ℝ 2 U) (i : Fin 3) : Continuous fun q => dU U i q :=
  (contDiff_one_dU hU i).continuous

/-- Each energy current component is continuous. -/
lemma continuous_energyCurrent (hU : ContDiff ℝ 2 U) (i : Fin 3) :
    Continuous fun q => energyCurrent U i q :=
  (contDiff_one_energyCurrent hU i).continuous

/-- The energy density is continuous. -/
lemma continuous_energyDensity (hU : ContDiff ℝ 2 U) :
    Continuous fun q => energyDensity U q :=
  (contDiff_one_energyDensity hU).continuous

/-- The time derivative of the energy density is continuous in the spatial
variable at fixed time. -/
lemma continuous_dtEnergyDensity_slice (hU : ContDiff ℝ 2 U) (t : ℝ) :
    Continuous fun x => dtEnergyDensity U (t, x) := by
  have h1 : Continuous (fderiv ℝ (fun q => energyDensity U q)) :=
    (contDiff_one_energyDensity hU).continuous_fderiv one_ne_zero
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (t, x) :=
    continuous_const.prodMk continuous_id
  exact (h1.comp h2).clm_apply continuous_const

/-- The wave operator is continuous in the spatial variable at fixed time. -/
lemma continuous_waveOp_slice (hU : ContDiff ℝ 2 U) (t : ℝ) :
    Continuous fun x => waveOp U (t, x) := by
  have hA : Continuous (fderiv ℝ (fun q => dtU U q)) :=
    (contDiff_one_dtU hU).continuous_fderiv one_ne_zero
  have hB : ∀ i : Fin 3, Continuous (fderiv ℝ (fun q => dU U i q)) :=
    fun i => (contDiff_one_dU hU i).continuous_fderiv one_ne_zero
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (t, x) :=
    continuous_const.prodMk continuous_id
  show Continuous fun x => (fderiv ℝ (fun q => dtU U q) (t, x)) timeDir
      - ∑ i, (fderiv ℝ (fun q => dU U i q) (t, x)) (spaceDir i)
  refine Continuous.sub ((hA.comp h2).clm_apply continuous_const) ?_
  have hsum : Continuous fun x =>
      ∑ i, (fderiv ℝ (fun q => dU U i q) (t, x)) (spaceDir i) := by
    simp only [Fin.sum_univ_three]
    exact (((hB 0 |>.comp h2).clm_apply continuous_const).add
      ((hB 1 |>.comp h2).clm_apply continuous_const)).add
      ((hB 2 |>.comp h2).clm_apply continuous_const)
  exact hsum

/-- The divergence of the current is continuous in the spatial variable at
fixed time. -/
lemma continuous_divCurrent_slice (hU : ContDiff ℝ 2 U) (t : ℝ) :
    Continuous fun x => divCurrent U (t, x) := by
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (t, x) :=
    continuous_const.prodMk continuous_id
  have hJ : ∀ i : Fin 3, Continuous fun x =>
      fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i) := by
    intro i
    have hJi : Continuous (fderiv ℝ (fun q => energyCurrent U i q)) :=
      (contDiff_one_energyCurrent hU i).continuous_fderiv one_ne_zero
    exact (hJi.comp h2).clm_apply continuous_const
  show Continuous fun x =>
    ∑ i, (fderiv ℝ (fun q => energyCurrent U i q) (t, x)) (spaceDir i)
  simp only [Fin.sum_univ_three]
  exact ((hJ 0).add (hJ 1)).add (hJ 2)

/-- The divergence summand for coordinate `i` is continuous in the spatial
variable at fixed time. -/
lemma continuous_divSummand_slice (hU : ContDiff ℝ 2 U) (t : ℝ) (i : Fin 3) :
    Continuous fun x =>
      fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i) := by
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (t, x) :=
    continuous_const.prodMk continuous_id
  have hJi : Continuous (fderiv ℝ (fun q => energyCurrent U i q)) :=
    (contDiff_one_energyCurrent hU i).continuous_fderiv one_ne_zero
  exact (hJi.comp h2).clm_apply continuous_const

end Continuity

section Integrability

variable {U : Spacetime → ℝ}

/-- The energy density slice is integrable. -/
lemma integrable_energyDensity_slice (hU : ContDiff ℝ 2 U)
    (hK : UniformlyCompactlySupported U) (t : ℝ) :
    Integrable (fun x => energyDensity U (t, x)) volume :=
  ((continuous_energyDensity hU).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (hasCompactSupport_energyDensity_slice hK t)

/-- The time derivative of the energy density, as a spatial slice, is
integrable. -/
lemma integrable_dtEnergyDensity_slice (hU : ContDiff ℝ 2 U)
    (hK : UniformlyCompactlySupported U) (t : ℝ) :
    Integrable (fun x => dtEnergyDensity U (t, x)) volume :=
  (continuous_dtEnergyDensity_slice hU t).integrable_of_hasCompactSupport
    (hasCompactSupport_dtEnergyDensity_slice hK t)

/-- The divergence of the current, as a spatial slice, is integrable. -/
lemma integrable_divCurrent_slice (hU : ContDiff ℝ 2 U)
    (hK : UniformlyCompactlySupported U) (t : ℝ) :
    Integrable (fun x => divCurrent U (t, x)) volume :=
  (continuous_divCurrent_slice hU t).integrable_of_hasCompactSupport
    (hasCompactSupport_divCurrent_slice hK t)

/-- The product `(∂t U)(□U)`, as a spatial slice, is integrable. -/
lemma integrable_mul_dtU_waveOp_slice (hU : ContDiff ℝ 2 U)
    (hK : UniformlyCompactlySupported U) (t : ℝ) :
    Integrable (fun x => dtU U (t, x) * waveOp U (t, x)) volume := by
  have hc : Continuous fun x => dtU U (t, x) * waveOp U (t, x) :=
    ((continuous_dtU hU).comp (continuous_const.prodMk continuous_id)).mul
      (continuous_waveOp_slice hU t)
  exact hc.integrable_of_hasCompactSupport (hasCompactSupport_mul_dtU_waveOp_slice hK t)

/-- The divergence summand for coordinate `i`, as a spatial slice, is
integrable. -/
lemma integrable_divSummand_slice (hU : ContDiff ℝ 2 U)
    (hK : UniformlyCompactlySupported U) (t : ℝ) (i : Fin 3) :
    Integrable (fun x => fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i))
      volume :=
  (continuous_divSummand_slice hU t i).integrable_of_hasCompactSupport
    (hasCompactSupport_divSummand_slice hK t i)

end Integrability

section OneDimensional

/-- The integral over `ℝ` of the derivative of a `C^1` compactly supported
function is zero. -/
theorem integral_deriv_eq_zero_of_compactSupport {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) : ∫ x, deriv f x = 0 := by
  have hderiv_int : Integrable (deriv f) volume :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := 0),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hderiv_int.integrableOn hderiv_int.integrableOn,
    HasCompactSupport.integral_Iic_deriv_eq hf hs 0,
    HasCompactSupport.integral_Ioi_deriv_eq hf hs 0]
  simp

end OneDimensional

section DivergenceIntegral

variable {U : Spacetime → ℝ}

/-- The one-dimensional slice of the `i`-th current component along the line
through `x₀` in the `i`-th spatial direction. -/
noncomputable def sliceFun (U : Spacetime → ℝ) (t : ℝ) (i : Fin 3)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ → ℝ :=
  fun r => energyCurrent U i (t, x₀ + r • EuclideanSpace.single i 1)

/-- The slice function is `C^1`. -/
lemma contDiff_one_sliceFun (hU : ContDiff ℝ 2 U) (t : ℝ) (i : Fin 3)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : ContDiff ℝ 1 (sliceFun U t i x₀) := by
  unfold sliceFun
  show ContDiff ℝ 1 ((fun q => energyCurrent U i q) ∘
    fun r => (t, x₀ + r • EuclideanSpace.single i 1))
  exact (contDiff_one_energyCurrent hU i).comp
    (contDiff_const.prodMk
      (contDiff_const.add (contDiff_id.smul contDiff_const)))

/-- The derivative of the slice function is the spatial derivative of the
current component. -/
lemma deriv_sliceFun (hU : ContDiff ℝ 2 U) (t : ℝ) (i : Fin 3)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    deriv (sliceFun U t i x₀) s =
      fderiv ℝ (fun q => energyCurrent U i q) (t, x₀ + s • EuclideanSpace.single i 1)
        (spaceDir i) := by
  have hF : DifferentiableAt ℝ (fun q => energyCurrent U i q)
      (t, x₀ + s • EuclideanSpace.single i 1) :=
    (contDiff_one_energyCurrent hU i).differentiable one_ne_zero _
  have h1 : deriv (sliceFun U t i x₀) s =
      deriv (fun u => sliceFun U t i x₀ (u + s)) 0 := by
    have h := deriv_comp_add_const (f := sliceFun U t i x₀) (a := s) (x := 0)
    simpa using h.symm
  rw [h1]
  have hcongr : (fun u => sliceFun U t i x₀ (u + s)) =
      fun u => energyCurrent U i
        ((t, x₀ + s • EuclideanSpace.single i 1) + u • spaceDir i) := by
    funext u
    unfold sliceFun
    congr 1
    show (t, x₀ + (u + s) • EuclideanSpace.single i 1) =
      (t, x₀ + s • EuclideanSpace.single i 1) + u • spaceDir i
    rw [spaceDir]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    rw [add_smul,
      add_comm (u • EuclideanSpace.single i 1) (s • EuclideanSpace.single i 1),
      ← add_assoc]
  rw [hcongr]
  exact hF.lineDeriv_eq_fderiv

/-- Inserting a coordinate into a tuple, viewed in `EuclideanSpace`, is
translation along the corresponding basis vector. -/
lemma toLp_insertNth (i : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) :
    WithLp.toLp 2 (Fin.insertNth i s y : Fin 3 → ℝ) =
      WithLp.toLp 2 (Fin.insertNth i (0 : ℝ) y : Fin 3 → ℝ)
        + s • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [PiLp.toLp_apply, Fin.insertNth_apply_same]
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    simp [PiLp.toLp_apply, Fin.insertNth_apply_succAbove]

/-- The slice function has compact support when the field does. -/
lemma hasCompactSupport_sliceFun (hK : UniformlyCompactlySupported U) (t : ℝ) (i : Fin 3)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : HasCompactSupport (sliceFun U t i x₀) := by
  obtain ⟨K, hKc, hU0⟩ := hK
  by_cases hKe : K.Nonempty
  · obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ K, ‖x‖ ≤ R := by
      have hb : Bornology.IsBounded K := hKc.isBounded
      exact hb.exists_norm_le
    have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      rw [show EuclideanSpace.single i (1 : ℝ) = PiLp.single 2 i 1 from rfl,
        PiLp.norm_single]
      simp
    -- The set of parameters whose line point lies in `K` is compact.
    set S : Set ℝ := {r | x₀ + r • EuclideanSpace.single i 1 ∈ K} with hS
    have hSclosed : IsClosed S := hKc.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const))
    have hSsub : S ⊆ Set.Icc (-(R + ‖x₀‖)) (R + ‖x₀‖) := by
      intro r hr
      have h1 : ‖r • EuclideanSpace.single i (1 : ℝ)‖ ≤ R + ‖x₀‖ := by
        have h2 : ‖x₀ + r • EuclideanSpace.single i (1 : ℝ)‖ ≤ R := hR _ hr
        calc ‖r • EuclideanSpace.single i (1 : ℝ)‖
            = ‖(x₀ + r • EuclideanSpace.single i (1 : ℝ)) - x₀‖ := by
              rw [add_sub_cancel_left]
          _ ≤ ‖x₀ + r • EuclideanSpace.single i (1 : ℝ)‖ + ‖x₀‖ := norm_sub_le _ _
          _ ≤ R + ‖x₀‖ := by linarith [h2]
      rw [norm_smul, hnorm, mul_one, Real.norm_eq_abs] at h1
      exact abs_le.mp h1
    have hScompact : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed hSsub
    apply hasCompactSupport_of_support_subset hScompact
    intro r hr
    by_contra hrK
    exact hr (by
      unfold sliceFun energyCurrent
      rw [dtU_eq_zero_of_not_mem hKc hU0 hrK]
      simp)
  · -- `K` is empty, so the field, hence the slice, is identically zero.
    have hzero : sliceFun U t i x₀ = 0 := by
      funext r
      unfold sliceFun energyCurrent
      rw [dtU_eq_zero_of_not_mem hKc hU0 (by
        intro hx
        exact hKe ⟨x₀ + r • EuclideanSpace.single i 1, hx⟩)]
      simp
    rw [hzero]
    exact HasCompactSupport.zero

/-- The spatial integral of one divergence summand vanishes. -/
lemma integral_divSummand_eq_zero (hU : ContDiff ℝ 2 U)
    (hK : UniformlyCompactlySupported U) (t : ℝ) (i : Fin 3) :
    ∫ x, fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i) = 0 := by
  -- Step 1: transfer the integral from `EuclideanSpace` to `Fin 3 → ℝ`.
  have hg_int := integrable_divSummand_slice hU hK t i
  have hPi : ∫ y : Fin 3 → ℝ,
        fderiv ℝ (fun q => energyCurrent U i q) (t, WithLp.toLp 2 y) (spaceDir i)
      = ∫ x, fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i) :=
    (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (fun x => fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i))
  -- Step 2: split off coordinate `i` by Fubini.
  have hsplit : ∫ z : ℝ × (Fin 2 → ℝ),
        fderiv ℝ (fun q => energyCurrent U i q)
          (t, WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm z))
          (spaceDir i)
      = ∫ y : Fin 3 → ℝ,
        fderiv ℝ (fun q => energyCurrent U i q) (t, WithLp.toLp 2 y) (spaceDir i) := by
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.integral_comp'
      (fun y => fderiv ℝ (fun q => energyCurrent U i q) (t, WithLp.toLp 2 y) (spaceDir i))
  have hH_int : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        fderiv ℝ (fun q => energyCurrent U i q)
          (t, WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm z))
          (spaceDir i)) volume := by
    have h1 : Integrable (fun y : Fin 3 → ℝ =>
        fderiv ℝ (fun q => energyCurrent U i q) (t, WithLp.toLp 2 y) (spaceDir i)) volume :=
      (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable hg_int
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
      |>.integrable_comp_of_integrable h1
  -- Step 3: the inner integral over the `i`-th coordinate is zero.
  have hz : ∀ y : Fin 2 → ℝ, (∫ s : ℝ,
        fderiv ℝ (fun q => energyCurrent U i q)
          (t, WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
            (s, y))) (spaceDir i)) = 0 := by
    intro y
    have hinner : (∫ s : ℝ,
          fderiv ℝ (fun q => energyCurrent U i q)
            (t, WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
              (s, y))) (spaceDir i))
        = ∫ s : ℝ, deriv (sliceFun U t i (WithLp.toLp 2 (Fin.insertNth i 0 y))) s := by
      apply integral_congr_ae
      filter_upwards with s
      conv_lhs => rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        toLp_insertNth]
      exact (deriv_sliceFun hU t i (WithLp.toLp 2 (Fin.insertNth i 0 y)) s).symm
    rw [hinner]
    exact integral_deriv_eq_zero_of_compactSupport
      (contDiff_one_sliceFun hU t i _)
      (hasCompactSupport_sliceFun hK t i _)
  calc ∫ x, fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i)
      = ∫ z : ℝ × (Fin 2 → ℝ), fderiv ℝ (fun q => energyCurrent U i q)
          (t, WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm z))
          (spaceDir i) ∂(volume.prod volume) := by
        rw [← hPi]
        exact hsplit.symm
    _ = ∫ y : Fin 2 → ℝ, ∫ s : ℝ, fderiv ℝ (fun q => energyCurrent U i q)
          (t, WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
            (s, y))) (spaceDir i) :=
        integral_prod_symm _ hH_int
    _ = 0 := by simp only [hz, integral_zero]

/-- The spatial integral of `div J` vanishes for compactly supported fields. -/
theorem integral_div_current_eq_zero (hU : ContDiff ℝ 2 U)
    (hK : UniformlyCompactlySupported U) (t : ℝ) :
    ∫ x, divCurrent U (t, x) = 0 := by
  have hsum : (∫ x, divCurrent U (t, x))
      = ∑ i, ∫ x, fderiv ℝ (fun q => energyCurrent U i q) (t, x) (spaceDir i) := by
    unfold divCurrent
    rw [integral_finsetSum _ (fun i _ => integrable_divSummand_slice hU hK t i)]
  rw [hsum]
  simp [integral_divSummand_eq_zero hU hK t]

/-- The integral identity: `∫ ∂t J⁰ = ∫ (∂t U)(□U)` at every time. -/
theorem integral_identity (hU : ContDiff ℝ 2 U) (hK : UniformlyCompactlySupported U)
    (t : ℝ) :
    ∫ x, dtEnergyDensity U (t, x) = ∫ x, dtU U (t, x) * waveOp U (t, x) := by
  have hpt : ∀ x, dtEnergyDensity U (t, x)
      = dtU U (t, x) * waveOp U (t, x) - divCurrent U (t, x) := by
    intro x
    have h := divergence_identity hU (t, x)
    linarith [h]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub (integrable_mul_dtU_waveOp_slice hU hK t)
      (integrable_divCurrent_slice hU hK t),
    integral_div_current_eq_zero hU hK t]
  simp

end DivergenceIntegral

section Energy

variable {U : Spacetime → ℝ}

/-- The energy is nonnegative. -/
theorem energy_nonneg (hU : ContDiff ℝ 2 U) (t : ℝ) : 0 ≤ energy U t := by
  unfold energy
  apply integral_nonneg_of_ae
  filter_upwards with x
  unfold energyDensity
  apply mul_nonneg (by norm_num)
  apply add_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  exact sq_nonneg _

/-- If the energy vanishes at time `t`, then `∂t U` and every `∂i U` vanish
almost everywhere in space at that time. -/
theorem energy_eq_zero (hU : ContDiff ℝ 2 U) (hK : UniformlyCompactlySupported U)
    (t : ℝ) (hE : energy U t = 0) :
    (fun x => dtU U (t, x)) =ᵐ[volume] 0 ∧
      ∀ i : Fin 3, (fun x => dU U i (t, x)) =ᵐ[volume] 0 := by
  have hnn : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ≤ᵐ[volume]
      fun x => energyDensity U (t, x) := by
    filter_upwards with x
    unfold energyDensity
    apply mul_nonneg (by norm_num)
    apply add_nonneg (sq_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    exact sq_nonneg _
  have hae : (fun x => energyDensity U (t, x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn
      (integrable_energyDensity_slice hU hK t)).mp hE
  have hpoint : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      (dtU U (t, x)) ^ 2 + ∑ i, (dU U i (t, x)) ^ 2 = 0 := by
    filter_upwards [hae] with x hx
    unfold energyDensity at hx
    have : (1 / 2 : ℝ) * ((dtU U (t, x)) ^ 2 + ∑ i, (dU U i (t, x)) ^ 2) = 0 := hx
    linarith [this]
  constructor
  · filter_upwards [hpoint] with x hx
    have h1 : (dtU U (t, x)) ^ 2 = 0 := by
      have hle : (dtU U (t, x)) ^ 2
          ≤ (dtU U (t, x)) ^ 2 + ∑ i, (dU U i (t, x)) ^ 2 := by
        apply le_add_of_nonneg_right
        apply Finset.sum_nonneg
        intro i _
        exact sq_nonneg _
      rw [hx] at hle
      exact le_antisymm hle (sq_nonneg _)
    exact sq_eq_zero_iff.mp h1
  · intro i
    filter_upwards [hpoint] with x hx
    have h1 : (dU U i (t, x)) ^ 2 = 0 := by
      have hle : (dU U i (t, x)) ^ 2
          ≤ (dtU U (t, x)) ^ 2 + ∑ j, (dU U j (t, x)) ^ 2 :=
        le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (dU U j (t, x)))
          (Finset.mem_univ i)) (le_add_of_nonneg_left (sq_nonneg (dtU U (t, x))))
      rw [hx] at hle
      exact le_antisymm hle (sq_nonneg _)
    exact sq_eq_zero_iff.mp h1

end Energy

end

#print axioms divergence_identity
#print axioms integral_deriv_eq_zero_of_compactSupport
#print axioms integral_div_current_eq_zero
#print axioms integral_identity
#print axioms energy_nonneg
#print axioms energy_eq_zero
#print axioms dtU
#print axioms dU
#print axioms energyDensity
#print axioms energyCurrent
#print axioms waveOp
#print axioms divCurrent
#print axioms dtEnergyDensity
#print axioms energy
#print axioms UniformlyCompactlySupported
#print axioms contDiff_one_fderiv
#print axioms contDiff_one_dtU
#print axioms contDiff_one_dU
#print axioms contDiff_one_energyCurrent
#print axioms contDiff_one_energyDensity
#print axioms differentiableAt_dtU
#print axioms differentiableAt_dU
#print axioms fderiv_dtU_apply
#print axioms fderiv_dU_apply
#print axioms mixed_partial_eq
#print axioms fderiv_eq_zero_of_eventuallyEq_zero
#print axioms eventuallyEq_zero_of_not_mem
#print axioms dtU_eq_zero_of_not_mem
#print axioms dU_eq_zero_of_not_mem
#print axioms energyDensity_eq_zero_of_not_mem
#print axioms fderiv_dtU_eq_zero_of_not_mem
#print axioms fderiv_dU_eq_zero_of_not_mem
#print axioms waveOp_eq_zero_of_not_mem
#print axioms dtEnergyDensity_eq_zero_of_not_mem
#print axioms divCurrent_eq_zero_of_not_mem
#print axioms hasCompactSupport_of_support_subset
#print axioms hasCompactSupport_energyDensity_slice
#print axioms hasCompactSupport_dtEnergyDensity_slice
#print axioms hasCompactSupport_divCurrent_slice
#print axioms hasCompactSupport_mul_dtU_waveOp_slice
#print axioms hasCompactSupport_divSummand_slice
#print axioms continuous_dtU
#print axioms continuous_dU
#print axioms continuous_energyCurrent
#print axioms continuous_energyDensity
#print axioms continuous_dtEnergyDensity_slice
#print axioms continuous_waveOp_slice
#print axioms continuous_divCurrent_slice
#print axioms continuous_divSummand_slice
#print axioms integrable_energyDensity_slice
#print axioms integrable_dtEnergyDensity_slice
#print axioms integrable_divCurrent_slice
#print axioms integrable_mul_dtU_waveOp_slice
#print axioms integrable_divSummand_slice
#print axioms sliceFun
#print axioms contDiff_one_sliceFun
#print axioms deriv_sliceFun
#print axioms toLp_insertNth
#print axioms hasCompactSupport_sliceFun
#print axioms integral_divSummand_eq_zero
