/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/

import PseudoRiemannian.SobolevSlice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Wave decay: wave data, wave energy, the `EnergyDecay`
structure, a decay-rate predicate, and the full decay estimate, stated only.

Exact statements proved in this file:
- `waveDatumEnergy_nonneg`, `waveDatumEnergy_eq_zero`, `waveDatumEnergy_smul`: the wave
  energy `(‖ut‖^2 + ‖u‖^2) / 2` of a `WaveDatum` is nonnegative, vanishes
  exactly on zero data, and scales quadratically.
- `EnergyDecay.energy_le_initial`, `EnergyDecay.energy_bounded`: an
  `EnergyDecay` never exceeds its initial energy, and stays between `0` and
  its initial energy, for all `t ≥ 0`.
- `HasDecayRate.le_initial`: a decay rate with `0 ≤ p` and `0 ≤ E 0` already
  forces `E t ≤ E 0` for all `t ≥ 0`, since `(1 + t) ^ p ≥ 1`.

Exact statements stated only, not proved, in this file:
- `DecayEstimate`: the full decay estimate for the wave equation, namely that
  the wave energy of a time-dependent `WaveDatum` is an `EnergyDecay` and
  satisfies `HasDecayRate · 1`. Its doc comment lists the remaining steps.
- `MorawetzToDecay`: the implication from a Morawetz bound plus energy
  monotonicity to a (constant) decay rate. Its doc comment lists the
  remaining steps.

Packaging the wave energy, the Morawetz hypothesis, and the decay-rate
predicate as Lean structures is a new formalization of known analysis.
Nothing here claims a new mathematical result.

State of the art: the classical Morawetz / integrated local energy decay
argument for the wave equation is in Morawetz, "Time decay for the
nonlinear Klein-Gordon equation", 1968, and in its modern form in the
Dafermos–Rodnianski–Shlapentokh-Rothman lecture notes on Kerr stability.
The energy method on R^n is in Evans, Partial Differential Equations, 2010,
Chapter 7. Mathlib v4.36.0 has the real-power API used for the decay rate
and the interval-integral API used for the Morawetz bound, but no wave
equation, energy current, or decay estimate.

The stability argument needs a place to write down
"the energy decays like `1 / (1 + t)`" before any estimate exists. A
researcher who writes the decay estimate gets unknown identifier, because
there is no wave datum, no wave energy, and no decay-rate predicate in Lean.
This file gives the first such scaffolding, with the energy algebra proved
and the hard estimates stated exactly, so the energy-current and Morawetz
arguments can land into named hypotheses instead of prose.

Hypotheses, named explicitly: `EnergyDecay` assumes `energy_nonneg`
(nonnegativity of the energy at every time), `energy_antitone`
(monotonicity on `[0, ∞)`), and `morawetz_bound` (the integrated bound
`∫ t in 0..T, energy t ≤ C * energy 0` for some `C ≥ 0`). `DecayEstimate`
and `MorawetzToDecay` assume those hypotheses and state what would follow;
they are Props, not theorems, and no proof of either is attempted here.
This file is standalone: it imports neither the energy-current file nor
`Morawetz.lean`; the wave energy of a Sobolev element is defined inline
as `‖x‖^2 / 2` terms.

The hypotheses are strong: the total energy of a free wave is conserved,
so a nonzero free-wave energy does not satisfy them. The structure
packages what a decay argument needs, to be established wherever it can
be, for example for a local or weighted energy.

Every theorem in this file depends only on the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`; the axiom check is run from
`test/AxiomCheck.lean`.

It would be misleading to claim that this file proves the full decay
estimate or any part of Kerr stability. The decay estimate is stated only,
and the Morawetz-to-decay implication is stated only, with a constant in
the conclusion: the sharp constant-free rate in `DecayEstimate` does not
follow from the Morawetz bound and monotonicity alone (a step energy shows
the constant cannot be forced to `1`), so absorbing the Morawetz constant
is listed as a remaining step, not hidden. Energy monotonicity from the
divergence theorem, the Morawetz bound from the energy current, and the
pigeonhole step from the integral bound to pointwise decay are all still
open.
-/

open MeasureTheory

noncomputable section

/-- Wave data on `R^n`: a `W^{1,2}` function `u` and its time derivative
`ut`, taken as an `L^2` function. No wave equation is imposed here; the
datum is the raw pair that the energy is computed from. -/
structure WaveDatum (n : ℕ) where
  u : sobolevSpace n
  ut : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- The wave energy of a datum: half the sum of the squared `L^2` norm of
the time derivative and the squared `W^{1,2}` norm of the function. -/
noncomputable def waveDatumEnergy {n : ℕ} (d : WaveDatum n) : ℝ :=
  (‖d.ut‖ ^ 2 + ‖d.u‖ ^ 2) / 2

/-- The wave energy is nonnegative. -/
theorem waveDatumEnergy_nonneg {n : ℕ} (d : WaveDatum n) : 0 ≤ waveDatumEnergy d := by
  unfold waveDatumEnergy
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)

/-- The wave energy vanishes exactly on zero data. -/
theorem waveDatumEnergy_eq_zero {n : ℕ} (d : WaveDatum n) :
    waveDatumEnergy d = 0 ↔ d.u = 0 ∧ d.ut = 0 := by
  constructor
  · intro h
    have hsum : ‖d.ut‖ ^ 2 + ‖d.u‖ ^ 2 = 0 := by
      unfold waveDatumEnergy at h
      linarith
    have hut2 : ‖d.ut‖ ^ 2 = 0 := by
      have hle : ‖d.ut‖ ^ 2 ≤ ‖d.ut‖ ^ 2 + ‖d.u‖ ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg ‖d.u‖)
      rw [hsum] at hle
      exact le_antisymm hle (sq_nonneg _)
    have hu2 : ‖d.u‖ ^ 2 = 0 := by
      have hle : ‖d.u‖ ^ 2 ≤ ‖d.ut‖ ^ 2 + ‖d.u‖ ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg ‖d.ut‖)
      rw [hsum] at hle
      exact le_antisymm hle (sq_nonneg _)
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hu2),
      norm_eq_zero.mp (sq_eq_zero_iff.mp hut2)⟩
  · rintro ⟨hu, hut⟩
    unfold waveDatumEnergy
    rw [hu, hut]
    simp

/-- The wave energy scales quadratically: scaling the datum by `c` scales
the energy by `c ^ 2`. -/
theorem waveDatumEnergy_smul {n : ℕ} (c : ℝ) (d : WaveDatum n) :
    waveDatumEnergy ⟨c • d.u, c • d.ut⟩ = c ^ 2 * waveDatumEnergy d := by
  unfold waveDatumEnergy
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- An energy with the three properties the decay argument needs: it is
nonnegative at every time, it is antitone on `[0, ∞)`, and it satisfies a
Morawetz (integrated) bound `∫ t in 0..T, energy t ≤ C * energy 0` for some
`C ≥ 0`. The interval integral is defined for any function, so no
integrability proof is needed for this field. -/
structure EnergyDecay where
  energy : ℝ → ℝ
  energy_nonneg : ∀ t, 0 ≤ energy t
  energy_antitone : AntitoneOn energy (Set.Ici 0)
  morawetz_bound : ∃ C, 0 ≤ C ∧ ∀ T, 0 ≤ T →
    ∫ t in (0 : ℝ)..T, energy t ≤ C * energy 0

/-- An `EnergyDecay` never exceeds its initial energy. This is monotonicity
on `[0, ∞)` applied to `0 ≤ t`. -/
theorem EnergyDecay.energy_le_initial (E : EnergyDecay) :
    ∀ t, 0 ≤ t → E.energy t ≤ E.energy 0 := by
  intro t ht
  exact E.energy_antitone (Set.mem_Ici.mpr (le_refl (0 : ℝ)) : (0 : ℝ) ∈ Set.Ici 0)
    (Set.mem_Ici.mpr ht : t ∈ Set.Ici 0) ht

/-- An `EnergyDecay` stays between `0` and its initial energy for all
`t ≥ 0`. -/
theorem EnergyDecay.energy_bounded (E : EnergyDecay) :
    ∀ t, 0 ≤ t → 0 ≤ E.energy t ∧ E.energy t ≤ E.energy 0 := by
  intro t ht
  exact ⟨E.energy_nonneg t, E.energy_le_initial t ht⟩

/-- A decay rate of order `p`: the energy at time `t ≥ 0` is at most the
initial energy divided by `(1 + t) ^ p`. -/
def HasDecayRate (E : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ t, 0 ≤ t → E t ≤ E 0 / (1 + t) ^ p

/-- A decay rate with `0 ≤ p` and `0 ≤ E 0` already forces `E t ≤ E 0` for
all `t ≥ 0`, since `(1 + t) ^ p ≥ 1` and hence `E 0 / (1 + t) ^ p ≤ E 0`. -/
theorem HasDecayRate.le_initial {E : ℝ → ℝ} {p : ℝ} (h : HasDecayRate E p)
    (hp : 0 ≤ p) (hE0 : 0 ≤ E 0) : ∀ t, 0 ≤ t → E t ≤ E 0 := by
  intro t ht
  have h1 : (1 : ℝ) ≤ (1 + t) ^ p := Real.one_le_rpow (by linarith) hp
  exact le_trans (h t ht) (div_le_self hE0 h1)

/-- The full decay estimate for the wave equation on `R^n`, stated, not
proved: there is an `EnergyDecay` whose energy at each time `t` is the wave
energy of a time-dependent wave datum, and that energy decays at rate `1`,
that is `E t ≤ E 0 / (1 + t)`.
Remaining steps, in order:
1. Morawetz bound from the energy current: produce the constant
   `C` and the integrated bound `∫ t in 0..T, energy t ≤ C * energy 0`
   for the wave energy. The bound is only
   assumed here, as the `morawetz_bound` field of `EnergyDecay`.
2. Energy monotonicity from the divergence theorem: the wave-energy
   current has nonnegative divergence flux, so the wave energy is antitone
   on `[0, ∞)`. This is the `energy_antitone` field of `EnergyDecay`.
3. Pigeonhole step from the integral bound to pointwise decay: the content
   of `MorawetzToDecay` below, turning the Morawetz bound plus
   monotonicity into a decay rate.
4. Absorb the Morawetz constant: `MorawetzToDecay` yields the rate only
   up to a constant factor, while `HasDecayRate` here has constant `1`,
   so the constant must be tracked through steps 1–3 (or the energy
   rescaled) to reach the stated form.
5. Assemble: exhibit the `EnergyDecay` and the datum-valued curve `d`
   with `E.energy t = waveDatumEnergy (d t)` at every time, and conclude
   `HasDecayRate E.energy 1`. -/
def DecayEstimate (n : ℕ) : Prop :=
  (∃ E : EnergyDecay, ∃ d : ℝ → WaveDatum n,
    (∀ t, E.energy t = waveDatumEnergy (d t)) ∧ HasDecayRate E.energy 1)

/-- The Morawetz-to-decay implication, stated, not proved: a Morawetz bound
plus energy monotonicity imply a decay rate, up to a constant factor. The
hypotheses are spelled out instead of bundled into `EnergyDecay`, so the
implication names exactly what it uses: nonnegativity, antitonicity on
`[0, ∞)`, and the integrated bound with constant `C`.
The conclusion carries an explicit constant `C'`: the sharp constant-free
rate does not follow from these two hypotheses alone (a step energy equal
to `E 0` up to time `C` and `0` afterwards satisfies both hypotheses but
violates the constant-`1` bound at `t = C`), so the constant is part of
the statement, not hidden.
Remaining steps, in order:
1. Pigeonhole: for `t > 0`, monotonicity gives `E s ≥ E t` for every
   `s ∈ [0, t]`, hence `t * E t ≤ ∫ t in 0..t, E t`. This step needs the
   interval-integral comparison for the antitone function `E`.
2. Apply the Morawetz bound to cap that integral by `C * E 0`, giving
   `E t ≤ C * E 0 / t` for `t > 0`.
3. Split cases: for `0 ≤ t ≤ C` use monotonicity `E t ≤ E 0` instead,
   and for `t ≥ C` use the `1 / t` bound from step 2.
4. Combine with the single constant `C' = C + 1` to get
   `E t ≤ C' * E 0 / (1 + t)` for all `t ≥ 0`. -/
def MorawetzToDecay : Prop :=
  ∀ (E : ℝ → ℝ) (C : ℝ), 0 ≤ C → (∀ t, 0 ≤ E t) →
    AntitoneOn E (Set.Ici 0) →
    (∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, E t ≤ C * E 0) →
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t, 0 ≤ t → E t ≤ C' * E 0 / (1 + t)

end

