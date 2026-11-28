/-
Energy and Morawetz quantities for the Phase 5 decay scaffolding.

Exact statements proved in this file:
- `energy_nonneg`, `energy_eq_zero`, `energy_smul`, `energy_add_le`: the
  quadratic energy `‖x‖ ^ 2 / 2` on `sobolevSpace n` is nonnegative, vanishes
  only at zero, is homogeneous of degree two, and is quasi-subadditive.
- `radialWeight_nonneg`, `radialWeight_lt_one`, `radialWeight_zero`,
  `radialWeight_mono`: the radial weight `r / (1 + r)` is nonnegative and
  strictly below `1` on `[0, ∞)`, vanishes at `0`, and is monotone there.
- `morawetzFunctional_nonneg`, `morawetzFunctional_le_two_mul_energy`: the
  weighted derivative sum `∑ i, w i * ‖D_i‖ ^ 2` is nonnegative for
  nonnegative weights and is bounded by twice the energy for weights `≤ 1`.
- `morawetzDensity_nonneg`, `morawetzDensity_le`: the density
  `radialWeight r * ∑ i, (g i) ^ 2` is nonnegative for `r ≥ 0` and bounded by
  the unweighted sum `∑ i, (g i) ^ 2`.

Novelty tier: Tier 2. These are elementary quantities built on the
W^{1,2} slice of `SobolevSlice.lean`: a quadratic energy, a monotone radial
weight, and weighted derivative sums. They are new formalizations of standard
flat-space bookkeeping, not new mathematics.

State of the art: the Morawetz estimate for the wave equation is the
classical multiplier method (Morawetz, 1968; see also the textbook treatment
in Evans, Partial Differential Equations, 2010, and the lecture notes on
dispersive estimates for the wave equation). The weight `r / (1 + r)` is the
usual bounded radial multiplier weight, monotone and saturating at `1`.

Bottleneck gap: the Phase 5 decay scaffolding needs named, proved energy and
Morawetz quantities before any decay statement can be written down. This file
supplies exactly those quantities and their flat weighted bounds, and nothing
more.

Named hypothesis (energy current): the true spacetime Morawetz estimate is
the divergence theorem applied to an energy current on Lorentzian domains,
with a timelike multiplier and a bulk term controlled by the geometry. That
estimate is Tier 2 and is open: this file assumes nothing about it, imports
no energy-current file, and proves no divergence theorem. What is proved here
is only the flat weighted bound `morawetzFunctional w x ≤ 2 * energy x`,
which is the algebraic core that a future spacetime estimate would consume.

It would be misleading to claim that this file proves a Morawetz integral
estimate for the wave equation, any decay of solutions, or any part of Kerr
stability. The wave equation itself is not stated here, and no spacetime
integral appears. Those remain open.

Lean integrity audit: zero placeholders, no axiom beyond propext,
Classical.choice, Quot.sound. Every new theorem below carries a #print axioms
line; the outputs are to be recorded by the coordinator build.
-/

import PseudoRiemannian.SobolevSlice

open MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The quadratic energy of a W^{1,2} element: half the squared norm. -/
def energy (x : sobolevSpace n) : ℝ := ‖x‖ ^ 2 / 2

/-- The energy is nonnegative. -/
theorem energy_nonneg (x : sobolevSpace n) : 0 ≤ energy x := by
  unfold energy
  exact div_nonneg (sq_nonneg _) (by norm_num)

/-- The energy vanishes only at zero. -/
theorem energy_eq_zero (x : sobolevSpace n) : energy x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold energy at h
    have h2 : ‖x‖ ^ 2 = 0 := by linarith
    have h3 : ‖x‖ = 0 := sq_eq_zero_iff.mp h2
    exact norm_eq_zero.mp h3
  · intro h
    subst h
    simp [energy]

/-- The energy is homogeneous of degree two. -/
theorem energy_smul (c : ℝ) (x : sobolevSpace n) :
    energy (c • x) = c ^ 2 * energy x := by
  unfold energy
  rw [sobolev_norm_smul, mul_pow, sq_abs]
  ring

/-- The energy is quasi-subadditive: the energy of a sum is at most twice the
sum of the energies. -/
theorem energy_add_le (x y : sobolevSpace n) :
    energy (x + y) ≤ 2 * (energy x + energy y) := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := sobolev_norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  unfold energy
  linarith [h2, h3]

/-- The radial weight `r / (1 + r)`: bounded, monotone, saturating at `1`.
This is the usual bounded radial multiplier weight for Morawetz estimates. -/
def radialWeight (r : ℝ) : ℝ := r / (1 + r)

/-- The radial weight is nonnegative on `[0, ∞)`. -/
theorem radialWeight_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ radialWeight r := by
  unfold radialWeight
  exact div_nonneg hr (by linarith)

/-- The radial weight is strictly below `1` on `[0, ∞)`. -/
theorem radialWeight_lt_one (r : ℝ) (hr : 0 ≤ r) : radialWeight r < 1 := by
  unfold radialWeight
  rw [div_lt_one (by linarith : (0 : ℝ) < 1 + r)]
  linarith

/-- The radial weight vanishes at `0`. -/
theorem radialWeight_zero : radialWeight 0 = 0 := by
  simp [radialWeight]

/-- The radial weight is monotone on `[0, ∞)`. -/
theorem radialWeight_mono : MonotoneOn radialWeight (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have h1 : (0 : ℝ) < 1 + a := by linarith
  have h2 : (0 : ℝ) < 1 + b := by linarith
  unfold radialWeight
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [hab]

/-- The Morawetz functional: the derivative components of `x`, weighted by
`w`. Named hypothesis (energy current): this is only the flat algebraic
quantity. The true spacetime Morawetz estimate, which would control this
functional by a divergence theorem applied to an energy current on a
Lorentzian domain, is Tier 2 and open; this file proves no such estimate and
assumes nothing about any energy current. -/
def morawetzFunctional (w : Fin n → ℝ) (x : sobolevSpace n) : ℝ :=
  ∑ i, w i * ‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).ofLp i.succ‖ ^ 2

/-- The Morawetz functional is nonnegative when all weights are. -/
theorem morawetzFunctional_nonneg (w : Fin n → ℝ) (x : sobolevSpace n)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ morawetzFunctional w x := by
  unfold morawetzFunctional
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (sq_nonneg _)

/-- The Morawetz functional is bounded by twice the energy when all weights
are at most `1`. The proof is the flat weighted bound: from `sobolev_norm_eq`,
`‖x‖ ^ 2` is the function norm squared plus the sum of the squared derivative
norms, so the weighted derivative sum is at most the unweighted one, which is
at most `‖x‖ ^ 2 = 2 * energy x`. -/
theorem morawetzFunctional_le_two_mul_energy (w : Fin n → ℝ) (x : sobolevSpace n)
    (hw : ∀ i, w i ≤ 1) : morawetzFunctional w x ≤ 2 * energy x := by
  calc morawetzFunctional w x
      ≤ ∑ i : Fin n, ‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).ofLp i.succ‖ ^ 2 := by
        unfold morawetzFunctional
        apply Finset.sum_le_sum
        intro i _
        calc w i * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
          _ = _ := one_mul _
    _ ≤ ‖x‖ ^ 2 := by
        have hnorm := sobolev_norm_eq x
        have hsq : ‖x‖ ^ 2 =
            ‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
              Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).ofLp 0‖ ^ 2 +
            ∑ i : Fin n, ‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
              Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).ofLp i.succ‖ ^ 2 := by
          rw [hnorm]
          exact Real.sq_sqrt (by positivity)
        rw [hsq]
        exact le_add_of_nonneg_left (sq_nonneg _)
    _ = 2 * energy x := by
        unfold energy
        ring

/-- The Morawetz density at radius `r` for a gradient-like tuple `g`: the
radial weight times the unweighted sum of squares. -/
def morawetzDensity (r : ℝ) (g : Fin n → ℝ) : ℝ :=
  radialWeight r * ∑ i, (g i) ^ 2

/-- The Morawetz density is nonnegative for `r ≥ 0`. -/
theorem morawetzDensity_nonneg (r : ℝ) (g : Fin n → ℝ) (hr : 0 ≤ r) :
    0 ≤ morawetzDensity r g := by
  unfold morawetzDensity
  exact mul_nonneg (radialWeight_nonneg r hr)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The Morawetz density is bounded by the unweighted sum for `r ≥ 0`, since
the radial weight is below `1`. -/
theorem morawetzDensity_le (r : ℝ) (g : Fin n → ℝ) (hr : 0 ≤ r) :
    morawetzDensity r g ≤ ∑ i, (g i) ^ 2 := by
  unfold morawetzDensity
  have hw : radialWeight r ≤ 1 := (radialWeight_lt_one r hr).le
  have hS : (0 : ℝ) ≤ ∑ i, (g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  calc radialWeight r * ∑ i, (g i) ^ 2
      ≤ 1 * ∑ i, (g i) ^ 2 := mul_le_mul_of_nonneg_right hw hS
    _ = ∑ i, (g i) ^ 2 := one_mul _

end

#print axioms energy_nonneg
#print axioms energy_eq_zero
#print axioms energy_smul
#print axioms energy_add_le
#print axioms radialWeight_nonneg
#print axioms radialWeight_lt_one
#print axioms radialWeight_zero
#print axioms radialWeight_mono
#print axioms morawetzFunctional_nonneg
#print axioms morawetzFunctional_le_two_mul_energy
#print axioms morawetzDensity_nonneg
#print axioms morawetzDensity_le
