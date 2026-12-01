/-
Sobolev thin specialization: W^{1,2} on R^n as the k = 1, p = 2, whole-space,
unit-weight case of the general carrier, with the H^1 bridge statement.
Run: stage2-mathlib-geometry-phase3-bridge-01, unit U1.
Baseline: Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

This file is the thin specialization. The 15 carrier theorems live in
WeakDeriv.lean and SobolevSpace.lean: the weak derivative API
(`HasWeakDerivOn.unique`, `HasWeakDerivOn.congr_ae`,
`HasWeakDerivOn.iff_integral`, `HasWeakDerivOn.zero`, `HasWeakDerivOn.add`,
`HasWeakDerivOn.smul`), the defect functional (`weakDefect`,
`weakDefect_apply`), the carrier norm formulas, closedness, and completeness.
What stays here: the `HasWeakDeriv` abbrev, its six one-line wrappers, the
test-function embedding, the pairing functional, the complexified function,
and the bridge statement `sobolevBridge`, stated as a Prop, not proved, with
the exact norm comparison and the remaining steps listed in its doc comment.
The bridge norm comparison uses the carrier's own component norms; at unit
weight the component measures are propositionally the domain measure, so
these are the same numbers as the L2 norms in the original statement.

Restore note (bridge-restore-thin-2026-12-01): this file restores the
thin W^{1,2} API from the live slice: `memLp_locallyIntegrableOn`, the
one-argument `sobolevSpace`, the five `sobolev_norm` lemmas,
`sobolevSpace_isClosed`, the instances `sobolevInnerProductSpace` and
`sobolevCompleteSpace`, and `sobolevSpace_complete`. The live forms of
`sobolevComplex`, `testFunLp`, `weakFunctional`, and
`weakFunctional_apply` stay superseded by the carrier forms above:
they take `Hk` and `SobolevAmbient` arguments, and the bridge proof
uses those forms. The PiLp copies of the pairing functional live under
the names `testFunLpPiLp`, `weakFunctionalPiLp`, and
`weakFunctionalPiLp_apply`, and they serve the closedness proof only.
Header form: this file keeps plain imports and holds no `module`
line. A module file cannot import the non-module carrier files in
any import form, and the bridge proof needs the carriers. The live
slice holds module form only because it imports Mathlib alone.
The file opens three carrier names from the PseudoRiemannian
namespace. The live carriers declare that namespace around them.
A full open would clash with the root HasWeakDeriv abbrev and
with the thin names, so the open names only the three.
Three root wrappers rebuild the Mac carrier call shapes for
testFunLpOn, weakDefect, and weakDefect_apply. The live carriers
take the weight and the exponent as implicit arguments there.
Two term spellings adapt to the live implicit forms:
SobolevWeight.one and MultiIndex.zero take named arguments.
-/

import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import PseudoRiemannian.SobolevUnweighted
import PseudoRiemannian.SobolevHilbert

open MeasureTheory Distribution TopologicalSpace
open scoped LineDeriv FourierTransform
open PseudoRiemannian (HasWeakDerivOn Hk SobolevAmbient)
open scoped NNReal ENNReal

/-- Restore wrapper: the Mac carrier took the weight and the exponent
as explicit arguments. The live carrier takes both as implicit. -/
noncomputable def testFunLpOn {n : ℕ} (W : SobolevWeight n 1 ⊤) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [LocalControl W p] (α : MultiIndex n 1)
    (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤)
    (h : MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) p (W.measure α)) :
    Lp ℝ p (W.measure α) :=
  PseudoRiemannian.testFunLpOn (W := W) (p := p) α φ

/-- Restore wrapper: the Mac carrier took the weight and the exponent
as explicit arguments. The live carrier takes both as implicit. -/
noncomputable def weakDefect {n : ℕ} (W : SobolevWeight n 1 ⊤) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [LocalControl W p] (α : MultiIndex n 1) (i : Fin n)
    (hi : α.order < 1)
    (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
    SobolevAmbient n 1 p ⊤ W →L[ℝ] ℝ :=
  PseudoRiemannian.weakDefect (W := W) (p := p) α i hi φ

/-- Restore wrapper: the Mac carrier took the weight and the exponent
as explicit arguments. The live carrier takes both as implicit. The
live equation writes the line derivative through lineDerivCLM, and the
proof rewrites that form into the lineDeriv form. -/
theorem weakDefect_apply {n : ℕ} (W : SobolevWeight n 1 ⊤) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [LocalControl W p] (α : MultiIndex n 1) (i : Fin n)
    (hi : α.order < 1)
    (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤)
    (x : SobolevAmbient n 1 p ⊤ W) :
    weakDefect W p α i hi φ x =
      (∫ a, (x (α.step i hi) : EuclideanSpace ℝ (Fin n) → ℝ) a * φ a) +
        ∫ a, (x α : EuclideanSpace ℝ (Fin n) → ℝ) a *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a
            (EuclideanSpace.single i 1) := by
  have hderiv : ∀ a : EuclideanSpace ℝ (Fin n),
      ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
        TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
        EuclideanSpace ℝ (Fin n) → ℝ) a =
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a
        (EuclideanSpace.single i 1) := by
    intro a
    simp [TestFunction.lineDerivCLM_apply]
  unfold weakDefect
  rw [PseudoRiemannian.weakDefect_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  rw [hderiv a]

noncomputable section

variable {n : ℕ}

/-- A weak directional derivative on R^n, as an abbrev for the general
definition at the whole space. -/
abbrev HasWeakDeriv (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasWeakDerivOn (⊤ : Opens (EuclideanSpace ℝ (Fin n))) u v m

/-- Uniqueness of weak derivatives: two weak derivatives of the same function
in the same direction agree almost everywhere. -/
theorem HasWeakDeriv.unique {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)} (hv : HasWeakDeriv u v m) (hw : HasWeakDeriv u w m) :
    v =ᵐ[volume] w := by
  have h := HasWeakDerivOn.unique hv hw
  simpa using h

/-- Weak derivatives only depend on almost everywhere classes: changing `u`
and `v` on a null set keeps the weak derivative relation. -/
theorem HasWeakDeriv.congr_ae {u u' v v' : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)} (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v')
    (h : HasWeakDeriv u v m) : HasWeakDeriv u' v' m := by
  apply HasWeakDerivOn.congr_ae _ _ h
  · simpa using hu
  · simpa using hv

/-- The integration by parts characterization: the distribution definition is
equivalent to the textbook identity against every smooth compactly supported
test function. -/
theorem HasWeakDeriv.iff_integral {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)}
    (hu : LocallyIntegrableOn u ⊤ volume) (hv : LocallyIntegrableOn v ⊤ volume) :
    HasWeakDeriv u v m ↔
      ∀ φ : TestFunction ⊤ ℝ ⊤,
        ∫ x, φ x * v x = -∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x :=
  HasWeakDerivOn.iff_integral hu hv

/-- The zero function has weak derivative zero. -/
theorem HasWeakDeriv.zero {m : EuclideanSpace ℝ (Fin n)} :
    HasWeakDeriv (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 m :=
  HasWeakDerivOn.zero

/-- Weak derivatives add. -/
theorem HasWeakDeriv.add {u u' v v' : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)} (h : HasWeakDeriv u v m) (h' : HasWeakDeriv u' v' m) :
    HasWeakDeriv (u + u') (v + v') m :=
  HasWeakDerivOn.add h h'

/-- Weak derivatives scale. -/
theorem HasWeakDeriv.smul {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)} (c : ℝ) (h : HasWeakDeriv u v m) :
    HasWeakDeriv (c • u) (c • v) m :=
  HasWeakDerivOn.smul c h


/-- Local integrability of an L2 representative on the whole space. -/
theorem memLp_locallyIntegrableOn (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    LocallyIntegrableOn (f : EuclideanSpace ℝ (Fin n) → ℝ) ⊤ volume :=
  ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn ⊤

/-- W^{1,2} on R^n, as a submodule of the (n+1)-fold L2 product. Component 0
is the function, components 1 to n are its weak derivatives in the basis
directions. The PiLp 2 norm on the ambient space is the Hilbert sum norm, so
the inherited norm is the standard W^{1,2} norm. -/
def sobolevSpace (n : ℕ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin (n + 1) =>
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) where
  carrier := {x | ∀ i : Fin n, HasWeakDeriv
    ((x 0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      EuclideanSpace ℝ (Fin n) → ℝ)
    ((x i.succ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      EuclideanSpace ℝ (Fin n) → ℝ)
    (EuclideanSpace.single i 1)}
  add_mem' := by
    intro x y hx hy i
    have hadd := (hx i).add (hy i)
    apply hadd.congr_ae
    · rw [PiLp.add_apply]
      exact (MeasureTheory.Lp.coeFn_add _ _).symm
    · rw [PiLp.add_apply]
      exact (MeasureTheory.Lp.coeFn_add _ _).symm
  zero_mem' := by
    intro i
    have h0 := HasWeakDeriv.zero (m := EuclideanSpace.single i (1 : ℝ))
    apply h0.congr_ae
    · rw [PiLp.zero_apply]
      exact (MeasureTheory.Lp.coeFn_zero _ _ _).symm
    · rw [PiLp.zero_apply]
      exact (MeasureTheory.Lp.coeFn_zero _ _ _).symm
  smul_mem' := by
    intro c x hx i
    have hs := (hx i).smul c
    apply hs.congr_ae
    · rw [PiLp.smul_apply]
      exact (MeasureTheory.Lp.coeFn_smul _ _).symm
    · rw [PiLp.smul_apply]
      exact (MeasureTheory.Lp.coeFn_smul _ _).symm

/-- The norm formula: the W^{1,2} norm is the square root of the squared L2
norm of the function plus the sum of the squared L2 norms of the weak
derivatives. -/
theorem sobolev_norm_eq {n : ℕ} (x : sobolevSpace n) :
    ‖x‖ = Real.sqrt (‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).ofLp 0‖ ^ 2 +
        ∑ i : Fin n, ‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).ofLp i.succ‖ ^ 2) := by
  have h1 : ‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) )‖ =
        Real.sqrt (∑ j : Fin (n + 1), ‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))).ofLp j‖ ^ 2) :=
    PiLp.norm_eq_of_L2 _
  rw [show ‖x‖ = ‖(x : PiLp 2 (fun _ : Fin (n + 1) =>
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) )‖ from rfl, h1,
    Fin.sum_univ_succ]

/-- The W^{1,2} norm is nonnegative. -/
theorem sobolev_norm_nonneg {n : ℕ} (x : sobolevSpace n) : 0 ≤ ‖x‖ :=
  norm_nonneg x

/-- The W^{1,2} norm vanishes only at zero. -/
theorem sobolev_norm_eq_zero {n : ℕ} (x : sobolevSpace n) : ‖x‖ = 0 ↔ x = 0 :=
  norm_eq_zero

/-- The W^{1,2} norm satisfies the triangle inequality. -/
theorem sobolev_norm_add_le {n : ℕ} (x y : sobolevSpace n) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_add_le x y

/-- The W^{1,2} norm is homogeneous. -/
theorem sobolev_norm_smul {n : ℕ} (c : ℝ) (x : sobolevSpace n) :
    ‖c • x‖ = |c| * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]
/-- The function component of a `W^{1,2}` element is in L2 over volume. -/
theorem memLp_zero_component (n : ℕ) (x : Hk n 1 ⊤) :
    MemLp (((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) ((MultiIndex.zero (n := n) (k := 1)))) :
      EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))).measure ((MultiIndex.zero (n := n) (k := 1))) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [SobolevWeight.measure_one]
    simp
  rw [← hmeas]
  exact Lp.memLp ((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) ((MultiIndex.zero (n := n) (k := 1))))

/-- The complexified L2 function of a W^{1,2} element, as a complex L2
element. Used to form the tempered distribution in the bridge statement. -/
noncomputable def sobolevComplex (n : ℕ) (x : Hk n 1 ⊤) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((memLp_zero_component n x).ofReal (K := ℂ)).toLp

/-- The H^1 = W^{1,2} bridge on R^n, stated, not proved. Forward only: for
each W^{1,2} element `x`, with function `u` and weak derivatives `D`, the
tempered distribution of the complexified `u` is a Sobolev function of order
1, and the witness `h` is the Bessel witness itself, the Lp function
representing the order 1 Bessel potential of that distribution, that is
`besselPotential` applied to the complexified distribution equals `h` as a
tempered distribution. The H^1 witness norm equals the W^{1,2} norm with the
exact comparison
`‖h‖ = sqrt (‖u‖^2 + (2 pi)^(-2) * sum_i ‖D_i‖^2)`. The (2 pi) factor comes
from the Mathlib Bessel convention, where the order 1 symbol is
(1 + ‖xi‖^2)^(1/2) and the derivative symbol is 2 pi i xi. This states the
forward direction only. It does not state the reverse direction, no iff over
L2 classes, and no uniqueness of the derivative tuple.
Remaining steps, in order:
1. Read off both symbols in the same Fourier coordinates and fix the norm
   statement. The comparison above is the formula to prove, not a proved fact.
2. Identify the L2 to tempered distribution representation, prove it
   injective, and relate its compact test evaluations to `Distribution.ofFun`.
3. Identify a graph derivative with a tempered derivative, passing from
   equality on compact tests to equality of tempered distributions.
4. Forward from the graph: use the derivative multiplier identity and
   Plancherel to obtain the Bessel witness in L2.
5. Reverse from a witness: recover `u` and `D` by the multipliers 1/b_1 and
   q_i/b_1, proving boundedness from the checked symbols.
6. Apply Plancherel with those same symbols to conclude the norm formula. -/
def sobolevBridge (n : ℕ) : Prop :=
  ∀ x : Hk n 1 ⊤,
    ∃ h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ 1
          (Lp.toTemperedDistributionCLM ℂ volume 2 (sobolevComplex n x)) = h ∧
      TemperedDistribution.MemSobolev 1 2
        (Lp.toTemperedDistributionCLM ℂ volume 2 (sobolevComplex n x)) ∧
      ‖h‖ = Real.sqrt (‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))))
          ((MultiIndex.zero (n := n) (k := 1))))‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖((x : SobolevAmbient n 1 2 ⊤
          ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) (((MultiIndex.zero (n := n) (k := 1))).step i
            (by rw [MultiIndex.order_zero]; norm_num)))‖ ^ 2)

/-- A smooth compactly supported test function, viewed as an L2 element for
one component measure, at unit weight on the whole space. The MemLp proof
comes from the Schwartz route: the test function is a Schwartz function, so
it is in L2 over volume, and the unit-weight measure is the domain measure. -/
noncomputable def testFunLp {n : ℕ} (α : MultiIndex n 1)
    (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
    Lp ℝ 2 (((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))).measure α) :=
  testFunLpOn ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))) 2 α φ (by
    have hψ : MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      SchwartzMap.memLp ((TestFunction.hasCompactSupport φ).toSchwartzMap
        (TestFunction.contDiff φ)) 2 volume
    rw [SobolevWeight.measure_one]
    simpa using hψ)

/-- The pairing functional that tests the weak derivative identity in direction `i`
against the test function `φ`, as a wrapper around the general defect
functional at the zero multi-index. -/
noncomputable def weakFunctional {n : ℕ} (i : Fin n)
    (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
    SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))) →L[ℝ] ℝ :=
  weakDefect ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))) 2 ((MultiIndex.zero (n := n) (k := 1))) i
    (by rw [MultiIndex.order_zero]; norm_num) φ

/-- The functional, written out as the two integrals of the integration-by-parts
identity. -/
theorem weakFunctional_apply {n : ℕ} (i : Fin n)
    (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤)
    (x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) :
    weakFunctional i φ x =
      (∫ a, (x (((MultiIndex.zero (n := n) (k := 1))).step i
        (by rw [MultiIndex.order_zero]; norm_num)) :
        EuclideanSpace ℝ (Fin n) → ℝ) a * φ a) +
        ∫ a, (x ((MultiIndex.zero (n := n) (k := 1))) : EuclideanSpace ℝ (Fin n) → ℝ) a *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a (EuclideanSpace.single i 1) := by
  unfold weakFunctional
  exact weakDefect_apply _ _ _ _ _ _ _


/- Restore note: the three declarations below rebuild the live PiLp
pairing functional under PiLp names. The bridge `weakFunctional` and
`testFunLp` act on the carrier ambient space, so the closedness proof
for the thin `sobolevSpace` needs its own PiLp copies. -/
/-- A smooth compactly supported test function, viewed as an L2 element. -/
noncomputable def testFunLpPiLp {n : ℕ} (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((TestFunction.hasCompactSupport φ).toSchwartzMap (TestFunction.contDiff φ)).toLp 2 volume

/-- The pairing functional that tests the weak derivative identity in direction `i`
against the test function `φ`. Its kernel is the set of pairs satisfying the
integration-by-parts identity for this `i` and `φ`. -/
noncomputable def weakFunctionalPiLp {n : ℕ} (i : Fin n)
    (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
    (PiLp 2 (fun _ : Fin (n + 1) =>
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) →L[ℝ] ℝ where
  toFun x := inner ℝ (x.ofLp i.succ) (testFunLpPiLp φ) +
    inner ℝ (x.ofLp 0)
      (testFunLpPiLp (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
        TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤))
  map_add' x y := by
    simp only [PiLp.add_apply, inner_add_left]
    ring
  map_smul' c x := by
    simp [PiLp.smul_apply, inner_smul_left, mul_add]
  cont := by
    have hcoord : ∀ j : Fin (n + 1),
        Continuous (fun x : PiLp 2 (fun _ : Fin (n + 1) =>
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) => x.ofLp j) :=
      fun j => (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
    exact ((hcoord i.succ).inner continuous_const).add ((hcoord 0).inner continuous_const)


/-- The functional, written out as the two integrals of the integration-by-parts
identity. -/
theorem weakFunctionalPiLp_apply {n : ℕ} (i : Fin n)
    (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤)
    (x : PiLp 2 (fun _ : Fin (n + 1) =>
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    weakFunctionalPiLp i φ x =
      (∫ a, (x.ofLp i.succ : EuclideanSpace ℝ (Fin n) → ℝ) a * φ a) +
        ∫ a, (x.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) a *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a (EuclideanSpace.single i 1) := by
  have hφ : ((testFunLpPiLp φ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    SchwartzMap.coeFn_toLp _ 2 volume
  have hdφ : ((testFunLpPiLp (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
        TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
        TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
        EuclideanSpace ℝ (Fin n) → ℝ) :=
    SchwartzMap.coeFn_toLp _ 2 volume
  have hderiv : ∀ a : EuclideanSpace ℝ (Fin n),
      ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
        TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
        EuclideanSpace ℝ (Fin n) → ℝ) a =
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a (EuclideanSpace.single i 1) := by
    intro a
    simp [TestFunction.lineDerivCLM_apply]
  have hinner : ∀ p q : ℝ, inner ℝ p q = q * p := fun p q => by
    rw [RCLike.inner_apply]
    simp
  have e1 : (∫ a, (testFunLpPiLp φ : EuclideanSpace ℝ (Fin n) → ℝ) a *
        (x.ofLp i.succ : EuclideanSpace ℝ (Fin n) → ℝ) a) =
      ∫ a, (x.ofLp i.succ : EuclideanSpace ℝ (Fin n) → ℝ) a * φ a := by
    apply integral_congr_ae
    filter_upwards [hφ] with a ha
    rw [ha]
    exact mul_comm _ _
  have e2 : (∫ a, (testFunLpPiLp (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
        TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤) :
        EuclideanSpace ℝ (Fin n) → ℝ) a * (x.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) a) =
      ∫ a, (x.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) a *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards [hdφ] with a ha
    rw [ha, hderiv a]
    exact mul_comm _ _
  change inner ℝ (x.ofLp i.succ) (testFunLpPiLp φ) +
      inner ℝ (x.ofLp 0)
        (testFunLpPiLp (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ :
          TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤)) = _
  rw [L2.inner_def, L2.inner_def]
  simp only [hinner]
  rw [e1, e2]

/-- W^{1,2} is closed in the ambient Hilbert sum: it is the intersection of the
kernels of the pairing functionals, and each kernel is closed. -/
theorem sobolevSpace_isClosed {n : ℕ} :
    IsClosed (↑(sobolevSpace n) : Set (PiLp 2 (fun _ : Fin (n + 1) =>
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))) := by
  have hset : ((sobolevSpace n : Submodule ℝ (PiLp 2 (fun _ : Fin (n + 1) =>
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))) : Set _) =
      ⋂ (i : Fin n) (φ : TestFunction (E := EuclideanSpace ℝ (Fin n)) ⊤ ℝ ⊤),
        ((weakFunctionalPiLp i φ).ker : Set (PiLp 2 (fun _ : Fin (n + 1) =>
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))) := by
    ext x
    simp only [Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker]
    constructor
    · intro hx i φ
      change weakFunctionalPiLp i φ x = 0
      have hx' : ∀ j : Fin n, HasWeakDeriv
          ((x.ofLp 0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
            EuclideanSpace ℝ (Fin n) → ℝ)
          ((x.ofLp j.succ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
            EuclideanSpace ℝ (Fin n) → ℝ)
          (EuclideanSpace.single j 1) := hx
      have hiff := (HasWeakDeriv.iff_integral (memLp_locallyIntegrableOn (x.ofLp 0))
        (memLp_locallyIntegrableOn (x.ofLp i.succ))).mp (hx' i) φ
      rw [weakFunctionalPiLp_apply]
      have e1 : (∫ a, (x.ofLp i.succ : EuclideanSpace ℝ (Fin n) → ℝ) a * φ a) =
          ∫ a, φ a * (x.ofLp i.succ : EuclideanSpace ℝ (Fin n) → ℝ) a :=
        integral_congr_ae (Filter.Eventually.of_forall fun a => mul_comm _ _)
      have e2 : (∫ a, (x.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) a *
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a (EuclideanSpace.single i 1)) =
          ∫ a, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a (EuclideanSpace.single i 1) *
            (x.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) a :=
        integral_congr_ae (Filter.Eventually.of_forall fun a => mul_comm _ _)
      rw [e1, e2, hiff]
      exact neg_add_cancel _
    · intro h i
      apply (HasWeakDeriv.iff_integral (memLp_locallyIntegrableOn (x.ofLp 0))
        (memLp_locallyIntegrableOn (x.ofLp i.succ))).mpr
      intro φ
      have h0 : weakFunctionalPiLp i φ x = 0 := h i φ
      rw [weakFunctionalPiLp_apply] at h0
      have e1 : (∫ a, (x.ofLp i.succ : EuclideanSpace ℝ (Fin n) → ℝ) a * φ a) =
          ∫ a, φ a * (x.ofLp i.succ : EuclideanSpace ℝ (Fin n) → ℝ) a :=
        integral_congr_ae (Filter.Eventually.of_forall fun a => mul_comm _ _)
      have e2 : (∫ a, (x.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) a *
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a (EuclideanSpace.single i 1)) =
          ∫ a, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) a (EuclideanSpace.single i 1) *
            (x.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) a :=
        integral_congr_ae (Filter.Eventually.of_forall fun a => mul_comm _ _)
      rw [e1, e2] at h0
      exact eq_neg_of_add_eq_zero_left h0
  rw [hset]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro φ
  exact (weakFunctionalPiLp i φ).isClosed_ker

/-- The inner product on W^{1,2}, inherited from the ambient Hilbert sum. -/
noncomputable instance sobolevInnerProductSpace {n : ℕ} :
    InnerProductSpace ℝ (sobolevSpace n) :=
  inferInstance

/-- W^{1,2} is complete, because it is a closed subspace of a Hilbert space. -/
noncomputable instance sobolevCompleteSpace {n : ℕ} : CompleteSpace (sobolevSpace n) :=
  @IsClosed.completeSpace_coe _ _ _ _ sobolevSpace_isClosed

/-- W^{1,2} is complete. The inner product is the instance `sobolevInnerProductSpace`
above, inherited from the ambient Hilbert sum, so together the two make W^{1,2} a
Hilbert space. -/
theorem sobolevSpace_complete {n : ℕ} : CompleteSpace (sobolevSpace n) :=
  inferInstance
/-- Line derivative of a real function, viewed as a complex function, is the
complexification of the real line derivative. This is the one place where
the real weak-derivative identity crosses into the complex Schwartz picture. -/
theorem lineDeriv_ofReal {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x m : EuclideanSpace ℝ (Fin n)} (hf : LineDifferentiableAt ℝ f x m) :
    lineDeriv ℝ (fun y => ((f y : ℝ) : ℂ)) x m = ((lineDeriv ℝ f x m : ℝ) : ℂ) := by
  have hd : HasDerivAt (fun t : ℝ => f (x + t • m)) (lineDeriv ℝ f x m) 0 :=
    hf.hasDerivAt
  exact (hd.ofReal_comp).deriv

/-- A real Schwartz function satisfies the weak-derivative integral identity.
This is step 3 in its integral form: the identity known for compactly
supported test functions passes to Schwartz functions by cutoff
approximation in the Schwartz topology, using continuity of the
Schwartz-to-L2 map and of the line derivative on Schwartz space. -/
theorem schwartz_weakDeriv_integral {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)} (h : HasWeakDeriv u v m)
    (hu2 : MemLp u 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hv2 : MemLp v 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    ∫ x, ψ x * v x = -∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x := by
  set b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩ with hbdef
  set approx : ℝ → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ :=
    fun ε => SchwartzMap.smulLeftCLM ℝ (fun x => b (ε • x)) ψ with happdef
  have htend : Filter.Tendsto approx (nhds 0) (nhds ψ) :=
    SchwartzMap.tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
      b.eventuallyEq_one ψ
  -- The identity for each nonzero cutoff.
  have hident : ∀ ε : ℝ, ε ≠ 0 →
      ∫ x, (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) x * v x =
        -∫ x, lineDeriv ℝ (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x := by
    intro ε hε
    have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => b (ε • x)) :=
      b.hasCompactSupport.comp_smul hε
    have htg : (fun x : EuclideanSpace ℝ (Fin n) => b (ε • x)).HasTemperateGrowth :=
      hcs.hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul ε))
    have happε : (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) =
        ((SchwartzMap.smulLeftCLM ℝ (fun x => b (ε • x)) ψ :
          SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
          EuclideanSpace ℝ (Fin n) → ℝ) := rfl
    have hcsψ : HasCompactSupport (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [happε, SchwartzMap.smulLeftCLM_apply htg]
      exact hcs.smul_right
    let φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
      ⟨approx ε, (approx ε).smooth ⊤, hcsψ, Set.subset_univ _⟩
    exact (HasWeakDeriv.iff_integral h.1 h.2.1).mp h φ
  -- Both integrals, as L2 inner products.
  have hinner : ∀ θ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ,
      ∫ x, (θ : EuclideanSpace ℝ (Fin n) → ℝ) x * v x =
        inner ℝ (θ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) hv2.toLp := by
    intro θ
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [θ.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      hv2.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp [mul_comm]
  have hinneru : ∀ θ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ,
      ∫ x, lineDeriv ℝ (θ : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x =
        inner ℝ ((∂_{m} θ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) hu2.toLp := by
    intro θ
    have hθ : ∀ x : EuclideanSpace ℝ (Fin n),
        lineDeriv ℝ (θ : EuclideanSpace ℝ (Fin n) → ℝ) x m = (∂_{m} θ) x :=
      fun x => (SchwartzMap.lineDerivOp_apply m θ x).symm
    simp only [hθ]
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(∂_{m} θ).coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      hu2.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp [mul_comm]
  -- The left side tends to the Schwartz integral.
  have hA : Filter.Tendsto
      (fun ε => ∫ x, (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) x * v x)
      (nhds 0) (nhds (∫ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x * v x)) := by
    have h1 : Filter.Tendsto
        (fun ε => (approx ε).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (nhds 0) (nhds (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :=
      (SchwartzMap.continuous_toLp.tendsto ψ).comp htend
    have h2 : Filter.Tendsto
        (fun ε => inner ℝ ((approx ε).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) hv2.toLp)
        (nhds 0) (nhds (inner ℝ (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) hv2.toLp)) :=
      h1.inner tendsto_const_nhds
    simp only [hinner] at h2 ⊢
    exact h2
  -- The right side tends to the Schwartz integral.
  have hB : Filter.Tendsto
      (fun ε => -∫ x, lineDeriv ℝ (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x)
      (nhds 0) (nhds (-∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x)) := by
    apply Filter.Tendsto.neg
    have hderiv : Filter.Tendsto (fun ε => ∂_{m} (approx ε)) (nhds 0) (nhds (∂_{m} ψ)) :=
      ((LineDeriv.lineDerivOpCLM ℝ (SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) m).continuous.tendsto ψ).comp
        htend
    have h1 : Filter.Tendsto
        (fun ε => (∂_{m} (approx ε)).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (nhds 0) (nhds ((∂_{m} ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :=
      (SchwartzMap.continuous_toLp.tendsto _).comp hderiv
    have h2 : Filter.Tendsto
        (fun ε => inner ℝ ((∂_{m} (approx ε)).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) hu2.toLp)
        (nhds 0) (nhds (inner ℝ ((∂_{m} ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) hu2.toLp)) :=
      h1.inner tendsto_const_nhds
    simp only [hinneru] at h2 ⊢
    exact h2
  -- The two sides agree off zero, so their limits agree.
  have heq : (fun ε => ∫ x, (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) x * v x) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun ε => -∫ x, lineDeriv ℝ (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hident ε hε
  have hA' : Filter.Tendsto
      (fun ε => ∫ x, (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) x * v x)
      (nhdsWithin 0 {0}ᶜ) (nhds (∫ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x * v x)) :=
    hA.mono_left nhdsWithin_le_nhds
  have hB' : Filter.Tendsto
      (fun ε => -∫ x, lineDeriv ℝ (approx ε : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (-∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x m * u x)) :=
    hB.mono_left nhdsWithin_le_nhds
  have hB'' := Filter.Tendsto.congr' heq hA'
  exact tendsto_nhds_unique hB'' hB'

end

/-- The derivative component of a `W^{1,2}` element is in L2 over volume. -/
theorem memLp_step_component (n : ℕ) (x : Hk n 1 ⊤) (i : Fin n) :
    MemLp (((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) (((MultiIndex.zero (n := n) (k := 1))).step i
      (by rw [MultiIndex.order_zero]; norm_num))) :
      EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))).measure (((MultiIndex.zero (n := n) (k := 1))).step i
        (by rw [MultiIndex.order_zero]; norm_num)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [SobolevWeight.measure_one]
    simp
  rw [← hmeas]
  exact Lp.memLp _

/-- The complexified L2 derivative component of a W^{1,2} element. -/
noncomputable def sobolevComplexDeriv (n : ℕ) (x : Hk n 1 ⊤) (i : Fin n) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((memLp_step_component n x i).ofReal (K := ℂ)).toLp

/-- The line derivative commutes with complexification of a real Schwartz
function. -/
theorem schwartz_lineDeriv_ofReal {n : ℕ} (ψ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (m : EuclideanSpace ℝ (Fin n)) :
    ∂_{m} (ψ.postcompCLM Complex.ofRealCLM) =
      (∂_{m} ψ).postcompCLM Complex.ofRealCLM := by
  have hfun : (ψ.postcompCLM Complex.ofRealCLM : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun y => ((ψ y : ℝ) : ℂ) := by
    funext y
    simp [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  ext x
  rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply,
    SchwartzMap.lineDerivOp_apply, hfun, Complex.ofRealCLM_apply]
  exact lineDeriv_ofReal ψ.differentiableAt.lineDifferentiableAt

/-- A complex Schwartz function is the complexification of its real and
imaginary parts. -/
theorem schwartz_complex_decomp {n : ℕ} (g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    g = (g.postcompCLM Complex.reCLM).postcompCLM Complex.ofRealCLM +
      Complex.I • (g.postcompCLM Complex.imCLM).postcompCLM Complex.ofRealCLM := by
  ext y
  have h1 : ((g.postcompCLM Complex.reCLM).postcompCLM Complex.ofRealCLM +
        Complex.I • (g.postcompCLM Complex.imCLM).postcompCLM Complex.ofRealCLM :
        SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) y =
      ((g y).re : ℂ) + Complex.I * ((g y).im : ℂ) := by
    simp [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
  rw [h1, mul_comm Complex.I]
  exact (RCLike.re_add_im (g y)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A tempered distribution from a complexified real L2 function, tested
against a complexified real Schwartz function, is the complexification of
the real integral. -/
theorem tempered_ofReal_apply {n : ℕ} (ψ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu2 : MemLp u 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
        ((hu2.ofReal (K := ℂ)).toLp)) (ψ.postcompCLM Complex.ofRealCLM) =
      ((∫ x, ψ x * u x : ℝ) : ℂ) := by
  have h1 : (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
        ((hu2.ofReal (K := ℂ)).toLp)) (ψ.postcompCLM Complex.ofRealCLM) =
      ∫ x, (ψ.postcompCLM Complex.ofRealCLM : EuclideanSpace ℝ (Fin n) → ℂ) x •
        (((hu2.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
          EuclideanSpace ℝ (Fin n) → ℂ) x :=
    MeasureTheory.Lp.toTemperedDistribution_apply _ _
  have hae : (fun x => (ψ.postcompCLM Complex.ofRealCLM : EuclideanSpace ℝ (Fin n) → ℂ) x •
        (((hu2.ofReal (K := ℂ)).toLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
          EuclideanSpace ℝ (Fin n) → ℂ) x) =ᵐ[volume]
      fun x => ((ψ x * u x : ℝ) : ℂ) := by
    filter_upwards [(hu2.ofReal (K := ℂ)).coeFn_toLp] with x hx
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, hx, smul_eq_mul]
    exact (Complex.ofReal_mul _ _).symm
  rw [h1, MeasureTheory.integral_congr_ae hae]
  exact integral_ofReal

/-- Step 3 in its tempered form: the tempered derivative of the
complexified L2 function is the complexified weak derivative. This is the
passage from the real TestFunction identity to the complex Schwartz
identity, by splitting the test function into real and imaginary Schwartz
parts and using the integral identity on each part. -/
theorem temperedWeakDeriv_of {n : ℕ} {u D : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)}
    (hwd : HasWeakDeriv u D m) (hu2 : MemLp u 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hv2 : MemLp D 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∂_{m} (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
        ((hu2.ofReal (K := ℂ)).toLp)) =
      Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
        ((hv2.ofReal (K := ℂ)).toLp) := by
  have hderiv : ∀ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      ∂_{m} g =
        (∂_{m} (g.postcompCLM Complex.reCLM)).postcompCLM Complex.ofRealCLM +
          Complex.I • (∂_{m} (g.postcompCLM Complex.imCLM)).postcompCLM Complex.ofRealCLM := by
    intro g
    conv_lhs => rw [schwartz_complex_decomp g]
    rw [LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul, schwartz_lineDeriv_ofReal,
      schwartz_lineDeriv_ofReal]
  have hLHS : ∀ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
          ((hu2.ofReal (K := ℂ)).toLp)) (-∂_{m} g) =
        -(↑(∫ x, ((∂_{m} (g.postcompCLM Complex.reCLM) :
              SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
              EuclideanSpace ℝ (Fin n) → ℝ) x * u x) +
          Complex.I • ↑(∫ x, ((∂_{m} (g.postcompCLM Complex.imCLM) :
              SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
              EuclideanSpace ℝ (Fin n) → ℝ) x * u x)) := by
    intro g
    rw [map_neg, hderiv g, map_add, map_smul,
      tempered_ofReal_apply (ψ := ∂_{m} (g.postcompCLM Complex.reCLM)) hu2,
      tempered_ofReal_apply (ψ := ∂_{m} (g.postcompCLM Complex.imCLM)) hu2]
  have hRHS : ∀ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
          ((hv2.ofReal (K := ℂ)).toLp)) g =
        ↑(∫ x, (g.postcompCLM Complex.reCLM : EuclideanSpace ℝ (Fin n) → ℝ) x * D x) +
          Complex.I • ↑(∫ x, (g.postcompCLM Complex.imCLM :
              EuclideanSpace ℝ (Fin n) → ℝ) x * D x) := by
    intro g
    conv_lhs => rw [schwartz_complex_decomp g]
    rw [map_add, map_smul,
      tempered_ofReal_apply (ψ := g.postcompCLM Complex.reCLM) hv2,
      tempered_ofReal_apply (ψ := g.postcompCLM Complex.imCLM) hv2]
  have hre : ∀ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      ∫ x, ((∂_{m} (g.postcompCLM Complex.reCLM) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
          EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (g.postcompCLM Complex.reCLM : EuclideanSpace ℝ (Fin n) → ℝ) x * D x := by
    intro g
    have h := schwartz_weakDeriv_integral (ψ := g.postcompCLM Complex.reCLM) hwd hu2 hv2
    rw [h, neg_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [SchwartzMap.lineDerivOp_apply]
  have him : ∀ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      ∫ x, ((∂_{m} (g.postcompCLM Complex.imCLM) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
          EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (g.postcompCLM Complex.imCLM : EuclideanSpace ℝ (Fin n) → ℝ) x * D x := by
    intro g
    have h := schwartz_weakDeriv_integral (ψ := g.postcompCLM Complex.imCLM) hwd hu2 hv2
    rw [h, neg_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [SchwartzMap.lineDerivOp_apply]
  ext g
  rw [TemperedDistribution.lineDerivOp_apply_apply, hLHS g, hRHS g, hre g, him g]
  simp only [Complex.ofReal_neg, smul_neg, ← neg_add, neg_neg]

/-- Step 3 for a Sobolev element: the tempered derivative of the
complexified function component is the complexified derivative component. -/
theorem temperedWeakDeriv (n : ℕ) (x : Hk n 1 ⊤) (i : Fin n) :
    ∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))}
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
          (sobolevComplex n x)) =
      Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
        (sobolevComplexDeriv n x i) := by
  have hwd : HasWeakDeriv
      (((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) ((MultiIndex.zero (n := n) (k := 1)))) :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) (((MultiIndex.zero (n := n) (k := 1))).step i
        (by rw [MultiIndex.order_zero]; norm_num))) : EuclideanSpace ℝ (Fin n) → ℝ)
      (EuclideanSpace.single i 1) :=
    x.2 ((MultiIndex.zero (n := n) (k := 1))) i (by rw [MultiIndex.order_zero]; norm_num)
  exact temperedWeakDeriv_of hwd (memLp_zero_component n x) (memLp_step_component n x i)

/-- The squared L2 norm is the integral of the squared pointwise norm,
over any measure. -/
theorem lp_norm_sq_eq_integral {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (F : Lp 𝕜 2 μ) :
    ‖F‖ ^ 2 = ∫ ξ, ‖F ξ‖ ^ 2 ∂μ := by
  have h1 : ‖F‖ ^ 2 = RCLike.re (inner 𝕜 F F) := by
    rw [inner_self_eq_norm_sq_to_K,
      show ((‖F‖ : 𝕜)) ^ 2 = ((‖F‖ ^ 2 : ℝ) : 𝕜) by norm_cast, RCLike.ofReal_re]
  have h2 : ∫ ξ, inner 𝕜 (F ξ) (F ξ) ∂μ = ((∫ ξ, ‖F ξ‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [← integral_ofReal]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, MeasureTheory.L2.inner_def, h2, RCLike.ofReal_re]

/-- The L2 norm of a function component's `toLp` equals the L2 norm of the
component Lp element itself, even though the two live over measures
identified only by `measure_one`. -/
theorem memLp_zero_toLp_norm (n : ℕ) (x : Hk n 1 ⊤) :
    ‖(memLp_zero_component n x).toLp‖ =
      ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) ((MultiIndex.zero (n := n) (k := 1))))‖ := by
  have hmeas : ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))).measure ((MultiIndex.zero (n := n) (k := 1))) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [SobolevWeight.measure_one]
    simp
  have hsq : ‖(memLp_zero_component n x).toLp‖ ^ 2 =
      ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) ((MultiIndex.zero (n := n) (k := 1))))‖ ^ 2 := by
    have hmeasInt : (∫ ξ, ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))))
          ((MultiIndex.zero (n := n) (k := 1)))) ξ‖ ^ 2
          ∂(((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))).measure ((MultiIndex.zero (n := n) (k := 1))))) =
        ∫ ξ, ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))))
          ((MultiIndex.zero (n := n) (k := 1)))) ξ‖ ^ 2 := by
      exact congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) =>
        ∫ ξ, ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))))
          ((MultiIndex.zero (n := n) (k := 1)))) ξ‖ ^ 2 ∂μ) hmeas
    rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral, hmeasInt]
    apply integral_congr_ae
    filter_upwards [(memLp_zero_component n x).coeFn_toLp] with ξ hξ
    rw [hξ]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- The L2 norm of a derivative component's `toLp` equals the L2 norm of
the component Lp element itself. -/
theorem memLp_step_toLp_norm (n : ℕ) (x : Hk n 1 ⊤) (i : Fin n) :
    ‖(memLp_step_component n x i).toLp‖ =
      ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) (((MultiIndex.zero (n := n) (k := 1))).step i
        (by rw [MultiIndex.order_zero]; norm_num)))‖ := by
  have hmeas : ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))).measure (((MultiIndex.zero (n := n) (k := 1))).step i
        (by rw [MultiIndex.order_zero]; norm_num)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [SobolevWeight.measure_one]
    simp
  have hsq : ‖(memLp_step_component n x i).toLp‖ ^ 2 =
      ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) (((MultiIndex.zero (n := n) (k := 1))).step i
        (by rw [MultiIndex.order_zero]; norm_num)))‖ ^ 2 := by
    have hmeasInt : (∫ ξ, ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))))
          (((MultiIndex.zero (n := n) (k := 1))).step i
            (by rw [MultiIndex.order_zero]; norm_num))) ξ‖ ^ 2
          ∂(((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))).measure (((MultiIndex.zero (n := n) (k := 1))).step i
            (by rw [MultiIndex.order_zero]; norm_num)))) =
        ∫ ξ, ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))))
          (((MultiIndex.zero (n := n) (k := 1))).step i
            (by rw [MultiIndex.order_zero]; norm_num))) ξ‖ ^ 2 := by
      exact congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) =>
        ∫ ξ, ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))))
          (((MultiIndex.zero (n := n) (k := 1))).step i
            (by rw [MultiIndex.order_zero]; norm_num))) ξ‖ ^ 2 ∂μ) hmeas
    rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral, hmeasInt]
    apply integral_congr_ae
    filter_upwards [(memLp_step_component n x i).coeFn_toLp] with ξ hξ
    rw [hξ]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Complexifying a real L2 function does not change its L2 norm. -/
theorem ofReal_lp_norm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖((hf.ofReal (K := ℂ)).toLp)‖ = ‖hf.toLp‖ := by
  have hsq : ‖((hf.ofReal (K := ℂ)).toLp)‖ ^ 2 = ‖hf.toLp‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hf.ofReal (K := ℂ)).coeFn_toLp, hf.coeFn_toLp] with ξ hξ hξ'
    rw [hξ, hξ']
    simp [RCLike.norm_ofReal, Real.norm_eq_abs]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Step 4 in its tempered Fourier form: the Fourier transform of the
tempered derivative is the derivative symbol times the Fourier transform
of the function, as tempered distributions. -/
theorem fourierDeriv_tempered (n : ℕ) (x : Hk n 1 ⊤) (i : Fin n) :
    (2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ
          (inner ℝ · (EuclideanSpace.single i (1 : ℝ)))
          (Lp.toTemperedDistribution (𝓕 (sobolevComplex n x))) =
      Lp.toTemperedDistribution (𝓕 (sobolevComplexDeriv n x i)) := by
  have h1 := temperedWeakDeriv n x i
  have h2 := congrArg 𝓕 h1
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM] at h2
  rw [FourierTransform.fourier_smul] at h2
  have h3 : 𝓕 (TemperedDistribution.fourierMultiplierCLM ℂ
        (inner ℝ · (EuclideanSpace.single i (1 : ℝ)))
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
          (sobolevComplex n x))) =
      TemperedDistribution.smulLeftCLM ℂ
        (inner ℝ · (EuclideanSpace.single i (1 : ℝ)))
        (𝓕 (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2
          (sobolevComplex n x))) := by
    rw [TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  rw [h3, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq] at h2
  exact h2

/-- A tempered distribution obtained by multiplying an L2 Fourier transform
by a temperate growth symbol, tested against a Schwartz function, is the
integral of the pointwise product. -/
theorem integral_smulLeftCLM_tempered {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℂ)
    (hq : q.HasTemperateGrowth) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (Ψ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    (TemperedDistribution.smulLeftCLM ℂ q (Lp.toTemperedDistribution F)) Ψ =
      ∫ ξ, (q ξ * Ψ ξ) • F ξ := by
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply_apply hq]
  apply integral_congr_ae
  filter_upwards with ξ
  simp [smul_eq_mul, mul_assoc]

set_option maxHeartbeats 8000000
/-- Step 4 in its pointwise form: the derivative symbol times the Fourier
transform of the function equals the Fourier transform of the derivative,
almost everywhere. -/
theorem fourierDeriv_ae (n : ℕ) (x : Hk n 1 ⊤) (i : Fin n) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (2 * Real.pi * Complex.I) * ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
          (𝓕 (sobolevComplex n x)) ξ =
        (𝓕 (sobolevComplexDeriv n x i)) ξ := by
  have hq : (fun ξ : EuclideanSpace ℝ (Fin n) =>
      ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_inner_left _)
  have hloc' : LocallyIntegrable (fun ξ => (𝓕 (sobolevComplexDeriv n x i)) ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (Lp.memLp (𝓕 (sobolevComplexDeriv n x i))).locallyIntegrable (by norm_num)
  have hloc : LocallyIntegrable
      (fun ξ => (2 * Real.pi * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
        (𝓕 (sobolevComplex n x)) ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (2 * Real.pi * Complex.I) * ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ)) :=
      Continuous.mul continuous_const
        (Complex.ofRealCLM.comp
          ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ)))).continuous
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ ξ ∈ K, ‖(2 * Real.pi * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ)‖ ≤ C := by
      obtain ⟨C, hC⟩ := (hK.image hcont.norm).bddAbove
      exact ⟨C, fun ξ hξ => hC ⟨ξ, hξ, rfl⟩⟩
    have hU : IntegrableOn (fun ξ => (𝓕 (sobolevComplex n x)) ξ) K
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      have hfin : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact ((Lp.memLp (𝓕 (sobolevComplex n x))).mono_measure
        Measure.restrict_le_self).integrable (by norm_num)
    have hU' : Integrable (fun ξ => (𝓕 (sobolevComplex n x)) ξ) (volume.restrict K) := hU
    exact hU'.bdd_mul (hcont.aestronglyMeasurable) (by
      filter_upwards [MeasureTheory.ae_restrict_mem hK.isClosed.measurableSet] with ξ hξ
      exact hC ξ hξ)
  apply ae_eq_of_integral_contDiff_smul_eq hloc hloc'
  intro g hg_diff hg_supp
  set ψ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ := hg_supp.toSchwartzMap hg_diff with hψ
  have hψξ : ∀ ξ, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ξ = g ξ := fun ξ => rfl
  have hPΨ := congrArg (· (ψ.postcompCLM Complex.ofRealCLM)) (fourierDeriv_tempered n x i)
  rw [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply] at hPΨ
  have hIntU := MeasureTheory.Lp.toTemperedDistribution_apply (𝓕 (sobolevComplex n x))
    (SchwartzMap.smulLeftCLM ℂ (fun ξ => ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
      (ψ.postcompCLM Complex.ofRealCLM))
  have hIntD := MeasureTheory.Lp.toTemperedDistribution_apply (𝓕 (sobolevComplexDeriv n x i))
    (ψ.postcompCLM Complex.ofRealCLM)
  rw [hIntU, hIntD] at hPΨ
  simp only [SchwartzMap.smulLeftCLM_apply_apply hq, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, hψξ] at hPΨ
  have hLHS : ∫ ξ, g ξ • ((2 * Real.pi * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
        (𝓕 (sobolevComplex n x)) ξ) =
      (2 * Real.pi * Complex.I) • ∫ ξ,
        (((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) • ((g ξ : ℝ) : ℂ)) •
          (𝓕 (sobolevComplex n x)) ξ := by
    have hsmul : (2 * Real.pi * Complex.I) • ∫ ξ,
          (((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) • ((g ξ : ℝ) : ℂ)) •
            (𝓕 (sobolevComplex n x)) ξ =
        ∫ ξ, (2 * Real.pi * Complex.I) •
          ((((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) • ((g ξ : ℝ) : ℂ)) •
            (𝓕 (sobolevComplex n x)) ξ) :=
      (MeasureTheory.integral_smul _ _).symm
    rw [hsmul]
    apply integral_congr_ae
    filter_upwards with ξ
    have hcoe : g ξ • ((2 * Real.pi * Complex.I) *
          ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
          (𝓕 (sobolevComplex n x)) ξ) =
        ((g ξ : ℝ) : ℂ) * ((2 * Real.pi * Complex.I) *
          ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
          (𝓕 (sobolevComplex n x)) ξ) :=
      RCLike.real_smul_eq_coe_mul _ _
    rw [hcoe]
    simp only [smul_eq_mul]
    ring
  have hRHS : ∫ ξ, g ξ • (𝓕 (sobolevComplexDeriv n x i)) ξ =
      ∫ ξ, ((g ξ : ℝ) : ℂ) • (𝓕 (sobolevComplexDeriv n x i)) ξ := by
    apply integral_congr_ae
    filter_upwards with ξ
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) (g ξ) _
  rw [hLHS, hRHS]
  exact hPΨ

/-- Per-coordinate norm identity, for arbitrary complex values. The pointwise
algebra does not depend on where the values come from, so it is stated
without any Fourier transform: this keeps the elaborator from unfolding the
transform while checking the proof. -/
theorem norm_deriv_pointwise {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (u v : ℂ)
    (hi : (2 * Real.pi * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) * u = v) :
    ‖v‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ i) ^ 2 * ‖u‖ ^ 2 := by
  rw [← hi, norm_mul, norm_mul]
  have h2pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp
  have hqi : ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) =
      ((ξ i : ℝ) : ℂ) := by
    congr 1
    simp [EuclideanSpace.inner_single_right]
  have hnorm' : ‖((ξ i : ℝ) : ℂ)‖ = |ξ i| := RCLike.norm_ofReal _
  rw [h2pi, hqi, hnorm', mul_pow, mul_pow, sq_abs]

/-- The summed per-coordinate identity, for arbitrary complex values. -/
theorem sum_deriv_pointwise {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (u : ℂ)
    (v : Fin n → ℂ)
    (hnorm : ∀ i : Fin n, ‖v i‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ i) ^ 2 * ‖u‖ ^ 2) :
    ∑ i : Fin n, ‖v i‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ((∑ i : Fin n, (ξ i) ^ 2) * ‖u‖ ^ 2) := by
  have hthis : ∀ i : Fin n, ‖v i‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ((ξ i) ^ 2 * ‖u‖ ^ 2) := by
    intro i; rw [hnorm i]; ring
  rw [Finset.sum_congr rfl (fun i _ => hthis i), ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_mul]

/-- The Bessel symbol norm, for an arbitrary complex value. -/
theorem bessel_symbol_norm_sq {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (w : ℂ) :
    ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * w‖ ^ 2
      = (1 + ‖ξ‖ ^ 2) * ‖w‖ ^ 2 := by
  have hnn : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (by positivity) _
  have hnorm : ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)‖ =
      (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    have h1 : ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)‖ =
        |(1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)| := RCLike.norm_ofReal _
    rw [h1, abs_of_nonneg hnn]
  have hsq : ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    have h1 : (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) = Real.sqrt (1 + ‖ξ‖ ^ 2) :=
      (Real.sqrt_eq_rpow _).symm
    rw [h1, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 by positivity)]
  rw [norm_mul, hnorm, mul_pow, hsq]

/-- Split off the function part via the Euclidean norm, for an arbitrary value. -/
theorem one_add_norm_sq_mul {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (w : ℂ) :
    (1 + ‖ξ‖ ^ 2) * ‖w‖ ^ 2 =
      ‖w‖ ^ 2 + (∑ i : Fin n, (ξ i) ^ 2) * ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Trade the coordinate sum for the derivative sum, for arbitrary values. -/
theorem add_sum_trade {n : ℕ} (u : ℂ) (v : Fin n → ℂ) (s : ℝ)
    (hsum : ∑ i : Fin n, ‖v i‖ ^ 2 = (2 * Real.pi) ^ 2 * (s * ‖u‖ ^ 2)) :
    ‖u‖ ^ 2 + s * ‖u‖ ^ 2 =
      ‖u‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity : ((2 : ℝ) * Real.pi) ^ 2 ≠ 0),
    one_mul]

/-- The derivative multiplier identity holds almost everywhere, as a single
`∀ᵐ` statement (ascribed type, so the `ae_all_iff.mpr` step elaborates
first-order). -/
theorem fourierDeriv_ae_all (n : ℕ) (x : Hk n 1 ⊤) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ i : Fin n, (2 * Real.pi * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
        (𝓕 (sobolevComplex n x)) ξ =
        (𝓕 (sobolevComplexDeriv n x i)) ξ :=
  MeasureTheory.ae_all_iff.mpr (fun i => fourierDeriv_ae n x i)

/-- The pointwise Bessel norm identity at one point, for arbitrary functions
`F` and `G`. Stated without any Fourier transform so the proof never
elaborates one. -/
theorem bessel_pointwise_at {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℂ) (G : Fin n → EuclideanSpace ℝ (Fin n) → ℂ)
    (hξ : ∀ i : Fin n, (2 * Real.pi * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) * F ξ = G i ξ) :
    ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * F ξ‖ ^ 2 =
      ‖F ξ‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖G i ξ‖ ^ 2 := by
  have hnorm : ∀ i : Fin n, ‖G i ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * (ξ i) ^ 2 * ‖F ξ‖ ^ 2 :=
    fun i => norm_deriv_pointwise ξ i _ _ (hξ i)
  have hsum : ∑ i : Fin n, ‖G i ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ((∑ i : Fin n, (ξ i) ^ 2) * ‖F ξ‖ ^ 2) :=
    sum_deriv_pointwise ξ _ _ hnorm
  calc ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * F ξ‖ ^ 2
      = (1 + ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2 :=
        bessel_symbol_norm_sq ξ _
    _ = ‖F ξ‖ ^ 2 + (∑ i : Fin n, (ξ i) ^ 2) * ‖F ξ‖ ^ 2 :=
        one_add_norm_sq_mul ξ _
    _ = ‖F ξ‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖G i ξ‖ ^ 2 :=
        add_sum_trade _ _ _ hsum

/-- The pointwise Bessel norm identity, for the Fourier transform of a
`W^{1,2}` function and its derivatives. Split out so it gets its own
heartbeat budget. -/
theorem bessel_pointwise (n : ℕ) (x : Hk n 1 ⊤) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (𝓕 (sobolevComplex n x)) ξ‖ ^ 2 =
        ‖(𝓕 (sobolevComplex n x)) ξ‖ ^ 2 +
          ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖(𝓕 (sobolevComplexDeriv n x i)) ξ‖ ^ 2 :=
  Filter.Eventually.mono (fourierDeriv_ae_all n x)
    (fun ξ hξ => bessel_pointwise_at ξ _ _ hξ)

/-- The Bessel-weighted Fourier transform is in L2. -/
theorem bessel_memLp (n : ℕ) (x : Hk n 1 ⊤) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) =>
      (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (𝓕 (sobolevComplex n x)) ξ)
      2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (𝓕 (sobolevComplex n x)) ξ) volume := by
    apply AEStronglyMeasurable.mul
    · exact (Complex.continuous_ofReal.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n))
          ((1 : ℝ) / 2)).1.continuous).aestronglyMeasurable
    · exact Lp.aestronglyMeasurable (𝓕 (sobolevComplex n x))
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hintU : Integrable (fun ξ => ‖(𝓕 (sobolevComplex n x)) ξ‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (𝓕 (sobolevComplex n x)))).mp (Lp.memLp _)
  have hintD : ∀ i : Fin n, Integrable (fun ξ => ‖(𝓕 (sobolevComplexDeriv n x i)) ξ‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    intro i
    exact (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (𝓕 (sobolevComplexDeriv n x i)))).mp (Lp.memLp _)
  have hInt : Integrable (fun ξ => ‖(𝓕 (sobolevComplex n x)) ξ‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖(𝓕 (sobolevComplexDeriv n x i)) ξ‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    apply Integrable.add hintU
    apply Integrable.const_mul
    exact integrable_finsetSum Finset.univ (fun i _ => hintD i)
  exact hInt.congr (Filter.EventuallyEq.symm (bessel_pointwise n x))

/-- The Bessel symbol times the Fourier transform of the function is the
tempered distribution of the Bessel-weighted L2 function. -/
theorem bessel_smul_eq (n : ℕ) (x : Hk n 1 ⊤) :
    TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin n) => (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ))
        (Lp.toTemperedDistribution (𝓕 (sobolevComplex n x))) =
      Lp.toTemperedDistribution ((bessel_memLp n x).toLp) := by
  ext g
  rw [TemperedDistribution.smulLeftCLM_apply_apply]
  have h1 := MeasureTheory.Lp.toTemperedDistribution_apply (𝓕 (sobolevComplex n x))
    (SchwartzMap.smulLeftCLM ℂ
      (fun ξ : EuclideanSpace ℝ (Fin n) => (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) g)
  rw [h1]
  have h2 := MeasureTheory.Lp.toTemperedDistribution_apply ((bessel_memLp n x).toLp) g
  rw [h2]
  have hqB : (fun ξ : EuclideanSpace ℝ (Fin n) =>
      (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n))
        ((1 : ℝ) / 2))
  apply integral_congr_ae
  filter_upwards [(bessel_memLp n x).coeFn_toLp] with ξ hξ
  rw [SchwartzMap.smulLeftCLM_apply_apply hqB g ξ, hξ]
  simp only [smul_eq_mul]
  ring

/-- The integral of the pointwise Bessel identity splits into the function
integral plus the scaled derivative integrals, for arbitrary Lp functions.
Stated without any Fourier transform so the proof never elaborates one. -/
theorem bessel_integral_split_gen {n : ℕ}
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (D : Fin n → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hintU : Integrable (fun ξ => ‖F ξ‖ ^ 2) (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hintD : ∀ i : Fin n, Integrable (fun ξ => ‖D i ξ‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∫ ξ, (‖F ξ‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖D i ξ‖ ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      (∫ ξ, ‖F ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) +
        ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n,
          ∫ ξ, ‖D i ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  calc (∫ ξ, (‖F ξ‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖D i ξ‖ ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))))
      = (∫ ξ, ‖F ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) +
          ∫ ξ, (((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖D i ξ‖ ^ 2)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) :=
        MeasureTheory.integral_add hintU
          (Integrable.const_mul (integrable_finsetSum Finset.univ (fun i _ => hintD i))
            ((2 * Real.pi) ^ 2)⁻¹)
    _ = (∫ ξ, ‖F ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) +
          ((2 * Real.pi) ^ 2)⁻¹ * ∫ ξ, (∑ i : Fin n, ‖D i ξ‖ ^ 2)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
        rw [MeasureTheory.integral_const_mul]
    _ = (∫ ξ, ‖F ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) +
          ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n,
            ∫ ξ, ‖D i ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hintD i)]

/-- The squared norm of the Bessel witness, in Fourier coordinates, for
arbitrary Lp functions. The pointwise identity is the only hypothesis. -/
theorem bessel_norm_sq_gen {n : ℕ}
    (B F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (D : Fin n → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hptB : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖B ξ‖ ^ 2 = ‖F ξ‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖D i ξ‖ ^ 2) :
    ‖B‖ ^ 2 = ‖F‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖D i‖ ^ 2 := by
  have hintU : Integrable (fun ξ => ‖F ξ‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable F)).mp (Lp.memLp _)
  have hintD : ∀ i : Fin n, Integrable (fun ξ => ‖D i ξ‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    intro i
    exact (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (D i))).mp (Lp.memLp _)
  have e0 : (∫ ξ, ‖F ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      ‖F‖ ^ 2 :=
    (lp_norm_sq_eq_integral F).symm
  have e1 : ∀ i : Fin n, (∫ ξ, ‖D i ξ‖ ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) = ‖D i‖ ^ 2 :=
    fun i => (lp_norm_sq_eq_integral (D i)).symm
  have esum : (∑ i : Fin n, ∫ ξ, ‖D i ξ‖ ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      ∑ i : Fin n, ‖D i‖ ^ 2 :=
    Finset.sum_congr rfl (fun i _ => e1 i)
  calc ‖B‖ ^ 2
      = ∫ ξ, ‖B ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) :=
        lp_norm_sq_eq_integral B
    _ = ∫ ξ, (‖F ξ‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖D i ξ‖ ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) :=
        MeasureTheory.integral_congr_ae hptB
    _ = (∫ ξ, ‖F ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) +
          ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n,
            ∫ ξ, ‖D i ξ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) :=
        bessel_integral_split_gen F D hintU hintD
    _ = ‖F‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖D i‖ ^ 2 := by
        rw [e0, esum]

/-- The squared norm of the Bessel witness, in Fourier coordinates. Split
out of `sobolevBridge_proved` so it gets its own heartbeat budget. -/
theorem bessel_norm_sq (n : ℕ) (x : Hk n 1 ⊤) :
    ‖(bessel_memLp n x).toLp‖ ^ 2 =
      ‖(𝓕 (sobolevComplex n x))‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n, ‖(𝓕 (sobolevComplexDeriv n x i))‖ ^ 2 := by
  have hptB : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖((bessel_memLp n x).toLp) ξ‖ ^ 2 =
        ‖(𝓕 (sobolevComplex n x)) ξ‖ ^ 2 +
          ((2 * Real.pi) ^ 2)⁻¹ *
            ∑ i : Fin n, ‖(𝓕 (sobolevComplexDeriv n x i)) ξ‖ ^ 2 := by
    filter_upwards [(bessel_memLp n x).coeFn_toLp, bessel_pointwise n x] with ξ hξ hptξ
    rw [hξ]
    exact hptξ
  exact bessel_norm_sq_gen _ _ _ hptB

/-- The squared norm of the Bessel witness, in W^{1,2} coordinates. Split
out of `sobolevBridge_proved` so it gets its own heartbeat budget. -/
theorem bessel_norm_sq' (n : ℕ) (x : Hk n 1 ⊤) :
    ‖(bessel_memLp n x).toLp‖ ^ 2 =
      ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) ((MultiIndex.zero (n := n) (k := 1))))‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin n,
          ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) (((MultiIndex.zero (n := n) (k := 1))).step i
            (by rw [MultiIndex.order_zero]; norm_num)))‖ ^ 2 := by
  have hU0 : ‖sobolevComplex n x‖ =
      ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) ((MultiIndex.zero (n := n) (k := 1))))‖ := by
    have h1 := ofReal_lp_norm (memLp_zero_component n x)
    rw [memLp_zero_toLp_norm n x] at h1
    exact h1
  have hDi : ∀ i : Fin n, ‖sobolevComplexDeriv n x i‖ =
      ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) (((MultiIndex.zero (n := n) (k := 1))).step i
        (by rw [MultiIndex.order_zero]; norm_num)))‖ := by
    intro i
    have h1 := ofReal_lp_norm (memLp_step_component n x i)
    rw [memLp_step_toLp_norm n x i] at h1
    exact h1
  rw [bessel_norm_sq n x]
  have eU : ‖(𝓕 (sobolevComplex n x))‖ ^ 2 =
      ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤)))) ((MultiIndex.zero (n := n) (k := 1))))‖ ^ 2 := by
    rw [Lp.norm_fourier_eq, hU0]
  have eD : (∑ i : Fin n, ‖(𝓕 (sobolevComplexDeriv n x i))‖ ^ 2) =
      ∑ i : Fin n, ‖((x : SobolevAmbient n 1 2 ⊤ ((SobolevWeight.one (n := n) (k := 1) (Ω := ⊤))))
        (((MultiIndex.zero (n := n) (k := 1))).step i (by rw [MultiIndex.order_zero]; norm_num)))‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Lp.norm_fourier_eq, hDi i]
  rw [eU, eD]

/-- The bridge, proved: the forward direction of H^1 = W^{1,2}. -/
theorem sobolevBridge_proved (n : ℕ) : sobolevBridge n := by
  intro x
  refine ⟨𝓕⁻ ((bessel_memLp n x).toLp), ?_, ?_, ?_⟩
  · have hB := bessel_smul_eq n x
    rw [TemperedDistribution.besselPotential, TemperedDistribution.fourierMultiplierCLM_apply,
      MeasureTheory.Lp.toTemperedDistributionCLM_apply, Lp.fourier_toTemperedDistribution_eq,
      hB, Lp.fourierInv_toTemperedDistribution_eq]
  · exact (TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier).mpr
      ⟨(bessel_memLp n x).toLp, by
        rw [MeasureTheory.Lp.toTemperedDistributionCLM_apply,
          Lp.fourier_toTemperedDistribution_eq]
        exact bessel_smul_eq n x⟩
  · have hnormB : ‖𝓕⁻ ((bessel_memLp n x).toLp)‖ = ‖(bessel_memLp n x).toLp‖ := by
      rw [← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq]
    rw [hnormB]
    have hsqrt : Real.sqrt (‖(bessel_memLp n x).toLp‖ ^ 2) = ‖(bessel_memLp n x).toLp‖ :=
      Real.sqrt_sq (norm_nonneg ((bessel_memLp n x).toLp))
    rw [← hsqrt, bessel_norm_sq' n x]

#print axioms HasWeakDeriv.unique
#print axioms HasWeakDeriv.congr_ae
#print axioms HasWeakDeriv.iff_integral
#print axioms HasWeakDeriv.zero
#print axioms HasWeakDeriv.add
#print axioms HasWeakDeriv.smul
#print axioms weakFunctional_apply
#print axioms lineDeriv_ofReal
#print axioms schwartz_weakDeriv_integral
#print axioms memLp_step_component
#print axioms schwartz_lineDeriv_ofReal
#print axioms schwartz_complex_decomp
#print axioms tempered_ofReal_apply
#print axioms temperedWeakDeriv_of
#print axioms temperedWeakDeriv
#print axioms lp_norm_sq_eq_integral
#print axioms memLp_zero_toLp_norm
#print axioms memLp_step_toLp_norm
#print axioms ofReal_lp_norm
#print axioms fourierDeriv_tempered
#print axioms integral_smulLeftCLM_tempered
#print axioms fourierDeriv_ae
#print axioms bessel_pointwise
#print axioms fourierDeriv_ae_all
#print axioms bessel_pointwise_at
#print axioms bessel_memLp
#print axioms bessel_smul_eq
#print axioms sobolevBridge_proved
#print axioms norm_deriv_pointwise
#print axioms sum_deriv_pointwise
#print axioms bessel_symbol_norm_sq
#print axioms one_add_norm_sq_mul
#print axioms add_sum_trade
#print axioms bessel_integral_split_gen
#print axioms bessel_norm_sq
#print axioms bessel_norm_sq_gen
#print axioms bessel_norm_sq'
#print axioms memLp_locallyIntegrableOn
#print axioms sobolev_norm_eq
#print axioms sobolev_norm_nonneg
#print axioms sobolev_norm_eq_zero
#print axioms sobolev_norm_add_le
#print axioms sobolev_norm_smul
#print axioms sobolevSpace_isClosed
#print axioms sobolevSpace_complete
#print axioms sobolevInnerProductSpace
#print axioms sobolevCompleteSpace
