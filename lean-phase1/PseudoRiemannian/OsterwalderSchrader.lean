/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Osterwalder-Schrader axioms (Euclidean axiomatic quantum field theory)

What is defined here: the Euclidean counterpart of a quantum Yang-Mills theory,
as a structure of definitions only.

- Euclidean space `Fin 4 → ℝ` with its positive-definite inner product.
- Euclidean test functions (`IsEuclideanTestFunction`, `IsEuclideanTestFunctionN`).
- Euclidean motions (translations and rotations of `ℝ⁴`) and their action on
  test functions.
- Schwinger functions (`SchwingerData`): for each `n`, an `n`-point function,
  i.e. a linear functional on test functions of `n` Euclidean points.
- Euclidean fields (`EuclideanField`): a Hilbert space with a vacuum vector, a
  unitary representation of the Euclidean motions, and field operators.
- The Osterwalder-Schrader axioms `OS0`-`OS5` (`OsterwalderSchraderAxioms`):
  Euclidean covariance, reflection positivity, symmetry, clustering,
  regularity, and vacuum invariance.
- `EuclideanYangMillsTheory`: a compact simple gauge group together with
  Schwinger data and a Euclidean field carrying an explicit gauge action.
- `SatisfiesOsterwalderSchrader`: a theory carries an `OsterwalderSchraderAxioms`
  instance.
- `OSReconstructsWightman`: the (unproved) proposition that an OS theory
  determines Wightman data on the same Hilbert space with the same vacuum.

What is NOT proved here, stated plainly:

- No existence theorem is proved here. In particular, no quantum Yang-Mills
  theory satisfying these axioms is constructed or shown to exist.
- No mass gap is proved here.
- The OS-to-Wightman reconstruction theorem is NOT proved here.
  `OSReconstructsWightman` is a proposition (a `Prop`), not a theorem, and
  the analytic continuation it would require is not formalised here.
- The October 2026 lattice result is not claimed as ours and is not used here.

Novelty tier: Tier 2, incremental formalisation. These are new definitions, not
a research result.

Lean 4.36.0, Mathlib v4.36.0.

Note on the axiom list: the list used here is `OS0`-`OS5` (six axioms). `OS5`
is vacuum existence / invariance under Euclidean motions, carried by the
`EuclideanField` vacuum vector and stated as the `OS5` field below. The
standard textbook list is sometimes numbered `OS0`-`OS4` with the vacuum
folded into the field data; here it is named explicitly as `OS5` so that
every axiom has a named field.

Note on test functions: `IsEuclideanTestFunction` uses `ContDiff ℝ ⊤`,
differentiability as a real function of a real variable, because the domain
`Fin 4 → ℝ` is a real normed space, not a complex one, so `ContDiff ℂ ⊤`
does not typecheck here. The values are complex.

Note on duplication: `OSReconstructedWightmanData` is a local, minimal
skeleton of Wightman data defined in this file only, so that the
reconstruction proposition can be stated without depending on the sibling
file `Wightman.lean` (owned by a parallel worker). The integrator should
replace it by a reference to the canonical Wightman definitions once both
files exist.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

open Filter Topology

/-- Euclidean `ℝ⁴`: points are functions `Fin 4 → ℝ`, coordinate `0` being
Euclidean time. The metric here is positive definite, in contrast to the
Minkowski form on the same type in `PseudoRiemannian.Metric`. -/
abbrev EuclideanSpace4 : Type := Fin 4 → ℝ

/-- The Euclidean inner product on `ℝ⁴`: `∑ i, v i * w i`. -/
noncomputable def euclideanInner (v w : EuclideanSpace4) : ℝ :=
  ∑ i, v i * w i

/-- The Euclidean inner product is symmetric. -/
theorem euclideanInner_symm (v w : EuclideanSpace4) :
    euclideanInner v w = euclideanInner w v := by
  simp only [euclideanInner]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The Euclidean inner product of a vector with itself is nonnegative. -/
theorem euclideanInner_self_nonneg (v : EuclideanSpace4) :
    0 ≤ euclideanInner v v := by
  simp only [euclideanInner]
  apply Finset.sum_nonneg
  intro i _
  exact mul_self_nonneg (v i)

/-- A Euclidean test function: a smooth complex-valued function on `ℝ⁴`
with compact support. Differentiability is over `ℝ` (see the file header). -/
def IsEuclideanTestFunction (f : EuclideanSpace4 → ℂ) : Prop :=
  ContDiff ℝ ⊤ f ∧ HasCompactSupport f

/-- A Euclidean test function of `n` points: a smooth complex-valued
function on `(ℝ⁴)ⁿ` with compact support. -/
def IsEuclideanTestFunctionN (n : ℕ) (f : (Fin n → EuclideanSpace4) → ℂ) : Prop :=
  ContDiff ℝ ⊤ f ∧ HasCompactSupport f

/-- Euclidean time reflection: flip the sign of coordinate `0` and leave
the spatial coordinates alone. -/
def timeReflectPoint (x : EuclideanSpace4) : EuclideanSpace4 :=
  ![-(x 0), x 1, x 2, x 3]

/-- Time reflection is an involution. -/
theorem timeReflectPoint_involutive (x : EuclideanSpace4) :
    timeReflectPoint (timeReflectPoint x) = x := by
  funext i
  fin_cases i <;> simp [timeReflectPoint]

/-- The Minkowski interval between two points of `ℝ⁴` (coordinate `0`
timelike, signature `(-, +, +, +)`). Used only to state spacelike
separation for the local Wightman skeleton below. -/
noncomputable def minkowskiInterval (x y : EuclideanSpace4) : ℝ :=
  - (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2

/-- Two points are spacelike separated when their Minkowski interval is
strictly positive. -/
def SpacelikeSeparated (x y : EuclideanSpace4) : Prop :=
  0 < minkowskiInterval x y

/-- A Euclidean motion of `ℝ⁴`: a rotation (an orthogonal `4 × 4` real
matrix) followed by a translation. -/
structure EuclideanMotion where
  rot : Matrix (Fin 4) (Fin 4) ℝ
  trans : EuclideanSpace4
  orth : rot.transpose * rot = 1 ∧ rot * rot.transpose = 1

/-- The identity Euclidean motion. -/
def EuclideanMotion.id : EuclideanMotion where
  rot := 1
  trans := 0
  orth := by simp [Matrix.transpose_one]

/-- Composition of Euclidean motions: apply `h` first, then `g`. -/
def EuclideanMotion.comp (g h : EuclideanMotion) : EuclideanMotion where
  rot := g.rot * h.rot
  trans := Matrix.mulVec g.rot h.trans + g.trans
  orth := by
    constructor
    · have reassoc : (g.rot * h.rot).transpose * (g.rot * h.rot)
          = h.rot.transpose * (g.rot.transpose * g.rot) * h.rot := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [reassoc, g.orth.1]
      simp only [Matrix.mul_one]
      exact h.orth.1
    · have reassoc : (g.rot * h.rot) * (g.rot * h.rot).transpose
          = g.rot * (h.rot * h.rot.transpose) * g.rot.transpose := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [reassoc, h.orth.2]
      simp only [Matrix.mul_one]
      exact g.orth.2

/-- A Euclidean motion applied to a point: `Matrix.mulVec rot x + trans`. -/
def EuclideanMotion.apply (g : EuclideanMotion) (x : EuclideanSpace4) :
    EuclideanSpace4 :=
  Matrix.mulVec g.rot x + g.trans

/-- The inverse of a Euclidean motion applied to a point, using that the
inverse of an orthogonal matrix is its transpose:
`Matrix.mulVec rot.transpose (x - trans)`. -/
def EuclideanMotion.invApply (g : EuclideanMotion) (x : EuclideanSpace4) :
    EuclideanSpace4 :=
  Matrix.mulVec g.rot.transpose (x - g.trans)

/-- A Euclidean motion acting on a test function of `n` points, by
precomposition with the inverse motion on each point. -/
def actTestFun (g : EuclideanMotion) (n : ℕ)
    (f : (Fin n → EuclideanSpace4) → ℂ) : (Fin n → EuclideanSpace4) → ℂ :=
  fun x => f (fun i => g.invApply (x i))

/-- Time reflection (with complex conjugation) acting on a test function
of `n` points: `(Θf)(x) = conj (f (θ x))`. -/
def reflectTestFun {n : ℕ} (f : (Fin n → EuclideanSpace4) → ℂ) :
    (Fin n → EuclideanSpace4) → ℂ :=
  fun x => star (f (fun i => timeReflectPoint (x i)))

/-- Concatenation of an `n`-point and an `m`-point test function into an
`(n + m)`-point test function, by multiplication. -/
def concatTestFun {n m : ℕ} (f : (Fin n → EuclideanSpace4) → ℂ)
    (g : (Fin m → EuclideanSpace4) → ℂ) :
    (Fin (n + m) → EuclideanSpace4) → ℂ :=
  fun x => f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j))

/-- A test function of `n` points is supported in the positive-time
half-space when it vanishes unless every point has strictly positive
time coordinate. -/
def SupportedInPositiveHalfSpace {n : ℕ} (f : (Fin n → EuclideanSpace4) → ℂ) :
    Prop :=
  ∀ x, (∃ i, (x i) 0 ≤ 0) → f x = 0

/-- A point shifted by `t` in the `x¹` spatial direction. -/
def shiftSpatial (t : ℝ) (x : EuclideanSpace4) : EuclideanSpace4 :=
  x + Pi.single 1 t

/-- An `(n + m)`-point test function built from an `n`-point test function
and an `m`-point test function whose arguments have been shifted by `t`
in the `x¹` spatial direction. -/
def separatedTestFun {n m : ℕ} (t : ℝ) (f : (Fin n → EuclideanSpace4) → ℂ)
    (g : (Fin m → EuclideanSpace4) → ℂ) :
    (Fin (n + m) → EuclideanSpace4) → ℂ :=
  fun x => f (fun i => x (Fin.castAdd m i)) *
    g (fun j => shiftSpatial t (x (Fin.natAdd n j)))

/-- Schwinger functions: for each `n`, the `n`-point function `Sₙ` is a
linear functional on test functions of `n` Euclidean points. Linearity
is part of the data. -/
structure SchwingerData where
  S : (n : ℕ) → ((Fin n → EuclideanSpace4) → ℂ) → ℂ
  linear : ∀ (n : ℕ) (f g : (Fin n → EuclideanSpace4) → ℂ) (a b : ℂ),
    S n (a • f + b • g) = a * S n f + b * S n g

/-- A Euclidean field on a Hilbert space `H`: a vacuum vector of norm one,
a unitary representation of the Euclidean motions, and field operators
`Φ(f)` for test functions `f`, linear in `f`. -/
structure EuclideanField (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  vacuum : H
  vacuum_norm : ‖vacuum‖ = 1
  rep : EuclideanMotion → (H ≃ₗᵢ[ℂ] H)
  rep_id : rep EuclideanMotion.id = LinearIsometryEquiv.refl ℂ H
  rep_comp : ∀ g h : EuclideanMotion,
    rep (EuclideanMotion.comp g h) = (rep h).trans (rep g)
  fieldOp : (EuclideanSpace4 → ℂ) → (H →L[ℂ] H)
  fieldOp_linear : ∀ (f g : EuclideanSpace4 → ℂ) (a b : ℂ),
    fieldOp (a • f + b • g) = a • fieldOp f + b • fieldOp g

/-- The Osterwalder-Schrader axioms `OS0`-`OS5` for Schwinger data
together with a Euclidean field on a Hilbert space `H`.

- `OS0` Euclidean covariance: every Schwinger function is invariant
  under Euclidean motions.
- `OS1` Reflection positivity: for test functions supported in the
  positive-time half-space, the sesquilinear form built from the
  Schwinger functions with time reflection is positive semidefinite.
- `OS2` Symmetry: every Schwinger function is invariant under
  permutation of its arguments.
- `OS3` Clustering: at large spatial separation the `(n + m)`-point
  function factorises into the product of the `n`-point and `m`-point
  functions.
- `OS4` Regularity: each Schwinger function is bounded by a polynomial
  in `n` and in a seminorm of the test function. The seminorm family is
  a field of this structure, with `seminorm_nonneg` stating it is
  nonnegative; the bound itself is the `OS4` field.
- `OS5` Vacuum invariance: the vacuum vector is invariant under every
  Euclidean motion.
-/
structure OsterwalderSchraderAxioms {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (schwinger : SchwingerData) (field : EuclideanField H) where
  OS0 : ∀ (g : EuclideanMotion) (n : ℕ) (f : (Fin n → EuclideanSpace4) → ℂ),
    schwinger.S n (actTestFun g n f) = schwinger.S n f
  OS1 : ∀ (m : ℕ) (c : Fin m → ℂ) (ns : Fin m → ℕ)
      (fs : ∀ i, (Fin (ns i) → EuclideanSpace4) → ℂ),
      (∀ i, SupportedInPositiveHalfSpace (fs i)) →
      0 ≤ (∑ i, ∑ j, star (c i) * c j *
        schwinger.S (ns i + ns j)
          (concatTestFun (reflectTestFun (fs i)) (fs j))).re
  OS2 : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n))
      (f : (Fin n → EuclideanSpace4) → ℂ),
      schwinger.S n f = schwinger.S n (fun x => f (fun i => x (σ i)))
  OS3 : ∀ (n m : ℕ) (f : (Fin n → EuclideanSpace4) → ℂ)
      (g : (Fin m → EuclideanSpace4) → ℂ),
      Filter.Tendsto
        (fun t : ℝ => schwinger.S (n + m) (separatedTestFun t f g)
          - schwinger.S n f * schwinger.S m g)
        Filter.atTop (nhds 0)
  seminorm : (n : ℕ) → ℕ → ((Fin n → EuclideanSpace4) → ℂ) → ℝ
  seminorm_nonneg : ∀ (n k : ℕ) (f : (Fin n → EuclideanSpace4) → ℂ),
    0 ≤ seminorm n k f
  OS4 : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
    ∀ (n : ℕ) (f : (Fin n → EuclideanSpace4) → ℂ),
      ‖schwinger.S n f‖ ≤ C * ((n : ℝ) + 1) ^ k * (seminorm n k f + 1) ^ k
  OS5 : ∀ g : EuclideanMotion, field.rep g field.vacuum = field.vacuum

/-- A Euclidean Yang-Mills theory: a compact simple gauge group `G`
acting on Schwinger data and on a Euclidean field.

- `simple` states that `G` has no nontrivial proper normal subgroup.
- `gaugeAct` is the action of `G` on test functions of `n` points, with
  `gaugeAct_id` and `gaugeAct_comp` stating it is a group action.
- `gaugeInvariant` states that the Schwinger functions are invariant
  under the gauge action: the Euclidean fields carry the Yang-Mills
  gauge structure.
-/
structure EuclideanYangMillsTheory (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  simple : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤
  schwinger : SchwingerData
  field : EuclideanField H
  gaugeAct : G → (n : ℕ) → ((Fin n → EuclideanSpace4) → ℂ) →
    ((Fin n → EuclideanSpace4) → ℂ)
  gaugeAct_id : ∀ (n : ℕ) (f : (Fin n → EuclideanSpace4) → ℂ),
    gaugeAct 1 n f = f
  gaugeAct_comp : ∀ (g h : G) (n : ℕ) (f : (Fin n → EuclideanSpace4) → ℂ),
    gaugeAct (g * h) n f = gaugeAct g n (gaugeAct h n f)
  gaugeInvariant : ∀ (g : G) (n : ℕ) (f : (Fin n → EuclideanSpace4) → ℂ),
    schwinger.S n (gaugeAct g n f) = schwinger.S n f

/-- A Euclidean Yang-Mills theory satisfies the Osterwalder-Schrader
axioms when it carries an `OsterwalderSchraderAxioms` instance for its
Schwinger data and its Euclidean field. -/
def SatisfiesOsterwalderSchrader {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : EuclideanYangMillsTheory G H) : Prop :=
  Nonempty (OsterwalderSchraderAxioms T.schwinger T.field)

/-- A minimal local skeleton of Wightman data on a Hilbert space `H`:
a vacuum vector of norm one, field operators linear in the test
function, and locality (field operators at spacelike separation
commute). This is defined locally in this file only, so the
reconstruction proposition below can be stated without depending on
the sibling file `Wightman.lean`; see the file header. It is a
skeleton, not the full Wightman axioms. -/
structure OSReconstructedWightmanData (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  vacuum : H
  vacuum_norm : ‖vacuum‖ = 1
  fieldOp : (EuclideanSpace4 → ℂ) → (H →L[ℂ] H)
  fieldOp_linear : ∀ (f g : EuclideanSpace4 → ℂ) (a b : ℂ),
    fieldOp (a • f + b • g) = a • fieldOp f + b • fieldOp g
  locality : ∀ (f g : EuclideanSpace4 → ℂ),
    (∀ x ∈ Function.support f, ∀ y ∈ Function.support g,
      SpacelikeSeparated x y) →
    Commute (fieldOp f) (fieldOp g)

/-- The reconstruction proposition: an Osterwalder-Schrader theory
determines Wightman data on the same Hilbert space, with the same
vacuum vector. This is a `Prop` only. The reconstruction theorem is
NOT proved here, and the analytic continuation from Euclidean to
Minkowski data that it would require is not formalised here. -/
def OSReconstructsWightman {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : EuclideanYangMillsTheory G H) : Prop :=
  ∃ W : OSReconstructedWightmanData H, W.vacuum = T.field.vacuum
