/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Wightman axioms and the quantum Yang-Mills setting

What is defined here: the Wightman axioms W0-W6 as a Lean structure
(`WightmanAxioms`), a quantum Yang-Mills theory carrying such axioms
(`QuantumYangMillsTheory`), the proposition that a theory satisfies the
axioms (`SatisfiesWightman`), and the mass gap as a definition
(`MassGap`, `HasMassGap`).

What is NOT proved here: no existence theorem is proved here, and no mass
gap is proved here. There is no theorem in this file asserting that a
quantum Yang-Mills theory exists, and no theorem asserting that any
theory has a positive mass gap. `MassGap` is a definition (the infimum of
the positive eigenvalues of the Hamiltonian above the vacuum energy), and
`HasMassGap` is the proposition that this defined number is positive;
its truth for any particular theory is an open statement, not proved
here. The Clay existence and mass-gap theorems remain open; this file
only supplies the precise definitions needed to state them.

Conventions: the Minkowski form is `minkowskiForm` from
`PseudoRiemannian.Metric`, signature `(-, +, +, +)`, coordinate `0`
timelike. A vector `v` is spacelike when `0 < minkowskiForm v v` and is
in the closed forward light cone when `minkowskiForm v v ≤ 0 ∧ 0 ≤ v 0`.

Lean 4.36.0, Mathlib v4.36.0.

Design notes (limitations of this formalisation, stated plainly):

* Test functions are plain functions `(Fin 4 → ℝ) → ℂ`, with
  `IsWightmanTestFunction` requiring real smoothness (`ContDiff ℝ ⊤ f`) and
  compact support. Complex smoothness `ContDiff ℂ ⊤ f` cannot be used
  here: it would require a `NormedSpace ℂ (Fin 4 → ℝ)` instance, which
  does not exist, since the domain is a real vector space. Real
  smoothness is the correct notion for a complex-valued function of a
  real spacetime variable.
* Each field operator `φ f` is modelled as an everywhere-defined linear
  map `H →ₗ[ℂ] H`, so its domain is all of `H`, which is dense. The
  general theory of unbounded operators with a proper dense common
  domain is not formalised here.
* The spectrum condition W5 is stated for joint eigenvectors: any joint
  eigenvector of the momentum operators has its eigenvalue in the
  closed forward light cone. The full joint spectrum via the spectral
  theorem for commuting self-adjoint operators is not formalised here.
* The Hamiltonian is `P 0`, the time-translation generator, and the
  vacuum energy is normalised to `0` by the field `P 0 vacuum = 0` in
  W5. `MassGap` is the infimum of the positive eigenvalues of `P 0`;
  if there are no positive eigenvalues, `sInf ∅ = 0` in `ℝ`.
-/

import PseudoRiemannian.Metric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Matrix.Basic

/-- Test functions: plain complex-valued functions on spacetime
`Fin 4 → ℝ`. No subtype is used, so translating a test function is plain
precomposition. -/
abbrev WightmanTestFunction : Type := (Fin 4 → ℝ) → ℂ

/-- A test function is smooth (as a function of a real variable) and
compactly supported. -/
def IsWightmanTestFunction (f : WightmanTestFunction) : Prop :=
  ContDiff ℝ ⊤ f ∧ HasCompactSupport f

/-- A Poincaré transform: a spacetime translation `a` and a Lorentz
matrix `Λ`, i.e. a real `4 × 4` matrix preserving the Minkowski form. -/
structure PoincareTransform where
  a : Fin 4 → ℝ
  Λ : Matrix (Fin 4) (Fin 4) ℝ
  preserves : ∀ v w : Fin 4 → ℝ,
    minkowskiForm (Matrix.mulVec Λ v) (Matrix.mulVec Λ w) = minkowskiForm v w

/-- The topology on Poincaré transforms is the one induced from the
translation and the matrix entries. There is no `TopologicalSpace`
instance for `Matrix` itself in Mathlib, so the matrix is read through
its definitional unfolding to `Fin 4 → Fin 4 → ℝ`. -/
instance : TopologicalSpace PoincareTransform :=
  TopologicalSpace.induced (fun g : PoincareTransform => (g.a, g.Λ))
    (inferInstanceAs (TopologicalSpace ((Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ))))

/-- Composition of Poincaré transforms: first `h`, then `g`. -/
def poincareMul (g h : PoincareTransform) : PoincareTransform where
  a := g.a + Matrix.mulVec g.Λ h.a
  Λ := g.Λ * h.Λ
  preserves := by
    intro v w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, g.preserves, h.preserves]

/-- The identity Poincaré transform: zero translation, identity matrix. -/
def poincareOne : PoincareTransform where
  a := 0
  Λ := 1
  preserves := by
    intro v w
    rw [Matrix.one_mulVec, Matrix.one_mulVec]

/-- The Wightman axioms W0-W6 for a quantum field theory on Minkowski
spacetime `Fin 4 → ℝ`.

* W0: the Hilbert space structure. The space `H` is a Hilbert space
  over `ℂ`: the typeclasses `NormedAddCommGroup`, `InnerProductSpace ℂ`
  and `CompleteSpace` are parameters of this structure, and the field
  `W0` records that the space is nontrivial.
* W1: a unitary representation `U` of the Poincaré group: a homomorphism
  into the unitary operators on `H`, strongly continuous in the
  transform.
* W2: a vacuum vector `vacuum` (denoted `Ω` in the physics literature):
  a unit vector, invariant under `U`, cyclic for the fields, and unique
  up to a phase among `U`-invariant vectors.
* W3: fields `φ` as operator-valued distributions: linear in the test
  function, with adjoint given by the field of the conjugate test
  function, defined on a dense domain (here, all of `H`).
* W4: locality: fields at spacelike separated supports commute.
* W5: the spectrum condition: momentum operators `P μ`, self-adjoint,
  whose joint eigenvalues lie in the closed forward light cone, with
  vacuum energy `0`.
* W6: the cluster property: vacuum expectation values factorise in the
  limit of large spacelike translation. -/
structure WightmanAxioms (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- W1 data: the unitary Poincaré representation. -/
  U : PoincareTransform → H ≃ₗᵢ[ℂ] H
  /-- W2 data: the vacuum vector `Ω`. -/
  vacuum : H
  /-- W3 data: the fields, as a linear map from test functions to
  operators on `H`. Linearity in the test function is built in. -/
  φ : WightmanTestFunction →ₗ[ℂ] (H →ₗ[ℂ] H)
  /-- W5 data: the momentum operators, indexed by the spacetime
  direction `μ : Fin 4`. The Hamiltonian is `P 0`. -/
  P : Fin 4 → H →ₗ[ℂ] H
  /-- W0: the Hilbert space is nontrivial. -/
  W0 : Nontrivial H
  /-- W1: `U` is a homomorphism into the unitary operators, with
  `U` of the identity equal to the identity, and strongly continuous. -/
  W1 : (∀ g h : PoincareTransform, U (poincareMul g h) = (U g).trans (U h)) ∧
    U poincareOne = LinearIsometryEquiv.refl ℂ H ∧
    ∀ ψ : H, Continuous fun g => U g ψ
  /-- W2: the vacuum is a unit vector, invariant under `U`, cyclic for
  the fields applied to it, and unique up to a phase among
  `U`-invariant vectors. -/
  W2 : ‖vacuum‖ = 1 ∧
    (∀ g : PoincareTransform, U g vacuum = vacuum) ∧
    Dense ((Submodule.span ℂ (Set.range fun p : PoincareTransform × WightmanTestFunction =>
      U p.1 (φ p.2 vacuum)) : Set H)) ∧
    ∀ ψ : H, (∀ g : PoincareTransform, U g ψ = ψ) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • vacuum
  /-- W3: the adjoint of `φ f` is `φ` of the conjugate test function,
  in the sense of the inner product; the domain is dense (here all
  of `H`, since each `φ f` is everywhere defined). -/
  W3 : (∀ (f : WightmanTestFunction) (ψ χ : H),
      (inner ℂ (φ f ψ) χ : ℂ) = (inner ℂ ψ (φ (fun x => star (f x)) χ) : ℂ)) ∧
    Dense (Set.univ : Set H)
  /-- W4: locality. When the supports of `f` and `g` are spacelike
  separated, the corresponding field operators commute. -/
  W4 : ∀ f g : WightmanTestFunction,
    (∀ x y : Fin 4 → ℝ, f x ≠ 0 → g y ≠ 0 →
      0 < minkowskiForm (x - y) (x - y)) →
    (φ f).comp (φ g) = (φ g).comp (φ f)
  /-- W5: the spectrum condition. The momentum operators are
  self-adjoint; every joint eigenvalue lies in the closed forward
  light cone; the vacuum has energy `0`. -/
  W5 : (∀ (μ : Fin 4) (ψ χ : H),
      (inner ℂ (P μ ψ) χ : ℂ) = (inner ℂ ψ (P μ χ) : ℂ)) ∧
    (∀ (ψ : H) (p : Fin 4 → ℝ),
      (∀ μ : Fin 4, P μ ψ = (p μ : ℂ) • ψ) →
      minkowskiForm p p ≤ 0 ∧ 0 ≤ p 0) ∧
    P 0 vacuum = 0
  /-- W6: the cluster property. Along a spacelike translation by
  `t • v`, the vacuum expectation of `φ f` followed by the translated
  `φ g` tends to the product of the separate vacuum expectations. -/
  W6 : ∀ (f g : WightmanTestFunction) (v : Fin 4 → ℝ), 0 < minkowskiForm v v →
    Filter.Tendsto
      (fun t : ℝ => (inner ℂ vacuum ((φ f) ((φ (fun x => g (x - t • v))) vacuum)) : ℂ))
      Filter.atTop
      (nhds ((inner ℂ vacuum (φ f vacuum) : ℂ) * (inner ℂ vacuum (φ g vacuum) : ℂ)))

/-- A quantum Yang-Mills theory: a compact simple gauge group `G`, a
set of Wightman axioms on the Hilbert space `H`, and the Yang-Mills
gauge structure on the fields: a unitary representation of `G` on `H`,
an action of `G` on test functions preserving the test-function
property, and gauge covariance of the fields,
`φ (g • f) = U_g ∘ φ f ∘ U_g⁻¹`. No existence claim is made here. -/
structure QuantumYangMillsTheory (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] where
  /-- The Wightman axioms carried by the theory. -/
  axioms : WightmanAxioms H
  /-- The gauge group is simple: its only normal subgroups are the
  trivial subgroup and the whole group. -/
  gaugeSimple : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤
  /-- The unitary representation of the gauge group on `H`. -/
  gaugeRep : G → H ≃ₗᵢ[ℂ] H
  /-- The action of the gauge group on test functions. -/
  gaugeAction : G → WightmanTestFunction → WightmanTestFunction
  /-- The gauge action preserves the test-function property. -/
  gaugeAction_preservesTest : ∀ (g : G) (f : WightmanTestFunction),
    IsWightmanTestFunction f → IsWightmanTestFunction (gaugeAction g f)
  /-- Gauge covariance of the fields: acting on the test function
  conjugates the field operator by the gauge representation. -/
  gaugeCovariant : ∀ (g : G) (f : WightmanTestFunction),
    axioms.φ (gaugeAction g f) =
      (gaugeRep g).toLinearEquiv.toLinearMap.comp
        ((axioms.φ f).comp (gaugeRep g).symm.toLinearEquiv.toLinearMap)

/-- A theory satisfies the Wightman axioms when it carries a
`WightmanAxioms` instance on its Hilbert space. Every
`QuantumYangMillsTheory` carries one by construction, through its
`axioms` field. -/
def SatisfiesWightman {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (theory : QuantumYangMillsTheory H G) : Prop :=
  Nonempty (WightmanAxioms H)

/-- Every quantum Yang-Mills theory satisfies the Wightman axioms, by
its `axioms` field. -/
theorem satisfiesWightman_of_theory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G]
    (theory : QuantumYangMillsTheory H G) : SatisfiesWightman theory :=
  ⟨theory.axioms⟩

/-- The Hamiltonian of a Wightman theory: the time-translation
generator `P 0`. -/
noncomputable def hamiltonian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : WightmanAxioms H) : H →ₗ[ℂ] H :=
  A.P 0

/-- The mass gap of a theory: the infimum of the positive eigenvalues
of its Hamiltonian above the vacuum energy `0`. This is a definition,
not a theorem: it does not assert that the infimum is positive. If
there are no positive eigenvalues, the infimum of the empty set in `ℝ`
is `0`. -/
noncomputable def MassGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (theory : QuantumYangMillsTheory H G) : ℝ :=
  sInf {E : ℝ | 0 < E ∧ ∃ ψ : H, ψ ≠ 0 ∧ theory.axioms.P 0 ψ = (E : ℂ) • ψ}

/-- A theory has a mass gap when its (defined) mass gap is strictly
positive. This is a proposition, not a proved theorem. -/
def HasMassGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (theory : QuantumYangMillsTheory H G) : Prop :=
  0 < MassGap theory
