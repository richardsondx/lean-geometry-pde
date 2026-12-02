/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.FinCases

/-!
# Pseudo-Riemannian metric interface

What is proved here: a metric interface on a finite-dimensional real vector space,
a symmetric nondegenerate form whose signature is derived from the form
(`sigPos`, `sigNeg`, reusing Mathlib's `QuadraticForm` signature) and stated as the
`HasSignature` predicate, with Lorentzian (3, 1) and Riemannian (n, 0) as cases, plus
the Minkowski metric on `Fin 4 → ℝ` as a concrete example with its signature proved.
No general manifold metric is constructed here.

What is NOT proved here: a general manifold Levi-Civita connection, curvature in general,
Sobolev theory, Einstein equations, Kerr stability. Those are later modules or not in scope.


Diamond note: this module registers no instances at all. There is no `pos` field and no
`isVonNBounded` field, because a Lorentzian form cannot satisfy them: on Mathlib v4.36.0
the `pos` field of `Bundle.ContMDiffRiemannianMetric` is strict positive definiteness,
`pos (b) (v) (hv : v ≠ 0) : 0 < inner b v v`
(`Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean:249`), and a nonzero null vector
already violates it since `0 < 0` is false. A negative vector violates both `pos` and
`isVonNBounded`. The fiber inner product for a positive-definite metric is a plain
definition (`PseudoRiemannianMetric.fiberInner`), and its equality with the form is
`rfl` on that explicit definition, not a typeclass synthesis result. The bundle-level
objects live in `BundleMetric.lean`: the general-signature shape
`Bundle.GeneralMetric`, conversions from Mathlib's Riemannian metrics, and for a
metric that is the identity on a basis, the constant-family construction
`PseudoRiemannianMetric.toTrivialBundleRiemannianMetric`. Zero instances here means these
modules cannot be the source of a typeclass diamond; that does not stop a downstream file
registering two competing instances on the same fibers.
-/

@[expose] public section

open Module Finset

/-- A pseudo-Riemannian metric on a finite-dimensional real vector space:
a bilinear form that is symmetric and nondegenerate. The signature is not
data: `sigPos` and `sigNeg` below derive it from the form, and
`HasSignature` states it as a Prop. There is deliberately no
positive-definiteness field: a Lorentzian form cannot satisfy one. -/
structure PseudoRiemannianMetric (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] where
  form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ v w, form v w = form w v
  nondeg : ∀ v, (∀ w, form v w = 0) → v = 0

/-- The quadratic form of a metric, `v ↦ g.form v v`. -/
noncomputable def PseudoRiemannianMetric.toQuadraticForm {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) : QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap g.form

theorem PseudoRiemannianMetric.toQuadraticForm_apply {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) (v : V) :
    g.toQuadraticForm v = g.form v v :=
  rfl

/-- The positive index of a metric: the number of positive directions of
its form, derived by Mathlib's `sigPos`. -/
noncomputable def PseudoRiemannianMetric.sigPos {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (g : PseudoRiemannianMetric V) : ℕ :=
  _root_.sigPos g.toQuadraticForm

/-- The negative index of a metric, derived by Mathlib's `sigNeg`. -/
noncomputable def PseudoRiemannianMetric.sigNeg {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (g : PseudoRiemannianMetric V) : ℕ :=
  _root_.sigNeg g.toQuadraticForm

/-- The signature of a metric as a Prop: `g` has signature `(p, q)` when
its derived positive index is `p` and its derived negative index is `q`. -/
def PseudoRiemannianMetric.HasSignature {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (g : PseudoRiemannianMetric V)
    (p q : ℕ) : Prop :=
  g.sigPos = p ∧ g.sigNeg = q

/-- A metric is Lorentzian in dimension `n` when it has signature
`(n - 1, 1)`. -/
def LorentzianMetric {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (g : PseudoRiemannianMetric V) (n : ℕ) : Prop :=
  g.HasSignature (n - 1) 1

/-- A metric is a spacetime metric when it has signature `(3, 1)`. -/
def SpacetimeMetric {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (g : PseudoRiemannianMetric V) : Prop :=
  g.HasSignature 3 1

/-- A metric is positive definite in dimension `n` when it has signature
`(n, 0)`. -/
def PositiveDefiniteMetric {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (g : PseudoRiemannianMetric V) (n : ℕ) : Prop :=
  g.HasSignature n 0

/-- The two derived indices and the dimension of the radical add up to
the dimension of the space: Mathlib's `sigPos_add_sigNeg_add_radical`
for the metric's quadratic form. -/
theorem PseudoRiemannianMetric.sigPos_add_sigNeg_add_radical {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) :
    g.sigPos + g.sigNeg + Module.finrank ℝ g.toQuadraticForm.radical
      = Module.finrank ℝ V := by
  show _root_.sigPos g.toQuadraticForm + _root_.sigNeg g.toQuadraticForm +
    Module.finrank ℝ g.toQuadraticForm.radical = Module.finrank ℝ V
  exact QuadraticForm.sigPos_add_sigNeg_add_radical (Q := g.toQuadraticForm)

/-- Sylvester's law of inertia, counting form: on a basis where the form
is diagonal with entries `w i`, the signature of the metric is the count
of positive and of negative entries. -/
theorem PseudoRiemannianMetric.hasSignature_of_diagonal {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (g : PseudoRiemannianMetric V)
    (b : Basis ι ℝ V) (w : ι → ℝ)
    (hdiag : ∀ i j, g.form (b i) (b j) = if i = j then w i else 0) :
    g.HasSignature {i | 0 < w i}.ncard {i | w i < 0}.ncard := by
  have key : ∀ v : V, g.form v v = ∑ i, w i * (b.repr v i) ^ 2 := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp only [hdiag, ite_true, pow_two]
      ring
    · intro j _ hji
      simp [hdiag, hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hequiv : QuadraticMap.Equivalent g.toQuadraticForm
      (QuadraticMap.weightedSumSquares ℝ w) :=
    ⟨{ (b.repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ ι)) with
       map_app' := fun v => by
         rw [QuadraticMap.weightedSumSquares_apply, g.toQuadraticForm_apply,
           key v]
         apply Finset.sum_congr rfl
         intro i _
         simp only [smul_eq_mul, pow_two]
         rfl }⟩
  refine ⟨?_, ?_⟩
  · exact QuadraticForm.sigPos_of_equiv_weightedSumSquares hequiv
  · exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv

/-- The bilinear form of a pseudo-Riemannian metric is nondegenerate in
Mathlib's sense: the `nondeg` field is left separation, and in finite
dimension left separation gives nondegeneracy. -/
theorem PseudoRiemannianMetric.form_nondegenerate {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) : g.form.Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft g.nondeg

/-- The flat isomorphism (musical isomorphism) of a pseudo-Riemannian
metric: the linear equivalence `V ≃ₗ[ℝ] Module.Dual ℝ V` sending `v` to
the covector `w ↦ g.form v w`. -/
noncomputable def PseudoRiemannianMetric.flatEquiv {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) : V ≃ₗ[ℝ] Module.Dual ℝ V :=
  LinearMap.BilinForm.toDual g.form g.form_nondegenerate

theorem PseudoRiemannianMetric.flatEquiv_apply {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) (v w : V) :
    g.flatEquiv v w = g.form v w :=
  rfl

/-- The sharp isomorphism: the inverse of `flatEquiv`, as a linear map
from covectors to vectors. -/
noncomputable def PseudoRiemannianMetric.sharp {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) : Module.Dual ℝ V →ₗ[ℝ] V :=
  g.flatEquiv.symm.toLinearMap

theorem PseudoRiemannianMetric.sharp_flatEquiv {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) (v : V) :
    g.sharp (g.flatEquiv v) = v :=
  g.flatEquiv.symm_apply_apply v

theorem PseudoRiemannianMetric.flatEquiv_sharp {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) (f : Module.Dual ℝ V) :
    g.flatEquiv (g.sharp f) = f :=
  g.flatEquiv.apply_symm_apply f

theorem PseudoRiemannianMetric.form_sharp_apply {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V]
    (g : PseudoRiemannianMetric V) (f : Module.Dual ℝ V) (w : V) :
    g.form (g.sharp f) w = f w := by
  rw [← g.flatEquiv_apply, g.flatEquiv_sharp]

/-- The Minkowski bilinear form on `Fin 4 → ℝ`: `- v 0 * w 0 + v 1 * w 1 + v 2 * w 2
+ v 3 * w 3`, diagonal `(-1, 1, 1, 1)`, coordinate `0` timelike. This is the locked
signature `(-, +, +, +)`. -/
noncomputable def minkowskiForm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w => - v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3
      map_add' := by
        intro w w'
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro r w
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' := by
    intro v v'
    apply LinearMap.ext
    intro w
    simp only [Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    ring
  map_smul' := by
    intro r v
    apply LinearMap.ext
    intro w
    simp only [Pi.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, smul_eq_mul]
    ring

/-- Applying the Minkowski form is the explicit four-term sum. -/
theorem minkowskiForm_apply (v w : Fin 4 → ℝ) :
    minkowskiForm v w = - v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 :=
  rfl

theorem minkowskiForm_symm (v w : Fin 4 → ℝ) :
    minkowskiForm v w = minkowskiForm w v := by
  simp only [minkowskiForm_apply]
  ring

theorem minkowskiForm_nondeg (v : Fin 4 → ℝ) :
    (∀ w, minkowskiForm v w = 0) → v = 0 := by
  intro hv
  have h0 := hv (Pi.single 0 1)
  have h1 := hv (Pi.single 1 1)
  have h2 := hv (Pi.single 2 1)
  have h3 := hv (Pi.single 3 1)
  simp only [minkowskiForm_apply, Pi.single_apply] at h0 h1 h2 h3
  -- Each hypothesis now says a single component of `v` is zero (up to sign).
  have e0 : v 0 = 0 := by
    simpa using h0
  have e1 : v 1 = 0 := by
    simpa using h1
  have e2 : v 2 = 0 := by
    simpa using h2
  have e3 : v 3 = 0 := by
    simpa using h3
  funext i
  fin_cases i <;> assumption

/-- The Minkowski metric on `Fin 4 → ℝ`. Its signature is the theorem
`minkowskiMetric_hasSignature` below. -/
noncomputable def minkowskiMetric : PseudoRiemannianMetric (Fin 4 → ℝ) where
  form := minkowskiForm
  symm := minkowskiForm_symm
  nondeg := minkowskiForm_nondeg

/-- The Minkowski metric has the expected form on vectors. -/
theorem minkowskiMetric_apply (v w : Fin 4 → ℝ) :
    minkowskiMetric.form v w = - v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 :=
  rfl

/-- The Minkowski metric has signature `(3, 1)`: in the standard basis
the form is diagonal `(-1, 1, 1, 1)`, coordinate `0` timelike, and
Sylvester's law counts three positive and one negative entry. -/
theorem minkowskiMetric_hasSignature : minkowskiMetric.HasSignature 3 1 := by
  have h := minkowskiMetric.hasSignature_of_diagonal (Pi.basisFun ℝ (Fin 4))
    (fun i => if i = 0 then (-1 : ℝ) else 1) (by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [minkowskiMetric_apply, Pi.basisFun_apply, Pi.single_apply])
  have hp : {i : Fin 4 | 0 < (if i = 0 then (-1 : ℝ) else 1)}.ncard = 3 := by
    rw [show {i : Fin 4 | 0 < (if i = 0 then (-1 : ℝ) else 1)} = {1, 2, 3} from by
      ext i
      fin_cases i <;> simp]
    rw [Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  have hq : {i : Fin 4 | (if i = 0 then (-1 : ℝ) else 1) < 0}.ncard = 1 := by
    rw [show {i : Fin 4 | (if i = 0 then (-1 : ℝ) else 1) < 0} = {0} from by
      ext i
      fin_cases i <;> simp]
    exact Set.ncard_singleton 0
  rwa [hp, hq] at h

/-- The constant component field of a metric on `Fin n → ℝ`: the components of the
fiber form in the standard basis, the same at every point. -/
noncomputable def PseudoRiemannianMetric.constantComponents {n : ℕ}
    (g : PseudoRiemannianMetric (Fin n → ℝ)) :
    (Fin n → ℝ) → Fin n → Fin n → ℝ :=
  fun _ i j => g.form (Pi.single i 1) (Pi.single j 1)

/-- The fiber inner product of a positive-definite `(n, 0)` metric, as a plain
definition. This is not an instance: nothing is registered with typeclass inference,
so this definition cannot create a diamond. -/
noncomputable def PseudoRiemannianMetric.fiberInner {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (g : PseudoRiemannianMetric V) (hg : PositiveDefiniteMetric g n) :
    V → V → ℝ :=
  fun v w => g.form v w

/-- The fiber inner product is the metric form, by definition. -/
theorem PseudoRiemannianMetric.fiberInner_apply {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (g : PseudoRiemannianMetric V) (hg : PositiveDefiniteMetric g n)
    (v w : V) :
    g.fiberInner hg v w = g.form v w :=
  rfl

/-- The fiber inner product of a positive-definite metric is symmetric. -/
theorem PseudoRiemannianMetric.fiberInner_symm {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (g : PseudoRiemannianMetric V) (hg : PositiveDefiniteMetric g n)
    (v w : V) :
    g.fiberInner hg v w = g.fiberInner hg w v :=
  g.symm v w
