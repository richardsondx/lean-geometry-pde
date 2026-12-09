/-
Steward urgency unit F6: volume forms on R^n.
Named result: the standard volume form on R^n, in Lee, Introduction to
Smooth Manifolds, Chapter 14, and Tu, An Introduction to Manifolds,
Section 15: the volume form `dx^1 ∧ ... ∧ dx^n` is the alternating
`n`-form whose value on the standard basis `(e_1, ..., e_n)` is `1`.
Equivalently it is the determinant of the matrix of components. This
file constructs it at a point as the determinant alternating map of
the standard orthonormal basis of `R^n`, and proves its value on the
standard basis is `1`, the alternating property, the sign change under
a permutation of the entries, and the uniqueness statement: every
alternating `n`-form to `ℝ` is a constant multiple of this one.
-/

import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.PiL2

variable {n : ℕ}

/-- The standard volume form on `R^n`, at the algebraic (single point)
level: the determinant alternating map of the standard orthonormal
basis, an alternating `n`-form on `EuclideanSpace ℝ (Fin n)` with
values in `ℝ`. Named result: Lee, Introduction to Smooth Manifolds,
Chapter 14, the standard volume form `dx^1 ∧ ... ∧ dx^n`. -/
noncomputable def volumeForm (n : ℕ) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det

/-- The standard volume form, evaluated on the standard basis as a
family of vectors, is `1`. -/
theorem volumeForm_apply_basis :
    volumeForm n (EuclideanSpace.basisFun (Fin n) ℝ).toBasis = 1 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det_self

/-- The standard volume form, evaluated on the standard basis vectors
`e_i = EuclideanSpace.single i 1`, is `1`. This is the named
normalization of the standard volume form. -/
theorem volumeForm_apply_single :
    volumeForm n (fun i => EuclideanSpace.single i (1 : ℝ)) = 1 := by
  have h : (fun i => EuclideanSpace.single i (1 : ℝ)) =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
    funext i
    simp [EuclideanSpace.basisFun_apply]
  rw [h]
  exact volumeForm_apply_basis

/-- The alternating property of the volume form, stated directly: it
is zero on any family of vectors with a repeated entry. -/
theorem volumeForm_eq_zero_of_eq
    {v : Fin n → EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (h : v i = v j) (hij : i ≠ j) :
    volumeForm n v = 0 :=
  (volumeForm n).map_eq_zero_of_eq v h hij

/-- The volume form changes by the sign of a permutation when its
entries are permuted: `vol (v ∘ σ) = sign σ • vol v`. -/
theorem volumeForm_perm (v : Fin n → EuclideanSpace ℝ (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    volumeForm n (v ∘ σ) = σ.sign • volumeForm n v :=
  (volumeForm n).map_perm v σ

/-- Uniqueness of the volume form up to a constant factor: every
alternating `n`-form `f` on `R^n` with values in `ℝ` equals its own
value on the standard basis times the standard volume form. -/
theorem eq_smul_volumeForm
    (f : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ) :
    f = f (EuclideanSpace.basisFun (Fin n) ℝ).toBasis • volumeForm n :=
  f.eq_smul_basis_det _

#print axioms volumeForm_apply_basis
#print axioms volumeForm_apply_single
#print axioms volumeForm_eq_zero_of_eq
#print axioms volumeForm_perm
#print axioms eq_smul_volumeForm
