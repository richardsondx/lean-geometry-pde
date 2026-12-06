/-
Steward urgency unit F4: differential forms on R^n, first step.
Named result: the wedge product of two 1-forms, in Lee, Introduction to
Smooth Manifolds, Chapter 14, and Tu, An Introduction to Manifolds,
Section 12: for covectors `a` and `b`, the wedge `a ∧ b` is the
alternating 2-form with `(a ∧ b)(v, w) = a v * b w - a w * b v`.
This file defines scalar alternating forms on `R^n` as Mathlib
alternating maps, constructs the wedge of two 1-forms by that
determinant formula, and proves the alternating property, the
antisymmetry `b ∧ a = -(a ∧ b)`, additivity in the first factor, and
`a ∧ a = 0`.
-/

import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

variable {n : ℕ}

/-- A scalar alternating `k`-form on `R^n`, at the algebraic (single
point) level: a Mathlib alternating map from `Fin k` copies of
`EuclideanSpace ℝ (Fin n)` to `ℝ`. A differential `k`-form on `R^n`
assigns one of these to each point; this unit works with the fiber. -/
abbrev AlternatingForm (n k : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) [⋀^Fin k]→ₗ[ℝ] ℝ

/-- The wedge product of two 1-forms (covectors) `a` and `b` on `R^n`,
by the determinant formula `(a ∧ b)(v, w) = a v * b w - a w * b v`.
The result is an alternating 2-form: the `map_eq_zero_of_eq'` field is
the alternating property, proved by cases on the two indices. Named
result: Lee, Introduction to Smooth Manifolds, Chapter 14, the wedge
product of 1-forms. -/
def wedgeOne (a b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    AlternatingForm n 2 where
  toFun v := a (v 0) * b (v 1) - a (v 1) * b (v 0)
  map_update_add' v i x y := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by omega), map_add]
      ring
    · simp only [Function.update_self,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by omega), map_add]
      ring
  map_update_smul' v i c x := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by omega), map_smul, RingHom.id_apply,
        smul_eq_mul]
      ring
    · simp only [Function.update_self,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by omega), map_smul, RingHom.id_apply,
        smul_eq_mul]
      ring
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The wedge of two 1-forms, evaluated: the determinant formula. -/
theorem wedgeOne_apply (a b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (v : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    wedgeOne a b v = a (v 0) * b (v 1) - a (v 1) * b (v 0) :=
  rfl

/-- The alternating property of the wedge, stated directly: the wedge
of two 1-forms is zero on any pair of vectors with a repeated entry. -/
theorem wedgeOne_eq_zero_of_eq (a b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    {v : Fin 2 → EuclideanSpace ℝ (Fin n)} {i j : Fin 2}
    (h : v i = v j) (hij : i ≠ j) :
    wedgeOne a b v = 0 :=
  (wedgeOne a b).map_eq_zero_of_eq v h hij

/-- The wedge of a 1-form with itself is zero. -/
theorem wedgeOne_self (a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    wedgeOne a a = 0 := by
  ext v
  simp only [wedgeOne_apply, zero_apply]
  rw [mul_comm (a (v 1)) (a (v 0))]
  exact sub_self _

/-- The wedge of two 1-forms is antisymmetric: `b ∧ a = -(a ∧ b)`. -/
theorem wedgeOne_antisymm (a b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    wedgeOne b a = -wedgeOne a b := by
  ext v
  simp only [wedgeOne_apply, neg_apply]
  ring

/-- The wedge of two 1-forms is additive in its first factor. -/
theorem wedgeOne_add_left (a a' b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    wedgeOne (a + a') b = wedgeOne a b + wedgeOne a' b := by
  ext v
  simp only [wedgeOne_apply, add_apply, LinearMap.add_apply]
  ring

#print axioms wedgeOne_apply
#print axioms wedgeOne_eq_zero_of_eq
#print axioms wedgeOne_self
#print axioms wedgeOne_antisymm
#print axioms wedgeOne_add_left
