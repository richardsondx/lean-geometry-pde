/-
Steward urgency unit F5: exterior derivative on R^n, degree 0.
Named result: the exterior derivative of a function is its differential,
in Lee, Introduction to Smooth Manifolds, Chapter 14, and Tu, An
Introduction to Manifolds, Section 17: for a smooth function `f` on
`R^n`, the exterior derivative `df` is the 1-form whose value at a point
`x` on a tangent vector `w` is the directional derivative
`df_x(w) = Df(x) w`, the Fréchet derivative of `f` at `x` applied to `w`.
This file constructs `df` at a point as a Mathlib alternating map of
degree 1 (the same fiber type that unit F4's `AlternatingForm n 1`
abbreviates; this file is self-contained so it does not depend on the
unmerged F4 branch), and proves the evaluation formula, that the
exterior derivative of a constant function is zero, additivity, and
homogeneity under multiplication by a constant.
-/

import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

variable {n : ℕ}

/-- The exterior derivative of a function `f : R^n → ℝ` at a point `x`,
as a 1-form at `x`: the alternating map of degree 1 whose single entry
is evaluated by the Fréchet derivative, `df_x(w) = Df(x) w`. A degree 1
alternating map has no repeated-entry condition to check (two distinct
indices in `Fin 1` do not exist), so the alternating field is vacuous.
Named result: Lee, Introduction to Smooth Manifolds, Chapter 14, the
exterior derivative in degree 0 is the differential. -/
noncomputable def extDerivZero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→ₗ[ℝ] ℝ where
  toFun v := fderiv ℝ f x (v 0)
  map_update_add' v i y z := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Function.update_self, map_add]
  map_update_smul' v i c y := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Function.update_self, map_smul, RingHom.id_apply, smul_eq_mul]
  map_eq_zero_of_eq' _ i j _ hij := (hij (Subsingleton.elim i j)).elim

/-- The exterior derivative in degree 0, evaluated: `df` at `x` on the
single vector `v 0` is the Fréchet derivative of `f` at `x` applied to
that vector. -/
theorem extDerivZero_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    extDerivZero f x v = fderiv ℝ f x (v 0) :=
  rfl

/-- The exterior derivative in degree 0 on one tangent vector `w`:
`df_x(w) = Df(x) w`. -/
theorem extDerivZero_apply_single (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) :
    extDerivZero f x (fun _ => w) = fderiv ℝ f x w :=
  rfl

/-- The exterior derivative of a constant function is the zero 1-form. -/
theorem extDerivZero_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    extDerivZero (fun _ => c) x = 0 := by
  ext v
  simp only [extDerivZero_apply, fderiv_const_apply, zero_apply]

/-- The exterior derivative in degree 0 is additive: for differentiable
`f` and `g`, `d(f + g) = df + dg` at each point. -/
theorem extDerivZero_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    extDerivZero (f + g) x = extDerivZero f x + extDerivZero g x := by
  ext v
  simp only [extDerivZero_apply, fderiv_add hf hg, add_apply]

/-- The exterior derivative in degree 0 is homogeneous under
multiplication by a constant: for differentiable `f`,
`d(c * f) = c • df` at each point. -/
theorem extDerivZero_const_mul (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    extDerivZero (fun y => c * f y) x = c • extDerivZero f x := by
  ext v
  show fderiv ℝ (fun y => c * f y) x (v 0) = c • fderiv ℝ f x (v 0)
  rw [fderiv_const_mul hf]
  rfl

#print axioms extDerivZero_apply
#print axioms extDerivZero_apply_single
#print axioms extDerivZero_const
#print axioms extDerivZero_add
#print axioms extDerivZero_const_mul
