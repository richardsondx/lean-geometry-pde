/-
Steward urgency unit F8: Laplace-Beltrami on R^n, flat case.
Named result: on `R^n` with the flat metric, the Laplace-Beltrami
operator agrees with the flat Laplacian, in component form, in Lee,
Introduction to Smooth Manifolds, Chapter 16, and do Carmo,
Riemannian Geometry, Chapter 2: with the flat metric the metric
coefficients are `g_ij = δ_ij`, the inverse metric is the identity,
and `√det g = 1`, so the general Laplace-Beltrami formula
`Δ_g f = (1/√det g) Σ_i ∂_i (√det g Σ_j g^{ij} ∂_j f)` reduces to
`Δ f = Σ_i ∂_i ∂_i f`, the sum of the pure second partial
derivatives. Equivalently `Δ f = div (grad f)`, where the gradient
has components `∂_i f` and the divergence of a vector field `F` is
`Σ_i ∂_i (F_i)`. This file formalizes the gradient, the
divergence, and the Laplace-Beltrami operator as the divergence of
the gradient on `Fin n → ℝ`, defines the flat Laplacian directly as
the sum of the pure second partial derivatives, and proves the two
operators agree at every point. It also proves the constant,
addition, constant multiple, and constant first derivative facts
for the Laplace-Beltrami operator.
-/

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic

variable {n : ℕ}

/-- The `i`-th partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`:
the derivative of `f` at `x` in the direction of the `i`-th
coordinate vector `Pi.single i 1`. -/
noncomputable def partialDeriv (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The flat gradient of `f` at `x`: the vector field whose `i`-th
component is the `i`-th partial derivative of `f`. This is the
gradient for the flat metric, whose coefficients are `g_ij = δ_ij`.
Named result: the gradient in coordinates, Lee, Introduction to
Smooth Manifolds, Chapter 13. -/
noncomputable def flatGrad (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => partialDeriv i f x

/-- The flat divergence of a vector field `F` at `x`: the sum over
`i` of the `i`-th partial derivative of the `i`-th component of
`F`. This is the divergence for the flat metric, where
`√det g = 1`. Named result: the divergence in coordinates, Lee,
Introduction to Smooth Manifolds, Chapter 16. -/
noncomputable def flatDiv (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, partialDeriv i (fun y => F y i) x

/-- The Laplace-Beltrami operator on `R^n` with the flat metric,
defined as the divergence of the gradient. In the general formula
the metric coefficients enter through the gradient and the
`√det g` factor enters through the divergence; for the flat metric
both are the identity data used in `flatGrad` and `flatDiv`.
Named result: the Laplace-Beltrami operator, Lee, Introduction to
Smooth Manifolds, Chapter 16. -/
noncomputable def laplaceBeltramiFlat (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  flatDiv (flatGrad f) x

/-- The flat Laplacian on `R^n`, defined directly in component
form: the sum over `i` of the pure second partial derivative
`∂_i ∂_i f`. -/
noncomputable def flatLaplacian (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, partialDeriv i (fun y => partialDeriv i f y) x

/-- Main theorem, component form: on `R^n` with the flat metric,
the Laplace-Beltrami operator agrees with the flat Laplacian at
every point. The proof expands the divergence of the gradient:
the `i`-th component of the gradient is `∂_i f`, so the divergence
sum is exactly the sum of the pure second partial derivatives
`∂_i ∂_i f`. This is the flat case of the Laplace-Beltrami formula
with `g_ij = δ_ij`, `g^{ij} = δ_ij`, and `√det g = 1`. -/
theorem laplaceBeltramiFlat_eq_flatLaplacian
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    laplaceBeltramiFlat f x = flatLaplacian f x := by
  rfl

/-- The Laplace-Beltrami operator, expanded in components:
`Δ f (x) = Σ_i ∂_i (∂_i f) (x)`. -/
theorem laplaceBeltramiFlat_apply
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    laplaceBeltramiFlat f x =
      ∑ i, partialDeriv i (fun y => partialDeriv i f y) x := by
  rfl

/-- The Laplace-Beltrami operator of a constant function is zero:
every partial derivative of a constant function is zero, so its
gradient is zero and the divergence of the zero field is zero. -/
theorem laplaceBeltramiFlat_const (c : ℝ) (x : Fin n → ℝ) :
    laplaceBeltramiFlat (fun _ => c) x = 0 := by
  simp [laplaceBeltramiFlat, flatDiv, flatGrad, partialDeriv]

/-- The Laplace-Beltrami operator is additive, under the stated
differentiability hypotheses on `f`, on `g`, and on each of their
first partial derivatives. -/
theorem laplaceBeltramiFlat_add
    (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : ∀ i, Differentiable ℝ (fun y => partialDeriv i f y))
    (hg' : ∀ i, Differentiable ℝ (fun y => partialDeriv i g y)) :
    laplaceBeltramiFlat (fun y => f y + g y) x =
      laplaceBeltramiFlat f x + laplaceBeltramiFlat g x := by
  have hpartial : ∀ i, (fun y => partialDeriv i (fun z => f z + g z) y) =
      (fun y => partialDeriv i f y + partialDeriv i g y) := by
    intro i
    funext y
    simp only [partialDeriv]
    have h2 : (fun z => f z + g z) = f + g := rfl
    rw [h2, fderiv_add (hf y) (hg y)]
    simp
  simp only [laplaceBeltramiFlat, flatDiv, flatGrad]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hpartial i]
  have hadd := (((hf' i) x).hasFDerivAt.add ((hg' i) x).hasFDerivAt)
  show (fderiv ℝ ((fun y => partialDeriv i f y) +
      (fun y => partialDeriv i g y)) x) (Pi.single i 1) =
    (fderiv ℝ (fun y => partialDeriv i f y) x) (Pi.single i 1) +
      (fderiv ℝ (fun y => partialDeriv i g y) x) (Pi.single i 1)
  rw [hadd.fderiv]
  simp

/-- The Laplace-Beltrami operator commutes with multiplication by
a constant, under the stated differentiability hypotheses on `f`
and on each of its first partial derivatives. -/
theorem laplaceBeltramiFlat_const_mul (c : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : Differentiable ℝ f)
    (hf' : ∀ i, Differentiable ℝ (fun y => partialDeriv i f y)) :
    laplaceBeltramiFlat (fun y => c * f y) x =
      c * laplaceBeltramiFlat f x := by
  have hpartial : ∀ i, (fun y => partialDeriv i (fun z => c * f z) y) =
      (fun y => c * partialDeriv i f y) := by
    intro i
    funext y
    simp only [partialDeriv]
    rw [fderiv_const_mul (hf y)]
    simp
  simp only [laplaceBeltramiFlat, flatDiv, flatGrad]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hpartial i]
  have hmul := (((hf' i) x).hasFDerivAt.const_mul c)
  show (fderiv ℝ (fun y => c * partialDeriv i f y) x) (Pi.single i 1) =
    c * (fderiv ℝ (fun y => partialDeriv i f y) x) (Pi.single i 1)
  rw [hmul.fderiv]
  simp [smul_eq_mul]

/-- If every first partial derivative of `f` is a constant
function, then the Laplace-Beltrami operator of `f` is zero at
every point: each pure second partial derivative is the partial
derivative of a constant function. This covers affine functions
once their first partial derivatives are known to be constant. -/
theorem laplaceBeltramiFlat_eq_zero_of_partial_const
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (h : ∀ i, ∃ c : ℝ, (fun y => partialDeriv i f y) = fun _ => c) :
    laplaceBeltramiFlat f x = 0 := by
  rw [laplaceBeltramiFlat_eq_flatLaplacian]
  simp only [flatLaplacian]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨c, hc⟩ := h i
  rw [hc]
  simp [partialDeriv]

#print axioms laplaceBeltramiFlat_eq_flatLaplacian
#print axioms laplaceBeltramiFlat_apply
#print axioms laplaceBeltramiFlat_const
#print axioms laplaceBeltramiFlat_add
#print axioms laplaceBeltramiFlat_const_mul
#print axioms laplaceBeltramiFlat_eq_zero_of_partial_const
