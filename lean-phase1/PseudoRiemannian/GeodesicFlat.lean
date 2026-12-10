/-
Steward urgency unit F7: geodesics on R^n with the flat metric.
Named result: a geodesic on Euclidean space is a straight line, in
Lee, Introduction to Smooth Manifolds, Chapter 12, and do Carmo,
Riemannian Geometry, Chapter 3: on `R^n` with the flat metric the
Christoffel symbols are all zero, so the geodesic equation, stated
with the covariant derivative along the curve, is `γ''(t) = 0`, and
its solutions are exactly the affine curves `γ(t) = a + t • b`.
This file works on `EuclideanSpace ℝ (Fin n)`. The flat covariant
derivative of the velocity field along `γ` is the ordinary second
derivative `deriv (deriv γ)`, because every Christoffel correction
term is zero in the flat metric. The file defines a flat geodesic by
that equation, proves the velocity is constant, proves the curve is
the affine line through its starting point with its starting
velocity, and proves the converse: every affine curve is a flat
geodesic.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

variable {n : ℕ}

/-- A curve in `R^n` is a geodesic for the flat metric when its
velocity is differentiable and the flat covariant derivative of the
velocity along the curve is zero everywhere. In the flat metric the
Christoffel symbols vanish, so the covariant derivative along the
curve is the ordinary derivative of the velocity, `deriv (deriv γ)`.
Named result: the geodesic equation on Euclidean space, Lee,
Introduction to Smooth Manifolds, Chapter 12. -/
def IsFlatGeodesic (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Differentiable ℝ γ ∧ Differentiable ℝ (deriv γ) ∧
    ∀ t, deriv (deriv γ) t = 0

/-- The velocity of a flat geodesic is constant: the velocity at any
two times is the same. -/
theorem IsFlatGeodesic.velocity_const {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsFlatGeodesic γ) (t s : ℝ) :
    deriv γ t = deriv γ s :=
  is_const_of_deriv_eq_zero hγ.2.1 hγ.2.2 t s

/-- A flat geodesic is a straight line: the curve at time `t` is its
starting point plus `t` times its starting velocity. This is the
named conclusion: geodesics on `R^n` with the flat metric are
straight lines. -/
theorem IsFlatGeodesic.eq_affine {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsFlatGeodesic γ) (t : ℝ) :
    γ t = γ 0 + t • deriv γ 0 := by
  set v := deriv γ 0 with hv
  have hstep : ∀ s, γ (s) = γ 0 + s • v := by
    intro s
    have hderiv : ∀ x, deriv (fun u => γ u - u • v) x = 0 := by
      intro x
      have h1 : HasDerivAt (fun u => u • v) v x := by
        simpa using (hasDerivAt_id x).smul_const v
      have h2 := deriv_sub (hγ.1 x) h1.differentiableAt
      rw [h1.deriv] at h2
      show deriv (γ - fun u => u • v) x = 0
      rw [h2, hγ.velocity_const x 0, ← hv, sub_self]
    have hdiff : Differentiable ℝ (fun u => γ u - u • v) := by
      apply Differentiable.sub hγ.1
      fun_prop
    have hconst := is_const_of_deriv_eq_zero hdiff hderiv s 0
    simp only [zero_smul, sub_zero] at hconst
    have : γ s - s • v = γ 0 := hconst
    exact eq_add_of_sub_eq this
  exact hstep t

/-- A flat geodesic has the straight line form: there are a point
`a` and a vector `b` with `γ t = a + t • b` at every time `t`. -/
theorem IsFlatGeodesic.exists_affine {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsFlatGeodesic γ) :
    ∃ a b : EuclideanSpace ℝ (Fin n), ∀ t, γ t = a + t • b :=
  ⟨γ 0, deriv γ 0, fun t => hγ.eq_affine t⟩

/-- Stepping a flat geodesic: the point at time `t + s` is the point
at time `t` plus `s` times the starting velocity. -/
theorem IsFlatGeodesic.step {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsFlatGeodesic γ) (t s : ℝ) :
    γ (t + s) = γ t + s • deriv γ 0 := by
  rw [hγ.eq_affine (t + s), hγ.eq_affine t, add_smul]
  abel

/-- The converse: every affine curve `γ t = a + t • b` in `R^n` is a
flat geodesic. Its velocity is the constant `b`, so the flat
covariant derivative of the velocity is zero. -/
theorem isFlatGeodesic_affine (a b : EuclideanSpace ℝ (Fin n)) :
    IsFlatGeodesic (fun t => a + t • b) := by
  have hderiv : deriv (fun t => a + t • b) = fun _ : ℝ => b := by
    funext x
    have h1 : HasDerivAt (fun t : ℝ => t • b) b x := by
      simpa using (hasDerivAt_id x).smul_const b
    have h2 : HasDerivAt (fun t => a + t • b) (0 + b) x :=
      (hasDerivAt_const x a).add h1
    rw [h2.deriv]
    simp
  have hdiff : Differentiable ℝ (fun t : ℝ => a + t • b) := by
    fun_prop
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hderiv]
    exact differentiable_const b
  · intro t
    rw [hderiv]
    exact deriv_const t b

#print axioms IsFlatGeodesic.velocity_const
#print axioms IsFlatGeodesic.eq_affine
#print axioms IsFlatGeodesic.exists_affine
#print axioms IsFlatGeodesic.step
#print axioms isFlatGeodesic_affine
