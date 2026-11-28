/-
Tensor Sobolev spaces on R^n, componentwise.
Run: stage2-mathlib-geometry-phase3-tensor-sobolev-01.
Baseline: Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Exact statements proved in this file:
- `TensorSobolevSpace (n k : ℕ)`: a tensor field of `k` components, each in
  W^{1,2}(R^n), as `PiLp 2 (fun _ : Fin k => sobolevSpace n)`.
- `tensorSobolev_norm_eq`: the norm on the tensor Sobolev space is the square
  root of the sum over components of the squared component W^{1,2} norms.
- `tensorSobolev_norm_nonneg`, `tensorSobolev_norm_eq_zero`,
  `tensorSobolev_norm_add_le`, `tensorSobolev_norm_smul`: that norm satisfies
  the norm axioms, derived from the PiLp norm.
- `tensorSobolevCompleteSpace`: the tensor Sobolev space is complete, from
  completeness of each W^{1,2} component (`sobolevCompleteSpace`) via the
  completeness of the PiLp product. `tensorSobolevInnerProductSpace` makes it
  a Hilbert space.
- `tensorSobolev_hasWeakDeriv`: the `i`-th component of a tensor Sobolev
  element has weak derivatives in the sense of `HasWeakDeriv`, in every basis
  direction.
- `tensorSobolev_hasWeakDeriv_zero`, `tensorSobolev_hasWeakDeriv_add`,
  `tensorSobolev_hasWeakDeriv_smul`: the componentwise weak-derivative
  relation is closed under zero, addition, and scalar multiplication of
  tensor fields.

Novelty tier: Tier 2. Sobolev spaces of tensor fields, componentwise on R^n,
are a new formalization of known analysis in Lean. Nothing here claims a new
mathematical result.

State of the art: the classical theory is in Evans, Partial Differential
Equations, 2010, Chapter 5, weak derivatives and Sobolev spaces on R^n. The
W^{1,2} slice built on here is `PseudoRiemannian/SobolevSlice.lean`. Mathlib
has no Sobolev space of tensor fields; this file builds the first one, on R^n,
componentwise, from the finished W^{1,2} slice.

Limit: this is R^n, componentwise. A Sobolev space of tensor fields on a
general manifold — with charts, transition maps, and a bundle metric — is out
of scope for this file and is still open. No claim is made about manifolds,
embeddings, traces, or Poincare inequalities for tensor fields.

Lean integrity audit: zero placeholders, no axiom beyond propext,
Classical.choice, Quot.sound. Every new theorem below carries a #print axioms
line, and the outputs are recorded in the subagent report.
-/

import PseudoRiemannian.SobolevSlice
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory

noncomputable section

/-- A tensor field of `k` components on R^n, each in W^{1,2}. This is the
componentwise Sobolev space of tensor fields on R^n: a `k`-tuple of W^{1,2}
functions, with the PiLp 2 (Hilbert sum) norm. A general-manifold version,
with charts and a bundle metric, is out of scope here. -/
abbrev TensorSobolevSpace (n k : ℕ) : Type :=
  PiLp 2 (fun _ : Fin k => sobolevSpace n)

/-- The scalar function underlying the `i`-th component of a tensor Sobolev
field: component 0 of the W^{1,2} element. -/
noncomputable def tensorSobolevFun {n k : ℕ} (x : TensorSobolevSpace n k) (i : Fin k) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  (((x i).1.ofLp 0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    EuclideanSpace ℝ (Fin n) → ℝ)

/-- The `j`-th weak derivative of the `i`-th component of a tensor Sobolev
field: component `j.succ` of the W^{1,2} element. -/
noncomputable def tensorSobolevDeriv {n k : ℕ} (x : TensorSobolevSpace n k) (i : Fin k)
    (j : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (((x i).1.ofLp j.succ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    EuclideanSpace ℝ (Fin n) → ℝ)

/-- The norm formula: the tensor Sobolev norm is the square root of the sum
over components of the squared W^{1,2} norms of the components. -/
theorem tensorSobolev_norm_eq {n k : ℕ} (x : TensorSobolevSpace n k) :
    ‖x‖ = Real.sqrt (∑ i : Fin k, ‖x.ofLp i‖ ^ 2) :=
  PiLp.norm_eq_of_L2 x

/-- The tensor Sobolev norm is nonnegative. -/
theorem tensorSobolev_norm_nonneg {n k : ℕ} (x : TensorSobolevSpace n k) :
    0 ≤ ‖x‖ :=
  norm_nonneg x

/-- The tensor Sobolev norm vanishes only at zero. -/
theorem tensorSobolev_norm_eq_zero {n k : ℕ} (x : TensorSobolevSpace n k) :
    ‖x‖ = 0 ↔ x = 0 :=
  norm_eq_zero

/-- The tensor Sobolev norm satisfies the triangle inequality. -/
theorem tensorSobolev_norm_add_le {n k : ℕ} (x y : TensorSobolevSpace n k) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_add_le x y

/-- The tensor Sobolev norm is homogeneous. -/
theorem tensorSobolev_norm_smul {n k : ℕ} (c : ℝ) (x : TensorSobolevSpace n k) :
    ‖c • x‖ = |c| * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- The tensor Sobolev space is complete, from completeness of each W^{1,2}
component via completeness of the PiLp product. -/
noncomputable instance tensorSobolevCompleteSpace {n k : ℕ} :
    CompleteSpace (TensorSobolevSpace n k) :=
  inferInstance

/-- The tensor Sobolev space is a Hilbert space: the inner product is the
PiLp 2 inner product over the W^{1,2} components. -/
noncomputable instance tensorSobolevInnerProductSpace {n k : ℕ} :
    InnerProductSpace ℝ (TensorSobolevSpace n k) :=
  inferInstance

/-- The `i`-th component of a tensor Sobolev element has weak derivatives in
the sense of `HasWeakDeriv`, in every basis direction: this is exactly the
defining property of the W^{1,2} component. -/
theorem tensorSobolev_hasWeakDeriv {n k : ℕ} (x : TensorSobolevSpace n k)
    (i : Fin k) (j : Fin n) :
    HasWeakDeriv (tensorSobolevFun x i) (tensorSobolevDeriv x i j)
      (EuclideanSpace.single j 1) :=
  (x i).property j

/-- The zero tensor field has weak derivative zero in every component. -/
theorem tensorSobolev_hasWeakDeriv_zero {n k : ℕ} (i : Fin k) (j : Fin n) :
    HasWeakDeriv (tensorSobolevFun (0 : TensorSobolevSpace n k) i)
      (tensorSobolevDeriv (0 : TensorSobolevSpace n k) i j)
      (EuclideanSpace.single j 1) := by
  have h0 := HasWeakDeriv.zero (m := EuclideanSpace.single j (1 : ℝ))
  apply h0.congr_ae
  · have e : tensorSobolevFun (0 : TensorSobolevSpace n k) i =ᵐ[volume]
        (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
      show (((0 : TensorSobolevSpace n k) i).1.ofLp 0 :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] 0
      rw [PiLp.zero_apply]
      exact MeasureTheory.Lp.coeFn_zero _ _ _
    exact e.symm
  · have e : tensorSobolevDeriv (0 : TensorSobolevSpace n k) i j =ᵐ[volume]
        (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
      show (((0 : TensorSobolevSpace n k) i).1.ofLp j.succ :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] 0
      rw [PiLp.zero_apply]
      exact MeasureTheory.Lp.coeFn_zero _ _ _
    exact e.symm

/-- Weak derivatives of tensor fields add componentwise. -/
theorem tensorSobolev_hasWeakDeriv_add {n k : ℕ} (x y : TensorSobolevSpace n k)
    (i : Fin k) (j : Fin n) :
    HasWeakDeriv (tensorSobolevFun (x + y) i) (tensorSobolevDeriv (x + y) i j)
      (EuclideanSpace.single j 1) := by
  have h := (tensorSobolev_hasWeakDeriv x i j).add (tensorSobolev_hasWeakDeriv y i j)
  apply h.congr_ae
  · have e : tensorSobolevFun (x + y) i =ᵐ[volume]
        (tensorSobolevFun x i + tensorSobolevFun y i) := by
      show (((x + y) i).1.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (((x i).1.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) +
          ((y i).1.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ))
      rw [PiLp.add_apply]
      exact MeasureTheory.Lp.coeFn_add _ _
    exact e.symm
  · have e : tensorSobolevDeriv (x + y) i j =ᵐ[volume]
        (tensorSobolevDeriv x i j + tensorSobolevDeriv y i j) := by
      show (((x + y) i).1.ofLp j.succ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (((x i).1.ofLp j.succ : EuclideanSpace ℝ (Fin n) → ℝ) +
          ((y i).1.ofLp j.succ : EuclideanSpace ℝ (Fin n) → ℝ))
      rw [PiLp.add_apply]
      exact MeasureTheory.Lp.coeFn_add _ _
    exact e.symm

/-- Weak derivatives of tensor fields scale componentwise. -/
theorem tensorSobolev_hasWeakDeriv_smul {n k : ℕ} (c : ℝ) (x : TensorSobolevSpace n k)
    (i : Fin k) (j : Fin n) :
    HasWeakDeriv (tensorSobolevFun (c • x) i) (tensorSobolevDeriv (c • x) i j)
      (EuclideanSpace.single j 1) := by
  have h := (tensorSobolev_hasWeakDeriv x i j).smul c
  apply h.congr_ae
  · have e : tensorSobolevFun (c • x) i =ᵐ[volume]
        (c • tensorSobolevFun x i) := by
      show (((c • x) i).1.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (c • ((x i).1.ofLp 0 : EuclideanSpace ℝ (Fin n) → ℝ))
      rw [PiLp.smul_apply]
      exact MeasureTheory.Lp.coeFn_smul _ _
    exact e.symm
  · have e : tensorSobolevDeriv (c • x) i j =ᵐ[volume]
        (c • tensorSobolevDeriv x i j) := by
      show (((c • x) i).1.ofLp j.succ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (c • ((x i).1.ofLp j.succ : EuclideanSpace ℝ (Fin n) → ℝ))
      rw [PiLp.smul_apply]
      exact MeasureTheory.Lp.coeFn_smul _ _
    exact e.symm

end

#print axioms tensorSobolevFun
#print axioms tensorSobolevDeriv
#print axioms tensorSobolev_norm_eq
#print axioms tensorSobolev_norm_nonneg
#print axioms tensorSobolev_norm_eq_zero
#print axioms tensorSobolev_norm_add_le
#print axioms tensorSobolev_norm_smul
#print axioms tensorSobolevCompleteSpace
#print axioms tensorSobolevInnerProductSpace
#print axioms tensorSobolev_hasWeakDeriv
#print axioms tensorSobolev_hasWeakDeriv_zero
#print axioms tensorSobolev_hasWeakDeriv_add
#print axioms tensorSobolev_hasWeakDeriv_smul
