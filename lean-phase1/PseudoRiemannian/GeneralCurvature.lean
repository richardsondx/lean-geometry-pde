/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Curvature for a general non-flat metric on R^n

What is proved here: Riemann, Ricci, and scalar curvature for the Koszul
symbols of a general metric field, built on `koszulGamma` from
`PseudoRiemannian.GeneralLeviCivita` and the component definitions from
`PseudoRiemannian.LeviCivita`. The curvature of any symbol field is
antisymmetric in its last two indices, it vanishes on the diagonal, and it
vanishes for the flat symbols. A concrete symbol field on `Fin 2 → ℝ` has
nonzero curvature, so the definitions can see non-flat geometry.

What is NOT proved here: the witness field is a symbol field only. It is not
shown to be the Koszul field of any metric, so it does not prove that some
metric has nonzero curvature. The Bianchi identities are not proved here.
No manifold theory, no Einstein equations, no Kerr content.

Lean 4.36.0, Mathlib v4.36.0.

Convention: `Γ i k j` means `Γ^i_{kj}`, as in `PseudoRiemannian.LeviCivita`.
-/

import PseudoRiemannian.GeneralLeviCivita
import PseudoRiemannian.LeviCivita
import Mathlib.Analysis.Calculus.FDeriv.Prod

open Module Finset
open scoped BigOperators

/-- Riemann curvature of the Koszul symbols of a general metric field `g`
with inverse field `ginv`. -/
noncomputable def generalRiemann (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  riemannComponents n (koszulGamma n g ginv) x i j k l

/-- `generalRiemann` is the Riemann components of the Koszul symbols. -/
theorem generalRiemann_eq (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (i j k l : Fin n) :
    generalRiemann n g ginv x i j k l
      = riemannComponents n (koszulGamma n g ginv) x i j k l :=
  rfl

/-- Ricci curvature of the Koszul symbols of a general metric field. -/
noncomputable def generalRicci (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (j l : Fin n) : ℝ :=
  ricciComponents n (koszulGamma n g ginv) x j l

/-- `generalRicci` is the Ricci components of the Koszul symbols. -/
theorem generalRicci_eq (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (j l : Fin n) :
    generalRicci n g ginv x j l
      = ricciComponents n (koszulGamma n g ginv) x j l :=
  rfl

/-- Scalar curvature of the Koszul symbols of a general metric field, traced
with the inverse metric components `ginvField`. -/
noncomputable def generalScalar (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginvField : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  scalarCurvature n (koszulGamma n g ginv) ginvField x

/-- `generalScalar` is the scalar curvature of the Koszul symbols. -/
theorem generalScalar_eq (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginvField : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    generalScalar n g ginv ginvField x
      = scalarCurvature n (koszulGamma n g ginv) ginvField x :=
  rfl

/-- Riemann components are antisymmetric in the last two indices. This holds
for any symbol field, with no hypotheses. The two derivative terms swap with
a sign, and the two product terms swap with a sign. -/
theorem riemannComponents_antisymm {n : ℕ}
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n) (x : Fin n → ℝ)
    (i j k l : Fin n) :
    riemannComponents n Γ x i j k l = - riemannComponents n Γ x i j l k := by
  have hsum : (∑ m, (Γ x i l m * Γ x m k j - Γ x i k m * Γ x m l j))
      = -∑ m, (Γ x i k m * Γ x m l j - Γ x i l m * Γ x m k j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  unfold riemannComponents
  rw [hsum]
  ring

/-- Riemann components vanish on the diagonal. This holds for any symbol
field, with no hypotheses. -/
theorem riemannComponents_diag {n : ℕ}
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n) (x : Fin n → ℝ)
    (i j k : Fin n) :
    riemannComponents n Γ x i j k k = 0 := by
  unfold riemannComponents
  simp

/-- The Koszul Riemann curvature is antisymmetric in its last two indices. -/
theorem generalRiemann_antisymm (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (i j k l : Fin n) :
    generalRiemann n g ginv x i j k l = - generalRiemann n g ginv x i j l k :=
  riemannComponents_antisymm (koszulGamma n g ginv) x i j k l

/-- The Koszul Riemann curvature vanishes on the diagonal. -/
theorem generalRiemann_diag (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (i j k : Fin n) :
    generalRiemann n g ginv x i j k k = 0 :=
  riemannComponents_diag (koszulGamma n g ginv) x i j k

/-- Riemann components vanish for the flat symbols. The symbols are zero, so
their derivatives are zero and every product term is zero. -/
theorem riemannComponents_flat (n : ℕ) (x : Fin n → ℝ) (i j k l : Fin n) :
    riemannComponents n (flatChristoffel n) x i j k l = 0 := by
  have h : ∀ a b : Fin n,
      (fun y : Fin n → ℝ => flatChristoffel n y i a b) = Function.const _ (0 : ℝ) :=
    fun _ _ => rfl
  unfold riemannComponents
  rw [h l j, h k j, fderiv_const]
  simp [flatChristoffel]

/-- Ricci components vanish for the flat symbols. -/
theorem ricciComponents_flat (n : ℕ) (x : Fin n → ℝ) (j l : Fin n) :
    ricciComponents n (flatChristoffel n) x j l = 0 := by
  unfold ricciComponents
  exact Finset.sum_eq_zero fun i _ => riemannComponents_flat n x i j i l

/-- Scalar curvature vanishes for the flat symbols, for any inverse metric
components. -/
theorem scalarCurvature_flat (n : ℕ) (ginv : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    scalarCurvature n (flatChristoffel n) ginv x = 0 := by
  unfold scalarCurvature
  simp [ricciComponents_flat]

/-- The derivative of the zeroth coordinate function on `Fin 2 → ℝ`, in the
zeroth coordinate direction, is `1`. The coordinate function is the
projection, and the projection applied to the zeroth basis vector is `1`. -/
theorem fderiv_coord_zero :
    fderiv ℝ (fun y : Fin 2 → ℝ => y 0) (0 : Fin 2 → ℝ) (Pi.single 0 1) = 1 := by
  have h : fderiv ℝ (fun y : Fin 2 → ℝ => y 0) (0 : Fin 2 → ℝ)
      = ContinuousLinearMap.proj (0 : Fin 2) :=
    (hasFDerivAt_apply (0 : Fin 2) (0 : Fin 2 → ℝ)).fderiv
  rw [h, ContinuousLinearMap.proj_apply]
  simp

/-- An explicit symbol field on `Fin 2 → ℝ` with nonzero curvature. The only
nonzero components are `Γ^1_{01} = x 0` and `Γ^1_{10} = x 0`. This is a
symbol field only. It is not claimed to be the Koszul field of any metric. -/
def witnessGamma : (Fin 2 → ℝ) → ChristoffelSymbols 2 :=
  fun x i k j =>
    if i = 1 ∧ k = 0 ∧ j = 1 then x 0
    else if i = 1 ∧ k = 1 ∧ j = 0 then x 0
    else 0

/-- The witness field vanishes at the origin, so every product term in the
curvature formula is zero there. -/
theorem witnessGamma_at_zero (i k j : Fin 2) :
    witnessGamma (0 : Fin 2 → ℝ) i k j = 0 := by
  simp [witnessGamma]

/-- The witness component `Γ^1_{00}` is zero everywhere. -/
theorem witnessGamma_100 (y : Fin 2 → ℝ) : witnessGamma y 1 0 0 = 0 := by
  simp [witnessGamma]

/-- The witness component `Γ^1_{10}` is the zeroth coordinate function. -/
theorem witnessGamma_110 (y : Fin 2 → ℝ) : witnessGamma y 1 1 0 = y 0 := by
  simp [witnessGamma]

/-- The witness field has nonzero curvature: `R^1_{010} = -1` at the origin.
The first derivative term is zero, the second is `1`, and the product terms
are zero, so the total is `0 - 1 + 0 = -1`. -/
theorem witness_riemann_nonzero :
    riemannComponents 2 witnessGamma 0 1 0 1 0 = -1 := by
  have hfun1 : (fun y : Fin 2 → ℝ => witnessGamma y 1 0 0) = Function.const _ (0 : ℝ) := by
    funext y
    rw [witnessGamma_100]
    rfl
  have hfun2 : (fun y : Fin 2 → ℝ => witnessGamma y 1 1 0) = (fun y : Fin 2 → ℝ => y 0) := by
    funext y
    exact witnessGamma_110 y
  have hsum : (∑ m : Fin 2, (witnessGamma (0 : Fin 2 → ℝ) 1 1 m * witnessGamma 0 m 0 0
      - witnessGamma (0 : Fin 2 → ℝ) 1 0 m * witnessGamma 0 m 1 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    simp [witnessGamma_at_zero]
  unfold riemannComponents
  rw [hfun1, hfun2, fderiv_const, fderiv_coord_zero, hsum]
  norm_num

#print axioms generalRiemann_eq
#print axioms generalRicci_eq
#print axioms generalScalar_eq
#print axioms riemannComponents_antisymm
#print axioms riemannComponents_diag
#print axioms generalRiemann_antisymm
#print axioms generalRiemann_diag
#print axioms riemannComponents_flat
#print axioms ricciComponents_flat
#print axioms scalarCurvature_flat
#print axioms fderiv_coord_zero
#print axioms witnessGamma_at_zero
#print axioms witnessGamma_100
#print axioms witnessGamma_110
#print axioms witness_riemann_nonzero
