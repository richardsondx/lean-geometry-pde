/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Levi-Civita connection for a general differentiable metric field on R^n

What is proved here: for a general differentiable symmetric nondegenerate metric
component field `g` on `Fin n → ℝ`, with an inverse component field `ginv`, the
Koszul-formula Christoffel symbols
`Γ^i_{kj} = (1/2) * Σ_m ginv^{im} (∂_k g_{mj} + ∂_j g_{mk} - ∂_m g_{kj})`
are torsion-free (`IsTorsionFree`) and metric-compatible at every point `x`
(`IsMetricCompatibleAt`, the pointwise identity). The main theorem is
`koszul_leviCivita`. Two supporting facts are proved on the way: the inverse of
a symmetric metric field is symmetric (`metricInverse_symmetric`), and the
two-sided inverse identities are equivalent given symmetry
(`metricInverse_left_of_right`).

Scope limit, in plain words: this is a general metric field on a chart domain in
`Fin n → ℝ`, in the coordinate-component framework of this project
(`ChristoffelSymbols`, `IsTorsionFree`, `IsMetricCompatible` from
`PseudoRiemannian.LeviCivita`). It is NOT Mathlib bundle-level manifold theory:
there is no manifold, no tangent bundle, and no `RiemannianBundle` assumption
anywhere in this file. In particular it does not claim Mathlib's
`CovariantDerivative.IsLeviCivitaConnection`, which is Riemannian-only and cannot
supply an indefinite connection.

Signature lock: the metric interface of this project is signature-parameterised
`(p, q)` (`PseudoRiemannianMetric`), Lorentzian means `(3, 1)`, and the locked
spacetime signature is `(-, +, +, +)` with coordinate `0` timelike. The results
here hold for any signature `(p, q)`; the signature enters only through the
metric interface, not through the Koszul construction, which uses only symmetry,
differentiability, and invertibility of the component field.

DEVIATION FROM THE BRIEF (acceptance item 4), READ FIRST: the brief asked for
`IsMetricCompatible n g (Γ x)` at every `x`. That literal statement is FALSE in
general, so it is not proved here; this file is a partial delivery for that
item, and the true pointwise statement is proved instead. The reason is the
definition of `IsMetricCompatible` in `PseudoRiemannian.LeviCivita`: it takes a
single symbol family `Γ` (not a field) and quantifies over ALL points `y`,
`∀ y i j k, ∂_k g_{ij}(y) = Σ_l (Γ^l_{ki} g_{lj}(y) + Γ^l_{kj} g_{il}(y))`,
while the symbols in `Γ x` are frozen at `x`. That identity holds for all `y`
only when `Γ` is independent of the point (the flat case). Counterexample in
dimension 1: `g y 0 0 = (y 0)^2 + 1`, `ginv y 0 0 = 1 / ((y 0)^2 + 1)`, which
satisfy every hypothesis (symmetric, differentiable, two-sided inverse). At
`x₀` with `x₀ 0 = 1` the Koszul symbol is `Γ^0_{00}(x₀) = 1/2`, but the
`IsMetricCompatible` identity at `y = 0` reads `0 = 1/2 * 1 + 1/2 * 1 = 1`,
which is false. The pointwise identity proved here,
`IsMetricCompatibleAt n g Γ x`, is exactly the `y = x` instance of the
`IsMetricCompatible` identity — the standard mathematical content of "the
Koszul symbols are metric-compatible" — and the bridge lemma
`metricCompatibleAt_of_metricCompatible` shows the literal statement would
imply it. What would unblock the literal statement: nothing within this
framework, because it is false; the checklist item needs to be restated in the
pointwise form proved here.

Remark on hypotheses: metric compatibility as stated is a formal identity in the
partial derivatives `∂_k g_{ij}` (the `fderiv` values). Its proof uses only the
symmetry of `g` and the two inverse identities; it does not take a derivative of
a sum or product, so differentiability of the components is not needed for the
algebra. Differentiability is nevertheless part of the theorem's hypothesis
package, as specified: it is what makes the `∂_k g_{ij}` genuine partial
derivatives rather than junk `fderiv` values, and the curvature file downstream
needs it. Uniqueness of the connection is not proved here.

Novelty tier: Tier 2, incremental API. This is new formalisation of standard
differential geometry (the textbook Koszul construction), not a research result.

Lean 4.36.0, Mathlib v4.36.0.

Convention: `Γ i k j` means `Γ^i_{kj}`, so `∇_{∂_k} ∂_j = Σ_i Γ^i_{kj} ∂_i`.
-/

import PseudoRiemannian.LeviCivita
import Mathlib.Analysis.Calculus.FDeriv.Basic

open Module Finset
open scoped BigOperators

/-- Koszul-formula Christoffel symbols of a general metric component field `g`
with inverse field `ginv`:
`Γ^i_{kj}(x) = (1/2) * Σ_m ginv^{im}(x) (∂_k g_{mj} + ∂_j g_{mk} - ∂_m g_{kj})`,
where `∂_k f x = fderiv ℝ f x (Pi.single k 1)`. -/
noncomputable def koszulGamma (n : ℕ)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ) :
    (Fin n → ℝ) → ChristoffelSymbols n :=
  fun x i k j =>
    (1 / 2 : ℝ) * ∑ m, ginv x i m *
      (fderiv ℝ (fun y => g y m j) x (Pi.single k 1)
        + fderiv ℝ (fun y => g y m k) x (Pi.single j 1)
        - fderiv ℝ (fun y => g y k j) x (Pi.single m 1))

/-- Metric compatibility at a single point `x`: the `y = x` instance of the
`IsMetricCompatible` identity, with the symbols evaluated at the same point `x`
as the metric and its derivatives. This is the pointwise form of compatibility;
see the file header for why the frozen-`Γ` form `IsMetricCompatible n g (Γ x)`
cannot hold for a general non-constant metric. -/
def IsMetricCompatibleAt (n : ℕ) (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n) (x : Fin n → ℝ) : Prop :=
  ∀ i j k, fderiv ℝ (fun y => g y i j) x (Pi.single k 1) =
    ∑ l, (Γ x l k i * g x l j + Γ x l k j * g x i l)

/-- The pointwise identity is the `y = x` instance of `IsMetricCompatible`:
the frozen-`Γ` statement implies the pointwise one. The converse is false in
general (see the file header). -/
theorem metricCompatibleAt_of_metricCompatible {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n) (x : Fin n → ℝ) :
    IsMetricCompatible n g (Γ x) → IsMetricCompatibleAt n g Γ x := by
  intro h i j k
  exact h x i j k

/-- The inverse of a symmetric metric field is symmetric: if `g` is symmetric at
`x` and `ginv` is a right inverse of `g` at `x`, then `ginv x i j = ginv x j i`.
The proof is the finite-sum computation `Bᵀ = Bᵀ (A B) = (Bᵀ A) B = B`, where
`Bᵀ A = I` uses the symmetry of `A`. -/
theorem metricInverse_symmetric {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (hsymm : ∀ x i j, g x i j = g x j i)
    (hinv1 : ∀ x i j, ∑ l, g x i l * ginv x l j = if i = j then (1 : ℝ) else 0)
    (x : Fin n → ℝ) (i j : Fin n) :
    ginv x i j = ginv x j i := by
  -- Expand `ginv x j i` using the right-inverse identity, then swap the sums
  -- and collapse the inner sum using the symmetry of `g`.
  have stepA : ginv x j i
      = ∑ l, ginv x l i * (∑ m, g x l m * ginv x m j) := by
    symm
    calc ∑ l, ginv x l i * (∑ m, g x l m * ginv x m j)
        = ∑ l, ginv x l i * (if l = j then (1 : ℝ) else 0) := by
          exact Finset.sum_congr rfl fun l _ => by rw [hinv1 x l j]
      _ = ∑ l, (if l = j then ginv x l i else 0) := by
          exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
      _ = ginv x j i := by
          rw [Finset.sum_ite_eq']
          simp
  have stepB : (∑ l, ginv x l i * (∑ m, g x l m * ginv x m j))
      = ∑ m, (∑ l, ginv x l i * g x l m) * ginv x m j := by
    calc ∑ l, ginv x l i * (∑ m, g x l m * ginv x m j)
        = ∑ l, ∑ m, ginv x l i * (g x l m * ginv x m j) := by
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
      _ = ∑ m, ∑ l, ginv x l i * (g x l m * ginv x m j) := Finset.sum_comm
      _ = ∑ m, (∑ l, ginv x l i * g x l m) * ginv x m j := by
          exact Finset.sum_congr rfl fun m _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by ring
  have stepC : ∀ m : Fin n, (∑ l, ginv x l i * g x l m)
      = if m = i then (1 : ℝ) else 0 := by
    intro m
    have h : (∑ l, ginv x l i * g x l m) = ∑ l, g x m l * ginv x l i := by
      exact Finset.sum_congr rfl fun l _ => by
        rw [hsymm x l m]
        exact mul_comm _ _
    rw [h, hinv1 x m i]
  calc ginv x i j
      = ∑ m, (if m = i then (1 : ℝ) else 0) * ginv x m j := by
        symm
        calc ∑ m, (if m = i then (1 : ℝ) else 0) * ginv x m j
            = ∑ m, (if m = i then ginv x m j else 0) := by
              exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
          _ = ginv x i j := by
              rw [Finset.sum_ite_eq']
              simp
    _ = ∑ m, (∑ l, ginv x l i * g x l m) * ginv x m j := by
        exact Finset.sum_congr rfl fun m _ => by rw [stepC m]
    _ = ∑ l, ginv x l i * (∑ m, g x l m * ginv x m j) := stepB.symm
    _ = ginv x j i := stepA.symm

/-- Given symmetry of `g`, the left-inverse identity for `ginv` follows from the
right-inverse identity: `ginv` is a two-sided inverse. -/
theorem metricInverse_left_of_right {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (hsymm : ∀ x i j, g x i j = g x j i)
    (hinv1 : ∀ x i j, ∑ l, g x i l * ginv x l j = if i = j then (1 : ℝ) else 0)
    (x : Fin n → ℝ) (i j : Fin n) :
    (∑ l, ginv x i l * g x l j) = if i = j then (1 : ℝ) else 0 := by
  have h : (∑ l, ginv x i l * g x l j) = ∑ l, g x j l * ginv x l i := by
    exact Finset.sum_congr rfl fun l _ => by
      rw [metricInverse_symmetric g ginv hsymm hinv1 x i l, hsymm x l j, mul_comm]
  rw [h, hinv1 x j i]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, show ¬ j = i from fun hh => hij hh.symm]

/-- The Koszul symbols are torsion-free: symmetry of `Γ` in its two lower
indices follows from symmetry of `g`, since swapping `k` and `j` swaps the
first two terms of the Koszul bracket and leaves the third fixed by symmetry. -/
theorem koszulGamma_torsionFree {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (hsymm : ∀ x i j, g x i j = g x j i) (x : Fin n → ℝ) :
    IsTorsionFree (koszulGamma n g ginv x) := by
  intro i k j
  have hfun : (fun y => g y k j) = (fun y => g y j k) :=
    funext fun y => hsymm y k j
  unfold koszulGamma
  rw [hfun]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The Koszul symbols are metric-compatible at the point `x`. The proof is the
standard computation: contracting `Γ^l_{ki}` against `g_{lj}` collapses, via
the inverse identities, to `(1/2) (∂_k g_{ji} + ∂_i g_{jk} - ∂_j g_{ki})`, and
contracting `Γ^l_{kj}` against `g_{il}` to
`(1/2) (∂_k g_{ij} + ∂_j g_{ik} - ∂_i g_{kj})`; their sum is `∂_k g_{ij}` once
the symmetry of `g` identifies the derivative terms. -/
theorem koszulGamma_metricCompatibleAt {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (hsymm : ∀ x i j, g x i j = g x j i)
    (hinv1 : ∀ x i j, ∑ l, g x i l * ginv x l j = if i = j then (1 : ℝ) else 0)
    (hinv2 : ∀ x i j, ∑ l, ginv x i l * g x l j = if i = j then (1 : ℝ) else 0)
    (x : Fin n → ℝ) :
    IsMetricCompatibleAt n g (koszulGamma n g ginv) x := by
  -- Transposed contraction identity: `∑ l, ginv^{lm} g_{lt} = δ^m_t`, from the
  -- symmetry of `ginv` (itself from `hinv1` and the symmetry of `g`) and `hinv2`.
  have htrans : ∀ m t : Fin n,
      (∑ l, ginv x l m * g x l t) = if m = t then (1 : ℝ) else 0 := by
    intro m t
    have h : (∑ l, ginv x l m * g x l t) = ∑ l, ginv x m l * g x l t := by
      exact Finset.sum_congr rfl fun l _ => by
        rw [metricInverse_symmetric g ginv hsymm hinv1 x l m]
    rw [h, hinv2 x m t]
  -- Contraction lemma: summing a Koszul bracket against `g` collapses it.
  have contract : ∀ (F : Fin n → ℝ) (t : Fin n),
      (∑ l, ((1 / 2 : ℝ) * ∑ m, ginv x l m * F m) * g x l t)
        = (1 / 2 : ℝ) * F t := by
    intro F t
    have key : ∀ l : Fin n,
        ((1 / 2 : ℝ) * ∑ m, ginv x l m * F m) * g x l t
          = (1 / 2 : ℝ) * ∑ m, F m * (ginv x l m * g x l t) := by
      intro l
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hsum : (∑ m, F m * (∑ l, ginv x l m * g x l t)) = F t := by
      have h1 : ∀ m : Fin n, F m * (∑ l, ginv x l m * g x l t)
          = if m = t then F m else 0 := by
        intro m
        rw [htrans m t]
        split_ifs <;> simp
      calc ∑ m, F m * (∑ l, ginv x l m * g x l t)
          = ∑ m, (if m = t then F m else 0) :=
            Finset.sum_congr rfl fun m _ => h1 m
        _ = F t := by
            rw [Finset.sum_ite_eq']
            simp
    calc ∑ l, ((1 / 2 : ℝ) * ∑ m, ginv x l m * F m) * g x l t
        = ∑ l, (1 / 2 : ℝ) * ∑ m, F m * (ginv x l m * g x l t) :=
          Finset.sum_congr rfl fun l _ => key l
      _ = (1 / 2 : ℝ) * ∑ l, ∑ m, F m * (ginv x l m * g x l t) := by
          conv_rhs => rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) * ∑ m, ∑ l, F m * (ginv x l m * g x l t) := by
          conv_rhs => rw [Finset.sum_comm]
      _ = (1 / 2 : ℝ) * ∑ m, F m * (∑ l, ginv x l m * g x l t) := by
          congr 1
          exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) * F t := by
          rw [hsum]
  intro i j k
  -- The two contracted halves.
  have hA : (∑ l, koszulGamma n g ginv x l k i * g x l j)
      = (1 / 2 : ℝ) * (fderiv ℝ (fun y => g y j i) x (Pi.single k 1)
        + fderiv ℝ (fun y => g y j k) x (Pi.single i 1)
        - fderiv ℝ (fun y => g y k i) x (Pi.single j 1)) := by
    have h := contract (fun m => fderiv ℝ (fun y => g y m i) x (Pi.single k 1)
        + fderiv ℝ (fun y => g y m k) x (Pi.single i 1)
        - fderiv ℝ (fun y => g y k i) x (Pi.single m 1)) j
    have h2 : (∑ l, koszulGamma n g ginv x l k i * g x l j)
        = ∑ l, ((1 / 2 : ℝ) * ∑ m, ginv x l m *
          (fderiv ℝ (fun y => g y m i) x (Pi.single k 1)
            + fderiv ℝ (fun y => g y m k) x (Pi.single i 1)
            - fderiv ℝ (fun y => g y k i) x (Pi.single m 1))) * g x l j := by
      exact Finset.sum_congr rfl fun l _ => rfl
    rw [h2]
    exact h
  have hB : (∑ l, koszulGamma n g ginv x l k j * g x i l)
      = (1 / 2 : ℝ) * (fderiv ℝ (fun y => g y i j) x (Pi.single k 1)
        + fderiv ℝ (fun y => g y i k) x (Pi.single j 1)
        - fderiv ℝ (fun y => g y k j) x (Pi.single i 1)) := by
    have hswap : (∑ l, koszulGamma n g ginv x l k j * g x i l)
        = ∑ l, koszulGamma n g ginv x l k j * g x l i := by
      exact Finset.sum_congr rfl fun l _ => by rw [hsymm x i l]
    rw [hswap]
    have h := contract (fun m => fderiv ℝ (fun y => g y m j) x (Pi.single k 1)
        + fderiv ℝ (fun y => g y m k) x (Pi.single j 1)
        - fderiv ℝ (fun y => g y k j) x (Pi.single m 1)) i
    have h2 : (∑ l, koszulGamma n g ginv x l k j * g x l i)
        = ∑ l, ((1 / 2 : ℝ) * ∑ m, ginv x l m *
          (fderiv ℝ (fun y => g y m j) x (Pi.single k 1)
            + fderiv ℝ (fun y => g y m k) x (Pi.single j 1)
            - fderiv ℝ (fun y => g y k j) x (Pi.single m 1))) * g x l i := by
      exact Finset.sum_congr rfl fun l _ => rfl
    rw [h2]
    exact h
  -- Assemble: split the sum, substitute the two halves, identify derivative
  -- terms by symmetry of `g`, and finish by `ring`.
  rw [Finset.sum_add_distrib, hA, hB]
  have s1 : fderiv ℝ (fun y => g y j i) x (Pi.single k 1)
      = fderiv ℝ (fun y => g y i j) x (Pi.single k 1) := by
    rw [show (fun y => g y j i) = (fun y => g y i j) from
      funext fun y => hsymm y j i]
  have s2 : fderiv ℝ (fun y => g y j k) x (Pi.single i 1)
      = fderiv ℝ (fun y => g y k j) x (Pi.single i 1) := by
    rw [show (fun y => g y j k) = (fun y => g y k j) from
      funext fun y => hsymm y j k]
  have s3 : fderiv ℝ (fun y => g y k i) x (Pi.single j 1)
      = fderiv ℝ (fun y => g y i k) x (Pi.single j 1) := by
    rw [show (fun y => g y k i) = (fun y => g y i k) from
      funext fun y => hsymm y k i]
  rw [s1, s2, s3]
  ring

/-- Main theorem: the Koszul symbols of a general differentiable symmetric
nondegenerate metric field are torsion-free and metric-compatible at every
point. Every hypothesis is stated explicitly: symmetry of `g` at every point,
differentiability of every component at every point, and the two-sided inverse
identities for `ginv`. Metric compatibility is the pointwise identity
`IsMetricCompatibleAt`; see the file header for why the frozen-`Γ` form
`IsMetricCompatible n g (Γ x)` is false in general and is not claimed. -/
theorem koszul_leviCivita {n : ℕ}
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (hsymm : ∀ x i j, g x i j = g x j i)
    (hdiff : ∀ x i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hinv1 : ∀ x i j, ∑ l, g x i l * ginv x l j = if i = j then (1 : ℝ) else 0)
    (hinv2 : ∀ x i j, ∑ l, ginv x i l * g x l j = if i = j then (1 : ℝ) else 0) :
    ∀ x, IsTorsionFree (koszulGamma n g ginv x) ∧
      IsMetricCompatibleAt n g (koszulGamma n g ginv) x := by
  -- `hdiff` is part of the specified hypothesis package (see the header remark):
  -- it makes the `∂` symbols genuine derivatives. The compatibility identity
  -- itself is a formal consequence of symmetry and invertibility for the
  -- `fderiv` values, so the algebra below does not consume it.
  have _hdiff := hdiff
  intro x
  exact ⟨koszulGamma_torsionFree g ginv hsymm x,
    koszulGamma_metricCompatibleAt g ginv hsymm hinv1 hinv2 x⟩

#print axioms metricInverse_symmetric
#print axioms metricInverse_left_of_right
#print axioms koszulGamma_torsionFree
#print axioms koszulGamma_metricCompatibleAt
#print axioms koszul_leviCivita
