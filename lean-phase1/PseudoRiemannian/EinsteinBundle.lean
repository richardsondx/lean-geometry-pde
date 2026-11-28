/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Bundled Einstein API: metric, inverse, and connection in one structure

What is proved here, building on `PseudoRiemannian.Einstein`:
- `CoordinateMetricData`: one structure bundling a chart domain, a
  point-dependent metric field `g`, a point-dependent inverse field
  `ginv`, and a connection `Gamma`, with the inverse identity `mul_ginv`
  as a field: `sum_k g x i k * ginv x k j = (if i = j then 1 else 0)`
  at every point of the domain. The inverse is a field of the bundle,
  not a free argument outside the quantifier, which is the gap the
  Einstein verdict left Queued: `vacuumEinsteinTensor` used to take a
  constant `ginv` outside its `forall x`, and no chart domain existed.
- `CoordinateMetricData.vacuumEinsteinRicci` and
  `CoordinateMetricData.vacuumEinsteinTensor`: the vacuum equations
  quantified over the bundle's chart domain, with `ginv` supplied by
  the bundle at the point `x`.
- `CoordinateMetricData.ricci_zero_implies_einstein_zero` and
  `CoordinateMetricData.einstein_zero_implies_ricci_zero`: the two
  vacuum forms are equivalent over a bundle, the reverse direction
  given the trace identity as a hypothesis and `n ≠ 2` (so `n = 4`
  works, `n = 2` does not). The trace identity is a hypothesis, not
  a second certificate on every constructor.
- `schwarzschildChart`: the Schwarzschild chart domain
  `M > 0`, `r > 2M`, `sin theta != 0`, as a `Set (Fin 4 → ℝ)`.
- `schwarzschild_mul_ginv`: `schInvMetric` inverts `schMetric` on the
  chart, proved by `fin_cases` on the diagonal product.
- `schwarzschildData`: the Schwarzschild bundle, with
  `schwarzschildData_vacuumEinsteinRicci` and
  `schwarzschildData_vacuumEinsteinTensor` instantiating the bundled
  vacuum predicates for Schwarzschild, plus its trace identity and
  the vacuum equivalence.
- `minkowskiData`: the Minkowski bundle, with its vacuum tensor,
  vacuum Ricci, trace identity, and vacuum equivalence.

No existing theorem is changed or weakened: the unbundled API in
`Einstein.lean` stays as is, and the bundled theorems are new
wrappers over it.

Novelty tier: Tier 2, incremental API. This is new formalisation, not a
research result.

What is NOT proved here: divergence-free of the Einstein tensor from the
Bianchi identities (Queued: it needs general Bianchi machinery that does not
exist yet), a general manifold Einstein tensor, and no Kerr content.

Lean 4.36.0, Mathlib v4.36.0. Signature lock: (p, q) = (3, 1), (-, +, +, +).
Coordinate order for Schwarzschild: (t, r, theta, phi) = indices 0, 1, 2, 3.
-/

import PseudoRiemannian.Einstein

open Module Finset
open scoped BigOperators

/-- Tracing the Einstein tensor at a point, in any dimension: `sum_j sum_l
g^{jl} G_jl` is `R - (1/2) R * sum_j sum_l g^{jl} g_jl`. The `n = 4`
version is `einstein_trace_sum` in `Einstein.lean`; this generalises it
so the bundled reverse implication works for any `n ≠ 2`. -/
theorem einstein_trace_sum_general
    {n : ℕ}
    {Γ : (Fin n → ℝ) → ChristoffelSymbols n}
    {g : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {ginv : Fin n → Fin n → ℝ} (x : Fin n → ℝ) :
    (∑ j, ∑ l, ginv j l * einsteinComponents n Γ g ginv x j l)
      = scalarCurvature n Γ ginv x
        - (1 / 2) * scalarCurvature n Γ ginv x
          * (∑ j, ∑ l, ginv j l * g x j l) := by
  have hpoint : ∀ j l, ginv j l * einsteinComponents n Γ g ginv x j l
      = ginv j l * ricciComponents n Γ x j l
        - (1 / 2) * scalarCurvature n Γ ginv x * (ginv j l * g x j l) := by
    intro j l
    simp only [einsteinComponents]
    ring
  rw [Finset.sum_congr rfl
    (fun j _ => Finset.sum_congr rfl (fun l _ => hpoint j l))]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

/-- A bundled coordinate metric: a chart domain, a point-dependent metric
field, a point-dependent inverse field, and a connection, with the
inverse identity as a field. The record does not certify that an
arbitrary supplied `Gamma` is Levi-Civita; for Schwarzschild the
connection is the Koszul-derived `schKoszulGamma` by definition. -/
structure CoordinateMetricData (n : ℕ) where
  domain : Set (Fin n → ℝ)
  g : (Fin n → ℝ) → Fin n → Fin n → ℝ
  ginv : (Fin n → ℝ) → Fin n → Fin n → ℝ
  Gamma : (Fin n → ℝ) → ChristoffelSymbols n
  mul_ginv : ∀ x ∈ domain, ∀ i j : Fin n,
    (∑ k : Fin n, g x i k * ginv x k j) =
      (if i = j then (1 : ℝ) else 0)

namespace CoordinateMetricData

/-- The vacuum Einstein equations in `Ric = 0` form over the bundle's
chart domain. -/
def vacuumEinsteinRicci {n : ℕ} (D : CoordinateMetricData n) : Prop :=
  ∀ x ∈ D.domain, ∀ j l : Fin n,
    ricciComponents n D.Gamma x j l = 0

/-- The vacuum Einstein equations in `G = 0` form over the bundle's
chart domain. The inverse comes from the bundle at the point `x`. -/
def vacuumEinsteinTensor {n : ℕ} (D : CoordinateMetricData n) : Prop :=
  ∀ x ∈ D.domain, ∀ j l : Fin n,
    einsteinComponents n D.Gamma D.g (D.ginv x) x j l = 0

/-- The trace identity over the bundle's domain: the inverse times the
metric traces to the dimension. Kept as a hypothesis for the reverse
implication, not a constructor field. -/
def traceIdentity {n : ℕ} (D : CoordinateMetricData n) : Prop :=
  ∀ x ∈ D.domain,
    (∑ j : Fin n, ∑ l : Fin n, D.ginv x j l * D.g x j l) = (n : ℝ)

/-- `Ric = 0` implies `G = 0` over any bundle, in any dimension. -/
theorem ricci_zero_implies_einstein_zero {n : ℕ} (D : CoordinateMetricData n) :
    D.vacuumEinsteinRicci → D.vacuumEinsteinTensor := by
  intro h x hx j l
  have h' : ∀ (j l : Fin n),
      ricciComponents n D.Gamma x j l = 0 := h x hx
  have hsc : scalarCurvature n D.Gamma (D.ginv x) x = 0 := by
    show ∑ j, ∑ l, D.ginv x j l * ricciComponents n D.Gamma x j l = 0
    simp only [h', mul_zero, Finset.sum_const_zero]
  simp only [einsteinComponents, h' j l, hsc, mul_zero, zero_mul, sub_zero]

/-- `G = 0` implies `Ric = 0` over a bundle, given the trace identity
and `n ≠ 2`: tracing `G` gives `0 = R - (1/2) R * n`, so `R = 0`
when `n ≠ 2`, and then `Ric = G + (1/2) R g = 0`. -/
theorem einstein_zero_implies_ricci_zero {n : ℕ} (D : CoordinateMetricData n)
    (htr : D.traceIdentity) (hdim : (n : ℝ) ≠ 2) :
    D.vacuumEinsteinTensor → D.vacuumEinsteinRicci := by
  intro h x hx j l
  have h' : ∀ (j l : Fin n),
      einsteinComponents n D.Gamma D.g (D.ginv x) x j l = 0 :=
    fun j l => h x hx j l
  have hR : scalarCurvature n D.Gamma (D.ginv x) x = 0 := by
    have htr0 : ∑ j, ∑ l, D.ginv x j l
        * einsteinComponents n D.Gamma D.g (D.ginv x) x j l = 0 := by
      simp only [h', mul_zero, Finset.sum_const_zero]
    rw [einstein_trace_sum_general x, htr x hx] at htr0
    have hS2 : scalarCurvature n D.Gamma (D.ginv x) x * (2 - (n : ℝ)) = 0 := by
      linear_combination 2 * htr0
    rcases mul_eq_zero.mp hS2 with hS | h2n
    · exact hS
    · exfalso
      apply hdim
      have hn2 : (n : ℝ) = 2 := by linarith
      exact hn2
  have hRic : ricciComponents n D.Gamma x j l
      = einsteinComponents n D.Gamma D.g (D.ginv x) x j l
        + (1 / 2) * scalarCurvature n D.Gamma (D.ginv x) x * D.g x j l := by
    simp only [einsteinComponents]
    ring
  rw [hRic, h' j l, hR, mul_zero, zero_mul, add_zero]

end CoordinateMetricData

#print axioms einstein_trace_sum_general
#print axioms CoordinateMetricData.ricci_zero_implies_einstein_zero
#print axioms CoordinateMetricData.einstein_zero_implies_ricci_zero

/- ## Schwarzschild chart, inverse identity, and vacuum instance -/

/-- The Schwarzschild chart domain: `M > 0`, `r > 2M`, `sin theta ≠ 0`.
`M` is a chart parameter, not a coordinate, so the chart is empty for
`M ≤ 0` and no positivity proof is needed to build the bundle. -/
def schwarzschildChart (M : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < M ∧ 2 * M < x 1 ∧ Real.sin (x 2) ≠ 0}

/-- `schInvMetric` inverts `schMetric` on the chart: the matrix product
is the identity. Proved by `fin_cases` on the two free indices; the
twelve off-diagonal cases have a zero factor in every summand, and
each diagonal product is `1` once the nonzero denominators are
cleared. -/
theorem schwarzschild_mul_ginv (M : ℝ)
    (x : Fin 4 → ℝ) (hx : x ∈ schwarzschildChart M) (i j : Fin 4) :
    (∑ k : Fin 4, schMetric M x i k * schInvMetric M x k j) =
      (if i = j then (1 : ℝ) else 0) := by
  obtain ⟨hM, hr, hs⟩ := hx
  have hr0 : x 1 ≠ 0 := ne_of_gt (by linarith)
  have hd : x 1 - 2 * M ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have hr2 : (x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hs2 : Real.sin (x 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hrs : (x 1) ^ 2 * Real.sin (x 2) ^ 2 ≠ 0 := mul_ne_zero hr2 hs2
  fin_cases i <;> fin_cases j <;>
    simp [schMetric, schInvMetric, hr0, hd, hr2] <;>
    field_simp [hr0, hd, hs, hr2, hs2, hrs] <;> ring

/-- The Schwarzschild bundle: metric `schMetric`, inverse `schInvMetric`,
connection `schKoszulGamma`, over the Schwarzschild chart. The inverse
identity field is `schwarzschild_mul_ginv`. -/
noncomputable def schwarzschildData (M : ℝ) : CoordinateMetricData 4 where
  domain := schwarzschildChart M
  g := schMetric M
  ginv := schInvMetric M
  Gamma := schKoszulGamma M
  mul_ginv := schwarzschild_mul_ginv M

/-- Schwarzschild satisfies the bundled `Ric = 0` vacuum equations. -/
theorem schwarzschildData_vacuumEinsteinRicci (M : ℝ) :
    (schwarzschildData M).vacuumEinsteinRicci := by
  intro y hy j l
  obtain ⟨hM, hr, hs⟩ := hy
  exact schwarzschild_ricci_eq_zero M hM y hr hs j l

/-- Schwarzschild satisfies the bundled `G = 0` vacuum equations: the
vacuum tensor predicate instantiates for Schwarzschild. The bundle
supplies `schInvMetric M y` at the point `y` by definition. -/
theorem schwarzschildData_vacuumEinsteinTensor (M : ℝ) :
    (schwarzschildData M).vacuumEinsteinTensor := by
  intro y hy j l
  obtain ⟨hM, hr, hs⟩ := hy
  exact schwarzschild_einstein_eq_zero M hM y hr hs j l

/-- The Schwarzschild trace identity on the chart: the inverse times
the metric traces to `4`. Each diagonal product is `1`, as in
`schwarzschild_mul_ginv`, and every off-diagonal term vanishes. -/
theorem schwarzschild_trace_identity (M : ℝ) (x : Fin 4 → ℝ)
    (hx : x ∈ schwarzschildChart M) :
    ∑ j, ∑ l, schInvMetric M x j l * schMetric M x j l = 4 := by
  have hinner : ∀ j : Fin 4,
      ∑ l, schMetric M x j l * schInvMetric M x l j = 1 := by
    intro j
    have h := schwarzschild_mul_ginv M x hx j j
    simpa using h
  calc ∑ j, ∑ l, schInvMetric M x j l * schMetric M x j l
      = ∑ j, ∑ l, schMetric M x j l * schInvMetric M x l j := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        by_cases h : l = j
        · subst h
          ring
        · have hgjl : schMetric M x j l = 0 := by
            simp [schMetric, Ne.symm h]
          have hglj : schInvMetric M x l j = 0 := by
            simp [schInvMetric, h]
          simp [hgjl, hglj]
    _ = ∑ _j : Fin 4, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact hinner j
    _ = 4 := by simp

/-- The Schwarzschild bundle satisfies the trace identity. -/
theorem schwarzschildData_traceIdentity (M : ℝ) :
    (schwarzschildData M).traceIdentity := by
  intro x hx
  have h := schwarzschild_trace_identity M x hx
  exact_mod_cast h

/-- For Schwarzschild the two bundled vacuum forms are equivalent. -/
theorem schwarzschildData_vacuum_iff (M : ℝ) :
    (schwarzschildData M).vacuumEinsteinRicci ↔
      (schwarzschildData M).vacuumEinsteinTensor :=
  ⟨CoordinateMetricData.ricci_zero_implies_einstein_zero _,
   CoordinateMetricData.einstein_zero_implies_ricci_zero _
     (schwarzschildData_traceIdentity M) (by norm_num)⟩

#print axioms schwarzschild_mul_ginv
#print axioms schwarzschild_trace_identity
#print axioms schwarzschildData_traceIdentity
#print axioms schwarzschildData_vacuumEinsteinRicci
#print axioms schwarzschildData_vacuumEinsteinTensor
#print axioms schwarzschildData_vacuum_iff
#print axioms schwarzschildData

/- ## Minkowski bundle -/

/-- The Minkowski bundle: constant metric field, constant inverse,
flat connection, over the whole space. -/
noncomputable def minkowskiData : CoordinateMetricData 4 where
  domain := Set.univ
  g := minkowskiMetric.constantComponents
  ginv := fun _ => minkowskiInverseComponents
  Gamma := flatChristoffel 4
  mul_ginv := by
    intro x _ i j
    fin_cases i <;> fin_cases j <;>
      simp [minkowskiInverseComponents, minkowski_constantComponents_apply]

/-- Minkowski satisfies the bundled `Ric = 0` vacuum equations. -/
theorem minkowskiData_vacuumEinsteinRicci :
    minkowskiData.vacuumEinsteinRicci := by
  intro x _ j l
  exact minkowski_ricci_eq_zero x j l

/-- Minkowski satisfies the bundled `G = 0` vacuum equations. -/
theorem minkowskiData_vacuumEinsteinTensor :
    minkowskiData.vacuumEinsteinTensor := by
  intro x _ j l
  exact minkowski_einstein_eq_zero x j l

/-- The Minkowski bundle satisfies the trace identity. -/
theorem minkowskiData_traceIdentity : minkowskiData.traceIdentity := by
  intro x _
  have h := minkowski_trace_identity x
  exact_mod_cast h

/-- For Minkowski the two bundled vacuum forms are equivalent. -/
theorem minkowskiData_vacuum_iff :
    minkowskiData.vacuumEinsteinRicci ↔
      minkowskiData.vacuumEinsteinTensor :=
  ⟨CoordinateMetricData.ricci_zero_implies_einstein_zero _,
   CoordinateMetricData.einstein_zero_implies_ricci_zero _
     minkowskiData_traceIdentity (by norm_num)⟩

#print axioms minkowskiData
#print axioms minkowskiData_vacuumEinsteinRicci
#print axioms minkowskiData_vacuumEinsteinTensor
#print axioms minkowskiData_traceIdentity
#print axioms minkowskiData_vacuum_iff
