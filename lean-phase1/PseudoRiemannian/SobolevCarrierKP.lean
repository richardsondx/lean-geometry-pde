/-
Steward urgency unit F10: W^{k,p} carriers, general k and p, first step.
Named result: the Sobolev space W^{k,p} on R^n, Evans, Partial
Differential Equations, Chapter 5, Section 5.2, and Adams and Fournier,
Sobolev Spaces, Chapter 3: W^{k,p} is the space of functions whose
weak derivatives D^alpha u, for every multi-index alpha with
|alpha| <= k, lie in L^p, with norm
  ||u||_{W^{k,p}} = (sum_{|alpha| <= k} ||D^alpha u||_{L^p}^p)^{1/p}
for 1 <= p < infinity. SobolevSlice.lean in this library proves the
case k = 1, p = 2 only: its carrier is a submodule of the (n+1)-fold
PiLp 2 product of L^2 components, and it proves the norm formula and
the norm facts (nonneg, eq_zero, add_le, smul) for that case.

This file extends the carrier and those norm facts to general p and
to a general finite number m of components. Here m stands for the
number of multi-indices alpha with |alpha| <= k, so the case
k = 1, p = 2, m = n + 1 is exactly the SobolevSlice carrier. The
carrier is the PiLp p product of m copies of L^p on R^n. The file
proves, for that carrier:
1. the general-p norm formula, in nnnorm form;
2. the p = 2 specialization, which is the SobolevSlice norm formula;
3. the p = 1 specialization, norm is the sum of component norms;
4. the norm facts SobolevSlice proves for k = 1, p = 2, now for
   general m and p: nonneg, eq_zero, add_le, smul.

This file does NOT construct the W^{k,p} submodule for general k
and p: it does not define weak derivatives of order above 1, and it
does not prove that the set of L^p tuples arising from a function
and its higher weak derivatives is closed. That submodule
construction, with HasWeakDeriv iterated to multi-indices, is the
remaining gap for this queue item, named in the decision log. The
carrier and its norm are the part the queue item asks to extend
first, and the norm facts proved here are exactly the facts a
future submodule will inherit, as SobolevSlice inherited them
from PiLp 2.
-/

import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- The general W^{k,p} carrier: the PiLp p product of `m` copies
of `L^p` on `R^n`. The integer `m` is the number of derivative
slots: for W^{k,p} it is the number of multi-indices of order at
most `k`. For `k = 1`, `p = 2`, `m = n + 1` this is the ambient
carrier of `sobolevSpace` in SobolevSlice.lean. -/
abbrev SobolevCarrierKP (n m : ℕ) (p : ℝ≥0∞) :=
  PiLp p (fun _ : Fin m => Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- The general-p norm formula: the nnnorm of a carrier element is
the p-th root of the sum of the p-th powers of the component
nnnorms. This is the W^{k,p} norm formula of Evans Chapter 5 for
the carrier, for every finite p with 1 <= p. -/
theorem sobolevCarrierKP_nnNorm_eq {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (x : SobolevCarrierKP n m p) :
    ‖x‖₊ = (∑ i : Fin m, ‖x i‖₊ ^ p.toReal) ^ (1 / p.toReal) :=
  PiLp.nnNorm_eq_sum hp x

/-- The p = 2 specialization: the carrier norm is the square root
of the sum of the squared component norms. At m = n + 1 this is
exactly the formula `sobolev_norm_eq` proves for W^{1,2} in
SobolevSlice.lean, so the general carrier recovers the proved
k = 1, p = 2 case. -/
theorem sobolevCarrierKP_norm_eq_of_two {n m : ℕ}
    (x : SobolevCarrierKP n m 2) :
    ‖x‖ = Real.sqrt (∑ i : Fin m, ‖x i‖ ^ 2) :=
  PiLp.norm_eq_of_L2 x

/-- The p = 1 specialization: the carrier norm is the sum of the
component norms, the W^{k,1} norm formula. -/
theorem sobolevCarrierKP_norm_eq_of_one {n m : ℕ}
    (x : SobolevCarrierKP n m 1) :
    ‖x‖ = ∑ i : Fin m, ‖x i‖ :=
  PiLp.norm_eq_of_L1 x

/-- The carrier norm is nonnegative, for general m and p. This is
one of the norm facts SobolevSlice proves for k = 1, p = 2 as
`sobolev_norm_nonneg`. -/
theorem sobolevCarrierKP_norm_nonneg {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : SobolevCarrierKP n m p) : 0 ≤ ‖x‖ :=
  norm_nonneg x

/-- The carrier norm vanishes only at zero, for general m and p.
SobolevSlice proves this for k = 1, p = 2 as
`sobolev_norm_eq_zero`. -/
theorem sobolevCarrierKP_norm_eq_zero {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : SobolevCarrierKP n m p) : ‖x‖ = 0 ↔ x = 0 :=
  norm_eq_zero

/-- The carrier norm satisfies the triangle inequality, for
general m and p. SobolevSlice proves this for k = 1, p = 2 as
`sobolev_norm_add_le`. -/
theorem sobolevCarrierKP_norm_add_le {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x y : SobolevCarrierKP n m p) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_add_le x y

/-- The carrier norm is homogeneous, for general m and p.
SobolevSlice proves this for k = 1, p = 2 as `sobolev_norm_smul`. -/
theorem sobolevCarrierKP_norm_smul {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (x : SobolevCarrierKP n m p) : ‖c • x‖ = |c| * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]

end

#print axioms sobolevCarrierKP_nnNorm_eq
#print axioms sobolevCarrierKP_norm_eq_of_two
#print axioms sobolevCarrierKP_norm_eq_of_one
#print axioms sobolevCarrierKP_norm_nonneg
#print axioms sobolevCarrierKP_norm_eq_zero
#print axioms sobolevCarrierKP_norm_add_le
#print axioms sobolevCarrierKP_norm_smul
