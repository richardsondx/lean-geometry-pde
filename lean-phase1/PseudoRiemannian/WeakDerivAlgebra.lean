/-
Steward urgency unit F1: weak derivative algebra, part 1.
Adds negation and subtraction for `HasWeakDeriv` from
`PseudoRiemannian/SobolevSlice.lean`, which proves zero, add, and smul.
These two facts complete the linear subspace facts for weak derivatives
on R^n: the W^{1,2} graph is closed under negation and subtraction.
-/

import PseudoRiemannian.SobolevSlice

variable {n : ℕ}

/-- Weak derivatives negate: if `v` is the weak derivative of `u` in
direction `m`, then `-v` is the weak derivative of `-u` in direction `m`. -/
theorem HasWeakDeriv.neg {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)} (h : HasWeakDeriv u v m) :
    HasWeakDeriv (-u) (-v) m := by
  simpa using h.smul (-1 : ℝ)

/-- Weak derivatives subtract: if `v` is the weak derivative of `u` and
`v'` is the weak derivative of `u'` in the same direction `m`, then
`v - v'` is the weak derivative of `u - u'` in direction `m`. -/
theorem HasWeakDeriv.sub {u u' v v' : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)} (h : HasWeakDeriv u v m)
    (h' : HasWeakDeriv u' v' m) :
    HasWeakDeriv (u - u') (v - v') m := by
  simpa [sub_eq_add_neg] using h.add h'.neg

#print axioms HasWeakDeriv.neg
#print axioms HasWeakDeriv.sub
