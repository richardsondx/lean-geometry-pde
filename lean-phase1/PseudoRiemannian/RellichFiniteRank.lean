/-
Steward urgency unit F9: Rellich on the unit cube, first step.
Named result: the Rellich-Kondrachov compact embedding theorem,
Evans, Partial Differential Equations, Chapter 5, Theorem 4, and
Adams and Fournier, Sobolev Spaces, Theorem 6.2: for a bounded
domain with Lipschitz boundary, the embedding of `W^{1,2}` into
`L^2` is compact, so the `W^{1,2}` unit ball maps into `L^2` by a
compact map. The standard proof route, named in the queue item for
this unit, goes through finite-rank maps: approximate the embedding
by maps that factor through finite-dimensional spaces, prove each
finite-rank map is compact, and close under operator-norm limits.
This file proves exactly those two route steps, in general form,
for continuous linear maps between real normed spaces:

1. a continuous linear map into a finite-dimensional normed space
   is a compact operator, proved directly: the image of the unit
   ball is bounded, and a closed bounded set in a
   finite-dimensional space is compact;
2. a continuous linear map that factors through a
   finite-dimensional space is a compact operator;
3. an operator-norm limit of compact operators is a compact
   operator, so an embedding that is a limit of finite-rank maps
   is compact.

This file does NOT prove the Rellich embedding itself. The missing
analytic input, that the cube inclusion is the operator-norm limit
of finite-rank maps, is an explicit hypothesis of the last
theorem, not a proved fact here. It belongs in the gap file for
this library until the cube approximation is formalized.
-/

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

open Metric Filter Topology

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Route step 1, direct form: the closure of the image of the
unit ball under a continuous linear map into a finite-dimensional
normed space is compact. The image is bounded because the map is
continuous and linear, the closure of a bounded set is bounded,
and in a finite-dimensional space a closed bounded set is
compact. -/
theorem isCompact_closure_image_unitBall_of_finiteDimensional
    [FiniteDimensional ℝ F] (T : E →L[ℝ] F) :
    IsCompact (closure (T '' Metric.ball (0 : E) 1)) := by
  have hb : Bornology.IsBounded (T '' Metric.ball (0 : E) 1) := by
    apply Metric.isBounded_closedBall.subset
    rintro y ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by
      have h := Metric.mem_ball.mp hx
      rw [dist_eq_norm, sub_zero] at h
      exact le_of_lt h
    have hTx : ‖T x‖ ≤ ‖T‖ := by
      calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
        _ ≤ ‖T‖ * 1 :=
            mul_le_mul_of_nonneg_left hx1 (norm_nonneg T)
        _ = ‖T‖ := mul_one _
    rwa [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact isCompact_of_isClosed_isBounded isClosed_closure hb.closure

/-- Route step 1: a continuous linear map into a
finite-dimensional normed space is a compact operator. This is
the finite-rank step of the Rellich proof route: a map whose
range lies in a finite-dimensional space sends the unit ball into
a set with compact closure. -/
theorem isCompactOperator_of_finiteDimensional_codomain
    [FiniteDimensional ℝ F] (T : E →L[ℝ] F) :
    IsCompactOperator (T : E → F) := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  exact ⟨Metric.ball (0 : E) 1, Metric.ball_mem_nhds 0 one_pos,
    closure (T '' Metric.ball (0 : E) 1),
    isCompact_closure_image_unitBall_of_finiteDimensional T,
    subset_closure⟩

/-- Route step 1, compact set form: there is a compact set in the
codomain that contains the image of the unit ball. For the
Rellich embedding this is the statement that a bounded set in
`W^{1,2}`, here the unit ball, lands inside a fixed compact set
of the target space under any finite-rank map. -/
theorem exists_compact_superset_image_unitBall_of_finiteDimensional
    [FiniteDimensional ℝ F] (T : E →L[ℝ] F) :
    ∃ K : Set F, IsCompact K ∧ T '' Metric.ball (0 : E) 1 ⊆ K :=
  ⟨closure (T '' Metric.ball (0 : E) 1),
    isCompact_closure_image_unitBall_of_finiteDimensional T,
    subset_closure⟩

/-- Route step 2, factorization form: a continuous linear map
that factors through a finite-dimensional normed space is a
compact operator. A finite-rank map is a map of this form, with
`G` its finite-dimensional range model. -/
theorem isCompactOperator_of_factor_finiteDimensional
    [FiniteDimensional ℝ G] (S : E →L[ℝ] G) (R : G →L[ℝ] F) :
    IsCompactOperator ((R.comp S : E →L[ℝ] F) : E → F) := by
  have hS : IsCompactOperator (S : E → G) :=
    isCompactOperator_of_finiteDimensional_codomain S
  have h := hS.clm_comp (R : G →SL[RingHom.id ℝ] F)
  exact h

/-- Route step 3: an operator-norm limit of compact operators is
a compact operator. The codomain is complete, as `L^2` is. This
is the closing step of the Rellich proof route. -/
theorem isCompactOperator_of_tendsto_compact {ι : Type*}
    {l : Filter ι} [l.NeBot] [CompleteSpace F]
    (T : ι → E →L[ℝ] F) (T₀ : E →L[ℝ] F)
    (hlim : Tendsto T l (𝓝 T₀))
    (hcomp : ∀ i, IsCompactOperator ((T i : E →L[ℝ] F) : E → F)) :
    IsCompactOperator (T₀ : E → F) :=
  isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall hcomp)

/-- The Rellich route, assembled: if a continuous linear map
`emb`, standing for the `W^{1,2}` to `L^2` inclusion, is the
operator-norm limit of maps that each factor through a
finite-dimensional space, then `emb` is a compact operator, so
it maps the unit ball into a set with compact closure. The
finite-dimensional space may vary with the approximant, so the
ranks of the approximants are not uniformly bounded. The
hypothesis `hlim` is the unproved analytic input for the unit
cube; this theorem is the route step only, and does not claim
the Rellich embedding for the cube. -/
theorem isCompactOperator_of_tendsto_factor_finiteDimensional
    {ι : Type*} {l : Filter ι} [l.NeBot] [CompleteSpace F]
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] [∀ i, FiniteDimensional ℝ (G i)]
    (S : ∀ i, E →L[ℝ] G i) (R : ∀ i, G i →L[ℝ] F) (emb : E →L[ℝ] F)
    (hlim : Tendsto (fun i => (R i).comp (S i)) l (𝓝 emb)) :
    IsCompactOperator (emb : E → F) :=
  isCompactOperator_of_tendsto_compact _ _ hlim
    (fun i => isCompactOperator_of_factor_finiteDimensional (S i) (R i))

#print axioms isCompact_closure_image_unitBall_of_finiteDimensional
#print axioms isCompactOperator_of_finiteDimensional_codomain
#print axioms exists_compact_superset_image_unitBall_of_finiteDimensional
#print axioms isCompactOperator_of_factor_finiteDimensional
#print axioms isCompactOperator_of_tendsto_compact
#print axioms isCompactOperator_of_tendsto_factor_finiteDimensional
