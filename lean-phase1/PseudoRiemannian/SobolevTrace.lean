/-
SobolevTrace.lean — the trace map for the model case: one face of the unit cube.
Run: handover-geometry-pde-embeddings-trace-mac-2026-11-30, v03.
Baseline: Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

WHAT IS PROVED HERE (labelled exactly; see also the generator log):
- C3, model case, smooth part: on the unit cube `cubeQ` (the interior of
  `[0,1]^3`), for globally smooth functions (`SmoothCube`), the jet into
  `H^1(cubeQ)` is defined (`cubeJet`, with its components proved to satisfy
  every edge identity), and the trace map on smooth functions
  (`traceSmoothLin : SmoothCube →ₗ[ℝ] Lp ℝ 2 (volume.restrict faceQ)`,
  evaluation at the face `x₀ = 0`) is defined and linear.
- The one-dimensional fundamental theorem along the first coordinate is
  proved (`trace_ftc`): the face value equals the value at `x₀ = 1` minus
  the integral of the first line derivative. This is the pointwise identity
  from which the `L^2` trace estimate is proved.
- NOT proved here: the `L^2` trace estimate
  `‖trace u‖₂ ≤ C (‖u‖₂ + ‖∂₁u‖₂)` on the cube, and its extension to the
  closure of the smooth-up-to-the-boundary jets. That estimate needs the
  Fubini identification of the cube volume with the product of the interval
  and the face volume, which is not in this file. Nothing in this file
  claims it.
- The file contains no placeholders; axioms only propext, Classical.choice,
  Quot.sound (checked by the `#print axioms` lines at the end of the file).
-/

import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PseudoRiemannian.SobolevUnweighted
import PseudoRiemannian.SobolevHilbert
import PseudoRiemannian.SobolevEmbeddings

open MeasureTheory
open TopologicalSpace
open scoped MeasureTheory NNReal ENNReal LineDeriv

noncomputable section

namespace PseudoRiemannian

/-! ### The cube, the face, and their measure theory -/

/-- The open unit cube in `E 3`. -/
def cubeQ : Opens (E 3) := ⟨interior (Set.Icc (0 : E 3) (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ)))), isOpen_interior⟩

/-- The closed unit square in `E 2`: the face of the cube at `x₀ = 0`. -/
def faceQ : Set (E 2) := Set.Icc (0 : E 2) (WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ)))

/-- Closed boxes in a Euclidean space are closed. -/
theorem isClosed_Icc_euclid {n : ℕ} (a b : E n) : IsClosed (Set.Icc a b) := by
  have h : Set.Icc a b = ⋂ i : Fin n, (fun x : E n => x.ofLp i) ⁻¹' Set.Icc (a.ofLp i) (b.ofLp i) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h i
      exact ⟨h.1 i, h.2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [h]
  exact isClosed_iInter fun i => isClosed_Icc.preimage ((PiLp.continuous_apply 2 _) i)

/-- Closed boxes in a Euclidean space are bounded. -/
theorem isBounded_Icc_euclid {n : ℕ} : Bornology.IsBounded (Set.Icc (0 : E n) (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)))) := by
  apply (Metric.isBounded_closedBall (x := (0 : E n)) (r := Real.sqrt n)).subset
  intro x hx
  rw [Set.mem_Icc] at hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h0 : (0 : ℝ) ≤ x i := hx.1 i
        have h1 : x i ≤ 1 := hx.2 i
        rw [Real.norm_eq_abs]
        have habs : |x i| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
        calc |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 1 := one_pow 2
    _ = n := by simp

/-- Closed boxes in a Euclidean space are compact. -/
theorem isCompact_Icc_euclid {n : ℕ} :
    IsCompact (Set.Icc (0 : E n) (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)))) := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E n) (Real.sqrt n))
    (isClosed_Icc_euclid _ _)
  intro x hx
  rw [Set.mem_Icc] at hx
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h0 : (0 : ℝ) ≤ x i := hx.1 i
        have h1 : x i ≤ 1 := hx.2 i
        rw [Real.norm_eq_abs]
        have habs : |x i| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
        calc |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 1 := one_pow 2
    _ = n := by simp

/-- The open cube sits inside the closed cube. -/
theorem cubeQ_subset_Icc : (↑cubeQ : Set (E 3)) ⊆ Set.Icc (0 : E 3) (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))) := interior_subset

/-- The cube has finite volume. -/
theorem volume_cubeQ_lt_top : volume (↑cubeQ : Set (E 3)) < ⊤ :=
  lt_of_le_of_lt (measure_mono cubeQ_subset_Icc) isBounded_Icc_euclid.measure_lt_top

/-- A continuous function is `MemLp` on the restriction to a set of finite
measure on whose compact closure it is bounded. -/
theorem memLp_of_boundedOn {n : ℕ} {f : E n → ℝ} (hf : Continuous f)
    {K : Set (E n)} (hK : IsCompact K) (hKvol : volume K < ⊤)
    {s : Set (E n)} (hs : s ⊆ K) (hsm : MeasurableSet s) :
    MemLp f 2 (volume.restrict s) := by
  haveI : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hs) hKvol⟩
  obtain ⟨U, hU⟩ := hK.bddAbove_image hf.continuousOn
  obtain ⟨L, hL⟩ := hK.bddBelow_image hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable (max |U| |L|) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem hsm] with x hx
  have h1 : f x ≤ max |U| |L| :=
    le_trans (hU ⟨x, hs hx, rfl⟩) (le_trans (le_abs_self U) (le_max_left _ _))
  have h2 : -max |U| |L| ≤ f x := by
    have hLx : L ≤ f x := hL ⟨x, hs hx, rfl⟩
    calc -max |U| |L| ≤ -|L| := neg_le_neg (le_max_right _ _)
      _ ≤ L := neg_abs_le L
      _ ≤ f x := hLx
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨h2, h1⟩

/-! ### Smooth functions on the closed cube, and their jets -/

/-- Globally smooth functions: the generating class for the trace jets
(no compact-support condition; boundedness on the closed cube gives the
`MemLp` statements). -/
def SmoothCube : Submodule ℝ (E 3 → ℝ) where
  carrier := {f | ContDiff ℝ ⊤ f}
  add_mem' := by
    intro f g hf hg
    have hf' : ContDiff ℝ ⊤ f := hf
    have hg' : ContDiff ℝ ⊤ g := hg
    exact hf'.add hg'
  zero_mem' := (contDiff_const : ContDiff ℝ ⊤ (0 : E 3 → ℝ))
  smul_mem' := by
    intro c f hf
    have hf' : ContDiff ℝ ⊤ f := hf
    exact hf'.const_smul c

/-- A smooth function is `MemLp` in every unit-weight component measure on
the cube. -/
theorem memLp_cube (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) (α : MultiIndex 3 1) :
    MemLp f 2 ((SobolevWeight.one (Ω := cubeQ)).measure α) := by
  rw [SobolevWeight.measure_one]
  exact memLp_of_boundedOn hf.continuous isCompact_Icc_euclid
    isBounded_Icc_euclid.measure_lt_top cubeQ_subset_Icc cubeQ.isOpen.measurableSet

/-- A line derivative of a smooth function is `MemLp` in every unit-weight
component measure on the cube. -/
theorem memLp_cube_lineDeriv (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) (i : Fin 3)
    (α : MultiIndex 3 1) :
    MemLp (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) 2
      ((SobolevWeight.one (Ω := cubeQ)).measure α) := by
  rw [SobolevWeight.measure_one]
  exact memLp_of_boundedOn (lineDeriv_continuous (hf.of_le le_top) _)
    isCompact_Icc_euclid isBounded_Icc_euclid.measure_lt_top cubeQ_subset_Icc
    cubeQ.isOpen.measurableSet

/-- The ambient jet tuple of a smooth function on the cube, built as a sum
of `PiLp` singles (the same construction as `smoothJetAmbient`, with the
cube `MemLp` statements in place of the compact-support ones). -/
noncomputable def cubeJetAmbient (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) :
    SobolevAmbient 3 1 2 cubeQ SobolevWeight.one :=
  PiLp.single 2 MultiIndex.zero ((memLp_cube f hf MultiIndex.zero).toLp f) +
    ∑ i : Fin 3, PiLp.single 2
      ((MultiIndex.zero (n := 3) (k := 1)).step i
        (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one))
      ((memLp_cube_lineDeriv f hf i _).toLp
        (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)))

/-- The zero component of a cube jet is the function itself. -/
theorem cubeJetAmbient_zero (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) :
    (cubeJetAmbient f hf) MultiIndex.zero = (memLp_cube f hf MultiIndex.zero).toLp f := by
  have hne : ∀ i : Fin 3,
      MultiIndex.zero ≠ (MultiIndex.zero (n := 3) (k := 1)).step i
        (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one) :=
    fun i => (step_ne_zero i _).symm
  simp [cubeJetAmbient, PiLp.ofLp_single, hne]

/-- A coordinate-step component of a cube jet is the corresponding line
derivative. -/
theorem cubeJetAmbient_step (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) (i : Fin 3) :
    (cubeJetAmbient f hf)
        ((MultiIndex.zero (n := 3) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)) =
      (memLp_cube_lineDeriv f hf i _).toLp
        (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
  have hne0 : ∀ j : Fin 3,
      (MultiIndex.zero (n := 3) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one) ≠ MultiIndex.zero :=
    fun j => step_ne_zero i _
  have hinj : ∀ j : Fin 3, j ≠ i →
      (MultiIndex.zero (n := 3) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one) ≠
        (MultiIndex.zero (n := 3) (k := 1)).step j
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one) := by
    intro j hji hcon
    exact hji (step_injective _ _ hcon.symm)
  simp [cubeJetAmbient, PiLp.ofLp_single]
  rw [Pi.single_eq_of_ne (hne0 i), Finset.sum_eq_single i, zero_add]
  · simp
  · intro b _ hb
    exact Pi.single_eq_of_ne (hinj b hb) _
  · simp

/-- The zero component of a cube jet is a.e. the function itself. -/
theorem cubeJetTuple_zero (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) :
    (((cubeJetAmbient f hf) MultiIndex.zero :
      Lp ℝ 2 ((SobolevWeight.one (Ω := cubeQ)).measure MultiIndex.zero)) : E 3 → ℝ)
      =ᵐ[volume.restrict (↑cubeQ : Set (E 3))] f := by
  rw [cubeJetAmbient_zero]
  exact ae_of_ae_measure (W := SobolevWeight.one (Ω := cubeQ))
    (memLp_cube f hf MultiIndex.zero).coeFn_toLp

/-- A coordinate-step component of a cube jet is a.e. the corresponding line
derivative. -/
theorem cubeJetTuple_step (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f)
    (i : Fin 3) (hi : (MultiIndex.zero (n := 3) (k := 1)).order < 1) :
    (((cubeJetAmbient f hf) ((MultiIndex.zero (n := 3) (k := 1)).step i hi) :
      Lp ℝ 2 ((SobolevWeight.one (Ω := cubeQ)).measure
        ((MultiIndex.zero (n := 3) (k := 1)).step i hi))) : E 3 → ℝ)
      =ᵐ[volume.restrict (↑cubeQ : Set (E 3))]
      fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1) := by
  have hstep : (cubeJetAmbient f hf)
        ((MultiIndex.zero (n := 3) (k := 1)).step i hi) =
      (memLp_cube_lineDeriv f hf i _).toLp
        (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
    have h := cubeJetAmbient_step f hf i
    exact h
  rw [hstep]
  exact ae_of_ae_measure (W := SobolevWeight.one (Ω := cubeQ))
    (memLp_cube_lineDeriv f hf i _).coeFn_toLp

/-- The smooth jet of `f` as an element of `H^1(cubeQ)`: its components
satisfy every edge identity, by integration by parts against test
functions on the cube (the test function is extended by zero to a
whole-space test function). -/
noncomputable def cubeJet (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) : Hk 3 1 cubeQ :=
  ⟨cubeJetAmbient f hf, by
    intro α i hi
    have hα0 : α.order = 0 := by
      have hle := α.2
      omega
    have hα : α = MultiIndex.zero := by
      apply Subtype.ext
      funext j
      have hle := MultiIndex.coord_le_order α j
      have hj0 : (α.1 j : ℕ) = 0 := by omega
      apply Fin.eq_of_val_eq
      show (α.1 j : ℕ) = ((MultiIndex.zero (n := 3) (k := 1)).1 j : ℕ)
      rw [hj0]
      rfl
    subst hα
    have hbase : HasWeakDerivOn cubeQ f (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) := by
      apply (HasWeakDerivOn.iff_integral
        ((hf.continuous.locallyIntegrable).locallyIntegrableOn (↑cubeQ : Set (E 3)))
        (((lineDeriv_continuous (hf.of_le le_top) _).locallyIntegrable).locallyIntegrableOn
          (↑cubeQ : Set (E 3)))).mpr
      intro φ
      let ψ : TestFunction (⊤ : Opens (E 3)) ℝ ⊤ :=
        ⟨(φ : E 3 → ℝ), TestFunction.contDiff φ, TestFunction.hasCompactSupport φ,
          Set.subset_univ _⟩
      exact integral_mul_lineDeriv_eq_neg (φ := ψ) (f := f)
        (m := EuclideanSpace.single i 1) (hf.of_le le_top)
    apply hbase.congr_ae
    · exact (cubeJetTuple_zero f hf).symm
    · exact (cubeJetTuple_step f hf i hi).symm
  ⟩

/-- The linear map sending a smooth function on the cube to its jet in
`H^1(cubeQ)`. -/
noncomputable def cubeJetLin : SmoothCube →ₗ[ℝ] Hk 3 1 cubeQ where
  toFun f := cubeJet (f : E 3 → ℝ) f.2
  map_add' := by
    intro f g
    apply Subtype.ext
    ext α
    rcases MultiIndex.eq_zero_or_step_zero α with rfl | ⟨i, rfl⟩
    · simp only [cubeJet, Submodule.coe_add, PiLp.add_apply, cubeJetAmbient_zero]
      rw [cubeJetAmbient_zero (f : E 3 → ℝ) f.2, cubeJetAmbient_zero (g : E 3 → ℝ) g.2]
      have hadd := MemLp.toLp_add (memLp_cube (f : E 3 → ℝ) f.2 MultiIndex.zero)
        (memLp_cube (g : E 3 → ℝ) g.2 MultiIndex.zero)
      exact Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ => (u : E 3 → ℝ)) hadd)
    · simp only [cubeJet, Submodule.coe_add, PiLp.add_apply, cubeJetAmbient_step]
      have hfun : (fun x => lineDeriv ℝ ((f : E 3 → ℝ) + (g : E 3 → ℝ)) x
            (EuclideanSpace.single i 1)) =
          (fun x => lineDeriv ℝ (f : E 3 → ℝ) x (EuclideanSpace.single i 1)) +
            (fun x => lineDeriv ℝ (g : E 3 → ℝ) x (EuclideanSpace.single i 1)) := by
        funext x
        rw [Pi.add_apply]
        have hf' : ContDiff ℝ ⊤ (f : E 3 → ℝ) := f.2
        have hg' : ContDiff ℝ ⊤ (g : E 3 → ℝ) := g.2
        exact lineDeriv_add' (ContDiff.differentiable hf' (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x)
          (ContDiff.differentiable hg' (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x)
      simp only [hfun]
      rw [cubeJetAmbient_step (f : E 3 → ℝ) f.2 i, cubeJetAmbient_step (g : E 3 → ℝ) g.2 i]
      have hadd := MemLp.toLp_add
        (memLp_cube_lineDeriv (f : E 3 → ℝ) f.2 i ((MultiIndex.zero (n := 3) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))
        (memLp_cube_lineDeriv (g : E 3 → ℝ) g.2 i ((MultiIndex.zero (n := 3) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))
      exact Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ => (u : E 3 → ℝ)) hadd)
  map_smul' := by
    intro c f
    apply Subtype.ext
    ext α
    rcases MultiIndex.eq_zero_or_step_zero α with rfl | ⟨i, rfl⟩
    · simp only [cubeJet, Submodule.coe_smul, PiLp.smul_apply, cubeJetAmbient_zero]
      rw [cubeJetAmbient_zero (f : E 3 → ℝ) f.2]
      have hadd := MemLp.toLp_const_smul c (memLp_cube (f : E 3 → ℝ) f.2 MultiIndex.zero)
      exact Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ => (u : E 3 → ℝ)) hadd)
    · simp only [cubeJet, Submodule.coe_smul, PiLp.smul_apply, cubeJetAmbient_step]
      have hfun : (fun x => lineDeriv ℝ (c • (f : E 3 → ℝ)) x (EuclideanSpace.single i 1)) =
          c • (fun x => lineDeriv ℝ (f : E 3 → ℝ) x (EuclideanSpace.single i 1)) := by
        funext x
        rw [Pi.smul_apply, smul_eq_mul]
        have hf' : ContDiff ℝ ⊤ (f : E 3 → ℝ) := f.2
        exact lineDeriv_const_smul' c (ContDiff.differentiable hf' (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x)
      simp only [hfun]
      rw [cubeJetAmbient_step (f : E 3 → ℝ) f.2 i]
      have hadd := MemLp.toLp_const_smul c (memLp_cube_lineDeriv (f : E 3 → ℝ) f.2 i ((MultiIndex.zero (n := 3) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))
      exact Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ => (u : E 3 → ℝ)) hadd)

/-! ### The face, and the trace map on smooth functions -/

/-- The point of the cube with first coordinate `t` and remaining
coordinates `y`: the first basis vector times `t` plus the embedding of
`y` into the last two coordinates. -/
def linePoint (t : ℝ) (y : E 2) : E 3 :=
  t • EuclideanSpace.single (0 : Fin 3) 1 +
    ∑ j : Fin 2, (y j) • EuclideanSpace.single (Fin.succ j) 1

/-- The point of the face `x₀ = 0` over `y : E 2`. -/
def facePoint (y : E 2) : E 3 := linePoint 0 y

/-- Moving along the first coordinate from `0` to `t` adds `t` times the
first basis vector. -/
theorem linePoint_add (t : ℝ) (y : E 2) :
    linePoint t y = facePoint y + t • EuclideanSpace.single (0 : Fin 3) 1 := by
  simp [linePoint, facePoint, add_comm, add_left_comm]

/-- The trace of a smooth function on the face: its values at `x₀ = 0`. -/
def traceFun (f : E 3 → ℝ) (y : E 2) : ℝ := f (facePoint y)

/-- The face point depends continuously on `y`. -/
theorem continuous_facePoint : Continuous (facePoint : E 2 → E 3) := by
  unfold facePoint linePoint
  fun_prop

/-- The trace function of a continuous function is continuous. -/
theorem continuous_traceFun {f : E 3 → ℝ} (hf : Continuous f) :
    Continuous (traceFun f) :=
  hf.comp continuous_facePoint

/-- The trace of a smooth function is `MemLp` on the face. -/
theorem memLp_trace (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) :
    MemLp (traceFun f) 2 (volume.restrict (faceQ : Set (E 2))) :=
  memLp_of_boundedOn (continuous_traceFun hf.continuous) isCompact_Icc_euclid
    isBounded_Icc_euclid.measure_lt_top (Set.Subset.refl _)
    (isClosed_Icc_euclid _ _).measurableSet

/-- The trace map on smooth functions on the cube, into `L^2` of the face. -/
noncomputable def traceSmoothLin :
    SmoothCube →ₗ[ℝ] Lp ℝ 2 (volume.restrict (faceQ : Set (E 2))) where
  toFun f := (memLp_trace (f : E 3 → ℝ) f.2).toLp (traceFun (f : E 3 → ℝ))
  map_add' := by
    intro f g
    exact MemLp.toLp_add (memLp_trace (f : E 3 → ℝ) f.2)
      (memLp_trace (g : E 3 → ℝ) g.2)
  map_smul' := by
    intro c f
    exact MemLp.toLp_const_smul c (memLp_trace (f : E 3 → ℝ) f.2)

/-! ### The one-dimensional fundamental theorem along the first coordinate -/

/-- The fundamental theorem along the first coordinate: the face value
equals the value at `x₀ = 1` minus the integral of the first line
derivative. -/
theorem trace_ftc (f : E 3 → ℝ) (hf : ContDiff ℝ ⊤ f) (y : E 2) :
    f (facePoint y) = f (linePoint 1 y) -
      ∫ t in (0 : ℝ)..1, lineDeriv ℝ f (linePoint t y)
        (EuclideanSpace.single (0 : Fin 3) 1) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (linePoint s y))
      (lineDeriv ℝ f (linePoint t y) (EuclideanSpace.single (0 : Fin 3) 1)) t := by
    intro t
    have hhl : HasDerivAt
        (fun s : ℝ => f (linePoint t y + s • EuclideanSpace.single (0 : Fin 3) 1))
        (fderiv ℝ f (linePoint t y) (EuclideanSpace.single (0 : Fin 3) 1)) (t - t) := by
      rw [sub_self t]
      exact (hdiff (linePoint t y)).hasFDerivAt.hasLineDerivAt
        (EuclideanSpace.single (0 : Fin 3) 1)
    have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp := HasDerivAt.comp (x := t) (h := fun s : ℝ => s - t) hhl hsub
    have heq : (fun s : ℝ => f (linePoint t y + (s - t) • EuclideanSpace.single (0 : Fin 3) 1)) =
        (fun s : ℝ => f (linePoint s y)) := by
      funext s
      congr 1
      rw [linePoint_add s y, linePoint_add t y, add_assoc, ← add_smul,
        show t + (s - t) = s by ring]
    rw [← heq, (hdiff (linePoint t y)).lineDeriv_eq_fderiv]
    simp only [Function.comp_def, mul_one] at hcomp
    exact hcomp
  have hderiv_eq : deriv (fun s : ℝ => f (linePoint s y)) =
      fun t => lineDeriv ℝ f (linePoint t y) (EuclideanSpace.single (0 : Fin 3) 1) := by
    funext t
    exact (hderiv t).deriv
  have hint : IntervalIntegrable (fun t => lineDeriv ℝ f (linePoint t y)
      (EuclideanSpace.single (0 : Fin 3) 1)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply (lineDeriv_continuous (hf.of_le le_top) _).comp
    unfold linePoint
    fun_prop
  have hint' : IntervalIntegrable (deriv (fun s : ℝ => f (linePoint s y))) volume 0 1 := by
    rw [hderiv_eq]
    exact hint
  have hftc : ∫ t in (0 : ℝ)..1, lineDeriv ℝ f (linePoint t y)
      (EuclideanSpace.single (0 : Fin 3) 1) =
      f (linePoint 1 y) - f (linePoint 0 y) := by
    rw [← hderiv_eq]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hderiv x).differentiableAt) hint'
  rw [hftc]
  show f (linePoint 0 y) =
    f (linePoint 1 y) - (f (linePoint 1 y) - f (linePoint 0 y))
  ring

/-! ### Axiom checks (C5): every theorem and definition in this file -/

#print axioms cubeQ
#print axioms faceQ
#print axioms isClosed_Icc_euclid
#print axioms isBounded_Icc_euclid
#print axioms isCompact_Icc_euclid
#print axioms cubeQ_subset_Icc
#print axioms volume_cubeQ_lt_top
#print axioms memLp_of_boundedOn
#print axioms SmoothCube
#print axioms memLp_cube
#print axioms memLp_cube_lineDeriv
#print axioms cubeJetAmbient
#print axioms cubeJetAmbient_zero
#print axioms cubeJetAmbient_step
#print axioms cubeJetTuple_zero
#print axioms cubeJetTuple_step
#print axioms cubeJet
#print axioms cubeJetLin
#print axioms linePoint
#print axioms facePoint
#print axioms linePoint_add
#print axioms traceFun
#print axioms continuous_facePoint
#print axioms continuous_traceFun
#print axioms memLp_trace
#print axioms traceSmoothLin
#print axioms trace_ftc

end PseudoRiemannian
