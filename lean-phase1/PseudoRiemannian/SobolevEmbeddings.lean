/-
SobolevEmbeddings.lean — Sobolev embedding, Dirichlet Poincaré, and trace
on the rewritten v02 carrier.
Run: handover-geometry-pde-embeddings-repair-mac-2026-11-30, v02.
Baseline: Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

WHAT IS PROVED HERE (labelled exactly; see also the generator log):
- C1 (closure version, critical exponent): on the topological closure in
  `Hk 3 1 ⊤` of the smooth compact-support jets, there is a continuous linear
  map `T` into `Lp ℝ 6 volume` with `‖T u‖ ≤ C * ‖u‖` for an explicit
  constant `C` (the Mathlib Gagliardo–Nirenberg–Sobolev constant times
  `√3`), and `T` agrees a.e. with the smooth function on every jet. Full
  graph density of smooth functions in `H^1(R^3)` is NOT proved here (no
  mollifier exists in this Mathlib), so the embedding is stated on the jet
  closure, not on all of `H^1(R^3)`; that is Astra's stated milestone.
- C2 (Dirichlet Poincaré, closure version): on the `H₀` closure in
  `Hk 3 1 Ω` of the smooth compact-support jets with `tsupport ⊆ Ω`, for
  `Ω` bounded, `‖val₂ u‖ ≤ C * gradNorm u` with
  `C = (volume Ω)^{1/3} * C_Sobolev`. This is the zero-boundary-value
  hypothesis by definition of `H₀`; it does not assert anything about
  elements of `H Ω` outside the closure.
- C3: NOT proved in this file. The trace map is a separate file
  (`SobolevTrace.lean`), not yet written; see the generator log for the
  plan (one face of the unit cube, face-operator estimate, closure of
  smooth-up-to-the-boundary jets).

The file contains no placeholders; axioms only propext, Classical.choice, Quot.sound
(checked by the `#print axioms` lines at the end of the file).
-/

import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.DerivNotation
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.DenseEmbedding
import PseudoRiemannian.SobolevUnweighted
import PseudoRiemannian.SobolevHilbert

open MeasureTheory Distribution
open TopologicalSpace
open scoped MeasureTheory NNReal ENNReal LineDeriv Topology

noncomputable section

namespace PseudoRiemannian

variable {n : ℕ} {Ω : Opens (E n)}

/-! ### The value and gradient norms on `H^1` -/

/-- The `L^2` norm of the function component of an `H^1` element. -/
noncomputable def valNorm (u : Hk n 1 Ω) : ℝ :=
  ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one) MultiIndex.zero)‖

/-- The `L^2` gradient norm of an `H^1` element: the square root of the sum
of the squared `L^2` norms of its coordinate weak derivatives. -/
noncomputable def gradNorm (u : Hk n 1 Ω) : ℝ :=
  Real.sqrt (∑ i : Fin n,
    ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one)
      ((MultiIndex.zero (n := n) (k := 1)).step i
        (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2)

/-- The value norm is continuous in the `H^1` element. -/
theorem continuous_valNorm : Continuous (valNorm (n := n) (Ω := Ω)) := by
  unfold valNorm
  fun_prop

/-- The gradient norm is continuous in the `H^1` element. -/
theorem continuous_gradNorm : Continuous (gradNorm (n := n) (Ω := Ω)) := by
  unfold gradNorm
  fun_prop

/-- The gradient norm is bounded by the `H^1` norm. -/
theorem gradNorm_le_norm (u : Hk n 1 Ω) : gradNorm u ≤ ‖u‖ := by
  have h := sobolev_norm_eq_of_L2 (n := n) (k := 1) (Ω := Ω) (W := SobolevWeight.one) u
  rw [MultiIndex.sum_eq_zero_add_sum_step
    (fun α : MultiIndex n 1 =>
      ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one) α)‖ ^ 2)] at h
  have hnonneg : (0:ℝ) ≤ ∑ i : Fin n,
      ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one)
        ((MultiIndex.zero (n := n) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ∑ i : Fin n,
      ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one)
        ((MultiIndex.zero (n := n) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h]
    have h0 : (0:ℝ) ≤ ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one) MultiIndex.zero)‖ ^ 2 :=
      sq_nonneg _
    have hsum : (0:ℝ) ≤ ∑ i : Fin n,
        ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one)
          ((MultiIndex.zero (n := n) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2 := hnonneg
    rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤
      ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one) MultiIndex.zero)‖ ^ 2 +
        ∑ i : Fin n, ‖((u : SobolevAmbient n 1 2 Ω SobolevWeight.one)
          ((MultiIndex.zero (n := n) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2)]
    exact le_add_of_nonneg_left h0
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg u))

/-! ### Smooth compact-support functions supported in `Ω` -/

/-- Smooth compactly supported functions whose closed support lies in `Ω`:
the generating class for the `H₀` closure (and, at `Ω = ⊤`, for the jet
closure used in the embedding). -/
def SmoothCcIn (Ω : Opens (E n)) : Submodule ℝ (E n → ℝ) where
  carrier := {f | ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧ tsupport f ⊆ (↑Ω : Set (E n))}
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
    have hsupp : Function.support (f + g) ⊆ Function.support f ∪ Function.support g := by
      intro x hx
      rw [Function.mem_support, Pi.add_apply] at hx
      rw [Set.mem_union, Function.mem_support, Function.mem_support]
      by_cases hf0 : f x = 0
      · right
        rw [hf0] at hx
        simpa using hx
      · left
        exact hf0
    have hcl : tsupport (f + g) ⊆ tsupport f ∪ tsupport g := by
      show closure (Function.support (f + g)) ⊆
        closure (Function.support f) ∪ closure (Function.support g)
      rw [← closure_union]
      exact closure_mono hsupp
    exact hcl.trans (Set.union_subset hf.2.2 hg.2.2)
  zero_mem' := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp [tsupport]
  smul_mem' := by
    intro c f hf
    have hsupp : Function.support (c • f) ⊆ Function.support f := by
      intro x hx
      rw [Function.mem_support] at hx ⊢
      by_contra hne
      exact hx (by simp [hne])
    have hcl : tsupport (c • f) ⊆ tsupport f := by
      show closure (Function.support (c • f)) ⊆ _
      exact closure_mono hsupp
    refine ⟨hf.1.const_smul c,
      IsCompact.of_isClosed_subset hf.2.1 (isClosed_tsupport (c • f)) hcl, ?_⟩
    exact hcl.trans hf.2.2

/-! ### Line derivatives of smooth functions -/

/-- The line derivative of a `C^1` function is continuous. -/
theorem lineDeriv_continuous {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (m : E n) :
    Continuous (fun x => lineDeriv ℝ f x m) := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hpair : Continuous (fun y : E n => (y, m)) :=
    continuous_id.prodMk continuous_const
  have h := (hf.continuous_fderiv_apply one_ne_zero).comp hpair
  simp only [Function.comp_def] at h
  exact h.congr (fun y => ((hdiff y).lineDeriv_eq_fderiv).symm)

/-- The line derivative of a sum is the sum of the line derivatives
(`lineDeriv_add` does not exist in this Mathlib; this is the `fderiv`
proof). -/
theorem lineDeriv_add' {f g : E n → ℝ} {x m : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (f + g) x m = lineDeriv ℝ f x m + lineDeriv ℝ g x m := by
  rw [(hf.add hg).lineDeriv_eq_fderiv, fderiv_add hf hg, hf.lineDeriv_eq_fderiv,
    hg.lineDeriv_eq_fderiv]
  rfl

/-- The line derivative of a constant multiple is the constant multiple of
the line derivative (`lineDeriv_smul` in this Mathlib is smul in the
direction, not in the function). -/
theorem lineDeriv_const_smul' {f : E n → ℝ} {x m : E n} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    lineDeriv ℝ (c • f) x m = c • lineDeriv ℝ f x m := by
  rw [(hf.const_smul c).lineDeriv_eq_fderiv, fderiv_const_smul hf c,
    hf.lineDeriv_eq_fderiv]
  rfl

/-- The line derivative of any function vanishes off its closed support. -/
theorem lineDeriv_eq_zero_of_notMem_tsupport' {f : E n → ℝ} {y m : E n}
    (hy : y ∉ tsupport f) : lineDeriv ℝ f y m = 0 := by
  have hopen : IsOpen (tsupport f)ᶜ := isClosed_closure.isOpen_compl
  have hcont : Continuous (fun t : ℝ => y + t • m) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (y + t • m) ∉ tsupport f := by
    have hlim : Filter.Tendsto (fun t : ℝ => y + t • m) (𝓝 0) (𝓝 y) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact hlim.eventually (hopen.mem_nhds hy)
  have heq : (fun t => f (y + t • m)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hev] with t ht
    by_contra hne
    exact ht (subset_closure (Function.mem_support.mpr hne))
  show deriv (fun t => f (y + t • m)) (0 : ℝ) = 0
  rw [Filter.EventuallyEq.deriv_eq heq]
  simp

/-- The line derivative of a compactly supported function is compactly
supported, with support inside the same closed support. -/
theorem hasCompactSupport_lineDeriv {f : E n → ℝ} (hsup : HasCompactSupport f) (m : E n) :
    HasCompactSupport (fun x => lineDeriv ℝ f x m) := by
  refine HasCompactSupport.of_support_subset_isCompact hsup.isCompact ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  exact hx (lineDeriv_eq_zero_of_notMem_tsupport' hnot)

/-! ### `MemLp` of a smooth function and of its line derivatives -/

/-- A smooth compactly supported function is `MemLp` in every unit-weight
component measure. -/
theorem memLp_smooth (f : E n → ℝ) (hf : ContDiff ℝ ⊤ f) (hsup : HasCompactSupport f)
    (α : MultiIndex n 1) :
    MemLp f 2 ((SobolevWeight.one (Ω := Ω)).measure α) := by
  rw [SobolevWeight.measure_one]
  exact hf.continuous.memLp_of_hasCompactSupport hsup

/-- A line derivative of a smooth compactly supported function is `MemLp` in
every unit-weight component measure. -/
theorem memLp_lineDeriv (f : E n → ℝ) (hf : ContDiff ℝ ⊤ f) (hsup : HasCompactSupport f)
    (i : Fin n) (α : MultiIndex n 1) :
    MemLp (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) 2
      ((SobolevWeight.one (Ω := Ω)).measure α) := by
  rw [SobolevWeight.measure_one]
  exact (lineDeriv_continuous (hf.of_le le_top) _).memLp_of_hasCompactSupport
    (hasCompactSupport_lineDeriv hsup _)

/-! ### The smooth jet, as a sum of singles -/

/-- The coordinate steps are never the zero multi-index. -/
theorem step_ne_zero (i : Fin n) (hi : (MultiIndex.zero (n := n) (k := 1)).order < 1) :
    (MultiIndex.zero (n := n) (k := 1)).step i hi ≠ MultiIndex.zero := by
  intro hc
  have h1 := congrArg (fun α : MultiIndex n 1 => (α.1 i : ℕ)) hc
  rw [MultiIndex.step_apply_self, MultiIndex.zero_apply] at h1
  simp at h1

/-- The coordinate steps are injective in the coordinate. -/
theorem step_injective {i j : Fin n}
    (hi : (MultiIndex.zero (n := n) (k := 1)).order < 1)
    (hj : (MultiIndex.zero (n := n) (k := 1)).order < 1)
    (h : (MultiIndex.zero (n := n) (k := 1)).step i hi =
      (MultiIndex.zero (n := n) (k := 1)).step j hj) : i = j := by
  by_contra hne
  have h1 := congrArg (fun α : MultiIndex n 1 => (α.1 i : ℕ)) h
  rw [MultiIndex.step_apply_self, MultiIndex.step_apply_of_ne _ _ hne,
    MultiIndex.zero_apply] at h1
  simp at h1

/-- The ambient jet tuple of a smooth compactly supported function, built as
a sum of `PiLp` singles: the function itself at the zero multi-index and
its coordinate line derivatives at the coordinate steps. -/
noncomputable def smoothJetAmbient (f : E n → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hsup : HasCompactSupport f) : SobolevAmbient n 1 2 Ω SobolevWeight.one :=
  PiLp.single 2 MultiIndex.zero ((memLp_smooth f hf hsup MultiIndex.zero).toLp f) +
    ∑ i : Fin n, PiLp.single 2
      ((MultiIndex.zero (n := n) (k := 1)).step i
        (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one))
      ((memLp_lineDeriv f hf hsup i _).toLp
        (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)))

/-- The zero component of a jet is the function itself. -/
theorem smoothJetAmbient_zero (f : E n → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hsup : HasCompactSupport f) :
    (smoothJetAmbient (Ω := Ω) f hf hsup) MultiIndex.zero =
      (memLp_smooth f hf hsup MultiIndex.zero).toLp f := by
  have hne : ∀ i : Fin n,
      MultiIndex.zero ≠ (MultiIndex.zero (n := n) (k := 1)).step i
        (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one) :=
    fun i => (step_ne_zero i _).symm
  simp [smoothJetAmbient, PiLp.ofLp_single, hne]

/-- A coordinate-step component of a jet is the corresponding line derivative. -/
theorem smoothJetAmbient_step (f : E n → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hsup : HasCompactSupport f) (i : Fin n) :
    (smoothJetAmbient (Ω := Ω) f hf hsup)
        ((MultiIndex.zero (n := n) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)) =
      (memLp_lineDeriv f hf hsup i _).toLp
        (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
  have hne0 : ∀ j : Fin n,
      (MultiIndex.zero (n := n) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one) ≠ MultiIndex.zero :=
    fun j => step_ne_zero i _
  have hinj : ∀ j : Fin n, j ≠ i →
      (MultiIndex.zero (n := n) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one) ≠
        (MultiIndex.zero (n := n) (k := 1)).step j
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one) := by
    intro j hji hcon
    exact hji (step_injective _ _ hcon.symm)
  simp [smoothJetAmbient, PiLp.ofLp_single]
  rw [Pi.single_eq_of_ne (hne0 i), Finset.sum_eq_single i, zero_add]
  · simp
  · intro b _ hb
    exact Pi.single_eq_of_ne (hinj b hb) _
  · simp

/-- The zero component of a jet is a.e. the function itself. -/
theorem jetTuple_zero (f : E n → ℝ) (hf : ContDiff ℝ ⊤ f) (hsup : HasCompactSupport f) :
    (((smoothJetAmbient (Ω := Ω) f hf hsup) MultiIndex.zero :
      Lp ℝ 2 ((SobolevWeight.one (Ω := Ω)).measure MultiIndex.zero)) : E n → ℝ)
      =ᵐ[volume.restrict (↑Ω : Set (E n))] f := by
  rw [smoothJetAmbient_zero]
  exact ae_of_ae_measure (W := SobolevWeight.one (Ω := Ω))
    (memLp_smooth f hf hsup MultiIndex.zero).coeFn_toLp

/-- A coordinate-step component of a jet is a.e. the corresponding line
derivative. -/
theorem jetTuple_step (f : E n → ℝ) (hf : ContDiff ℝ ⊤ f) (hsup : HasCompactSupport f)
    (i : Fin n) (hi : (MultiIndex.zero (n := n) (k := 1)).order < 1) :
    (((smoothJetAmbient (Ω := Ω) f hf hsup) ((MultiIndex.zero (n := n) (k := 1)).step i hi) :
      Lp ℝ 2 ((SobolevWeight.one (Ω := Ω)).measure
        ((MultiIndex.zero (n := n) (k := 1)).step i hi))) : E n → ℝ)
      =ᵐ[volume.restrict (↑Ω : Set (E n))]
      fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1) := by
  have hstep : (smoothJetAmbient (Ω := Ω) f hf hsup)
        ((MultiIndex.zero (n := n) (k := 1)).step i hi) =
      (memLp_lineDeriv f hf hsup i _).toLp
        (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
    have h := smoothJetAmbient_step (Ω := Ω) f hf hsup i
    exact h
  rw [hstep]
  exact ae_of_ae_measure (W := SobolevWeight.one (Ω := Ω))
    (memLp_lineDeriv f hf hsup i _).coeFn_toLp

/-! ### The smooth jet as a carrier element -/

/-- The smooth jet of `f` as an element of `H^1(Ω)`: its components satisfy
every edge identity, by integration by parts against test functions on `Ω`
(the test function is extended by zero to a whole-space test function). -/
noncomputable def smoothJet (f : E n → ℝ) (hf : ContDiff ℝ ⊤ f) (hsup : HasCompactSupport f)
    (hΩ : tsupport f ⊆ (↑Ω : Set (E n))) : Hk n 1 Ω :=
  ⟨smoothJetAmbient f hf hsup, by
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
      show (α.1 j : ℕ) = ((MultiIndex.zero (n := n) (k := 1)).1 j : ℕ)
      rw [hj0]
      rfl
    subst hα
    have hbase : HasWeakDerivOn Ω f (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) := by
      apply (HasWeakDerivOn.iff_integral
        ((hf.continuous.locallyIntegrable).locallyIntegrableOn (↑Ω : Set (E n)))
        (((lineDeriv_continuous (hf.of_le le_top) _).locallyIntegrable).locallyIntegrableOn
          (↑Ω : Set (E n)))).mpr
      intro φ
      let ψ : TestFunction (⊤ : Opens (E n)) ℝ ⊤ :=
        ⟨(φ : E n → ℝ), TestFunction.contDiff φ, TestFunction.hasCompactSupport φ,
          Set.subset_univ _⟩
      exact integral_mul_lineDeriv_eq_neg (φ := ψ) (f := f)
        (m := EuclideanSpace.single i 1) (hf.of_le le_top)
    apply hbase.congr_ae
    · exact (jetTuple_zero (Ω := Ω) f hf hsup).symm
    · exact (jetTuple_step (Ω := Ω) f hf hsup i hi).symm
  ⟩

/-- The linear map sending a smooth compactly supported function (supported
in `Ω`) to its jet in `H^1(Ω)`. -/
noncomputable def smoothJetLin : SmoothCcIn Ω →ₗ[ℝ] Hk n 1 Ω where
  toFun f := smoothJet (f : E n → ℝ) f.2.1 f.2.2.1 f.2.2.2
  map_add' := by
    intro f g
    apply Subtype.ext
    ext α
    rcases MultiIndex.eq_zero_or_step_zero α with rfl | ⟨i, rfl⟩
    · simp only [smoothJet, Submodule.coe_add, PiLp.add_apply, smoothJetAmbient_zero]
      have hadd := MemLp.toLp_add
        (memLp_smooth (Ω := Ω) (f : E n → ℝ) f.2.1 f.2.2.1 MultiIndex.zero)
        (memLp_smooth (Ω := Ω) (g : E n → ℝ) g.2.1 g.2.2.1 MultiIndex.zero)
      exact Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ => (u : E n → ℝ)) hadd)
    · simp only [smoothJet, Submodule.coe_add, PiLp.add_apply, smoothJetAmbient_step]
      have hfun : (fun x => lineDeriv ℝ (↑f + ↑g : E n → ℝ) x
            (EuclideanSpace.single i 1)) =
          (fun x => lineDeriv ℝ (f : E n → ℝ) x (EuclideanSpace.single i 1)) +
            (fun x => lineDeriv ℝ (g : E n → ℝ) x (EuclideanSpace.single i 1)) := by
        funext x
        rw [Pi.add_apply]
        exact lineDeriv_add' (f.2.1.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x) (g.2.1.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x)
      simp only [hfun]
      have hadd := MemLp.toLp_add
        (memLp_lineDeriv (Ω := Ω) (f : E n → ℝ) f.2.1 f.2.2.1 i
          ((MultiIndex.zero (n := n) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))
        (memLp_lineDeriv (Ω := Ω) (g : E n → ℝ) g.2.1 g.2.2.1 i
          ((MultiIndex.zero (n := n) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))
      exact Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ => (u : E n → ℝ)) hadd)
  map_smul' := by
    intro c f
    apply Subtype.ext
    ext α
    rcases MultiIndex.eq_zero_or_step_zero α with rfl | ⟨i, rfl⟩
    · simp only [smoothJet, Submodule.coe_smul, PiLp.smul_apply, smoothJetAmbient_zero]
      have hadd := MemLp.toLp_const_smul c
        (memLp_smooth (Ω := Ω) (f : E n → ℝ) f.2.1 f.2.2.1 MultiIndex.zero)
      exact Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ => (u : E n → ℝ)) hadd)
    · simp only [smoothJet, Submodule.coe_smul, PiLp.smul_apply, smoothJetAmbient_step]
      have hfun : (fun x => lineDeriv ℝ (c • (f : E n → ℝ)) x (EuclideanSpace.single i 1)) =
          c • (fun x => lineDeriv ℝ (f : E n → ℝ) x (EuclideanSpace.single i 1)) := by
        funext x
        rw [Pi.smul_apply, smul_eq_mul]
        exact lineDeriv_const_smul' c (f.2.1.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0) x)
      simp only [hfun]
      have hadd := MemLp.toLp_const_smul c
        (memLp_lineDeriv (Ω := Ω) (f : E n → ℝ) f.2.1 f.2.2.1 i
          ((MultiIndex.zero (n := n) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))
      exact Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℝ 2 _ => (u : E n → ℝ)) hadd)

/-! ### The `L^6` value map on smooth functions, and the smooth GNS bound -/

/-- The Mathlib Gagliardo–Nirenberg–Sobolev constant for `p = 2`, `p' = 6`
on `E 3`, as a real number. -/
noncomputable def sobolevConst : ℝ :=
  (MeasureTheory.eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E 3)) 2).toReal

/-- The embedding constant: the GNS constant times `√3` (from the
`L^2`-gradient estimate `∑ ‖∂ᵢ‖₂ ≤ √3 · gradNorm`). -/
noncomputable def embedConst : ℝ := sobolevConst * Real.sqrt 3

/-- The linear map sending a smooth compactly supported function on `R^3`
to its `L^6` representative. -/
noncomputable def smoothValLin : SmoothCcIn (⊤ : Opens (E 3)) →ₗ[ℝ]
    Lp ℝ 6 (volume : Measure (E 3)) where
  toFun f := (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1).toLp (f : E 3 → ℝ)
  map_add' := by
    intro f g
    exact MemLp.toLp_add
      (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1)
      (g.2.1.continuous.memLp_of_hasCompactSupport g.2.2.1)
  map_smul' := by
    intro c f
    exact MemLp.toLp_const_smul c
      (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1)

/-- The operator norm of the Fréchet derivative is bounded by the sum of the
absolute values of the coordinate line derivatives. -/
theorem fderiv_opNorm_le_sum {f : E 3 → ℝ} (hf : Differentiable ℝ f) (x : E 3) :
    ‖fderiv ℝ f x‖ ≤ ∑ i : Fin 3, |lineDeriv ℝ f x (EuclideanSpace.single i 1)| := by
  have hexp : ∀ (y : E 3), fderiv ℝ f x y =
      ∑ i : Fin 3, (y i) * lineDeriv ℝ f x (EuclideanSpace.single i 1) := by
    intro y
    have hsum : y = ∑ i : Fin 3, (y i) • EuclideanSpace.single i (1 : ℝ) := by
      apply PiLp.ext
      intro j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [show ((y b) • EuclideanSpace.single b (1 : ℝ)).ofLp j =
            (y b) • (EuclideanSpace.single b (1 : ℝ)).ofLp j from rfl,
          PiLp.single_eq_of_ne 2 hb.symm 1, smul_zero]
      · simp
    conv_lhs => rw [hsum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, (hf x).lineDeriv_eq_fderiv.symm]
  refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ f x)
    (Finset.sum_nonneg fun i _ => abs_nonneg _) ?_
  intro y
  rw [Real.norm_eq_abs, hexp y]
  calc |∑ i : Fin 3, (y i) * lineDeriv ℝ f x (EuclideanSpace.single i 1)|
      ≤ ∑ i : Fin 3, |(y i) * lineDeriv ℝ f x (EuclideanSpace.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 3, |y i| * |lineDeriv ℝ f x (EuclideanSpace.single i 1)| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul]
    _ ≤ ∑ i : Fin 3, ‖y‖ * |lineDeriv ℝ f x (EuclideanSpace.single i 1)| := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact PiLp.norm_apply_le y i
    _ = (∑ i : Fin 3, |lineDeriv ℝ f x (EuclideanSpace.single i 1)|) * ‖y‖ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]

/-- The `L^2` norm of the Fréchet derivative is bounded by the sum of the
`L^2` norms of the coordinate line derivatives. -/
theorem eLpNorm_fderiv_le {f : E 3 → ℝ} (hf : ContDiff ℝ ⊤ f) (hsup : HasCompactSupport f) :
    eLpNorm (fderiv ℝ f) 2 (volume : Measure (E 3)) ≤
      ∑ i : Fin 3, eLpNorm (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) 2
        (volume : Measure (E 3)) := by
  have hpt : ∀ x : E 3, ‖fderiv ℝ f x‖ ≤
      ∑ i : Fin 3, |lineDeriv ℝ f x (EuclideanSpace.single i 1)| :=
    fun x => fderiv_opNorm_le_sum (hf.differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0)) x
  have hmeasf : AEStronglyMeasurable (fderiv ℝ f) (volume : Measure (E 3)) :=
    (hf.continuous_fderiv (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).aestronglyMeasurable
  have hle : eLpNorm (fderiv ℝ f) 2 (volume : Measure (E 3)) ≤
      eLpNorm (fun x : E 3 => ∑ i : Fin 3, |lineDeriv ℝ f x (EuclideanSpace.single i 1)|) 2
        (volume : Measure (E 3)) := by
    apply eLpNorm_mono_ae hmeasf
    filter_upwards with x
    have hnn : 0 ≤ ∑ i : Fin 3, |lineDeriv ℝ f x (EuclideanSpace.single i 1)| :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    calc ‖fderiv ℝ f x‖
        ≤ ∑ i : Fin 3, |lineDeriv ℝ f x (EuclideanSpace.single i 1)| := hpt x
      _ = ‖∑ i : Fin 3, |lineDeriv ℝ f x (EuclideanSpace.single i 1)|‖ :=
        (Real.norm_of_nonneg hnn).symm
  refine hle.trans ?_
  have hsum : (fun x : E 3 => ∑ i : Fin 3, |lineDeriv ℝ f x (EuclideanSpace.single i 1)|) =
      (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 0 1)| +
        |lineDeriv ℝ f x (EuclideanSpace.single 1 1)| +
        |lineDeriv ℝ f x (EuclideanSpace.single 2 1)|) :=
    funext fun x => Fin.sum_univ_three _
  rw [hsum]
  have h1 : eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 0 1)| +
        |lineDeriv ℝ f x (EuclideanSpace.single 1 1)| +
        |lineDeriv ℝ f x (EuclideanSpace.single 2 1)|) 2 (volume : Measure (E 3)) ≤
      eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 0 1)|) 2
        (volume : Measure (E 3)) +
      eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 1 1)|) 2
        (volume : Measure (E 3)) +
      eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 2 1)|) 2
        (volume : Measure (E 3)) := by
    have e1 : eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 0 1)| +
          |lineDeriv ℝ f x (EuclideanSpace.single 1 1)| +
          |lineDeriv ℝ f x (EuclideanSpace.single 2 1)|) 2 (volume : Measure (E 3)) ≤
        eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 0 1)| +
          |lineDeriv ℝ f x (EuclideanSpace.single 1 1)|) 2 (volume : Measure (E 3)) +
        eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 2 1)|) 2
          (volume : Measure (E 3)) := by
      apply eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have e2 : eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 0 1)| +
          |lineDeriv ℝ f x (EuclideanSpace.single 1 1)|) 2 (volume : Measure (E 3)) ≤
        eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 0 1)|) 2
          (volume : Measure (E 3)) +
        eLpNorm (fun x : E 3 => |lineDeriv ℝ f x (EuclideanSpace.single 1 1)|) 2
          (volume : Measure (E 3)) :=
      eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact e1.trans (add_le_add_left e2 _)
  refine h1.trans ?_
  have habs : ∀ i : Fin 3, eLpNorm (fun x : E 3 =>
      |lineDeriv ℝ f x (EuclideanSpace.single i 1)|) 2 (volume : Measure (E 3)) =
      eLpNorm (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) 2
        (volume : Measure (E 3)) := by
    intro i
    simp only [← Real.norm_eq_abs]
    exact eLpNorm_norm _
      ((lineDeriv_continuous (hf.of_le le_top) (EuclideanSpace.single i 1)).aestronglyMeasurable)
  rw [Fin.sum_univ_three, habs 0, habs 1, habs 2]

/-- The support of a line derivative is contained in the closed support of
the function. -/
theorem support_lineDeriv_subset {f : E n → ℝ} (hsup : HasCompactSupport f) (m : E n) :
    Function.support (fun x => lineDeriv ℝ f x m) ⊆ tsupport f := by
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  exact hx (lineDeriv_eq_zero_of_notMem_tsupport' hnot)

/-- The `L^2` norm of a coordinate line derivative of a smooth jet equals the
norm of the corresponding jet component. -/
theorem deriv_component_norm {Ω : Opens (E 3)} {f : E 3 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hsup : HasCompactSupport f) (hΩ : tsupport f ⊆ (↑Ω : Set (E 3))) (i : Fin 3) :
    ‖((smoothJetAmbient (Ω := Ω) f hf hsup)
      ((MultiIndex.zero (n := 3) (k := 1)).step i
        (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ =
      (eLpNorm (fun x => lineDeriv ℝ f x (EuclideanSpace.single i 1)) 2
        (volume : Measure (E 3))).toReal := by
  rw [smoothJetAmbient_step, Lp.norm_def]
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_lineDeriv f hf hsup i _))]
  rw [SobolevWeight.measure_one]
  exact congrArg ENNReal.toReal (eLpNorm_restrict_eq_of_support_subset
    ((lineDeriv_continuous (hf.of_le le_top) _).aestronglyMeasurable)
    ((support_lineDeriv_subset hsup _).trans hΩ))

/-- The `L^2` norm of the Fréchet derivative of a smooth compactly supported
function is at most `√3` times the gradient norm of its jet. This is the
step shared by the embedding bound (via the `H^1` norm) and the Poincaré
bound (which needs the gradient norm directly). -/
theorem eLpNorm_fderiv_le_gradNorm {Ω : Opens (E 3)} (f : ↥(SmoothCcIn Ω)) :
    (eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2 (volume : Measure (E 3))).toReal ≤
      Real.sqrt 3 * gradNorm (smoothJetLin (Ω := Ω) f) := by
  have hf : ContDiff ℝ ⊤ (f : E 3 → ℝ) := f.2.1
  have hsup : HasCompactSupport (f : E 3 → ℝ) := f.2.2.1
  have hΩ : tsupport (f : E 3 → ℝ) ⊆ (↑Ω : Set (E 3)) := f.2.2.2
  have hmem_vol : ∀ i : Fin 3, MemLp (fun x => lineDeriv ℝ (f : E 3 → ℝ) x
      (EuclideanSpace.single i 1)) 2 (volume : Measure (E 3)) := fun i =>
    (lineDeriv_continuous (hf.of_le le_top) _).memLp_of_hasCompactSupport
      (hasCompactSupport_lineDeriv hsup _)
  have hfin : eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2 (volume : Measure (E 3)) < ⊤ := by
    refine lt_of_le_of_lt (eLpNorm_fderiv_le hf hsup) ?_
    exact ENNReal.sum_lt_top.mpr (fun i _ => (hmem_vol i).eLpNorm_lt_top)
  have hstep1 : (eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2 (volume : Measure (E 3))).toReal ≤
      ∑ i : Fin 3, (eLpNorm (fun x => lineDeriv ℝ (f : E 3 → ℝ) x
        (EuclideanSpace.single i 1)) 2 (volume : Measure (E 3))).toReal := by
    have hsum_toReal : (∑ i : Fin 3, eLpNorm (fun x => lineDeriv ℝ (f : E 3 → ℝ) x
          (EuclideanSpace.single i 1)) 2 (volume : Measure (E 3))).toReal =
        ∑ i : Fin 3, (eLpNorm (fun x => lineDeriv ℝ (f : E 3 → ℝ) x
          (EuclideanSpace.single i 1)) 2 (volume : Measure (E 3))).toReal :=
      ENNReal.toReal_sum (fun i _ => (hmem_vol i).eLpNorm_lt_top.ne)
    rw [← hsum_toReal]
    exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr (fun i _ => (hmem_vol i).eLpNorm_lt_top)).ne (eLpNorm_fderiv_le hf hsup)
  have hstep2 : ∑ i : Fin 3, (eLpNorm (fun x => lineDeriv ℝ (f : E 3 → ℝ) x
        (EuclideanSpace.single i 1)) 2 (volume : Measure (E 3))).toReal =
      ∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
        ((MultiIndex.zero (n := 3) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ := by
    apply Finset.sum_congr rfl
    intro i _
    exact (deriv_component_norm hf hsup hΩ i).symm
  have hstep3 : ∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
        ((MultiIndex.zero (n := 3) (k := 1)).step i
          (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ≤
      Real.sqrt 3 * gradNorm (smoothJetLin (Ω := Ω) f) := by
    have hcs : (∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
          ((MultiIndex.zero (n := 3) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖) ^ 2 ≤
        3 * ∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
          ((MultiIndex.zero (n := 3) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1 : ℝ))
        (fun i : Fin 3 => ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
          ((MultiIndex.zero (n := 3) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖)
      simpa using h
    have hgrad : gradNorm (smoothJetLin (Ω := Ω) f) =
        Real.sqrt (∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
          ((MultiIndex.zero (n := 3) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2) :=
      rfl
    rw [hgrad]
    have hnonneg : (0:ℝ) ≤ ∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
          ((MultiIndex.zero (n := 3) (k := 1)).step i
            (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg _
    calc ∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
            ((MultiIndex.zero (n := 3) (k := 1)).step i
              (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖
        = Real.sqrt ((∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
            ((MultiIndex.zero (n := 3) (k := 1)).step i
              (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (3 * ∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
            ((MultiIndex.zero (n := 3) (k := 1)).step i
              (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2) :=
          Real.sqrt_le_sqrt hcs
      _ = Real.sqrt 3 * Real.sqrt (∑ i : Fin 3, ‖((smoothJetAmbient (Ω := Ω) (f : E 3 → ℝ) hf hsup)
            ((MultiIndex.zero (n := 3) (k := 1)).step i
              (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one)))‖ ^ 2) :=
          Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3) _
  exact hstep1.trans (by rw [hstep2]; exact hstep3)

/-- The smooth Gagliardo–Nirenberg–Sobolev bound: the `L^6` norm of a smooth
compactly supported function on `R^3` is at most `embedConst` times the
`H^1` norm of its jet. -/
theorem smooth_sobolev_bound (f : ↥(SmoothCcIn (⊤ : Opens (E 3)))) :
    ‖smoothValLin f‖ ≤ embedConst * ‖smoothJetLin (Ω := (⊤ : Opens (E 3))) f‖ := by
  classical
  set g : E 3 → ℝ := (f : E 3 → ℝ) with hg
  have hf : ContDiff ℝ ⊤ g := f.2.1
  have hsup : HasCompactSupport g := f.2.2.1
  have hmem6 : MemLp g 6 (volume : Measure (E 3)) :=
    hf.continuous.memLp_of_hasCompactSupport hsup
  have hnorm_val : ‖smoothValLin f‖ = (eLpNorm g 6 (volume : Measure (E 3))).toReal := by
    show ‖(hf.continuous.memLp_of_hasCompactSupport hsup).toLp g‖ = _
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae (MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hsup)))
  have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner
      (volume : Measure (E 3))
      (hf.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)) hsup (p := 2) (p' := 6)
      (by norm_num : (1 : ℝ≥0) ≤ 2) (by norm_num [finrank_euclideanSpace_fin])
      (by norm_num [finrank_euclideanSpace_fin])
  have hmem_vol : ∀ i : Fin 3, MemLp (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1)) 2
      (volume : Measure (E 3)) := by
    intro i
    have hm := memLp_lineDeriv (Ω := (⊤ : Opens (E 3))) g hf hsup i
      ((MultiIndex.zero (n := 3) (k := 1)).step i
        (by rw [MultiIndex.order_zero]; exact Nat.zero_lt_one))
    rw [SobolevWeight.measure_one] at hm
    have hmeas : (volume.restrict (↑(⊤ : Opens (E 3)) : Set (E 3))) =
        (volume : Measure (E 3)) := by
      show volume.restrict (Set.univ : Set (E 3)) = volume
      rw [Measure.restrict_univ]
    rwa [hmeas] at hm
  have hfin_deriv : eLpNorm (fderiv ℝ g) 2 (volume : Measure (E 3)) < ⊤ := by
    refine lt_of_le_of_lt (eLpNorm_fderiv_le hf hsup) ?_
    exact ENNReal.sum_lt_top.mpr (fun i _ => (hmem_vol i).eLpNorm_lt_top)
  have hderiv : (eLpNorm (fderiv ℝ g) 2 (volume : Measure (E 3))).toReal ≤
      Real.sqrt 3 * ‖smoothJetLin (Ω := (⊤ : Opens (E 3))) f‖ :=
    (eLpNorm_fderiv_le_gradNorm f).trans
      (mul_le_mul_of_nonneg_left (gradNorm_le_norm _) (Real.sqrt_nonneg 3))
  rw [hnorm_val]
  have hC : (eLpNorm g 6 (volume : Measure (E 3))).toReal ≤
      sobolevConst * (eLpNorm (fderiv ℝ g) 2 (volume : Measure (E 3))).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin_deriv.ne) hgns
    rw [ENNReal.toReal_mul] at h
    exact h
  calc (eLpNorm g 6 (volume : Measure (E 3))).toReal
      ≤ sobolevConst * (eLpNorm (fderiv ℝ g) 2 (volume : Measure (E 3))).toReal := hC
    _ ≤ sobolevConst * (Real.sqrt 3 * ‖smoothJetLin (Ω := (⊤ : Opens (E 3))) f‖) :=
        mul_le_mul_of_nonneg_left hderiv (by unfold sobolevConst; positivity)
    _ = embedConst * ‖smoothJetLin (Ω := (⊤ : Opens (E 3))) f‖ := by
        unfold embedConst
        ring

/-- The `L^6` exponent satisfies `1 ≤ 6`, so `Lp ℝ 6 volume` is a normed
group and the embedding target carries a topology. -/
instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### C1: the Sobolev embedding on the jet closure -/

/-- The submodule spanned by the smooth compact-support jets in `H^1(R^3)`. -/
noncomputable def jetRange : Submodule ℝ (Hk 3 1 ⊤) :=
  LinearMap.range (smoothJetLin (Ω := (⊤ : Opens (E 3))))

/-- The closure of the jet submodule: the domain of the embedding theorem. -/
noncomputable def jetClosure : Submodule ℝ (Hk 3 1 ⊤) :=
  jetRange.topologicalClosure

/-- The kernel of the jet map is contained in the kernel of the `L^6` value
map: a jet that vanishes as an `H^1` element has vanishing function a.e.,
hence vanishing `L^6` representative. -/
theorem ker_smoothJetLin_le_ker_smoothValLin :
    LinearMap.ker (smoothJetLin (Ω := (⊤ : Opens (E 3)))) ≤
      LinearMap.ker smoothValLin := by
  intro f hf
  rw [LinearMap.mem_ker] at hf ⊢
  have hcomp : (smoothJetAmbient (Ω := (⊤ : Opens (E 3))) (f : E 3 → ℝ) f.2.1 f.2.2.1)
      MultiIndex.zero = 0 := by
    have h0 := congrArg (fun u : Hk 3 1 ⊤ =>
      ((u : SobolevAmbient 3 1 2 ⊤ SobolevWeight.one) MultiIndex.zero)) hf
    have h0' : ((smoothJetLin (Ω := (⊤ : Opens (E 3))) f :
        SobolevAmbient 3 1 2 ⊤ SobolevWeight.one) MultiIndex.zero) = 0 := by
      simpa using h0
    exact h0'
  rw [smoothJetAmbient_zero] at hcomp
  have hmem6 : MemLp (f : E 3 → ℝ) 6 (volume : Measure (E 3)) :=
    f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1
  have hae : (f : E 3 → ℝ) =ᵐ[volume] (0 : E 3 → ℝ) := by
    have h1 : (f : E 3 → ℝ) =ᵐ[((SobolevWeight.one (n := 3) (k := 1)
        (Ω := (⊤ : Opens (E 3)))).measure (MultiIndex.zero (n := 3) (k := 1)))]
        (0 : E 3 → ℝ) := by
      have h2 := (memLp_smooth (Ω := (⊤ : Opens (E 3))) (f : E 3 → ℝ) f.2.1 f.2.2.1
        (MultiIndex.zero (n := 3) (k := 1))).coeFn_toLp
      rw [hcomp] at h2
      have h3 : ((0 : Lp ℝ 2 ((SobolevWeight.one (n := 3) (k := 1)
          (Ω := (⊤ : Opens (E 3)))).measure (MultiIndex.zero (n := 3) (k := 1)))) :
        E 3 → ℝ) =ᵐ[((SobolevWeight.one (n := 3) (k := 1)
          (Ω := (⊤ : Opens (E 3)))).measure (MultiIndex.zero (n := 3) (k := 1)))]
          (0 : E 3 → ℝ) := Lp.coeFn_zero _ _ _
      exact h2.symm.trans h3
    have hmeas : ((SobolevWeight.one (n := 3) (k := 1)
        (Ω := (⊤ : Opens (E 3)))).measure (MultiIndex.zero (n := 3) (k := 1))) =
        (volume : Measure (E 3)) := by
      rw [SobolevWeight.measure_one]
      show volume.restrict (Set.univ : Set (E 3)) = volume
      rw [Measure.restrict_univ]
    rwa [hmeas] at h1
  have h1 : (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1).toLp (f : E 3 → ℝ) =
      (MemLp.zero (p := 6) (μ := (volume : Measure (E 3)))).toLp (0 : E 3 → ℝ) := by
    rw [MemLp.toLp_eq_toLp_iff]
    exact hae
  show (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1).toLp (f : E 3 → ℝ) = 0
  exact h1.trans (MemLp.toLp_zero _)

/-- The `L^6` value map on the jet submodule, defined by the first
isomorphism theorem from the kernel inclusion above. -/
noncomputable def smoothValOnRange : ↥jetRange →ₗ[ℝ] Lp ℝ 6 (volume : Measure (E 3)) :=
  ((LinearMap.ker (smoothJetLin (Ω := (⊤ : Opens (E 3))))).liftQ smoothValLin
      ker_smoothJetLin_le_ker_smoothValLin).comp
    (smoothJetLin (Ω := (⊤ : Opens (E 3)))).quotKerEquivRange.symm.toLinearMap

/-- The value map on the jet submodule agrees with the smooth function on
every jet. -/
theorem smoothValOnRange_apply (f : ↥(SmoothCcIn (⊤ : Opens (E 3)))) :
    smoothValOnRange ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
      LinearMap.mem_range_self _ f⟩ = smoothValLin f := by
  show ((LinearMap.ker (smoothJetLin (Ω := (⊤ : Opens (E 3))))).liftQ smoothValLin
      ker_smoothJetLin_le_ker_smoothValLin)
      ((smoothJetLin (Ω := (⊤ : Opens (E 3)))).quotKerEquivRange.symm
        ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f, LinearMap.mem_range_self _ f⟩) =
      smoothValLin f
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  exact Submodule.liftQ_apply (LinearMap.ker (smoothJetLin (Ω := (⊤ : Opens (E 3)))))
    smoothValLin f

/-- The value map on the jet submodule is bounded by `embedConst` times the
`H^1` norm. -/
theorem norm_smoothValOnRange_le (u : ↥jetRange) :
    ‖smoothValOnRange u‖ ≤ embedConst * ‖u‖ := by
  obtain ⟨f, hf⟩ := u.2
  have hu : u = ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f, LinearMap.mem_range_self _ f⟩ :=
    Subtype.ext hf.symm
  rw [hu, smoothValOnRange_apply]
  show ‖smoothValLin f‖ ≤ embedConst * ‖smoothJetLin (Ω := (⊤ : Opens (E 3))) f‖
  exact smooth_sobolev_bound f

/-- The inclusion of the jet submodule into its closure has dense range. -/
theorem denseRange_jetRangeInclusion :
    DenseRange (Submodule.inclusion (Submodule.le_topologicalClosure jetRange) :
      ↥jetRange →ₗ[ℝ] ↥jetClosure) := by
  have hle : jetRange ≤ jetClosure := Submodule.le_topologicalClosure jetRange
  rw [DenseRange, dense_iff_closure_eq]
  show closure (Set.range (Submodule.inclusion hle)) = Set.univ
  rw [(Submodule.isEmbedding_subtype jetClosure).closure_eq_preimage_closure_image]
  apply Set.eq_univ_of_forall
  intro x
  show (x : Hk 3 1 ⊤) ∈ closure
    (Subtype.val '' Set.range (Submodule.inclusion hle :
      ↥jetRange →ₗ[ℝ] ↥jetClosure))
  have himage : Subtype.val '' Set.range (Submodule.inclusion hle :
      ↥jetRange →ₗ[ℝ] ↥jetClosure) =
      (jetRange : Set (Hk 3 1 ⊤)) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, ⟨w, hw⟩, rfl⟩
      have hwz : (w : Hk 3 1 ⊤) = z := congrArg Subtype.val hw
      show z ∈ (jetRange : Set (Hk 3 1 ⊤))
      rw [← hwz]
      exact w.2
    · intro hy
      exact ⟨⟨y, hle hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  rw [himage]
  exact x.2

/-- C1 (closure version, critical exponent). On the closure in `H^1(R^3)` of
the smooth compact-support jets there is a continuous linear embedding into
`L^6(R^3)` with norm at most `embedConst`, agreeing a.e. with the smooth
function on every jet. -/
theorem sobolev_embedding_closure :
    ∃ (T : ↥jetClosure →L[ℝ] Lp ℝ 6 (volume : Measure (E 3))),
      (∀ u, ‖T u‖ ≤ embedConst * ‖u‖) ∧
      ∀ f : ↥(SmoothCcIn (⊤ : Opens (E 3))),
        (T ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
          Submodule.le_topologicalClosure jetRange
            (LinearMap.mem_range_self _ f)⟩ : E 3 → ℝ) =ᵐ[volume] (f : E 3 → ℝ) := by
  classical
  let e : ↥jetRange →ₗ[ℝ] ↥jetClosure :=
    Submodule.inclusion (Submodule.le_topologicalClosure jetRange)
  refine ⟨LinearMap.extendOfNorm smoothValOnRange e, ?_, ?_⟩
  · intro u
    exact LinearMap.norm_extendOfNorm_apply_le denseRange_jetRangeInclusion embedConst
      (fun v => norm_smoothValOnRange_le v) u
  · intro f
    have hT : (LinearMap.extendOfNorm smoothValOnRange e)
        ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
          Submodule.le_topologicalClosure jetRange (LinearMap.mem_range_self _ f)⟩ =
        smoothValOnRange ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
          LinearMap.mem_range_self _ f⟩ := by
      have h := LinearMap.extendOfNorm_eq denseRange_jetRangeInclusion
        ⟨embedConst, fun v => norm_smoothValOnRange_le v⟩
        ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f, LinearMap.mem_range_self _ f⟩
      have he : e ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f, LinearMap.mem_range_self _ f⟩ =
          ⟨smoothJetLin (Ω := (⊤ : Opens (E 3))) f,
            Submodule.le_topologicalClosure jetRange (LinearMap.mem_range_self _ f)⟩ := rfl
      rw [← he]
      exact h
    rw [hT, smoothValOnRange_apply]
    exact (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1).coeFn_toLp

/-! ### C2: Dirichlet Poincaré on the `H₀` closure -/

/-- The `H₀` submodule of `H^1(Ω)`: the closure of the smooth
compact-support jets with closed support in `Ω`. -/
noncomputable def hZero (Ω : Opens (E 3)) : Submodule ℝ (Hk 3 1 Ω) :=
  (LinearMap.range (smoothJetLin (Ω := Ω))).topologicalClosure

/-- The Poincaré constant for a bounded domain: the volume factor times the
embedding constant. -/
noncomputable def poincareConst (Ω : Opens (E 3)) : ℝ :=
  ((volume (Ω : Set (E 3))).toReal) ^ ((1 : ℝ) / 3) * embedConst

/-- C2 (Dirichlet Poincaré, closure version). On the `H₀` closure in
`H^1(Ω)` of a bounded open set `Ω ⊆ R^3`, the `L^2` norm of the value is at
most `poincareConst Ω` times the gradient norm. -/
theorem poincare_dirichlet (Ω : Opens (E 3)) (hb : Bornology.IsBounded (Ω : Set (E 3))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ↥(hZero Ω), valNorm (u : Hk 3 1 Ω) ≤ C * gradNorm (u : Hk 3 1 Ω) := by
  classical
  refine ⟨poincareConst Ω, by unfold poincareConst embedConst sobolevConst; positivity, ?_⟩
  -- The inequality is a closed condition on `H^1(Ω)`, and it holds on jets.
  have hclosed : IsClosed {u : Hk 3 1 Ω |
      valNorm u ≤ poincareConst Ω * gradNorm u} := by
    apply isClosed_le continuous_valNorm
    exact continuous_const.mul continuous_gradNorm
  have hjet : ∀ f : ↥(SmoothCcIn Ω),
      valNorm (smoothJetLin (Ω := Ω) f) ≤
        poincareConst Ω * gradNorm (smoothJetLin (Ω := Ω) f) := by
    intro f
    have hf : ContDiff ℝ ⊤ (f : E 3 → ℝ) := f.2.1
    have hsup : HasCompactSupport (f : E 3 → ℝ) := f.2.2.1
    have hΩ : tsupport (f : E 3 → ℝ) ⊆ (↑Ω : Set (E 3)) := f.2.2.2
    -- `L^2(Ω)` norm of `f` via Hölder against the `L^6` norm on `R^3`.
    have hmem2 : MemLp (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3))) :=
      hf.continuous.memLp_of_hasCompactSupport hsup
    have hmem6Ω : MemLp (f : E 3 → ℝ) 6 (volume.restrict (Ω : Set (E 3))) :=
      hf.continuous.memLp_of_hasCompactSupport hsup
    have hmem6 : MemLp (f : E 3 → ℝ) 6 (volume : Measure (E 3)) :=
      hf.continuous.memLp_of_hasCompactSupport hsup
    have hholder : eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3))) ≤
        eLpNorm (f : E 3 → ℝ) 6 (volume.restrict (Ω : Set (E 3))) *
          (volume (Ω : Set (E 3))) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict (Ω : Set (E 3)))
        (f := (f : E 3 → ℝ)) (by norm_num : (2 : ℝ≥0∞) ≤ 6) (by norm_num : (0 : ℝ≥0∞) < 2)
      rw [Measure.restrict_apply_univ] at h
      exact h
    have hval : valNorm (smoothJetLin (Ω := Ω) f) =
        (eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3)))).toReal := by
      show ‖((smoothJetLin (Ω := Ω) f : SobolevAmbient 3 1 2 Ω SobolevWeight.one)
          MultiIndex.zero)‖ = _
      rw [show ((smoothJetLin (Ω := Ω) f : SobolevAmbient 3 1 2 Ω SobolevWeight.one)
          MultiIndex.zero) = (memLp_smooth (f : E 3 → ℝ) hf hsup MultiIndex.zero).toLp
            (f : E 3 → ℝ) from
        smoothJetAmbient_zero _ hf hsup]
      rw [Lp.norm_def]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_smooth (f : E 3 → ℝ) hf hsup MultiIndex.zero))]
      rw [SobolevWeight.measure_one]
    have h6eq : (eLpNorm (f : E 3 → ℝ) 6 (volume.restrict (Ω : Set (E 3)))).toReal =
        (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal := by
      congr 1
      exact eLpNorm_restrict_eq_of_support_subset
        (hf.continuous.aestronglyMeasurable)
        ((subset_tsupport _).trans hΩ)
    have hfinal : (eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3)))).toReal ≤
        poincareConst Ω * gradNorm (smoothJetLin (Ω := Ω) f) := by
      have h1 : (eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3)))).toReal ≤
          (eLpNorm (f : E 3 → ℝ) 6 (volume.restrict (Ω : Set (E 3)))).toReal *
            ((volume (Ω : Set (E 3))).toReal) ^ ((1 : ℝ) / 3) := by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hmem6Ω.eLpNorm_lt_top.ne
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤
              1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
              hb.measure_lt_top.ne)) hholder
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h
        have hexp : 1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal = (1 : ℝ) / 3 := by
          show (1 : ℝ) / 2 - (1 : ℝ) / 6 = (1 : ℝ) / 3
          norm_num
        rw [hexp] at h
        exact h
      rw [h6eq] at h1
      have h2 : (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal ≤
          embedConst * gradNorm (smoothJetLin (Ω := Ω) f) := by
        have hC : (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal ≤
            sobolevConst * (eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2
              (volume : Measure (E 3))).toReal := by
          have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner
              (volume : Measure (E 3))
              (hf.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)) hsup (p := 2) (p' := 6)
              (by norm_num : (1 : ℝ≥0) ≤ 2) (by norm_num [finrank_euclideanSpace_fin])
              (by norm_num [finrank_euclideanSpace_fin])
          have hfin : eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2 (volume : Measure (E 3)) < ⊤ := by
            refine lt_of_le_of_lt (eLpNorm_fderiv_le hf hsup) ?_
            exact ENNReal.sum_lt_top.mpr (fun i _ =>
              ((lineDeriv_continuous (hf.of_le le_top) _).memLp_of_hasCompactSupport
                (hasCompactSupport_lineDeriv hsup _)).eLpNorm_lt_top)
          have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.ne) hgns
          rw [ENNReal.toReal_mul] at h
          exact h
        calc (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal
            ≤ sobolevConst * (eLpNorm (fderiv ℝ (f : E 3 → ℝ)) 2
                (volume : Measure (E 3))).toReal := hC
          _ ≤ sobolevConst * (Real.sqrt 3 * gradNorm (smoothJetLin (Ω := Ω) f)) :=
              mul_le_mul_of_nonneg_left (eLpNorm_fderiv_le_gradNorm f)
                (by unfold sobolevConst; positivity)
          _ = embedConst * gradNorm (smoothJetLin (Ω := Ω) f) := by
              unfold embedConst
              ring
      calc (eLpNorm (f : E 3 → ℝ) 2 (volume.restrict (Ω : Set (E 3)))).toReal
          ≤ (eLpNorm (f : E 3 → ℝ) 6 (volume : Measure (E 3))).toReal *
              ((volume (Ω : Set (E 3))).toReal) ^ ((1 : ℝ) / 3) := h1
        _ ≤ (embedConst * gradNorm (smoothJetLin (Ω := Ω) f)) *
              ((volume (Ω : Set (E 3))).toReal) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = poincareConst Ω * gradNorm (smoothJetLin (Ω := Ω) f) := by
            unfold poincareConst
            ring
    rw [hval]
    exact hfinal
  intro u
  have hsub : (LinearMap.range (smoothJetLin (Ω := Ω)) : Set (Hk 3 1 Ω)) ⊆
      {u : Hk 3 1 Ω | valNorm u ≤ poincareConst Ω * gradNorm u} := by
    intro v hv
    obtain ⟨f, rfl⟩ := hv
    exact hjet f
  have hu2 : (u : Hk 3 1 Ω) ∈ closure
      (LinearMap.range (smoothJetLin (Ω := Ω)) : Set (Hk 3 1 Ω)) := by
    have h : (u : Hk 3 1 Ω) ∈ ((hZero Ω : Submodule ℝ (Hk 3 1 Ω)) : Set (Hk 3 1 Ω)) := u.2
    unfold hZero at h
    rwa [Submodule.topologicalClosure_coe] at h
  exact closure_minimal hsub hclosed hu2

/-! ### Axiom checks (C5): every theorem and definition in this file -/

#print axioms valNorm
#print axioms gradNorm
#print axioms continuous_valNorm
#print axioms continuous_gradNorm
#print axioms gradNorm_le_norm
#print axioms lineDeriv_continuous
#print axioms lineDeriv_add'
#print axioms lineDeriv_const_smul'
#print axioms lineDeriv_eq_zero_of_notMem_tsupport'
#print axioms hasCompactSupport_lineDeriv
#print axioms memLp_smooth
#print axioms memLp_lineDeriv
#print axioms step_ne_zero
#print axioms step_injective
#print axioms smoothJetAmbient
#print axioms smoothJetAmbient_zero
#print axioms smoothJetAmbient_step
#print axioms jetTuple_zero
#print axioms jetTuple_step
#print axioms smoothJet
#print axioms smoothJetLin
#print axioms sobolevConst
#print axioms embedConst
#print axioms smoothValLin
#print axioms fderiv_opNorm_le_sum
#print axioms eLpNorm_fderiv_le
#print axioms support_lineDeriv_subset
#print axioms deriv_component_norm
#print axioms eLpNorm_fderiv_le_gradNorm
#print axioms smooth_sobolev_bound
#print axioms jetRange
#print axioms jetClosure
#print axioms ker_smoothJetLin_le_ker_smoothValLin
#print axioms smoothValOnRange
#print axioms smoothValOnRange_apply
#print axioms norm_smoothValOnRange_le
#print axioms denseRange_jetRangeInclusion
#print axioms sobolev_embedding_closure
#print axioms hZero
#print axioms poincareConst
#print axioms poincare_dirichlet

end PseudoRiemannian
