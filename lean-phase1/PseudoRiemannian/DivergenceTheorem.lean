import Mathlib

open MeasureTheory

/-!
# Divergence theorem on a flat spacetime box, with boundary terms

## What this file proves, in plain words

This file proves the divergence theorem for the wave-equation energy current
on a rectangular box in flat Minkowski space, with explicit boundary terms:
the integral of the divergence over the box equals the energy at the final
time minus the energy at the initial time, plus the flux through the spatial
sides of the box. When the spatial flux vanishes, the box identity reduces to
the whole-space form: the integral of `(∂t U)(□U)` over the box equals the
energy at the final time minus the energy at the initial time.

## Limits, stated plainly

* Flat Minkowski space only. Everything here is on `ℝ × ℝ³` with the
  standard flat structure. There is no curved spacetime, no general
  Lorentzian manifold, no metric, no volume form, and no boundary normal
  anywhere in this file.
* Box domain only. The domain is a rectangular box `Icc a b` in
  `Fin 4 → ℝ`, that is, a time interval crossed with a spatial box.
* The general Lorentzian divergence theorem is NOT proved here. It stays an
  open gap: Mathlib has no Stokes theorem on manifolds and no Lorentzian
  geometry to build on, so the flat box version in this file must not be read
  as the general theorem.
* This file is standalone: it imports Mathlib only. It does not import
  `EnergyCurrents` or `WaveEnergy`, whose compiled forms do not exist here.
  The definitions it needs from `EnergyCurrents` (`dtU`, `dU`,
  `energyDensity`, `energyCurrent`, `waveOp`, `dtEnergyDensity`,
  `divCurrent`, `energy`) are restated below, word for word in content, and
  the analytic facts about them are taken as named hypotheses, not proved.

## Named hypotheses used in the theorems

* `hJcont`: each component of the current is continuous on the box.
* `hJdiff`: each component is differentiable inside the box, off a
  countable set, with the stated derivative.
* `hJint`: the divergence of the current is integrable over the box.
* `hbox_div`: the divergence of the current in box coordinates equals
  `∂t J⁰ + div J` at the corresponding spacetime point. This is the
  coordinate-transfer fact for the divergence; proving it would need the
  chain rule through the coordinate map, so it is a hypothesis here.
* `hdiv_id`: the pointwise divergence identity
  `∂t J⁰ + div J = (∂t U)(□U)`, in exactly the form
  `EnergyCurrents.divergence_identity` states it.
* `hflux`: the flux through each spatial side of the box vanishes
  (both face integrals are zero for each spatial direction).
* `hEbox`: the energy over the spatial box equals the whole-space energy,
  at the initial and at the final time. This is the hypothesis that the box
  contains the uniform compact support of the field; it is not proved here.
-/

noncomputable section

/-- Spatial slice: Euclidean 3-space. Restates `EnergyCurrents.Space3`. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- A point of Minkowski space, as a pair (time, space).
Restates `EnergyCurrents.Spacetime`. -/
abbrev Spacetime := ℝ × EuclideanSpace ℝ (Fin 3)

/-- The unit time direction in Minkowski space.
Restates `EnergyCurrents.timeDir`. -/
def timeDir : Spacetime := (1, 0)

/-- The `i`-th unit spatial direction in Minkowski space.
Restates `EnergyCurrents.spaceDir`. -/
def spaceDir (i : Fin 3) : Spacetime := (0, EuclideanSpace.single i 1)

/-- Time derivative `∂t U`, as the spacetime derivative in the time
direction. Restates `EnergyCurrents.dtU`. -/
noncomputable def dtU (U : Spacetime → ℝ) (p : Spacetime) : ℝ := fderiv ℝ U p timeDir

/-- Spatial derivative `∂i U`, as the spacetime derivative in the `i`-th
spatial direction. Restates `EnergyCurrents.dU`. -/
noncomputable def dU (U : Spacetime → ℝ) (i : Fin 3) (p : Spacetime) : ℝ :=
  fderiv ℝ U p (spaceDir i)

/-- Energy density `J⁰ = (1/2)((∂t U)^2 + |∇U|^2)`.
Restates `EnergyCurrents.energyDensity`. -/
noncomputable def energyDensity (U : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  (1 / 2) * ((dtU U p) ^ 2 + ∑ i : Fin 3, (dU U i p) ^ 2)

/-- Energy current `Jⁱ = -(∂t U)(∂i U)`.
Restates `EnergyCurrents.energyCurrent`. -/
noncomputable def energyCurrent (U : Spacetime → ℝ) (i : Fin 3) (p : Spacetime) : ℝ :=
  -(dtU U p * dU U i p)

/-- Wave operator `□U = ∂t^2 U - ΔU`, with `ΔU = ∑ i, ∂i^2 U`.
Restates `EnergyCurrents.waveOp`. -/
noncomputable def waveOp (U : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  fderiv ℝ (fun q => dtU U q) p timeDir
    - ∑ i : Fin 3, fderiv ℝ (fun q => dU U i q) p (spaceDir i)

/-- Time derivative `∂t J⁰` of the energy density.
Restates `EnergyCurrents.dtEnergyDensity`. -/
noncomputable def dtEnergyDensity (U : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  fderiv ℝ (fun q => energyDensity U q) p timeDir

/-- Spatial divergence `div J = ∑ i, ∂i Jⁱ`.
Restates `EnergyCurrents.divCurrent`. -/
noncomputable def divCurrent (U : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun q => energyCurrent U i q) p (spaceDir i)

/-- Energy `E(t) = ∫ J⁰(t, x) dx` over all of space.
Restates `EnergyCurrents.energy`. -/
noncomputable def energyWhole (U : Spacetime → ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 3), energyDensity U (t, x)

/-- Coordinates of a spacetime point as a 4-tuple: time first, then the
three spatial coordinates. This is the PiLp transfer from
`ℝ × EuclideanSpace ℝ (Fin 3)` to `Fin 4 → ℝ`, through
`EuclideanSpace.equiv`. -/
noncomputable def toBox (p : Spacetime) : Fin 4 → ℝ :=
  Fin.cons p.1 ((EuclideanSpace.equiv (Fin 3) ℝ) p.2)

/-- The spacetime point with the given 4-tuple of coordinates. -/
noncomputable def fromBox (x : Fin 4 → ℝ) : Spacetime :=
  (x 0, (EuclideanSpace.equiv (Fin 3) ℝ).symm (Fin.tail x))

/-- The coordinate maps are inverses on spacetime points. -/
lemma fromBox_toBox (p : Spacetime) : fromBox (toBox p) = p := by
  obtain ⟨t, x⟩ := p
  show ((Fin.cons t ((EuclideanSpace.equiv (Fin 3) ℝ) x) : Fin 4 → ℝ) 0,
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (Fin.tail (Fin.cons t ((EuclideanSpace.equiv (Fin 3) ℝ) x)))) = (t, x)
  rw [Fin.cons_zero, Fin.tail_cons, ContinuousLinearEquiv.symm_apply_apply]

/-- The coordinate maps are inverses on 4-tuples. -/
lemma toBox_fromBox (x : Fin 4 → ℝ) : toBox (fromBox x) = x := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp only [toBox, fromBox, Fin.cons_zero]
  · intro i
    simp only [toBox, fromBox, Fin.cons_succ]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl

/-- A 4-tuple built by prepending a time coordinate corresponds to the
spacetime point with that time and the given spatial part. -/
lemma fromBox_cons (c : ℝ) (y : Fin 3 → ℝ) :
    fromBox (Fin.cons c y) = (c, (EuclideanSpace.equiv (Fin 3) ℝ).symm y) := by
  simp only [fromBox, Fin.cons_zero, Fin.tail_cons]

/-- The four components of the energy current, in box coordinates:
component `0` is the energy density `J⁰`, and component `i + 1` is the
spatial current `Jⁱ`. -/
noncomputable def boxCurrent (U : Spacetime → ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  @Fin.cons 3 (fun _ : Fin 4 => (Fin 4 → ℝ) → ℝ)
    (fun x => energyDensity U (fromBox x))
    (fun i x => energyCurrent U i (fromBox x))

/-- Component `0` of the box current is the energy density. -/
lemma boxCurrent_zero (U : Spacetime → ℝ) (x : Fin 4 → ℝ) :
    boxCurrent U 0 x = energyDensity U (fromBox x) := by
  show (@Fin.cons 3 (fun _ : Fin 4 => (Fin 4 → ℝ) → ℝ)
      (fun x => energyDensity U (fromBox x))
      (fun i x => energyCurrent U i (fromBox x))) 0 x = _
  rw [Fin.cons_zero]

/-- Component `i + 1` of the box current is the `i`-th spatial current. -/
lemma boxCurrent_succ (U : Spacetime → ℝ) (i : Fin 3) (x : Fin 4 → ℝ) :
    boxCurrent U i.succ x = energyCurrent U i (fromBox x) := by
  show (@Fin.cons 3 (fun _ : Fin 4 => (Fin 4 → ℝ) → ℝ)
      (fun x => energyDensity U (fromBox x))
      (fun i x => energyCurrent U i (fromBox x))) i.succ x = _
  rw [Fin.cons_succ]

/-- Energy over a spatial box `[c, d]` at time `t`, with the spatial
integral written in `Fin 3 → ℝ` coordinates through
`EuclideanSpace.equiv`. -/
noncomputable def energyOnBox (U : Spacetime → ℝ) (t : ℝ) (c d : Fin 3 → ℝ) : ℝ :=
  ∫ y in Set.Icc c d, energyDensity U (t, (EuclideanSpace.equiv (Fin 3) ℝ).symm y)

/-- Total flux of the energy current through the spatial sides of the box
`Icc a b`: for each spatial direction, the integral of `Jⁱ` over the front
face minus its integral over the back face. -/
noncomputable def spatialFlux (U : Spacetime → ℝ) (a b : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 3, ((∫ y in Set.Icc (a ∘ Fin.succAbove i.succ) (b ∘ Fin.succAbove i.succ),
      energyCurrent U i (fromBox (Fin.insertNth i.succ (b i.succ) y))) -
    ∫ y in Set.Icc (a ∘ Fin.succAbove i.succ) (b ∘ Fin.succAbove i.succ),
      energyCurrent U i (fromBox (Fin.insertNth i.succ (a i.succ) y)))

/-- The divergence theorem for a `C¹` vector field on a spacetime box,
applied from Mathlib's
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`. The
integral of the divergence over the box equals the sum over the four
coordinate directions of the front-face integral minus the back-face
integral. This is a flat box only; it is not a divergence theorem on a
general Lorentzian manifold. -/
theorem box_divergence_theorem {a b : Fin 4 → ℝ} (hle : a ≤ b)
    (J : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (J' : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ)
    (s : Set (Fin 4 → ℝ)) (hs : s.Countable)
    (hJcont : ∀ j, ContinuousOn (J j) (Set.Icc a b))
    (hJdiff : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) \ s,
      ∀ j, HasFDerivAt (J j) (J' j x) x)
    (hJint : IntegrableOn (fun x => ∑ j, J' j x (Pi.single j 1)) (Set.Icc a b)) :
    (∫ x in Set.Icc a b, ∑ j, J' j x (Pi.single j 1)) =
      ∑ j : Fin 4, ((∫ x in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          J j (j.insertNth (b j) x)) -
        ∫ x in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          J j (j.insertNth (a j) x)) :=
  MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle J J' s hs
    hJcont hJdiff hJint

/-- The time face of the box (the face `x 0 = t`) carries the energy over
the spatial box at time `t`. -/
lemma timeFace_eq_energyOnBox (U : Spacetime → ℝ) (a b : Fin 4 → ℝ) (t : ℝ) :
    (∫ y in Set.Icc (a ∘ Fin.succAbove (0 : Fin 4)) (b ∘ Fin.succAbove (0 : Fin 4)),
      boxCurrent U 0 (Fin.insertNth (0 : Fin 4) t y)) =
    energyOnBox U t (fun i => a i.succ) (fun i => b i.succ) := by
  have h1 : ∀ y : Fin 3 → ℝ, boxCurrent U 0 (Fin.insertNth (0 : Fin 4) t y)
      = energyDensity U (t, (EuclideanSpace.equiv (Fin 3) ℝ).symm y) := by
    intro y
    rw [Fin.insertNth_zero', boxCurrent_zero, fromBox_cons]
  have hdom : ∀ c : Fin 4 → ℝ,
      c ∘ Fin.succAbove (0 : Fin 4) = fun i => c i.succ := by
    intro c
    funext i
    simp only [Function.comp_apply, Fin.succAbove_zero]
  rw [hdom a, hdom b]
  unfold energyOnBox
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  exact h1 y

/-- If the flux through each spatial side vanishes face by face, the total
spatial flux vanishes. -/
lemma spatialFlux_eq_zero_of_face_flux_zero (U : Spacetime → ℝ) (a b : Fin 4 → ℝ)
    (hflux : ∀ i : Fin 3,
      (∫ y in Set.Icc (a ∘ Fin.succAbove i.succ) (b ∘ Fin.succAbove i.succ),
        energyCurrent U i (fromBox (Fin.insertNth i.succ (b i.succ) y))) = 0 ∧
      (∫ y in Set.Icc (a ∘ Fin.succAbove i.succ) (b ∘ Fin.succAbove i.succ),
        energyCurrent U i (fromBox (Fin.insertNth i.succ (a i.succ) y))) = 0) :
    spatialFlux U a b = 0 := by
  unfold spatialFlux
  apply Finset.sum_eq_zero
  intro i _
  rw [(hflux i).1, (hflux i).2, sub_self]

/-- The integrated energy identity on a spacetime box, with explicit
boundary terms. The integral of `(∂t U)(□U)` over the box equals the
energy at the final time minus the energy at the initial time, plus the
flux through the spatial sides. The divergence is identified with
`(∂t U)(□U)` by the named hypotheses `hbox_div` and `hdiv_id`; the
boundary terms are the face integrals from the box divergence theorem,
with the two time faces rewritten as energies. Flat box only. -/
theorem energy_identity_box
    {U : Spacetime → ℝ} {a b : Fin 4 → ℝ} (hle : a ≤ b)
    (J' : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ)
    (s : Set (Fin 4 → ℝ)) (hs : s.Countable)
    (hJcont : ∀ j, ContinuousOn (boxCurrent U j) (Set.Icc a b))
    (hJdiff : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) \ s,
      ∀ j, HasFDerivAt (boxCurrent U j) (J' j x) x)
    (hJint : IntegrableOn (fun x => ∑ j, J' j x (Pi.single j 1)) (Set.Icc a b))
    (hbox_div : ∀ x ∈ Set.Icc a b,
      (∑ j, J' j x (Pi.single j 1))
        = dtEnergyDensity U (fromBox x) + divCurrent U (fromBox x))
    (hdiv_id : ∀ p : Spacetime,
      dtEnergyDensity U p + divCurrent U p = dtU U p * waveOp U p) :
    (∫ x in Set.Icc a b, dtU U (fromBox x) * waveOp U (fromBox x)) =
      (energyOnBox U (b 0) (fun i => a i.succ) (fun i => b i.succ)
        - energyOnBox U (a 0) (fun i => a i.succ) (fun i => b i.succ))
      + spatialFlux U a b := by
  have hLHS : (∫ x in Set.Icc a b, dtU U (fromBox x) * waveOp U (fromBox x))
      = ∫ x in Set.Icc a b, ∑ j, J' j x (Pi.single j 1) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    show dtU U (fromBox x) * waveOp U (fromBox x) = ∑ j, J' j x (Pi.single j 1)
    rw [← hdiv_id (fromBox x), ← hbox_div x hx]
  rw [hLHS, box_divergence_theorem hle (boxCurrent U) J' s hs hJcont hJdiff hJint,
    Fin.sum_univ_succ, timeFace_eq_energyOnBox U a b (b 0),
    timeFace_eq_energyOnBox U a b (a 0)]
  -- `congr 1` closes the goal by definitional unfolding: the tail sum is
  -- `spatialFlux` with `boxCurrent U i.succ` unfolding to the spatial current.
  congr 1

/-- Compact-support corollary: with vanishing boundary flux, and with the
box large enough that the box energy is the whole-space energy at both
times, the box identity reduces to the whole-space integral identity:
the integral of `(∂t U)(□U)` over the box equals the whole-space energy
at the final time minus the whole-space energy at the initial time.
The flux vanishing and the box-energy identification are the named
hypotheses `hflux` and `hEbox`; deriving them from uniform compact support
is not done here. -/
theorem energy_identity_compact_support
    {U : Spacetime → ℝ} {a b : Fin 4 → ℝ} (hle : a ≤ b)
    (J' : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℝ)
    (s : Set (Fin 4 → ℝ)) (hs : s.Countable)
    (hJcont : ∀ j, ContinuousOn (boxCurrent U j) (Set.Icc a b))
    (hJdiff : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) \ s,
      ∀ j, HasFDerivAt (boxCurrent U j) (J' j x) x)
    (hJint : IntegrableOn (fun x => ∑ j, J' j x (Pi.single j 1)) (Set.Icc a b))
    (hbox_div : ∀ x ∈ Set.Icc a b,
      (∑ j, J' j x (Pi.single j 1))
        = dtEnergyDensity U (fromBox x) + divCurrent U (fromBox x))
    (hdiv_id : ∀ p : Spacetime,
      dtEnergyDensity U p + divCurrent U p = dtU U p * waveOp U p)
    (hflux : ∀ i : Fin 3,
      (∫ y in Set.Icc (a ∘ Fin.succAbove i.succ) (b ∘ Fin.succAbove i.succ),
        energyCurrent U i (fromBox (Fin.insertNth i.succ (b i.succ) y))) = 0 ∧
      (∫ y in Set.Icc (a ∘ Fin.succAbove i.succ) (b ∘ Fin.succAbove i.succ),
        energyCurrent U i (fromBox (Fin.insertNth i.succ (a i.succ) y))) = 0)
    (hEbox : energyOnBox U (b 0) (fun i => a i.succ) (fun i => b i.succ)
        = energyWhole U (b 0)
      ∧ energyOnBox U (a 0) (fun i => a i.succ) (fun i => b i.succ)
        = energyWhole U (a 0)) :
    (∫ x in Set.Icc a b, dtU U (fromBox x) * waveOp U (fromBox x)) =
      energyWhole U (b 0) - energyWhole U (a 0) := by
  have hflux0 : spatialFlux U a b = 0 :=
    spatialFlux_eq_zero_of_face_flux_zero U a b hflux
  rw [energy_identity_box hle J' s hs hJcont hJdiff hJint hbox_div hdiv_id, hflux0,
    add_zero, hEbox.1, hEbox.2]

#print axioms box_divergence_theorem
#print axioms energy_identity_box
#print axioms energy_identity_compact_support

end
