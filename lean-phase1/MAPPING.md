# Mapping: where each file would land in Mathlib

Every path below is a proposal. The design ruling (BLOCKERS.md
item 1) settles the placements, and reviewers may move any file.
Written 1 Dec 2026.

## Geometry: pseudo-Riemannian metric and curvature

| Staging file | Proposed Mathlib path |
| --- | --- |
| `PseudoRiemannian/Metric.lean` | `Mathlib/Geometry/Manifold/VectorBundle/PseudoRiemannianMetric.lean` |
| `PseudoRiemannian/LeviCivita.lean` | `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/CurvatureComponents.lean` |
| `PseudoRiemannian/GeneralLeviCivita.lean` | `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/GeneralMetric.lean` |
| `PseudoRiemannian/GeneralCurvature.lean` | `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/GeneralCurvature.lean` |
| `PseudoRiemannian/Einstein.lean` | `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/EinsteinTensor.lean` |
| `PseudoRiemannian/KerrMetric.lean` | Split first (BLOCKERS.md item 7). Proposed home after the split: `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Kerr.lean`, or it stays in a satellite repo. |

## Sobolev spaces and PDE estimates

| Staging file | Proposed Mathlib path |
| --- | --- |
| `PseudoRiemannian/MultiIndex.lean` | `Mathlib/Analysis/Calculus/MultiIndex.lean` (placement open) |
| `PseudoRiemannian/WeakDeriv.lean` | `Mathlib/Analysis/Distribution/WeakDerivative.lean` |
| `PseudoRiemannian/SobolevSpace.lean` | `Mathlib/Analysis/Distribution/SobolevSpace.lean` |
| `PseudoRiemannian/SobolevHilbert.lean` | `Mathlib/Analysis/Distribution/SobolevHilbert.lean` |
| `PseudoRiemannian/SobolevSlice.lean` | `Mathlib/Analysis/Distribution/SobolevBridge.lean` (the H^1 = W^{1,2} bridge) |
| `PseudoRiemannian/SobolevEmbeddings.lean` | Split first (BLOCKERS.md item 7), then `Mathlib/Analysis/Distribution/SobolevEmbeddings.lean` |
| `PseudoRiemannian/SobolevTrace.lean` | `Mathlib/Analysis/Distribution/SobolevTrace.lean` |
| `PseudoRiemannian/SobolevUnweighted.lean` | `Mathlib/Analysis/Distribution/SobolevUnweighted.lean` |
| `PseudoRiemannian/SobolevUnweightedV03.lean` | Merges into `SobolevUnweighted.lean` (BLOCKERS.md item 10); no separate Mathlib file |
| `PseudoRiemannian/SobolevWeight.lean` | `Mathlib/Analysis/Distribution/SobolevWeight.lean` |
| `PseudoRiemannian/TensorSobolev.lean` | `Mathlib/Analysis/Distribution/TensorSobolev.lean` (manifold step, last) |
| `PseudoRiemannian/EnergyCurrents.lean` | `Mathlib/Analysis/PDE/EnergyCurrents.lean` (new folder, placement open) |
| `PseudoRiemannian/WaveEnergy.lean` | `Mathlib/Analysis/PDE/WaveEnergy.lean` (new folder, placement open) |
| `PseudoRiemannian/Morawetz.lean` | `Mathlib/Analysis/PDE/Morawetz.lean` (new folder, placement open) |
| `PseudoRiemannian/DecayScaffolding.lean` | `Mathlib/Analysis/PDE/DecayScaffolding.lean` (new folder, placement open) |

## Field theory statements

| Staging file | Proposed Mathlib path |
| --- | --- |
| `PseudoRiemannian/Wightman.lean` | No current Mathlib home. New area; placement waits on the design ruling. |
| `PseudoRiemannian/OsterwalderSchrader.lean` | No current Mathlib home. New area; placement waits on the design ruling. |

## Evidence only: no Mathlib landing

| Staging file | Why it stays out of PRs |
| --- | --- |
| `PseudoRiemannian/MinkowskiTest.lean` | Test file. Evidence that the flat case computes. |
| `PseudoRiemannian/SphereTest.lean` | Test file. Evidence that the sphere case computes. |
| `PseudoRiemannian/SphereTestSpherical.lean` | Test file. Spherical-coordinate evidence. |
| `PseudoRiemannian/Showcase.lean` | Showcase file. Demonstrates the library end to end. |

## Root file

`PseudoRiemannian.lean` is the library root in this repo. In
Mathlib, `lake exe mk_all` generates the import lines in
`Mathlib.lean`; no root file moves across.
