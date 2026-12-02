# lean-geometry-pde

[![Lean](https://github.com/richardsondx/lean-geometry-pde/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-geometry-pde/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)
[![Mathlib review](https://img.shields.io/badge/Mathlib_review-not_submitted-lightgrey)](https://github.com/richardsondx/lean-geometry-pde/blob/main/docs/CHECKLIST.md)

Geometry and PDE tools for Mathlib. Pseudo-Riemannian metrics and curvature for any signature, Sobolev spaces on manifolds, and energy estimates for the wave equation. For the Einstein equations, wave equations, and Yang-Mills.

## Part of Physics in Lean

This project is part of [Physics in Lean](https://github.com/richardsondx/physics-in-lean). Physics in Lean builds the Lean libraries that physics needs. Lean checks every definition in the program.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: manifolds, analysis, and algebra. This project builds on that base. |
| **THIS PROJECT** |
| The floor. The other projects build on it. |
| **ADJACENT** · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → |
| Physlib is the community physics library in Lean. CSLib is the community computer science library in Lean. This project is separate from both. |

## Status

Built in part. 46 of 48 checklist items done, 1 Dec 2026.

- Phase 0 audit: DONE, 26 Nov 2026. 33 present, 9 absent, 1 satellite.
- Signature lock: DONE, 26 Nov 2026. (p, q) = (pluses, minuses), Lorentzian (3, 1), Riemannian (n, 0).
- Phase 1 planning: DONE (v03), 27 Nov 2026, pushed 28 Nov 2026.
- Phase 1 build: GAP (v01). Modules compile, sphere test DONE in spherical form. Close-out running.
- Phase 2 Einstein: DONE narrow (v01), 28 Nov 2026, pushed, CI green. API job and divergence-free running.
- Phase 3 Sobolev first slice: DONE (v02), 28 Nov 2026, pushed, CI green. Carrier design DONE (v03). Weighted spaces DONE (1 Dec 2026). Embeddings, Poincare, trace DONE (1 Dec 2026). Bridge proof DONE (1 Dec 2026).
- Phase 4 Kerr: Ric = 0 proved on a regular chart, poles and ring singularity handled, files pushed, 30 Nov 2026. Horizons located, proved 25 Nov 2026.
- Phase 5 stability scaffolding: running.
- Checklist: [docs/CHECKLIST.md](docs/CHECKLIST.md), 46 of 48 done, 1 Dec 2026.
- Full table: [docs/CHECKLIST-TABLE.md](docs/CHECKLIST-TABLE.md), all 48 items, 46 done, 2 remaining.

| Phase | Done | Remaining |
| --- | --- | --- |
| Phase 0: audit and architecture | 3 of 4 | RFCs approved by a Mathlib maintainer |
| Phase 1: Lorentzian metric, Levi-Civita, Ricci | 15 of 16 | Mathlib merge |
| Phase 2: Einstein equations and Ricci flat | 5 of 5 | Einstein tensor divergence-free from Bianchi |
| Phase 3: Sobolev, energy estimates, PDE tools | 11 of 11 | None |
| Phase 4: Kerr metric and horizons | 4 of 4 | None |
| Phase 5: decay and stability scaffolding | 5 of 5 | Stability statement, gap file |
| Repo and proof of work | 3 of 3 | None |

## What Lean has checked

- [SphereTestSpherical.lean](lean-phase1/PseudoRiemannian/SphereTestSpherical.lean) checks the unit 2-sphere in spherical coordinates. Scalar curvature equals 2 at theta = pi/4. It uses one chart. It uses coordinate components only.
- [Showcase.lean](lean-phase1/PseudoRiemannian/Showcase.lean) checks the 2D metric with signature (1, 1). Its matrix is `[[-1, 0], [0, 1]]` with determinant -1. A Python script checks the same numbers with exact arithmetic.

## What this project covers

### Why this exists

Mathlib is the largest library of checked mathematics in Lean. Every proof in it passes the Lean kernel. A proof in Mathlib hides no gap.

Our audit checked 43 pieces of Mathlib by name. 33 exist. 9 are absent. 1 lives in a side project. The absent ones are the reason this repo exists.

Mathlib has Riemannian geometry. Every direction measures positive there. It has no Lorentzian geometry. One direction measures negative in Lorentzian geometry. That is the geometry of spacetime. It has no Lorentzian metric. It has no indefinite Levi-Civita connection. It has no Ricci operator for indefinite metrics. It has Sobolev spaces only in one narrow form, on flat space. It has no Sobolev spaces on domains or manifolds. It has no embeddings, no trace theorem, and no weighted spaces. It has no energy estimates for the wave equation. The pull request for the Levi-Civita connection sits open and unmerged.

So general relativity has no home in the largest formal math library. This repo builds that home.

A proof checked by Lean hides no gap. The Kerr stability proof spans hundreds of pages across many papers. Infrastructure compounds. Once this layer exists, every later project starts from it.

The tree also holds [lean-phase1/PseudoRiemannian/Wightman.lean](lean-phase1/PseudoRiemannian/Wightman.lean) and [lean-phase1/PseudoRiemannian/OsterwalderSchrader.lean](lean-phase1/PseudoRiemannian/OsterwalderSchrader.lean).

### How it works, in one picture

```mermaid
flowchart LR
    A[Audit: what Mathlib has] --> B[Architecture: 10 modules]
    B --> C[Downstream example that fails today]
    C --> D[Build the missing API]
    D --> E[Lean check: exit 0, no sorry]
    E --> F[State the Einstein equations]
```

Start from a failing example. If a step does not unblock a failing example, it does not count.

### What a failing example looks like

A researcher wants a Levi-Civita connection on a spacetime. Today, Lean says no:

```lean
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

#check @CovariantDerivative
-- error: unknown identifier 'CovariantDerivative'
```

That is the bottleneck for Phase 1. The fix is a covariant derivative API, then a Levi-Civita connection, then curvature, then Ricci. Each step passes a Lean check. Each step must make a failing example pass.

See all four failing examples in [docs/DownstreamExamples.md](docs/DownstreamExamples.md).

### Try it: the 2D showcase

The smallest working example in this repo. On two dimensions, the form below is a metric with signature (1, 1):

`-v 0 * w 0 + v 1 * w 1`

Its matrix is `[[-1, 0], [0, 1]]` with determinant -1. Lean checks it. A Python script checks the same numbers with exact arithmetic.

- Lean: [lean-phase1/PseudoRiemannian/Showcase.lean](lean-phase1/PseudoRiemannian/Showcase.lean)
- Python check: [lean-phase1/check_showcase.py](lean-phase1/check_showcase.py)

Run the Lean check with `lake build` inside `lean-phase1/`. Run the Python check with `python3 check_showcase.py`. Both must pass. This proves the interface works on a small case. It proves nothing about curved space, the Einstein equations, or Kerr.

### See it: the sphere in 3D

The first curved case the tool proves. The unit 2-sphere in spherical coordinates, metric `g = diag(1, sin²θ)`. Lean checks three facts. The Koszul symbols equal the standard spherical symbols. Ricci equals the metric wherever `sinθ ≠ 0`. The scalar curvature is 2 at `θ = π/4`.

![Unit 2-sphere in spherical coordinates, with the theta = pi/4 circle highlighted](docs/showcase/sphere-hero.png?v=2)

The red circle is `θ = π/4`. There, `Γᶿ_φφ = −1/2` and `Γᵠ_θφ = 1`. The `ΓΓ` products are genuinely nonzero there. That is what makes this test discriminating. Delete the `ΓΓ` sum from the Riemann components and the build fails. Then `Rᶿ_φθφ` reads `0 = 1/2`.

![Flat Minkowski plane next to the curved 2-sphere](docs/showcase/flat-vs-curved.png?v=2)

Same pipeline, two answers. The flat plane gives `R = 0, Ric = 0, scalar = 0`. The sphere gives `Ric = g, scalar = 2`.

- Rotating video (5 seconds): [docs/showcase/sphere-rotate.mp4](docs/showcase/sphere-rotate.mp4)
- Interactive 3D, drag to rotate, with the tool pipeline: [docs/showcase-3d.html](docs/showcase-3d.html) (open it in a browser)
- The Lean file: [lean-phase1/PseudoRiemannian/SphereTestSpherical.lean](lean-phase1/PseudoRiemannian/SphereTestSpherical.lean)
- Progress per phase, with the same numbers: [docs/scoreboard.html](docs/scoreboard.html)

The tool itself is the pipeline. `Metric.lean` states what a metric is. `LeviCivita.lean` builds the connection and the curvature definitions. `SphereTestSpherical.lean` proves the sphere case. GitHub Actions rebuilds the whole project on every push. It fails on any `sorry`. The badge at the top of this page is that check, live.

This is one chart of one surface, coordinate components only. It proves nothing about general manifolds, the Einstein equations, or Kerr.

### How the signature is counted

The metric carries no signature. The signature is computed from the metric itself: p counts the plus directions, q counts the minus directions, written (p, q).

- Lorentzian: (3, 1)
- Riemannian: (n, 0)

In 4D spacetime, with one time direction and three space directions:

```
g(v, v) < 0   timelike
g(v, v) = 0   null
g(v, v) > 0   spacelike
```

### The 10 modules

```mermaid
flowchart TD
    Metric[PseudoRiemannian.Metric] --> Musical[Musical]
    Metric --> RiemannianInterop[RiemannianInterop]
    Metric --> LeviCivita[LeviCivita]
    LeviCivita --> Curvature[Curvature]
    Curvature --> RicciEinstein[RicciEinstein]
    Metric --> TensorContraction[TensorContraction]
    Metric --> SobolevLocal[Analysis.Sobolev.LocalDomain]
    SobolevLocal --> SobolevSection[Geometry.Manifold.SobolevSection]
    SobolevSection --> GeometricBase[Analysis.PDE.GeometricBase]
    LeviCivita --> GeometricBase
```

Full module list, with imports, exports, and forbids, in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

### Plan

- Phase 0: audit and architecture, 2 to 4 weeks
- Phase 1: Lorentzian metric, Levi-Civita, Ricci, 6 to 18 person-months
- Phase 2: Einstein equations and Ricci flat, 3 to 9 person-months
- Phase 3: Sobolev, energy estimates, PDE tools, 12 to 36 person-months
- Phase 4: Kerr metric and horizons in Lean, 6 to 18 person-months
- Phase 5: decay and stability scaffolding only, 24 to 60 person-months, no proof claimed

Total Phases 0 to 4: about 2.5 to 7 person-years.

## What this project does not claim

This repo does not prove Kerr stability. It does not prove the Yang-Mills mass gap. It builds the floor those proofs would stand on.

This is infrastructure. The theorems are known. We are making the computer check them. Mainstream mathematicians do not use Lean yet. This matters to the formalization community first. Mathlib review is slow. The full plan is years of work.

## How to build and check it

This project uses Lean 4 with Mathlib v4.36.0.

Build the whole project:

```bash
cd lean-phase1
lake build
```

Check one file:

```bash
lake env lean <FILE-PATH>
```

Every file must pass with exit 0. Every file must have no sorry. Every file may use only three axioms: propext, Classical.choice, and Quot.sound.

Lean decides. Every Lean file must compile, exit 0, no sorry, no admit. Every claim names a file, a line, and a source. A checker re-opens each one.

Read first:

- Read the plan: [PLAN.md](PLAN.md).
- Read the architecture: [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).
- Read the decisions:
  - [docs/BaselineDecision.md](docs/BaselineDecision.md) moves the baseline to Mathlib v4.36.0.
  - [docs/SobolevRoutes.md](docs/SobolevRoutes.md) compares the weak derivative route with the Bessel potential route.
  - [docs/InteropExample.md](docs/InteropExample.md) shows how the (n, 0) case converts to Mathlib's Riemannian API.
- Check the reviews: Astra's hostile review is in [handover/astra-review-phase1-planning.md](handover/astra-review-phase1-planning.md). The Gemini review prompt is in [handover/neon-review-prompt.md](handover/neon-review-prompt.md).

Run the audit file to check what Mathlib already has:

```bash
lake env lean Audit/MathlibInventory.lean
```

It prints 33 `#check` results for names that exist. It prints 10 commented out lines for names that do not. The 10 commented lines cover 9 absent names and 1 name in a side project. Exit 0, no sorry.

## The rules

- Every item needs Lean exit 0, no sorry, and only three axioms: propext, Classical.choice, Quot.sound.
- A definition with no theorem is a definition. We label a theorem about algebra as algebra.
- We claim no proof unless Lean checks it. Each gap file lists every hypothesis with no Lean proof. For each one, it names the paper and theorem that prove it in mathematics. If no paper proves it, the file says `open`.
- AI tools draft the Lean code. Lean checks every claim. An independent judge pass checks each claim against the files. A human approves each push.

## How it relates to the other projects

This project is the floor. The satellites build on it. [lean-kerr-wave-decay](https://github.com/richardsondx/lean-kerr-wave-decay) states linear wave decay on Kerr and Schwarzschild. It imports the floor metric files. The hub index is [physics-in-lean](https://github.com/richardsondx/physics-in-lean).

## Prior work

Mathlib has manifolds and positive definite geometry. It has no Lorentzian layer. This project adds that layer. The audit file lists every name checked: [Audit/MathlibInventory.lean](Audit/MathlibInventory.lean). Full detail sits in [Audit/inventory.md](Audit/inventory.md).

## References

Full detail sits in [PLAN.md](PLAN.md) and [Audit/inventory.md](Audit/inventory.md).

## Citing the project

To cite this library, use:

```bibtex
@misc{lean-geometry-pde,
  author = {Dackam, Richardson and the Physics in Lean community},
  title = {lean-geometry-pde: Geometry and PDE Tools for Mathlib},
  year = {2026},
  publisher = {GitHub},
  journal = {GitHub repository},
  howpublished = {\url{https://github.com/richardsondx/lean-geometry-pde}},
}
```

Cite the hub for the program as a whole. Cite this repo for this library only.

## Author

Richardson Dackam, independent researcher, Toronto, Canada.
LinkedIn: https://linkedin.com/in/richardsondx
X: https://x.com/RichardsonDx

## License

MIT license.
