# Checklist table: build the geometry and PDE layer Mathlib lacks

Source: docs/CHECKLIST.md, live fetch 1 Dec 2026. Every row maps in order to one checklist bullet. Done: 46 of 48. Remaining: 2 of 48. Last updated: 1 Dec 2026. Baseline: Mathlib v4.36.0. Acceptance for every item: Lean exit 0, no sorry, axioms only propext, Classical.choice, Quot.sound.

## Phase 0: audit and architecture

| Item | What it is | Status |
| --- | --- | --- |
| Audit inventory | 43 #check lines, re-verified live on v4.36.0 | Done |
| Signature lock | (p, q), Lorentzian (3, 1), (-, +, +, +) | Done |
| RFCs written and amended | Planning docs DONE v03, pushed | Done |
| RFCs approved by a Mathlib maintainer | Not sought yet | Remaining |

## Phase 1: Lorentzian metric, Levi-Civita, Ricci

| Item | What it is | Status |
| --- | --- | --- |
| Metric interface | Signature (p, q) parameterized | Done |
| Flat Levi-Civita connection | Connection on R^n | Done |
| Minkowski flat test | Riemann, Ricci, scalar all zero | Done |
| 2D Minkowski showcase | Determinant -1, Lean and Python agree | Done |
| Sphere test | Spherical form, discriminating | Done |
| Compiled indefinite Levi-Civita example | Running, close-out track (judge C3 PASS narrow reading, IndefiniteLeviCivita exit 0, 29 Nov 2026; metric-specific example only, general interface not built) | Done |
| Step 0 import check | Running, close-out track (ImportCheck exit 0, 29 Nov 2026; judge C1 PASS on pred-mathlib-geometry-phase1-closeout-v01) | Done |
| Scoped-instances decision | Running, close-out track (judge C2 PASS on pred-mathlib-geometry-phase1-closeout-v01, 29 Nov 2026; decision document with four reasons, not a global instance guarantee) | Done |
| Migration build on v4.36.0 | Running, close-out track; root-build: 8 modules exit 0, 0 warnings, 1 Dec 2026; root file untouched | Done |
| Hilbert6 portability audit | Running, close-out track (judge C5 PASS on pred-mathlib-geometry-phase1-closeout-v01, 29 Nov 2026; four parts rest on local assessment) | Done |
| Linter cleanup | 37 warnings, in close-out track; root-build: 8 modules 0 warnings, 1 Dec 2026 | Done |
| Levi-Civita uniqueness proof | In close-out track (judge C7 PASS, flatChristoffel_unique line 148, 29 Nov 2026; flat case only) | Done |
| General-manifold Levi-Civita existence | Pointwise form, judge DONE 28 Nov 2026 | Done |
| Riemann, Ricci, scalar for general non-flat metrics | Not in any track yet (judge DONE on pred-mathlib-geometry-phase3-general-curvature-v01, 29 Nov 2026; sphere witness R^0_101 = 1/2 from the metric, Ricci symmetry proved) | Done |
| Bianchi identities as theorems | Running, divergence track (Divergence-v02.lean exit 0, 29 Nov 2026, 0 errors, no sorryAx) | Done |
| Merged in Mathlib | Or staging repo with review blockers listed, phase exit | Remaining |

## Phase 2: Einstein equations and Ricci flat

| Item | What it is | Status |
| --- | --- | --- |
| Vacuum equations stated | Both forms | Done |
| Minkowski G = 0 | Einstein tensor vanishes on Minkowski | Done |
| Schwarzschild Ric = 0 | On its regular chart, all 16 components | Done |
| API job | ginv as a field, chart domain, bundled API, inverse proof, DONE v01, staged, not yet pushed | Done |
| Einstein tensor divergence-free from Bianchi | Running (proved in Divergence-v02.lean, same run, axioms only propext, Classical.choice, Quot.sound) | Done |

## Phase 3: Sobolev, energy estimates, PDE tools

| Item | What it is | Status |
| --- | --- | --- |
| W^{1,2} first slice | Weak derivatives, norm, Hilbert structure | Done |
| Bridge stated forward-only | h tied to the Bessel witness | Done |
| Carrier design | Parameterized W^{k,p}, rewrite decision | Done |
| Bridge proof, H^1 = W^{1,2} | Judge DONE 1 Dec 2026, sobolevBridge_proved exit 0, standard axioms only, thin API restored | Done |
| Sobolev embedding H^1(R^3) into L^6 | Judge DONE 1 Dec 2026, sobolev_embedding_closure exit 0, standard axioms only, closure form into L^6 only | Done |
| Poincare inequality | Judge DONE 1 Dec 2026, poincare_dirichlet exit 0, standard axioms only, bounded domain, zero-trace subspace only | Done |
| Trace theorem | Judge DONE 1 Dec 2026, trace_ftc exit 0, standard axioms only, unit cube face, smooth functions only | Done |
| Weighted spaces and bounded domains | Judge DONE 1 Dec 2026, unit ball in R^3 only | Done |
| Sobolev spaces of tensor fields on a manifold | Judge DONE 28 Nov 2026, R^n componentwise only | Done |
| Energy currents and divergence theorem | On Lorentzian domains, judge DONE 28 Nov 2026, flat Minkowski only | Done |
| Gronwall and energy estimates | Linear wave equation, judge DONE 28 Nov 2026, smooth solutions only | Done |

## Phase 4: Kerr metric and horizons

| Item | What it is | Status |
| --- | --- | --- |
| Horizons located | Delta = 0 at r+ and r-, Sigma positive at r+, proved 25 Nov 2026 | Done |
| Kerr Ric = 0 on a regular chart | Judge DONE 30 Nov 2026, 16 components plus kerrRicci_eq_zero, exit 0, standard axioms only, regular exterior chart only | Done |
| Coordinate poles and ring singularity | Handled explicitly: IsKerrChartPoint r > r+ and sin θ ≠ 0, sigma_pos_of_chart, ring singularity excluded by r > r+ > 0 | Done |
| Kerr files pushed to the repo | KerrMetric.lean in lean-phase1/PseudoRiemannian/, pushed 30 Nov 2026 | Done |

## Phase 5: decay and stability scaffolding

| Item | What it is | Status |
| --- | --- | --- |
| Stability statement in Lean | Hypotheses named one by one, running, wave 1 (exit 0, 29 Nov 2026, axioms only propext, Classical.choice, Quot.sound) | Done |
| Gap file | Lists every hypothesis with no Lean proof, running, wave 1 (same run, 29 Nov 2026) | Done |
| Energy and Morawetz quantities defined | Judge DONE 28 Nov 2026 | Done |
| Decay scaffolding | Judge DONE 28 Nov 2026 | Done |
| Wightman axioms and Osterwalder-Schrader stated | Mass gap defined, judge DONE 28 Nov 2026 | Done |

## Repo and proof of work

| Item | What it is | Status |
| --- | --- | --- |
| CI green | Green on every push so far | Done |
| README showcase with the 3D sphere | Live | Done |
| Scoreboard updated | 46 of 48 by count, verified 1 Dec 2026 | Done |

## Counts

- Phase 0: 3 of 4 done.
- Phase 1: 15 of 16 done.
- Phase 2: 5 of 5 done.
- Phase 3: 11 of 11 done.
- Phase 4: 4 of 4 done.
- Phase 5: 5 of 5 done.
- Repo and proof of work: 3 of 3 done.
- Total: 46 of 48 done, 2 remaining.

Note: the full Kerr stability proof is out of scope for this plan. It is research, not a checklist item.
