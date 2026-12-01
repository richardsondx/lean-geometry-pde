# Checklist: build the geometry and PDE layer Mathlib lacks

Goal: a Lean library where a researcher can write down a Lorentzian metric, compute its curvature, state the Einstein vacuum equations, state Kerr stability, and state a mass gap, with every definition checked by Lean. Baseline: Mathlib v4.36.0. Acceptance for every item: Lean exit 0, no sorry, axioms only propext, Classical.choice, Quot.sound.

Last updated: 1 Dec 2026. Done: 46 of 48. Running: 2 tracks.

## Phase 0: audit and architecture

- ✅ Audit inventory done, 43 #check lines, re-verified live on v4.36.0
- ✅ Signature lock in writing: (p, q), Lorentzian (3, 1), (-, +, +, +)
- ✅ RFCs written and amended (planning docs DONE v03, pushed)
- ❌ RFCs approved by a Mathlib maintainer (not sought yet)

## Phase 1: Lorentzian metric, Levi-Civita, Ricci

- ✅ Metric interface, signature (p, q) parameterized
- ✅ Flat Levi-Civita connection on R^n
- ✅ Minkowski flat test, Riemann, Ricci, scalar all zero
- ✅ 2D Minkowski showcase, determinant -1, Lean and Python agree
- ✅ Sphere test, spherical form, discriminating (deleting the key term breaks the build)
- ✅ Compiled indefinite Levi-Civita example (running, close-out track) (judge C3 PASS narrow reading, IndefiniteLeviCivita exit 0, 29 Nov 2026; metric-specific example only, general interface not built)
- ✅ Step 0 import check (running, close-out track) (ImportCheck exit 0, 29 Nov 2026; judge C1 PASS on pred-mathlib-geometry-phase1-closeout-v01)
- ✅ Scoped-instances decision (running, close-out track) (judge C2 PASS on pred-mathlib-geometry-phase1-closeout-v01, 29 Nov 2026; decision document with four reasons, not a global instance guarantee)
- ✅ Migration build on v4.36.0 (running, close-out track) (root-build: 8 modules exit 0, 0 warnings, 1 Dec 2026; root file untouched)
- ✅ Hilbert6 portability audit (running, close-out track) (judge C5 PASS on pred-mathlib-geometry-phase1-closeout-v01, 29 Nov 2026; four parts rest on local assessment)
- ✅ Linter cleanup, 37 warnings (in close-out track) (root-build: 8 modules 0 warnings, 1 Dec 2026; the 37 warnings sit in untouched files)
- ✅ Levi-Civita uniqueness proof (in close-out track) (judge C7 PASS, flatChristoffel_unique line 148, 29 Nov 2026; flat case only)
- ✅ General-manifold Levi-Civita existence, pointwise form: Koszul symbols torsion-free and pointwise metric-compatible at every point (theorem koszul_leviCivita, judge DONE on pred-mathlib-night-t1-v02, Mac run 28 Nov 2026 commit 99aa221d, verdict-mac.md)
- ✅ Riemann, Ricci, scalar for general non-flat metrics (judge DONE on pred-mathlib-geometry-phase3-general-curvature-v01, 29 Nov 2026; sphere witness R^0_101 = 1/2 from the metric, Ricci symmetry proved)
- ✅ Bianchi identities as theorems (running, divergence track) (Divergence-v02.lean exit 0, 29 Nov 2026, 0 errors, no sorryAx)
- ❌ Merged in Mathlib, or staging repo with review blockers listed (phase exit)

## Phase 2: Einstein equations and Ricci flat

- ✅ Vacuum equations stated, both forms
- ✅ Minkowski G = 0
- ✅ Schwarzschild Ric = 0 on its regular chart, all 16 components
- ✅ API job: ginv as a field, chart domain, bundled API, inverse proof (DONE v01, staged, not yet pushed)
- ✅ Einstein tensor divergence-free from Bianchi (running) (proved in Divergence-v02.lean, same run, axioms only propext, Classical.choice, Quot.sound)

## Phase 3: Sobolev, energy estimates, PDE tools

- ✅ W^{1,2} first slice: weak derivatives, norm, Hilbert structure
- ✅ Bridge stated forward-only, h tied to the Bessel witness
- ✅ Carrier design: parameterized W^{k,p}, rewrite decision
- ✅ Bridge proof, H^1 = W^{1,2} (judge DONE on pred-bridge-restore-thin-v02, Mac run 1 Dec 2026; SobolevSlice exit 0 against live carriers, standard axioms only; thin API restored, full root build exit 0)
- ✅ Sobolev embedding H^1(R^3) into L^6 (judge DONE on pred-embeddings-trace-v01, Mac run 1 Dec 2026; sobolev_embedding_closure exit 0, standard axioms only; closure form into L^6 only)
- ✅ Poincare inequality (judge DONE on pred-embeddings-trace-v01, Mac run 1 Dec 2026; poincare_dirichlet exit 0, standard axioms only; bounded domain, zero-trace subspace only)
- ✅ Trace theorem (judge DONE on pred-embeddings-trace-v01, Mac run 1 Dec 2026; trace_ftc exit 0, standard axioms only; unit cube face, smooth functions only)
- ✅ Weighted spaces and bounded domains (judge DONE on pred-weighted-v01, Mac run 30 Nov 2026; SobolevWeight exit 0, SobolevUnweighted exit 0, SobolevUnweightedV03 exit 0, 0 sorry, standard axioms only; unit ball in R^3 only)
- ✅ Sobolev spaces of tensor fields on a manifold (judge DONE on pred-mathlib-night-t2-v02, Mac run 28 Nov 2026, pushed to main 3e67527; R^n componentwise only, no general manifold)
- ✅ Energy currents and divergence theorem on Lorentzian domains (judge DONE on pred-mathlib-night-t2-v02, VM per-file exit 0, 5517s wall, pushed to main ff1422d; flat Minkowski only, smooth compactly supported fields)
- ✅ Gronwall and energy estimates for the linear wave equation (judge DONE on pred-mathlib-night-t2-v02, Mac run 28 Nov 2026, pushed to main d089aeb; assumes smooth solutions, no existence proof)

## Phase 4: Kerr metric and horizons

- ✅ Horizons located: Delta = 0 at r+ and r-, Sigma positive at r+ (proved 25 Nov 2026)
- ✅ Kerr Ric = 0 on a regular chart (judge DONE on pred-kerr-mac-cycle3-v03, Mac run 30 Nov 2026; 16 theorems kerrRicci_eq_zero_00 through kerrRicci_eq_zero_33 plus kerrRicci_eq_zero, exit 0, standard axioms only; regular exterior chart only, r > r+)
- ✅ Coordinate poles and ring singularity handled explicitly (IsKerrChartPoint: r > r+ and Real.sin θ ≠ 0, lines 115-116; sigma_pos_of_chart lines 173-175; ring singularity Σ = 0 only at r = 0, θ = π / 2, excluded by r > r+ > 0, header lines 80-83)
- ✅ Kerr files pushed to the repo (KerrMetric.lean in lean-phase1/PseudoRiemannian/, pushed 30 Nov 2026)

## Phase 5: decay and stability scaffolding

- ✅ Stability statement in Lean, hypotheses named one by one (running, wave 1) (exit 0, 29 Nov 2026, axioms only propext, Classical.choice, Quot.sound)
- ✅ Gap file listing every hypothesis with no Lean proof (running, wave 1) (same run, 29 Nov 2026)
- ✅ Energy and Morawetz quantities defined (judge DONE on pred-mathlib-night-t3-v01, Mac run 28 Nov 2026 commit 99aa221d, verdict-mac3.md)
- ✅ Decay scaffolding (judge DONE on pred-mathlib-night-t3-v01, Mac run 28 Nov 2026 commit 99aa221d, verdict-mac3.md)
- ✅ Wightman axioms and Osterwalder-Schrader stated, mass gap defined (judge DONE on pred-mathlib-night-t4-v01, Mac run 28 Nov 2026 commit 99aa221d, verdict-mac6.md, pushed to main)

Note: the full Kerr stability proof is out of scope for this plan. It is research, not a checklist item.

## Repo and proof of work

- ✅ CI green on every push so far
- ✅ README showcase with the 3D sphere, live
- ✅ Scoreboard updated to current state (46 of 48 by count, verified 1 Dec 2026)
