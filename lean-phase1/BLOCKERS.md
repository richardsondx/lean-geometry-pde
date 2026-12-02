# Review blockers

Every open blocker between this staging repo and a Mathlib merge.
Each blocker names its owner and its current state.
First written 1 Dec 2026, from the staging plan draft, refreshed
against the reviewer-ease checklist the same day. Project blockers
updated by the stage 2 fix run, 2 Dec 2026.

## Ruling blockers: a Mathlib maintainer or trusted reviewer decides

1. Design ruling not yet given.
   Owner: Mathlib maintainers. State: not sought.
   The Zulip draft is prepared. Richardson posts it in his own
   words; Mathlib bans LLM-written posts. The ruling covers the
   four open decisions below (items 2 to 5).
2. Migration shape for the Riemannian API.
   Owner: unassigned, waits on the design ruling. State: open.
   Is `Bundle.ContMDiffRiemannianMetric` replaced by the (n, 0)
   case of the general structure, or kept and wrapped?
   The staging tree now carries the evidence-based shape as a
   working candidate: `Bundle.GeneralMetric` in
   `PseudoRiemannian/BundleMetric.lean`, with conversions from
   `Bundle.RiemannianMetric` and
   `Bundle.ContMDiffRiemannianMetric`, and a constant-family
   `Bundle.RiemannianMetric` construction for a metric that is the
   identity on a basis. The ruling still decides for Mathlib.
3. Signature encoding, data versus predicate.
   Owner: design ruling. State: open.
   The code carries signature (p, q) as data. The alternative is a
   `HasSignature` predicate on a signature-free structure.
   The staging tree now implements the predicate form:
   `PseudoRiemannianMetric` carries no signature data, `sigPos` and
   `sigNeg` are derived from the form through Mathlib's `sigPos` and
   `sigNeg`, and `HasSignature` is a Prop predicate. The ruling
   still decides for Mathlib.
4. Curvature naming.
   Owner: design ruling. State: open.
   The code uses `riemannComponents`, `ricciComponents`, and
   `scalarCurvature`. The RFC naming list now says so; the earlier
   proposals `riemannCurvature` and `ricciTensor` are not names in
   the code.
5. Sobolev build order.
   Owner: design ruling. State: open.
   The work built weak derivatives first, under the swap the RFC
   itself allows. The RFC text now records the swap. A ruling
   confirms the order or sends it back to Bessel first.

## Project blockers: this project owns the fix

6. Musical isomorphisms missing from the code.
   Owner: this project. State: closed by the stage 2 fix run,
   2 Dec 2026.
   `PseudoRiemannianMetric.flatEquiv` and
   `PseudoRiemannianMetric.sharp` are built in
   `PseudoRiemannian/Metric.lean` on Mathlib's
   `LinearMap.BilinForm.toDual`, with the inverse and evaluation
   lemmas proved. The full build verifies them.
7. File splits not done.
   Owner: this project. State: closed by the stage 2 fix run,
   2 Dec 2026.
   `KerrMetric.lean` is split in dependency order into
   `KerrMetric.lean`, `KerrMetricDeriv.lean`,
   `KerrMetricChristoffel.lean`, `KerrMetricRicci.lean`, and
   `KerrMetricRicciFinal.lean` (declaration names unchanged).
   `SobolevEmbeddings.lean` is split into `SobolevEmbeddings.lean`
   and `SobolevEmbeddingClosure.lean`. `EnergyCurrents.lean` was
   left whole (979 lines as staged, 924 after the header pass),
   at the edge of the guide's rule of thumb.
8. Header pass not done.
   Owner: this project. State: closed by the stage 2 fix run,
   2 Dec 2026, with one recorded exception.
   Every library file now carries the standard copyright and
   authors header and a `/-!` module docstring after its imports.
   Exception: the `module` token is not uniform. The files that
   carried it keep it; the plain files were not flipped, because
   the module system's visibility rules change what cross-file
   references resolve, and flipping them is a separate migration.
   One mismatch is the owner's decision: the repo `LICENSE` file
   is MIT while the file headers say Apache 2.0. The headers keep
   the majority form already in the tree; the `LICENSE` file was
   not changed.
9. Docstring metadata not stripped.
   Owner: this project. State: closed by the stage 2 fix run,
   2 Dec 2026.
   Run names, baseline labels, restore notes, and internal phase
   and novelty language are stripped from the module docstrings;
   the statement lists are kept.
10. Version-suffixed file not merged.
    Owner: this project. State: closed by the stage 2 fix run,
    2 Dec 2026.
    `SobolevUnweightedV03.lean` is merged into
    `SobolevUnweighted.lean` and deleted; its seven unique
    declarations moved, and the duplicate `Wkp` and `Hk`
    definitions are resolved.
11. Linter counts not yet measured on the staged tree.
    Owner: this project. State: measured by the stage 2 fix run,
    2 Dec 2026; partly fixed, rest open.
    The Mathlib standard linter set is on in the lakefile and runs
    on every build; the staged tree builds with 0 errors. Warning
    counts on the final tree: 4,999 warnings, down from 5,035
    measured before the fix run. Fixed in this run: all 33
    deprecation warnings and all 16 missing maxHeartbeats
    explanation comments. What remains is concentrated in the
    Kerr component proofs: 3,382 unused simp arguments, 639 lines
    over 100 characters, and tactic-style warnings (`<;>` chains,
    unused `all_goals`). Those fixes touch verified proof bodies
    one site at a time and are staged as follow-up work; a PR
    still needs them gone.
12. Rename pass for curvature names.
    Owner: this project. State: waiting on the ruling (item 4).
    If the ruling picks other names, one rename pass lands before
    PR set 3.
13. Axiom check output for the staged tree not yet produced.
    Owner: this project. State: closed by the stage 2 fix run,
    2 Dec 2026.
    `AxiomCheck.lean` moved to `test/AxiomCheck.lean`, and the CI
    axiom step now fails on any axiom outside `propext`,
    `Classical.choice`, and `Quot.sound`. The comprehensive check
    `test/AxiomCheckAll.lean` (1,137 declarations) ran clean
    locally: no `sorryAx`, no non-standard axioms. Output and
    method are recorded in AXIOM-CHECK.md.
14. Import coverage of the root file.
    Owner: this project. State: closed by the stage 2 fix run,
    2 Dec 2026.
    `PseudoRiemannian.lean` imports all 32 library modules by name
    in alphabetical order, in `mk_all` shape.

## Notes

- Test and showcase files (`MinkowskiTest.lean`, `SphereTest.lean`,
  `SphereTestSpherical.lean`, `Showcase.lean`) stay in this repo as
  evidence. They do not enter Mathlib PRs.
- Route A (merge) waits on item 1. This staging repo is Route B:
  it closes checklist item 48 of the source repo with the blockers
  listed, and it does not block Route A.
