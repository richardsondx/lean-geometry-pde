# Axiom check

State as of 2 Dec 2026 (stage 2 fix run).

## Source library state

- The source repo (richardsondx/lean-geometry-pde) sets one
  acceptance bar for every checklist item: Lean exit 0, no sorry,
  axioms only `propext`, `Classical.choice`, and `Quot.sound`.
  Its checklist stands at 46 of 48 under that bar
  (docs/CHECKLIST.md in the source repo).
- The bridge file, `PseudoRiemannian/SobolevSlice.lean` in its
  restored form, passed an independent axiom probe on 1 Dec 2026:
  every probe line listed only the three standard axioms, with no
  `sorryAx`. The same run compiled the full root build at exit 0
  against the live carrier files.

## Staged tree state

- CI runs `test/AxiomCheck.lean` on every push: it prints the axioms
  of the three headline theorems (`minkowski_leviCivita`,
  `sobolevBridge_proved`, `KerrMetric.kerrRicci_eq_zero`), and the
  workflow fails the job if the output names any axiom outside
  `propext`, `Classical.choice`, and `Quot.sound`.
- Comprehensive check, run locally on 2 Dec 2026 against the staged
  tree as fixed by the stage 2 fix run: `test/AxiomCheckAll.lean`
  carries one `#print axioms` line for every declaration in the
  library (1,137 names, generated from the compiled environment).
  Output: 1,137 lines, no `sorryAx`, and every declaration's axiom
  list is inside the three standard axioms. The headline check
  prints exactly `[propext, Classical.choice, Quot.sound]` for each
  of its three theorems.
- The full library build for this tree state completed at exit 0
  (6,624 jobs) with no `sorry` in the library sources.
