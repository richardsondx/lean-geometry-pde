/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/

import PseudoRiemannian

/-!
# Axiom check for the headline theorems

CI runs this file on every push. The workflow fails the job if the
output names any axiom outside `propext`, `Classical.choice`, and
`Quot.sound` (in particular `sorryAx`). The comprehensive check over
every declaration in the library is `test/AxiomCheckAll.lean`; its
latest output is recorded in `AXIOM-CHECK.md`.
-/

#print axioms minkowski_leviCivita
#print axioms sobolevBridge_proved
#print axioms KerrMetric.kerrRicci_eq_zero
