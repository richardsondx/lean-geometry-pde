/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/

import PseudoRiemannian.BundleMetric
import PseudoRiemannian.DecayScaffolding
import PseudoRiemannian.Einstein
import PseudoRiemannian.EnergyCurrents
import PseudoRiemannian.GeneralCurvature
import PseudoRiemannian.GeneralLeviCivita
import PseudoRiemannian.KerrMetric
import PseudoRiemannian.KerrMetricChristoffel
import PseudoRiemannian.KerrMetricDeriv
import PseudoRiemannian.KerrMetricRicci
import PseudoRiemannian.KerrMetricRicciFinal
import PseudoRiemannian.LeviCivita
import PseudoRiemannian.Metric
import PseudoRiemannian.MinkowskiTest
import PseudoRiemannian.Morawetz
import PseudoRiemannian.MultiIndex
import PseudoRiemannian.OsterwalderSchrader
import PseudoRiemannian.Showcase
import PseudoRiemannian.SobolevEmbeddings
import PseudoRiemannian.SobolevEmbeddingClosure
import PseudoRiemannian.SobolevHilbert
import PseudoRiemannian.SobolevSlice
import PseudoRiemannian.WeakDerivAlgebra
import PseudoRiemannian.WeakDerivConst
import PseudoRiemannian.LaplaceBeltramiFlat
import PseudoRiemannian.SobolevSpace
import PseudoRiemannian.SobolevTrace
import PseudoRiemannian.SobolevUnweighted
import PseudoRiemannian.SobolevWeight
import PseudoRiemannian.SphereTest
import PseudoRiemannian.SphereTestSpherical
import PseudoRiemannian.TensorSobolev
import PseudoRiemannian.WaveEnergy
import PseudoRiemannian.WeakDeriv
import PseudoRiemannian.Wightman

/-!
# Pseudo-Riemannian geometry and Sobolev spaces

Library root; it imports every library file. The metric interface
(`PseudoRiemannian.Metric`), the Levi-Civita connection and curvature in
coordinates (`PseudoRiemannian.LeviCivita`,
`PseudoRiemannian.GeneralLeviCivita`, `PseudoRiemannian.GeneralCurvature`),
the Einstein tensor (`PseudoRiemannian.Einstein`), the Kerr metric
(`PseudoRiemannian.KerrMetric` and its derivative, Christoffel, and Ricci
parts), and the Sobolev carrier with its embeddings, trace, and bridge to
Mathlib's Bessel potential spaces (`PseudoRiemannian.SobolevSpace`,
`PseudoRiemannian.SobolevSlice`).
-/
