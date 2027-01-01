First day of 2027,\
In any system, the [equations in `Challenge.lean`](Challenge.lean#L605-L619) have a solution exactly when you can make [a consistent inference](https://github.com/emad-ii/tfp). Every such system gives the same [unique law of physics](Solution.lean#L60-L64). [`Cascade.lean`](Cascade.lean#L37-L49) proves this through [six steps](Derivations/ComparisonCascade.lean#L59-L65). With the [assembly equations](Physics/Cascade/Equations.lean#L1201-L1209) fixed, [all six are necessary](Scope.lean#L133-L136) to preserve the solutions across systems.

The [consequences](Derivations.lean#L138-L147) include [four dimensions under one vacuum comparison](Derivations/OneVacuum.lean#L271-L273), [Einstein’s local vacuum equations](Solution.lean#L31-L42), [Lorentz transformations between frames with the same metric](Derivations/ObserverMetric.lean#L19-L22), [Maxwell’s equations for currents from traceless eight-mode matrices](Derivations.lean#L92-L95), [Heisenberg evolution of finite-mode observables](Physics/Cascade/Consequences.lean#L145-L147) and [thermal equilibrium from fluctuations](Derivations/ThermalReconstruction.lean#L277-L289).

The determinant-one unitary symmetries of [five-mode thermal correlations](Derivations/ThermalGauge.lean#L14) form the [Standard Model gauge group](Derivations/ThermalGauge.lean#L291-L304), S(U(3) × U(2)). The [traceless invariant matrices with integer eigenvalues](Derivations/ThermalCenter.lean#L317-L322) are exactly the integer multiples of [hypercharge](Derivations/ThermalGauge.lean#L121-L131). The [finite coupling equations](Physics/Cascade/Occupation.lean#L418-L423) give [three families of sixteen occupation patterns](Physics/Cascade/Occupation.lean#L659-L667). The [vacuum temperature in free fall](Physics/Cascade/FreeFall.lean#L428-L435) is H/(2π) for H > 0.

Pure Lean, no new axioms. Old friends include [Newton’s slow-motion limit](Limits.lean#L338-L344), [Schwarzschild–de Sitter in a static region](Derivations/Gravity.lean#L132-L140), [the Schrödinger limit](Limits.lean#L978-L984), [free Dirac evolution](Derivations/Dirac.lean#L188-L193) and [the vacuum Friedmann equations](Derivations/Gravity.lean#L80-L84).

To check it, run `lake run cacheDeps` and then `lake run verify`. The seven `sorry`s in `Challenge.lean` are deliberate blanks. [`Solution.lean`](Solution.lean) fills all seven.

Cogito, ergo physics.
