# The cascade

Every inference system in which a consistent context entails a sentence has the same [unique law](Solution.lean#L60-L64). Without such a witness, its set of physical models is empty.

[The challenge](Challenge.lean) defines physical models in Lean using only Mathlib. [The solution](Solution.lean) proves all seven statements. [The cascade](Cascade.lean#L44-L56) gives a second proof of `oneLaw` through six steps. Both proofs compile independently.

One [consistent inference](https://github.com/emad-ii/tfp) realizes every finite Boolean pattern. Scores on these patterns fix the pairing and reflection. A [single comparison across dimensions](Derivations/OneVacuum.lean#L271-L276) selects four dimensions. The remaining steps recover the vacuum equation $R_{μν}=3H^2g_{μν}$, classify the scalar covariances and fix the displacement commutator coefficient $-H^2$.

The [two formulations agree at every step](Derivations/ComparisonCascade.lean#L59-L78) for every trial. [Each physical model](Cascade.lean#L19-L27) comes from a unique complete run by restricting its output to positive scales.

## Consequences

[The same run](Derivations.lean#L128-L137) gives [free Dirac evolution](Derivations/Dirac.lean#L188-L193), a [3+2 gauge decomposition and charge spectrum](Physics/Cascade/Gauge.lean#L632-L642), and [thermal equilibrium](Derivations/ThermalReconstruction.lean#L277-L306). The [finite coupling comparison](Physics/Cascade/Occupation.lean#L659-L664) selects three families of sixteen occupation patterns.

Under the corresponding curvature conditions the vacuum equation gives the [Friedmann equations](Derivations/Gravity.lean#L80-L86) and the [Schwarzschild–de Sitter form](Derivations/Gravity.lean#L132-L140).

## Verify

With [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake run cacheDeps
lake build
lake run verify
```

The default build covers the solution and cascade. Full verification checks all seven statements, confirms both proofs have the same type and [replays the entire development](Replay.lean) in an empty Lean kernel environment. The seven `sorry` placeholders belong to the standalone challenge.

## Limits and scope

[Newtonian motion](Limits.lean#L338-L344) and [Schrödinger evolution](Limits.lean#L978-L984) arise in the corresponding slow limits. The law specifies families of geometries and scalar covariances. Individual geometries and masses can vary.

With assembly fixed, [a unique complete run](Scope.lean#L17-L32) exists exactly when all six steps are retained and a consistent inference exists. Steps 2–6 alone fix the output while leaving [128 possible word tables per scale](Derivations/Entries.lean#L274-L276). [Step 1](Scope.lean#L60-L79) ties the run to the inference system.

The stepwise equivalence holds for the stated comparison classes. [Restricting the scalar comparison to bounded spectra](Derivations/FiniteReturns.lean#L118), for example, makes every bounded candidate exact.
