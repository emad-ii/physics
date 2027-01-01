# The cascade

What follows from being able to make [a consistent inference](https://github.com/emad-ii/tfp)?

[`Challenge.lean`](Challenge.lean) gives the definitions, six intermediate questions and one final question using only Mathlib. [`Solution.lean`](Solution.lean) proves all seven statements. The two files compile separately. The solution imports the definitions from [`Formulation.lean`](Formulation.lean).

## One law

`Physics.oneLaw` gives one law shared by every inference system that has a consistent context entailing a sentence. For a system with no such witness the set of physical models is empty. The unique law specifies families of geometries and scalar covariances. Individual geometries and masses can vary.

The first step needs just one witness to realize every finite Boolean pattern. Each later step compares realizations of the record it receives.

| Step | Question | Lean |
| --- | --- | --- |
| 1 | Which words are attainable? | [Patterns](Physics/Inference/Patterns.lean) |
| 2 | Which pairing and reflection reproduce the scores? | [Records](Physics/Inference/Records.lean) · [Signed flips](Derivations/ScoreComparison.lean) |
| 3 | Which dimension gives a common vacuum verdict? | [Two probes](Derivations/VacuumComparison.lean) |
| 4 | Which local geometries pass? | [Uniform responses](Derivations/FourDimensions.lean) |
| 5 | Which scalar operators pass? | [Radial repetitions](Derivations/RadialComparison.lean) · [Covariances](Derivations/ScalarRecovery.lean) |
| 6 | What do the ordered planes measure? | [Occupation reflections](Derivations/OccupationComparison.lean) · [Displacements](Derivations/PlaneComparison.lean) |

## What the comparisons determine

A permitted reading is [exact](Derivations/Comparison.lean) if it distinguishes two inputs precisely when every permitted reading distinguishes them. Within the respective families this picks out anticommuting signed flips, an informative vacuum comparison in four dimensions, and scalar spectra of the form $b(n(n+3)+s)$ with $b,s>0$.

[`Physics.Comparison.step_iff`](Derivations/ComparisonCascade.lean) compares the two formulations at every step for every trial. `models_iff` relates a physical model to a unique complete run restricted to positive scales.

The equivalence depends on which readings compete. For example, [restricting scalar competitors to bounded spectra](Derivations/FiniteReturns.lean) makes every competitor exact. [Adding a multiple of the identity](Derivations/ScalarBlind.lean) can leave all reflected measurements unchanged while failing the scalar test.

## Verify

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake run checkChallenge
lake run cacheDeps
lake run verify
```

The first command checks the shared definitions, theorem statements, comparator configuration and imports. Verification compares the compiled theorem types, checks the [public statements](Checks.lean) and [replays the proofs](Replay.lean) in an empty Lean kernel environment. The seven `sorry` placeholders belong only to the standalone challenge. The proof environment permits `propext`, `Quot.sound` and `Classical.choice`.

Cogito, ergo physics.
