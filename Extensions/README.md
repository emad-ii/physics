# Inference and measurement in the cascade

Fix a nonzero scale $H$, a positive inverse temperature $\beta$ and any
six modes satisfying `Meter.Pairing`. These choices can be made before
specifying an inference system $S$. Write $R(S)$ for the set of complete
two-register response tables obtained from its original solutions.
`MeasurementBridge.DetectorClass.implements_iff` proves

$$
\underbrace{\exists g,\ell,\ S.\mathrm{consistent}(g)\land S.\mathrm{valid}(g,\ell)}_{S.\mathrm{MU}}
\quad\Longleftrightarrow\quad R(S)=\{K\},
$$

where, for first bit $x$, drive strength $\theta$, free delay $t$ and second bit $z$,

$$
K(x,\theta,t,z)=
\begin{cases}
(1+\cos\theta)/2 & z=x,\\
(1-\cos\theta)/2 & z\ne x.
\end{cases}
$$

## Why this characterizes the class

1. `readings` takes the state and flow from a single solution of `Physics.geometric`.
   It evaluates the two register writes, intervening drive and delay for every
   setting. Its definition contains neither the cosine law nor a test for `MU`.
2. `eachSolution` identifies the profile of any such solution. `Meter.twoRegisters`
   reduces the joint effect to a scalar times the prepared first-record effect.
   `Meter.bothPos` proves the denominator is positive for either bit.
   Dividing gives $K$ in every solution.
3. The branch's domain theorem gives an original solution exactly when
   $S.\mathrm{MU}$ and $H\ne 0$. Thus `readings_iff` gives the singleton above
   in this case and the empty set otherwise. The continuation at zero supplies
   no original solution.
4. `Meter.inferences` warrants a claim about the next bit when it holds on
   every continuation of positive weight. At $0$ the bit repeats, at $\pi$ it
   flips, and at $\pi/2$ both answers remain possible. Repetition witnesses
   `MU` for the detector itself. `Meter.returns` recovers the same cascade run.

`DetectorClass.class_eq` identifies the entire `MU` class with the systems
having the same public models as one fixed detector. `oneRun` places the unique
run before the quantifier over systems. `atJudgment` gives the response-table
criterion for an individual judgment by restricting the original validity
relation to that judgment.

Here implementation means that the recovered dynamics realize the specified
protocol. The preparation and pulses define the experiment. Equality of
models allows different source vocabularies and validity relations.

## When a law comes from the source

[SourceCheck.lean](SourceCheck.lean) compares the full cascade with the
equations that remain after dropping the words condition. `erased` proves
that any other source, even one with different sentences and contexts,
satisfies exactly the same reduced equations for a given table and law.

The score condition requires every three-bit word to appear in the table.
The source must be able to realize those words for a full run to exist.
For a reduced solution, `sourceTest` proves that checking their attainability
at any one scale is equivalent to the existence of a full run of the original
source with the same law. By `oneTriple`, the all-true triple alone suffices.
It witnesses one valid judgment in a consistent context.

`restore` supplies the source's own words at every scale and preserves the
other five entries and the law. The shorter words can change. By `noRun`,
a source without a consistent inference has no full run for any law.

## Checking the proofs

From the repository root, run

```sh
bash Extensions/check.sh
```

The script builds the two imports and checks each file with warnings treated
as errors. The files print axiom dependencies for the central results.
These checks are separate from the core `lake run verify` replay.

- [CascadeBridge.lean](CascadeBridge.lean) derives the score form, studies
  the bracket deformation $k=-H^2$ and distinguishes the flat continuation
  from the domain of the original equations.
- [ObservationBridge.lean](ObservationBridge.lean) treats observations as
  restrictions of inference and explains which distinctions survive in
  indexed queries.
- [MeasurementBridge.lean](MeasurementBridge.lean) constructs the detector,
  computes the weights and proves the class results above.
