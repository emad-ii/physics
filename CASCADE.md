# The cascade

**[One consistent inference entails one law.](Derivations.lean#L253-L260)** Six steps, and the equations that assemble them into a law, are [stated in Lean with Mathlib](Determination.lean#L523-L537). When a system has a consistent inference, [exactly one table and law](Determination.lean#L628-L630) satisfy them. Otherwise none do. [The same law](Solution.lean#L14-L18) holds for every system with a consistent inference.

For Lean’s own logic, [“True, therefore True”](#a-consistent-inference-in-lean) supplies the inference. [`Physics.fromTrue`](Derivations.lean#L262-L265) gives the unique solution and all the consequences in `Derived`.

[Results by subject](#results-by-subject) · [Entailment](#entailment) · [The law itself](#the-law-itself) · [The six corollaries](#the-six-corollaries) · [Measurements](#measurements-and-reconstruction) · [Further consequences](#further-consequences) · [Proof modules](Derivations/README.md) · [Verification](#verification)

![The steps from a consistent inference to the common law, with seven subjects the proofs cover](docs/figures/cascade.png)

The [full map with Lean names](docs/figures/law-of-physics.png) shows where each subject comes from and how the same curvature scale enters the equations. The [Cauchy equation evaluated at the scale itself](Determination.lean#L846-L853) requires $H\ne0$. The [law over all real scales](Determination.lean#L862-L865) also covers $H=0$.

## Results by subject

| Topic | Results |
| --- | --- |
| Spacetime and general relativity | [Four dimensions](Physics/Cascade/Consequences.lean#L87-L90), also with [one rule for every dimension](Derivations/OneVacuum.lean#L305-L309), [local solutions of Einstein’s vacuum equations](Physics/Cascade/Consequences.lean#L96-L99) with $\Lambda=3H^2$, [the light cone](Physics/Cascade/EightGeometry.lean#L327-L335) and [the temperature of the de Sitter vacuum](Determination.lean#L771-L774) $T=H/(2\pi)$ for $H>0$ |
| Curvature and waves | [Changes of observer](docs/Observers.md), [twenty measurements of curvature](docs/Curvature.md#twenty-measurements), [vacuum evolution](docs/Curvature.md#vacuum-evolution) and [two polarizations on the light cone](docs/Curvature.md#the-light-cone-and-the-two-polarizations) |
| Electromagnetism | [Maxwell’s equations on the unit three-sphere](Determination.lean#L775-L778) in spin form, [charge conservation](Determination.lean#L779-L782) and [field reconstruction](Determination.lean#L800-L813) |
| Quantum mechanics | [Weyl’s equation](Physics/Cascade/Consequences.lean#L224-L231), [Heisenberg’s equation of motion](Physics/Cascade/Consequences.lean#L268-L272), [the exclusion principle](Physics/Cascade/Consequences.lean#L308-L310), [Fermi–Dirac](Physics/Cascade/Consequences.lean#L327-L329) and [Bose–Einstein](Physics/Cascade/Consequences.lean#L260-L263) statistics |
| Thermodynamics | [The zeroth law for thermal contact](Physics/Cascade/Consequences.lean#L347-L352), [the first law for finite Gibbs tables](Physics/Cascade/Consequences.lean#L288-L295), [the second law in terms of free energy](Physics/Cascade/Consequences.lean#L336-L341) and [the impossibility of reaching absolute zero through finitely many positive-temperature contacts](Physics/Cascade/Consequences.lean#L360-L362) |
| Standard Model | [The block form](Physics/Cascade/Gauge.lean#L642-L652) of the gauge group $S(\mathrm U(3)\times\mathrm U(2))$, [quark and lepton charges](Physics/Cascade/Gauge.lean#L650-L652), [weak mixing trace ratio](Physics/Cascade/Gauge.lean#L627-L636) $3/8$, [three families](Physics/Cascade/Consequences.lean#L180-L184) of occupation patterns and [cancellation of the linear and cubic charge traces](Determination.lean#L755-L758) |
| Motion and limits | [Newton](Limits.lean#L372), [Poisson](Limits.lean#L398), [Schrödinger](Limits.lean#L1050) and [the Lorentz force](Limits.lean#L728) |
| Further equations | [Dirac](Derivations.lean#L181-L187), [Friedmann in vacuum](Derivations.lean#L209-L215) and the [Kottler solution](Derivations/Gravity.lean#L148-L158) for static spherical curvature, Schwarzschild at $H=0$ and Schwarzschild–de Sitter at $H\ne 0$ |

The law has [entries](#the-law-itself) for the geometries, correlations, planes, evolution and thermal states. Some of the statements above are theorems in their own right and hold without reference to the law. They include those on [the gauge group](Physics/Cascade/Consequences.lean#L147-L150), [families](Physics/Cascade/Consequences.lean#L180-L184), [exclusion](Physics/Cascade/Consequences.lean#L308-L310), [the zeroth law](Physics/Cascade/Consequences.lean#L347-L351), [the first law](Physics/Cascade/Consequences.lean#L288-L295) and [Maxwell’s equations](Determination.lean#L775-L778). The gauge statement uses [five modes](Physics/Cascade/Affine.lean#L977-L978) of the Weyl operator that [the law’s planes generate](Physics/Cascade/Consequences.lean#L224-L226). The families are [occupation patterns on eight slots](Physics/Cascade/Occupation.lean#L691-L696). [Exactly one embedding](Determination.lean#L695-L698) sends these slots to the eight Weyl modes, and under it [the fermion vacuum is the empty pattern](Determination.lean#L699-L701).

## Entailment

The theorem quantifies over **every inference system**. It applies wherever a consistent inference can be made, including in our universe. That the law describes what we measure here is [a proposal](Musings.md#from-mathematics-to-physics).

An [inference system](Physics/Inference/Context.lean#L13-L29) $S$ has contexts and sentences. Two arbitrary predicates, `consistent` and `valid`, specify which contexts are consistent and which sentences each context entails. No rule is assumed to connect the two. A **consistent inference** pairs a consistent context with a sentence it entails. Write $\mathrm{MU}(S)$ when $S$ has at least one such pair.

### A consistent inference in Lean

In Lean, take propositions as both contexts and sentences. Consistency of `p` means `¬(p → False)`, and `p` entails `q` when `p → q`. Lean proves “True, therefore True” by the identity function, with zero axioms. Here $\mathrm{MU}$ says exactly that `True` does not entail `False`. It comes before all of Lean’s axioms, and the proofs below use none of them. If Lean could also prove `True → False`, it would prove every statement.

```lean
import Determination

def logic : Foundation.Root.Consequence Prop Prop := ⟨fun p => ¬(p → False), fun p q => p → q⟩
theorem premise : logic.MU := ⟨(True, True), fun h => h trivial, id⟩
theorem same : logic.MU ↔ ¬(True → False) :=
  ⟨fun _ h => h trivial, fun h => ⟨(True, True), h, id⟩⟩
#print axioms premise -- 'premise' does not depend on any axioms
#print axioms same -- 'same' does not depend on any axioms
```

For [propositions under implication](Derivations/Corollaries.lean#L324-L331), the solution is exactly the determined table and law. With the same context `True`, the conclusion can be any theorem, including [`Physics.Result`](Determination.lean#L657-L665) itself.

```lean
example : logic.CI (True, Physics.Result.{0,0}) :=
  ⟨fun h => h trivial, fun _ => Physics.determination.{0,0}⟩
```

### Existence entails uniqueness

Given a consistent inference, [six steps](Determination.lean#L526-L532) determine [six entries](docs/figures/law-of-physics.png) at each real scale $h$. The [dependency table](#the-six-corollaries) links each entry to its derivation.

1. The set of all attainable yes/no patterns.
2. The pairing and reflection that fit their scores at each width from three onwards.
3. The dimension $D$ with a unique vacuum set regardless of how the empty and full sets are counted, together with the pair on $D+1$ labels.
4. All local fields solving an allowed vacuum equation.
5. All nontrivial reflection-positive scalar field correlations in the specified class.
6. The coefficient and ordered planes that fit every sample.

Exactly one value satisfies each step once [the entries it uses have their determined values](Determination.lean#L29-L38). In steps 1, 4 and 5 the value is a whole set, and the corollary says which set. With the assembly equations, the six entries [determine one law](Determination.lean#L56-L58).

Let $X(h)$ be a proposed table at scale $h$ and $\mathcal L$ a proposed law over all real scales. The [six steps](Determination.lean#L523-L532) relate the entries of $X(h)$. The [assembly equations](Physics/Cascade/Equations.lean#L1238-L1249) read the Weyl generator from the ordered planes and relate its evolution, fermion vacuum and thermal states. They bring in two-component spinors, a [fermionic field algebra](Physics/Quantum/Field.lean#L135-L140) and the [KMS condition](Physics/Thermal/Boundary.lean#L422-L424). A table and law that satisfy the six steps and these equations are a solution, [`Physics.Entailment.run`](Determination.lean#L534-L537).

For every $S$, $X$ and $\mathcal L$, [`Entailment.Facts.complete`](Determination.lean#L628-L630) gives

$$
\mathrm{Solution}_S(X,\mathcal L)
\iff \mathrm{MU}(S)\land (X,\mathcal L)=(X_{\ast},\mathcal L_{\ast}).
$$

A consistent inference makes $(X_{\ast},\mathcal L_{\ast})$ a solution. Conversely, any solution supplies a consistent inference and equals that same pair.

| Lean statement | Meaning |
| --- | --- |
| [`Physics.equationsFromInference`](Derivations.lean#L253-L260) | A system admits a consistent inference if and only if it has a unique solution whose law satisfies `Derived`. |
| [`Physics.fromTrue`](Derivations.lean#L262-L265) | For propositions under implication, `True → True` supplies the consistent inference. |
| [Axiom check](#verification) | The verifier allows `propext`, `Classical.choice` and `Quot.sound`. |

Given `m : S.MU`, the Lean proof of joint uniqueness is

```lean
(Physics.determination.entailment S).determined.mp m
```

### One law across inference systems

[`Physics.oneLaw`](Solution.lean#L14-L18) states the common-law theorem at all positive scales. A **configuration** assigns values to the variables at one scale. Write $z\in\mathrm{Laws}(S)$ when, at each positive scale, the [joint relation](Formulation.lean#L815-L820) has a configuration and $z$ has [exactly its configurations](Formulation.lean#L823-L828). The relation covers the six entries, evolution, equilibrium and occupation measurements.

$$
\exists!\,\mathcal L\;\;\forall L,G,S,z,\quad
z\in\mathrm{Laws}(S)\iff
\bigl(\exists g,\ell,\; S.\mathrm{consistent}(g)\land S.\mathrm{valid}(g,\ell)\bigr)
\land z=\mathcal L.
$$

The quantifier for the law precedes those for the sentence type $L$, context type $G$, inference system $S$ and proposed law $z$. Thus $\mathrm{Laws}(S)$ is the same singleton for every system with a consistent inference and is empty for every other system.

A solution exists [exactly when there is a consistent inference](Determination.lean#L634-L636). All such systems share the same first entry because one consistent inference suffices for [every finite pattern of yes/no answers](Derivations/Corollaries.lean#L24-L29). For $i=2,\ldots,6$, [`entry`](Derivations/Corollaries.lean#L174-L176) gives the unique value at step $i$ when steps 1 through $i$ hold.

### Unique completion of partial solutions

For [any system with a consistent inference](Determination.lean#L821-L825), a partial table [extends uniquely](Determination.lean#L39-L43) whenever it includes every prerequisite of its entries and satisfies all the included equations. At any scale, a different table [fails at its first differing entry](Determination.lean#L44-L49). Every other law [with the same kinds of entry](Physics/Cascade/Equations.lean#L823) [disagrees on at least one configuration at some scale](Determination.lean#L71-L74).

For arbitrary first and second entries, steps 3–6 admit [a unique completion](Derivations/Corollaries.lean#L253-L256) if and only if the five-label reflection is the determined one. Step 3 carries forward the pair at five labels. The [last three entries](Derivations/Corollaries.lean#L205-L208) then take their determined values.

### The table requires all six steps

The six steps and the assembly equations describe one structure. For Lean’s own logic it [exists and is unique](Derivations.lean#L262-L265). Now keep some of the six steps and leave out the rest. With the assembly equations fixed, the proof classifies all 64 subsets.

* **The table and law together.** A [unique pair](Derivations/Entries.lean#L155-L158) exists exactly when the subset contains all six steps and the system has a consistent inference. Given such an inference, leaving out any one step [allows an alternative pair](Derivations/Entries.lean#L133-L141) satisfying the other five. Its law differs when the step is one of 2–6 and stays the same when it is step 1.
* **The law alone.** [Exactly two subsets can give a unique law](Derivations/Entries.lean#L220-L226). One is all six, when a consistent inference exists. The other is steps 2–6. Step 1 is the only one that reads the system $S$, so without it the law is the same [whether or not $S$ has a consistent inference](Derivations/Entries.lean#L214-L218). This too is proved in Lean, whose own logic has [a consistent inference](#a-consistent-inference-in-lean). Step 2 still requires [every pattern of length three or more](Derivations/Entries.lean#L165-L184) in the first entry. A system produces those patterns [exactly when it has a consistent inference](Derivations/Entries.lean#L385-L389). Steps 4–6 already [fix the law apart from its pairing matrix](Derivations/Entries.lean#L186-L191).
* **An extra property.** For a predicate $P$ on the same table and law, adding $P$ [preserves the unique solution](Derivations/Entries.lean#L37-L45) exactly when the system has a consistent inference and $P$ holds of the determined pair.

### One law and 128 possible first entries per scale

With steps 2–6 and assembly, the first entry [contains every pattern of length three or more](Derivations/Entries.lean#L165-L184). Step 2 [starts at length three](Determination.lean#L510-L514). The empty pattern, the two patterns of length one and the four of length two can each be present or absent. This gives [exactly $2^7=128$ first entries per scale](Derivations/Entries.lean#L327-L343), which can [vary independently across scales](Derivations/Entries.lean#L301-L325). Every assignment gives [the same law](Derivations/Entries.lean#L288-L299).

On these tables [step 1 is equivalent to two statements together](Derivations/Entries.lean#L391-L408).

1. The system can produce the triple **yes, yes, yes**. This is [equivalent to having a consistent inference](Derivations/Entries.lean#L385-L389).
2. At every scale the first entry contains each shorter prefix of every triple. Since it contains all eight triples, their [prefixes supply all seven shorter patterns](Derivations/Entries.lean#L368-L383).

Thus [restoring step 1](Derivations/Entries.lean#L347-L364) gives exactly one complete table when the system admits a consistent inference.

### Recovery from later entries

[Steps 4–6](Derivations/Entries.lean#L186-L194) already constrain the earlier entries. Step 6 requires a geometry and a scalar field correlation. Step 4 supplies a geometry only in dimension four, where the vacuum set is unique. Step 5 admits a correlation exactly for [the reflection of axis zero](Derivations/Corollaries.lean#L191-L200), the direction with equal entries on all five labels. The [lifts in step 6](Physics/Cascade/Equations.lean#L901-L907) encode the boosts of the determined pair by their columns.

With the reflection fixed by step 5, require the proposed boosts, with a factor of $i$ on axis zero, to lie in $\mathfrak{so}(5,\mathbb C)$ and preserve that correlation, with the proposed planes given by their commutators. The [five-label pairing matrix is then $cI$](Derivations/PairReturn.lean#L105-L115), and the [proposed planes are $c^2$ times those of entry 6](Derivations/PairReturn.lean#L48-L52). [Equality of the planes](Derivations/PairReturn.lean#L130-L134) leaves $c=\pm1$. The [time component $g_{00}=-1$](Derivations/PairReturn.lean#L118-L125) fixes $c=1$.

With those two relations on the boosts and metric, [steps 4–6 and assembly characterize the entire law](Derivations/LawReturn.lean#L29-L39). The subset classification above uses only the original equations.

The law includes a family of geometries. At a fixed scale, the [frame, connection and region](Formulation.lean#L112-L116) of one configuration [can replace those of another](Determination.lean#L607-L618) while all its other data stay fixed. The law itself has no coupling between the fields and the geometry.

### Theorems and proofs in Lean

| Result | Statement and proof |
| --- | --- |
| Standalone formulation | [Formulation.lean](Formulation.lean) sets out every term of the common law using only Mathlib. [Solution.lean](Solution.lean#L14-L18) states it. |
| Determination | [`Physics.determination`](Determination.lean#L948) proves [`Result`](Determination.lean#L657-L665). For every system with a consistent inference, the common law covers exactly the configurations of the [joint relation](Determination.lean#L348-L357) at positive scales. |
| Equivalence of the formulations | [`Palomar.oneLaw_iff`](Bridge/Laws.lean#L117-L124) proves both directions, preserving the quantifier order. |
| One law across systems | [`Physics.commonLaw`](Determination.lean#L936-L938) supplies both [`Physics.Result.oneLaw`](Determination.lean#L860-L861) and [`Physics.oneLaw`](Solution.lean#L13-L18) in [Solution.lean](Solution.lean). |
| Consequences of every solution | [`Physics.Derived`](Derivations.lean#L56-L58) specifies the conclusions and the hypotheses of each implication. [`Physics.derivedFromRun`](Derivations.lean#L224-L225) proves them for every solution. |
| Comparisons with further data | [`Physics.Conditional`](Derivations.lean#L267-L271) gives five such comparisons. The [limits](Limits.lean) and the [calculation of signed exchange](Reflection/Consolidation.lean) have their own hypotheses. |
| Verification | [Statement checks](Checks.lean) and [kernel replay](Replay.lean) |

## The law itself

A **table** records the six entries at one scale. A **configuration** consists of a label count, a pairing and reflection, a scalar field correlation, a commutator coefficient, ordered planes, a local geometry, a report and a thermal profile. The **law** specifies [exactly which configurations occur](Determination.lean#L53-L65) at each scale.

At each scale $H$ the [law](Physics/Cascade/Equations.lean#L825-L829) has seven entries in `atScale` and an eighth, `resolved`, for evolution and equilibrium.

```lean
def atScale (H : ℝ) : Equilibrium.Law :=
  ⟨5, ground, Observables.massiveCovariances 5, -(H^2), standard,
    {v | einstein ground (-(H^2)) v}, Equilibrium.answer⟩

def determinedLaw : AllScales := (atScale, fun _ => resolved)
```

| Entry | Meaning |
| --- | --- |
| `5` | [Five labels](Physics/Cascade/Consequences.lean#L87-L90), one more than the four spacetime dimensions |
| `ground` | The pairing and reflection that give the [Lorentz metric on the tangent space](Physics/Frame/Geometry.lean#L31-L36) |
| `Observables.massiveCovariances 5` | The full family of [scalar field correlations](Physics/Scalar/Selection.lean#L419-L427) |
| `-(H^2)` | The [coefficient of the displacement commutator](Physics/Cascade/Consequences.lean#L112-L115), giving $\Lambda=-3(-H^2)=3H^2$ |
| `standard` | The [ordered planes](Physics/Frame/Planes.lean#L346-L348) given by the commutators of the boosts |
| `einstein ground (-(H^2))` | All [local solutions of Einstein’s vacuum equations](Physics/Frame/Geometry.lean#L53-L59) at that curvature scale |
| `Equilibrium.answer` | [Weyl evolution, the fermion vacuum and occupation measurements](Physics/Frame/Configuration.lean#L569-L574) |
| `resolved` | The [evolution of the field algebra and its thermal state](Physics/Thermal/Boundary.lean#L414-L426) at each positive temperature |

## The six corollaries

Each step is a [statement in Lean](Determination.lean#L526-L532) built from Mathlib’s objects. Its [corollary](Determination.lean#L29-L38) is that exactly one value satisfies it, once the entries it uses have their determined values. The table gives the [direct dependencies](Physics/Cascade/Equations.lean#L294-L300) and links each corollary to its proof.

| Step | Uses | Stated in Lean and Mathlib | Corollary |
| --- | --- | --- | --- |
| [1 · Patterns](#1-every-finite-pattern-of-yesno-answers) | The inference system | The [lists of true and false](Physics/Inference/Context.lean#L42-L44) given by predicates that hold only at consistent inferences | [Every finite pattern of yes/no answers occurs](Derivations/Corollaries.lean#L24-L26) |
| [2 · Pairing](#2-pairing-and-reflection) | The patterns from step 1 | Two real matrices that [fit the scores](Physics/Cascade/Opening.lean#L28-L35), which are finite sums over those lists | [One pairing and one reflection](Derivations/Corollaries.lean#L36-L38) fit at each width from three onwards |
| [3 · Dimension](#3-four-dimensions-and-five-labels) | The pairs from step 2 and the vacuum equations in each dimension | A natural number whose [permitted equations have one vacuum set](Determination.lean#L516-L521), with the pair from step 2 for that number. The equations use Mathlib’s derivative and alternating forms | [Four dimensions](Derivations/Corollaries.lean#L63-L65) and the pair on five labels |
| [4 · Geometry](#4-local-solutions-of-einsteins-vacuum-equations) | The dimension from step 3 | The set of regular frames and connections that [solve a permitted equation](Physics/Cascade/Equations.lean#L882-L888) | The geometries are [exactly the local solutions of Einstein’s vacuum equations](Derivations/Corollaries.lean#L104-L107) at this scale |
| [5 · Correlations](#5-scalar-field-correlations) | The reflection from step 3 | The bounded operators on $L^2$ of the unit four-sphere, [in the specified class](Physics/Scalar/Selection.lean#L410-L416), that are nontrivially reflection positive | They form [exactly one family](Derivations/Corollaries.lean#L116-L118) |
| [6 · Curvature](#6-curvature-scale-and-ordered-planes) | The geometries from step 4 and correlations from step 5 | A real number and a table of matrices that [fit every sample](Physics/Cascade/Equations.lean#L934-L943) of the curvature and the Lie brackets | [One coefficient and one table of ordered planes](Derivations/Corollaries.lean#L124-L127). The coefficient is $-h^2$ |

Steps 4 and 5 follow from step 3 in either order. They meet at step 6. The curvature gives $h^2$. On any of the correlations, the commutator of two displacements at that scale gives the coefficient $-h^2$. The [assembly equations](Physics/Cascade/Equations.lean#L1238-L1249) then [give one law](Determination.lean#L56-L58). Below the numbered boxes, the arrows group consequences by the structures they use.

```mermaid
flowchart TD
    accTitle: Six corollaries from a consistent inference to the law of physics
    accDescr: The six corollaries and the assembly equations determine the Weyl evolution. The eight modes split into the five and the three. Current histories determine 55 of 64 coordinates. Nine pulse measurements recover the remaining nine.
    A["One consistent inference"] --> B["1 · Every finite pattern of yes and no"]
    B --> C["2 · Pairing and reflection<br/>at every width from three"]
    C --> D["3 · Four dimensions<br/>and five labels"]
    V["Vacuum responses<br/>in each dimension"] --> D
    D --> E["4 · Local solutions of Einstein’s vacuum equations"]
    D --> F["5 · Scalar field correlations"]
    E --> G["6 · Curvature scale<br/>and ordered planes"]
    F --> G
    G --> H["Weyl evolution"]
    H --> I["Fermion vacuum and<br/>thermal equilibrium"]
    I --> J["Scalar field correlations<br/>and the shift 2"]
    H ----> K["Eight modes from<br/>first-order data"]
    H ----> R["Sourced spin equation<br/>↔ Maxwell’s equations"]
    K --> M["Occupation patterns<br/>and quadratic operators"]
    K --> L["First marked return<br/>The five and the three"]
    K --> J1["Current histories<br/>55 coordinates"]
    M --> O["Clock and<br/>occupation grades"]
    L --> O
    L --> N["Hypercharge"]
    J1 --> D1["Nine directions<br/>hidden from the currents"]
    D1 --> N
    D1 ---> D2["Event planes<br/>and light cone"]
    J1 --> T["Neutral currents ↔<br/>54 field coordinates"]
    R --> T
    D1 --> X["54 field coordinates,<br/>charge and nine pulse<br/>measurements give all 64"]
    T --> X
    T ---> Y["15 directions from<br/>the three to the five"]
    O --> U["Three clock<br/>sectors of 27"]
    U --> P["Signed cubic and<br/>neutral pairing"]
    Y --> P
    P --> Q["Three families and<br/>six singlets<br/>51 kernel directions"]

    classDef start fill:#ffffff,stroke:#131c46,stroke-width:3px,color:#131c46,font-weight:bold
    classDef step fill:#26346f,stroke:#8b97bd,color:#ffffff
    classDef dim fill:#b23a48,stroke:#f2a3a8,color:#ffffff
    classDef grav fill:#a9540f,stroke:#f5b98a,color:#ffffff
    classDef light fill:#7d6300,stroke:#e2c860,color:#ffffff
    classDef quant fill:#1d7441,stroke:#8fd6a5,color:#ffffff
    classDef heat fill:#0b6f86,stroke:#7fd4e8,color:#ffffff
    classDef gauge fill:#3a5fc0,stroke:#a9c1fb,color:#ffffff
    classDef fam fill:#7d47a8,stroke:#d3adf0,color:#ffffff
    class A start
    class B,C,V,F step
    class D,D2 dim
    class E,G grav
    class H,K,M quant
    class I,J heat
    class J1,D1,R,T,X light
    class L,N gauge
    class O,U,Y,P,Q fam
```

### 1. Every finite pattern of yes/no answers

A yes/no predicate on a context and a sentence is sound if a yes implies that the context is consistent and entails the sentence. At a single consistent inference, [every finite pattern occurs](Physics/Inference/Context.lean#L42-L49). For any given pattern, the predicate at each yes position asserts that the inference is consistent. The predicate at each no position is always false. Both predicates are sound. Conversely, one yes from a sound predicate supplies a consistent inference. Lean calls this [entry of the table](Physics/Cascade/Equations.lean#L275-L282) `words`.

### 2. Pairing and reflection

At each width of three or more, step 2 [puts weight only on patterns that occur](Determination.lean#L510-L514) and requires the [score equations](Physics/Cascade/Opening.lean#L18-L40). Write each answer as $\epsilon_j=\pm1$. For coefficients $x_j$ the cost is the weighted average of $\ell(\sum_j x_j\epsilon_j)$. The score at position $i$ is the cost of the error $\sum_j(x_j+c)\epsilon_j-\epsilon_i$ in [predicting answer $i$](Formulation.lean#L67-L71), with a common shift $c$.

The weights sum to one. Invariance under every reversal of answers, [stated in step 2](Physics/Cascade/Opening.lean#L18-L20), makes them uniform. Given a consistent inference, this symmetry is equivalent to preserving the weight when [a single predicate is replaced by its opposite](Derivations/Opposite.lean#L38-L39). On consistent inferences the two predicates give opposite answers.

The diagonal of a symmetric bilinear pairing gives the cost. After a common shift, the inputs sharing the scores of $x$ must be exactly $x$ and its image under a linear map. With the unit normalization, these relations [fix the quadratic score, the shift and the reflection](Physics/Cascade/Opening.lean#L37-L40). The even part of the loss is $\ell_{\mathrm{even}}(t)=t^2$. Its odd part cancels in the average.

For a system with at least two distinct consistent inferences, equal weights are equivalent to [giving each list of yes/no predicates the same weight at every consistent inference](Derivations/Weights.lean#L89-L92). A [single inference](Derivations/Weights.lean#L58-L62) leaves this comparison vacuous. Giving each inference [two readable marks](Derivations/Weights.lean#L95-L98) restores the comparison and [preserves the solutions](Derivations/Weights.lean#L174-L179).

Unequal weights can change the pairing while preserving the reflection. For quadratic loss, let the real weights sum to one and be invariant under permutations of the positions. The products of signs at different positions have [one common average](Derivations/Alike.lean#L21-L30) $r$. In width $n=d+3$, the [score equations for this comparison](Derivations/Alike.lean#L119-L124) give a pair exactly when $r\ne 1$ and $1+(n-1)r\ne0$. Its matrix has diagonal $1$ and off-diagonal $r$. The shift remains $1/n$ and the reflection stays fixed. Entry 3 carries the pairing forward, while [entries 4–6 use only the reflection](Derivations/Alike.lean#L144-L151).

The occupation probabilities recover the same weights at high temperature. For any $n=d+3$ distinct modes, as inverse temperature decreases to zero each occupation pattern has [limiting probability $2^{-n}$](Derivations/PairReturn.lean#L159-L166). This is the weight in entry 2.

### 3. Four dimensions and five labels

A response gives a vacuum equation. Its vacuum set consists of the fields that solve it. Entry 3 is the dimension whose vacuum set is [unique under every convention](Determination.lean#L516-L521) for counting the empty and full sets. The main theorem specifies the [fields and responses](Physics/Cascade/Equations.lean#L356-L376) separately for each dimension. [One rule for every dimension](Derivations/OneVacuum.lean#L358-L365) gives the same table and law. Three dimensions have [one field, and every set of fields is a vacuum set](Derivations/Corollaries.lean#L77-L81). [Four is the only one](Physics/Cascade/Equations.lean#L423-L430) with a unique vacuum set, [whatever the pairing](Derivations/Corollaries.lean#L55-L58). The [joint comparison with the pairing](Determination.lean#L185-L189) gives the same dimension and five labels.

Above four dimensions a field of the main theorem is one real number, a constant factor on the de Sitter frame. The [two responses disagree](Derivations/Corollaries.lean#L90-L93) about such a field at $h\ne0$. At $h=0$ the [set of allowed responses is empty](Derivations/Corollaries.lean#L101-L102). With the linear response alone, [each of those dimensions would also have one vacuum set](Checks.lean#L215-L223) at every $h\ne0$.

For the version with one rule, use [one class of responses](Derivations/FourDimensions.lean#L54-L66) throughout. In dimension $n+1$ a response is a pair of $n$-forms with frame indices, built at each point from the frame, torsion and curvature. Both are covariant under the proper orthochronous Lorentz transformations of $(-,+,\ldots,+)$. At zero curvature the first detects every nonzero torsion. At zero torsion the second reads some curvature and vanishes at constant curvature $h^2$. The [uniform criterion](Physics/Dimension/Uniqueness.lean#L38-L43) requires at least one response, agreement on the vacuum set and a common solution whose curvature at some point lies outside the constant-curvature family. The pair from step 2 is carried forward as before. The two forms agree on [every table](Derivations/Corollaries.lean#L284-L287). Using the uniform form throughout [gives the same table and law](Derivations/Corollaries.lean#L309-L320).

* [Below four](Derivations/FourDimensions.lean#L561-L570), each common solution has the constant-curvature form at every point.
* [In four dimensions](Derivations/FourDimensions.lean#L253-L260), the two constructions give the same responses and vacuum relation. The curvature criteria agree on vacuum solutions.
* [Above four](Derivations/FourDimensions.lean#L574-L593), two responses in the uniform class disagree at every scale, including $h=0$. Take the same torsion-free field of constant curvature $c=h^2+1$ for both. Write $u=c-h^2=1$. The [linear response](Derivations/FourDimensions.lean#L316-L325) gives $u=1$ on the identity axes. The second gives $u-u^2=0$ times the frame determinant on every choice of axes. This field solves only the second.

For this class and criterion, [four is the only dimension at every real scale](Derivations/FourDimensions.lean#L899-L900). The others have [frames and connections](Derivations/FourDimensions.lean#L68-L72) too, and fail the criterion.

A second proof counts vacuum sets in the uniform class `Admissible`. In [dimensions one and two](Derivations/OneVacuum.lean#L193-L196) the response class is empty. In dimension three, [two responses disagree](Derivations/OneVacuum.lean#L220-L227). One uses the [wedge of two frame one-forms](Derivations/OneVacuum.lean#L20-L22), which can be nonzero even at zero torsion. Restricting the comparison to the [explicitly listed responses](Derivations/OneVacuum.lean#L317-L321) would give just one vacuum set in dimension three.

For the full uniform class, [dimension four alone has a unique vacuum set](Derivations/OneVacuum.lean#L305-L309), [however the empty and full sets are counted](Derivations/OneVacuum.lean#L263-L268). Using this count in step 3 [recovers the same table and law](Derivations/OneVacuum.lean#L358-L365).

### 4. Local solutions of Einstein’s vacuum equations

In four dimensions [every response satisfying the matching equations has the same vacuum set](Physics/Cascade/Equations.lean#L378-L390). The table contains the [regular local geometries](Physics/Cascade/Geometry.lean#L22-L31) with their Levi-Civita connection and $\mathrm{Ric}=3h^2 g$. Their scalar curvature is $12h^2$.

### 5. Scalar field correlations

On the unit four-sphere consider [correlations whose inverse is a polynomial in the Laplacian](Physics/Scalar/Selection.lean#L410-L416), positive on each mode. Nontrivial reflection positivity leaves [exactly the family](Physics/Scalar/Selection.lean#L418-L426) $b^{-1}(-\Delta+s)^{-1}$ with $b,s>0$. Later, the [fermion vacuum](Determination.lean#L680-L683) gives the weight $w_n=1/(2(n+1))$ at level $n$. The member with amplitude 1 and shift 2 takes the value $4w_nw_{n+1}=1/(n(n+3)+2)$ at the eigenvalue $n(n+3)$ of $-\Delta$.

### 6. Curvature scale and ordered planes

One sample [fixes the coefficient and planes](Physics/Cascade/Consequences.lean#L100-L103). It consists of one curvature measurement, one displacement commutator and the commutators of the boosts for every ordered pair of axes. At any point of a local solution, [the scalar curvature gives the magnitude of the scale](Physics/Cascade/Geometry.lean#L29-L32) $|h|=\sqrt{\mathrm{Scal}/12}$. The commutator coefficient is $-h^2$, so $\Lambda=3h^2$. The scale $h$ ranges over the real numbers, so every $\Lambda\ge0$ occurs. A negative $\Lambda$ would fail step 6, which sets the time component of the Ricci tensor equal to [$-3k^2$ for a real $k$](Physics/Cascade/Equations.lean#L934-L937). For every $h\ne0$ the law at $h$ equals the law at [exactly one positive scale](Determination.lean#L303-L311), $H=|h|$. At zero the table includes [flat Minkowski space](Physics/Cascade/Consequences.lean#L116-L121). The unique completion at zero uses the [spinor equation defined through nearby scales](Physics/Cascade/Consequences.lean#L224-L231).

For $H>0$, the [temperature $T$ of the de Sitter vacuum in free fall](Physics/Cascade/FreeFall.lean#L466-L468) and the [curvature at the same scale](Physics/Cascade/FreeFall.lean#L392-L396) give two ratios independent of $H$.

$$
\frac{\Lambda}{T^2}=12\pi^2,\qquad \frac{\mathrm{Scal}}{T^2}=48\pi^2.
$$

[`Entailment.Facts.prefixes`](Determination.lean#L624-L627) proves that [`step`](Determination.lean#L526-L532) and the explicit equations in [Equations.lean](Physics/Cascade/Equations.lean) agree on every set of entries containing its prerequisites.

## Measurements and reconstruction

### Eight modes and the light cone

Among the initial segments of the negative modes, the [eight Weyl modes](Physics/Cascade/Affine.lean#L413) give the [unique cutoff](Physics/Cascade/Affine.lean#L918-L922) at which the field value and its three frame derivatives at one point can be chosen freely and determine the field. Above width four, the score reflection [preserves the lattice](Reflection/Return.lean#L22-L29) of integer vectors with entries of equal parity and total divisible by four [only at width eight](Reflection/Return.lean#L94). A value and $r$ derivatives with $m$ components each have width $(r+1)m$. For $r,m\ge2$ this means [$r=3$ and $m=2$](Reflection/Return.lean#L104-L106). The eight split into **the five and the three**. At a point $z\in\mathbb C^2$ of the unit three-sphere, the field value depends only on the projection of the five amplitudes onto a plane. Evolution for time $t$ together with the rotation $z\mapsto e^{-it}z$ keeps this plane fixed. The [first return of the five amplitudes](Physics/Cascade/Clocks.lean#L71-L78) occurs at $t=4\pi/3$. The three acquire the phase [$(-1+i\sqrt{3})/2$](Physics/Cascade/Occupation.lean#L729).

The coefficient matrix of the eight modes has 64 complex entries. Complete current histories determine [55 independent coordinates](Physics/Cascade/EightCurrent.lean#L440-L449). [Fourteen events](Derivations/FourteenEvents.lean#L178-L205), each a phase and a point of the unit three-sphere, suffice. Each event supplies four complex numbers, so thirteen events can reveal at most 52 coordinates. [Fourteen is minimal](Derivations/FourteenEvents.lean#L202-L206).

The matrices with zero density and current at every event form a nine-dimensional space **hidden from the currents**. Each such matrix has the form [`K(D)` for a unique three-by-three matrix `D`](Determination.lean#L793-L795).

The largest planes on which all nine directions compress to zero are [parametrized by $U(2)$](Physics/Cascade/EightGeometry.lean#L317-L335). The eight modes consist of three pairs and two constants. A vector $v\in\mathbb C^2$ combines each pair into one mode, giving five with the constants. These five take equal values at two distinct events $U$ and $V$ exactly when $Uv=Vv$. The solutions $v$ form a line when $\det(U-V)=0$, the light cone condition, and otherwise only $v=0$ remains. At equal times, the denominator of the scalar vacuum kernel is [a determinant of the same event matrices](Physics/Cascade/EightGeometry.lean#L334-L338).

### The five and the three

Each of the eight slots can be filled or empty. The [fermion vacuum](Physics/Cascade/VacuumReading.lean#L15-L20) gives the **empty state**. A generator on the five, lifted to the occupation patterns, annihilates this state and leaves the three untouched. Preserving the signed pairing forces the generator to be traceless.

The five contain [three of the six modes](Physics/Cascade/Affine.lean#L969-L978) with energy $5/2$ and [both with energy $3/2$](Physics/Cascade/Gauge.lean#L367-L368). Within $SU(5)$ the matrices commuting with that energy have [exactly the $3+2$ block form](Physics/Cascade/Gauge.lean#L646) of $S(\mathrm U(3)\times\mathrm U(2))$. The hypercharges [follow from the energies](Physics/Cascade/Gauge.lean#L647-L649). The electric charges are [a specified list](Physics/Cascade/Gauge.lean#L370). The special unitaries that fix the three complementary modes pointwise and preserve the nine-dimensional space form the [hypercharge circle](Determination.lean#L814-L817). It meets the electric-charge circle in [exactly three elements](Physics/Cascade/EightCircle.lean#L264-L268).

### Currents and Maxwell fields

On traceless spin endomorphisms the [sourced spin equation](Physics/Cascade/Maxwell.lean#L194-L201) is equivalent to Maxwell’s equations. In the [18 harmonics of the eight modes](Physics/Cascade/EightMaxwell.lean#L202-L208), conserved neutral currents and complex Maxwell fields determine one another. Their 54 coordinates split as $24+15+15$. For the five modes, [measuring all six field components at four specified points](Physics/Cascade/ResponseField.lean#L524-L529) recovers the 24 coordinates. Three points never suffice.

The field of the neutral part, the net charge and [nine measurements after one quarter-turn pulse](Determination.lean#L807-L813) recover all 64 matrix coordinates. The pulse makes the nine hidden coordinates accessible through three current measurements at each of three points. Given the current histories, [nine is the minimum number of additional complex-linear measurements](Physics/Cascade/EightPulse.lean#L118-L127).

### Charges and families

The [240 roots of the $E_8$ lattice](Physics/Cascade/Consequences.lean#L189-L193) comprise [112 two-slot weights and 128 even occupation patterns](Physics/Cascade/Clocks.lean#L154-L162). The clock picks out [three levels of 27](Physics/Cascade/Clocks.lean#L225-L231) at $-5,1,4$, the values equal to $1$ modulo $3$. The negatives of these 81 roots lie at $5,-1,-4$ and have the opposite weights.

There are 15 matrix units from the three to the five. For each of the six matchings, the [signed exchange](Physics/Cascade/EightBridge.lean) maps these units onto the 15 inputs of the neutral pairing. The 270 cubic triples split as $90+60+60+60$. The [signed action](Physics/Cascade/SignedAction.lean) on the [51 kernel coordinates](Physics/Cascade/Kernel.lean) gives [three families and six singlets](Determination.lean#L745-L750) with weights after the exchange $3(\mathbf{10}\oplus\overline{\mathbf{5}})\oplus6\mathbf{1}$. The [count of three](Physics/Cascade/Occupation.lean#L691-L696) uses [a charge rule modulo three and a connected, cyclic, weight-conserving coupling of uniform strength](Physics/Cascade/Occupation.lean#L420-L443).

For each matching, the neutral pairing joins each of five roots at level $1$ to one root at level $4$ and one at level $-5$. On either root of [such a pair](Physics/Cascade/Pairing.lean#L767-L783) let $\widehat K$ be the sum of the clock levels before and after the exchange. Its values $(-1,-1,-1,0,0)$ give the hypercharge after the exchange through $6Y=-5\widehat K-3$.

For each of the six matchings, [exactly one of the 240 roots](Derivations/ChargeLink.lean#L54-L61) joins the colour and weak roots in the specified chain, obeys the two neutral-root exclusions and preserves the 81 coordinates. It is the exchanged joining root. With the labels after the exchange, [$6Y$ is 5 on that root and 0 on the three fixed roots](Derivations/ChargeLink.lean#L74-L78). On the remaining 51 coordinates the [cubic sum](Derivations/ChargeLink.lean#L80-L87) changes from $-1296$ to $0$ when the labels are exchanged.

### Static gravity and limits

On a connected open interval with $r>0$ and $f>0$, assume the [static spherical curvature](Derivations/Gravity.lean#L101-L105) with differentiable $f$ and $\delta$. The vacuum equations [force a constant mass and lapse offset](Derivations/Gravity.lean#L148-L158). The [radial function](Limits.lean#L500-L501) is $f(r)=1-2M/r-H^2r^2$. At $H=0$ this gives Schwarzschild. At $H\ne 0$ it gives Schwarzschild–de Sitter, also called the Kottler solution.

Under its stated hypotheses, [Limits.lean](Limits.lean) takes the cosmological term of Poisson’s equation from the law and the mass in the Schrödinger limit from a scalar field correlation of the law. Newtonian motion follows in the slow limit of the geodesic equation, and the Lorentz force follows from Hamilton’s equations.

The mass box in the [map](docs/figures/law-of-physics.png) uses $c=1$. The doubled Weyl operator gives [squared levels $\omega^2+m^2$](Physics/Cascade/Mass.lean#L20-L31). In the [positive energy formula](Limits.lean#L769-L771), $P$ is squared momentum. For $m\ge0$, $c>0$ and $P\ge0$, [$E=mc^2$ exactly at $P=0$](Derivations/MassReading.lean#L202-L214). Every [mode on the unit three-sphere](Derivations/MassReading.lean#L216-L226) lies strictly above that rest energy.

## Further consequences

[`Physics.equationsFromInference`](Derivations.lean#L253-L254) proves

```lean
S.MU ↔ ∃! y, Physics.Entailment.run S y ∧ Physics.Derived y.2
```

[`Physics.derivedFromRun`](Derivations.lean#L224-L225) proves these consequences for **every solution**. Each implication specifies the initial data, state or other parameters it uses.

### Currents, measurements and curvature

| Topic | Result | Scope |
| --- | --- | --- |
| [First moments](Derivations/Moments.lean) and [stress](Derivations/Stress.lean) | Nine coordinates are hidden from the currents. Differentiating just one of the two field factors at one event recovers all nine. | On the Hermitian slice these coordinates correspond to real symmetric trace-free tensors. |
| [Nine null pairs](Derivations/NullInverse.lean) and the [curvature duality defect](Derivations/MatterDuality.lean) | Nine specified two-event measurements recover the difference between two coefficients with the same current history. For algebraic curvature, the duality defect and the nine null contractions of Ricci carry the same trace-free information. | Null contractions discard the metric term. The scalar curvature is a separate part of the Einstein equation. |
| [Two-time recovery](Derivations/RelativeFlow.lean#L202) and [ordered measurements](Derivations/FibreDynamics.lean#L81) | Evolving both field factors by the same time preserves the nine directions hidden from the currents. With a relative time shift, the signal and its derivative together recover the coefficient at every lag. | For the nine fixed samples, [the signal at $u=\pi$](Derivations/RelativeFlow.lean#L283) vanishes exactly on the skew matrices. |
| [Spatial derivatives and trace](Derivations/FibreDynamics.lean#L29) | For a coefficient hidden from the currents, the spatial block of mixed derivatives recovers the coefficient. The Lorentz contraction vanishes. The real trace of the spatial block is $-4$ times the thermal measurement. | The [curvature comparison](Derivations/FibreDynamics.lean#L53) constructs an algebraic curvature representative for each hidden Hermitian coefficient and characterizes every curvature with that response. |
| [Transition frame](Derivations/FrameMeeting.lean#L62) | Take the frame set by the transition probability of two modes whose gaps differ by one, with clock rate $H$. The equations of a step 6 sample at scale $k$ hold at every event exactly when $H=k=0$. | That frame has response trace $-3$ and [fails the vacuum equation](Derivations/FrameMeeting.lean#L87). Its recovered coefficient is $-I_3/8$ in the three-by-three coordinates. |
| [Cosmological constant](Derivations/FixedLambda.lean#L214-L217) | On a [smooth connected region with its Levi-Civita connection](Derivations/FixedLambda.lean#L33-L37), $\mathrm{Ric}=\lambda(x)g$ forces $\lambda$ to be constant. The table at $H$ contains the geometry exactly when $\lambda=3H^2$. | The [first derivatives of the connection coefficients are differentiable](Derivations/CurvatureDynamics.lean#L32-L33). In the [sourced equation](Derivations/FixedLambda.lean#L39-L41) with differentiable source, $\lambda$ is constant [exactly when the source is conserved](Derivations/FixedLambda.lean#L185-L187). |
| [Curvature duality](Derivations/PatchConnection.lean) | A local geometry solves Einstein’s vacuum equations at scale $H$ exactly when it is regular with its Levi-Civita connection, its internal and external curvature duals agree, and its scalar curvature is $12H^2$. | This characterizes the geometries of corollary 4. |
| [Spin lift](Derivations/PlaneConnection.lean) | Transport of the balanced evaluation plane gives the spin connection. | The two levels of one sign give a different connection that does not solve the source-free Yang–Mills equation. |

### Observers, curvature and waves

[Changes of observer](docs/Observers.md) and [curvature evolution](docs/Curvature.md) develop the two clauses [`Derived.observers` and `Derived.curvature`](Derivations.lean#L72-L78) of the same theorem.

| Topic | Result | Scope |
| --- | --- | --- |
| [The metric and its frames](Derivations/ObserverMetric.lean#L26) | Two frames at a point give the same metric exactly when the change of frame is Lorentz. [Nine changes of observer](Derivations/ObserverInverse.lean#L54) give the nine null measurements of Ricci. | Take the six signed axes and three oblique directions at any one nonzero rapidity. One absolute measurement recovers the trace. |
| [Reconstruction of curvature](Derivations/TidalObservers.lean#L113) | Ten Ricci measurements and ten tidal measurements determine the full curvature tensor. | For [vacuum solutions at the same scale](Derivations/TidalObservers.lean#L125) the ten tidal measurements suffice. |
| [Time derivatives of curvature](Derivations/CurvatureDynamics.lean#L73) | Spatial derivatives fix three skew rates. The six real rates of the matrix hidden from the currents give the six remaining tidal rates and hence the scalar curvature rate. | In [vacuum](Derivations/BianchiEvolution.lean#L66), spatial derivatives fix the whole covariant time derivative wherever the required derivatives exist. |
| [Propagation along the light cone](Derivations/ModeReading.lean#L25) | The characteristic equation is the vanishing of the determinant already used for events. Each nonzero null direction has [two polarizations](Derivations/Polarization.lean#L250). | A passive rotation through $\theta$ multiplies the [complex amplitude](Derivations/ModeReading.lean#L100) by $e^{-2i\theta}$. |
| [The limits of one observer’s history](Derivations/VacuumWave.lean#L331) | Two exact solutions agree in frame, connection and curvature for $t-z\le0$ but have different tidal measurements on the central line for every $t>0$. | At zero curvature scale, the incoming wave is already present on the part of the initial slice with $z<0$. |

### Scalar field correlations and motion

| Topic | Result | Scope |
| --- | --- | --- |
| [Scalar field correlation](Derivations/SignedMass.lean) and [beat frequencies](Derivations/BeatMass.lean) | Adjacent mode weights fix the shift $2$ on the unit sphere. Integrated contrast limits identify the same scalar field correlation. | All positive shifts share the same heat generator. |
| [One correlation, four equations](Derivations/CrossChecks.lean) | Each of the four relations for the spectral shift, two-charge orbit, expanding coframe and doublet Gram matrix is equivalent to $m^2=2$. | This uses the specified matching, frequency $\sqrt{3}$, coframe and unit doublet. The two real values of $m$ are $\pm\sqrt{2}$. |
| [Rotated pair](Derivations/RotatedPair.lean) and [static cylinder](Derivations/StaticCylinder.lean) | The chosen orbit satisfies the coupled equations at $q=\omega=1$. The cylinder with the prescribed sum of three magnetic stresses satisfies the sourced equation exactly at $H^2=1/2$ and $\kappa=1$. | The pair uses a unit doublet and a phase of unit modulus. The static cylinder uses the specified magnetic triad. |
| [Global radii](Derivations/ScaleRigidity.lean#L99-L103) | The sourced equation holds exactly for $a^2-1=C\exp(mt)$ with $C\ge 0$ and $m^2=2$. For $C>0$, [a time translation](Derivations/ScaleRigidity.lean#L168-L170) absorbs $C$. | Positive radius for all real times, closed FLRW curvature, $H^2=1/2$ and the prescribed magnetic triad. |
| [Gauge pulse](Derivations/GaugePulse.lean#L114-L129) | The pulse and the static spin lift have different magnetic fields at time zero and [equal stress at every time](Derivations/GaugePulse.lean#L187). | Both use the specified homogeneous frame on the round cylinder. |

### Thermal evolution and symmetries

| Topic | Result | Scope |
| --- | --- | --- |
| [Three equivalents of KMS](Derivations/ThermalReturn.lean#L191-L202) | At the same inverse temperature $\beta>0$, any of the three conditions can replace KMS. With the other equations fixed, each gives the same unique solution whenever a consistent inference exists. | (1) Detailed balance for every eigenoperator. (2) [Minimum $\beta E-S$ on every finite set of modes](Derivations/ThermalReturn.lean#L93-L100) and $\varphi(nx)=\varphi(xn)$ for every occupation number $n$ and observable $x$. (3) Balance for a strictly decreasing multiplicative weight, with $\beta$ fixed by the [entropy slope of one mode](Derivations/ThermalReturn.lean#L135-L143). |
| [Reconstruction from fluctuations](docs/ThermalReconstruction.md) | The hot limit and the heat identity for each mode and pair [characterize the thermal family](Derivations/ThermalReconstruction.lean#L265-L315) under the symmetries of the evolution. | Positive normalized states invariant under every complex-linear star automorphism commuting with the flow. A [stationary family with the same occupation tables](Derivations/StationaryCoherence.lean#L376-L402) distinguishes this symmetry from time translation alone. |
| [Thermal evolution](Derivations/HorizonFlow.lean#L481-L489) | Conjugations from the joint occupation probabilities and their projectors extend uniquely to the field algebra. They recover the flow with time scaled by $\beta$. | The projectors retain the basis. Individual occupation numbers alone stay constant under that flow. |
| [Relaxation](Derivations/Settling.lean) | Any fixed function of the periodic flow is constant if it has a limit at infinity. | The quantity may take values in any Hausdorff space. |
| [Return times](Derivations/HorizonFlow.lean#L301-L311) and [time conversion](Derivations/Horizons.lean#L183) | Let $P$ be the first return time of the flow and $Q$ that of the flow with time scaled by the inverse temperature parameter. Then $P/Q^2=A/4$, with $A=4\pi r^2$, when this parameter is $2\pi r$. In the angle of the flow at the symmetric slice the parameter is $2\pi$ for every radius. | Proper-time temperature encodes the radius. Its conversion to flow time at the symmetric slice gives a constant ratio. |
| [Reflection of occupations](Reflection/Operators.lean) and [agreement on a sector](Reflection/Conservation.lean) | The signed lift requires a half-trace correction. Agreement with the reflected generator for every matrix on weight $k$ is equivalent to $n=4k$. | The width is positive and $k\le n$. Traceless generators alone do not suffice. |
| [Clock grading](Reflection/Grading.lean) and [two frequencies](Reflection/Signal.lean) | The specified reflections force a grading killed by three. For two positive frequencies, the two squared contrasts and a negative return determine $5/2$ and $3/2$. | The grading allows the zero map and reversal. Dropping the return leaves an ambiguity. |

[`Physics.conditional`](Derivations.lean#L299) treats a flat fluid, a freely specified charge, a free mass, a potential of bounded degree with its kinetic equation, and a sourced static geometry. Each clause states the exact relation between its parameters.

### Evolution and projection

At every scale, each solution supplies [two modes whose gaps differ by one](Derivations/BeforeReading.lean#L72-L88). Their transition probability sets the [spatial scale of the frame](Derivations/GravityFlow.lean#L243-L250). Its [derivative at two time scales](Derivations/BeforeReading.lean#L52-L55) gives the squared gauge and doublet profiles.

[Reconstruction of the radius](docs/QuantumSource.md) starts with an arbitrary positive radius. For a moving signal, the closed FLRW form of the diagonal Ricci tensor and the sourced Einstein equation with unit magnetic stress select $q^2$ from nonzero constant combinations of $q$ and $q^2$. With coefficient one on the square, [the equation recovers the radius](Derivations/InverseSource.lean#L92-L95) from $a^{-2}=q$. The same [regular cylinder](Derivations/InverseSource.lean#L103-L109) works at every positive temperature.

| Topic | Result | Scope |
| --- | --- | --- |
| [Signed evolution](Derivations/SignedEvolution.lean#L87-L93) | Iterated transfers converge for every initial packet. The [charged solution](Derivations/ChargedFlow.lean#L68-L79) at frequency $\sqrt{3}$ exists exactly when $m^2=2$. | The construction uses a unit doublet and an ordered matching. The $4\pi$ return of the free flow [excludes direct recovery](Derivations/SignedEvolution.lean#L103-L106) of that phase from its instantaneous automorphism. |
| [Kinetic equilibrium](Derivations/KineticFlow.lean#L156-L159) | All projected collision responses vanish exactly when the log odds are affine in the mode gap. | Each real log-odds schedule fixes a unique state. The projection [averages over one period](Derivations/KineticFlow.lean#L55-L60) for each quartet of distinct modes. |
| [Collision orbit](Derivations/CollisionOrbit.lean#L450-L458) | Two pulses give the same one-body matrix and opposite occupation derivatives $-1/4$ and $+1/4$ at $+\pi/4$ and $-\pi/4$, respectively. | The derivative is with respect to the pulse angle. |
| [Viscosity](Derivations/BeatSpectrum.lean#L81-L89) | The limiting contrast ratio fixes the decay rate $\lambda_m$ for each scalar mode. The Taylor–Green vortex solves Navier–Stokes exactly at $\nu=\lambda_m/2$, also [with uniform drift](Derivations/FluidProjection.lean#L118-L125). | The flat spatial profile has unit wave numbers. [Two-time measurements](Derivations/AdvectedFlow.lean#L289-L299) give a unit drift for adjacent modes. |
| [Fluid projection](Derivations/FluidProjection.lean#L70-L98) | Every drift $V$ gives the same initial relative velocity and pressure. The initial derivative of one probe is $2V$. | Relative velocity subtracts the velocity at the origin. |

### Matter and the timelike measurement

A curvature determines a [Hermitian matrix hidden from the currents](Derivations/Backreaction.lean#L94-L102). For the source defined by first moments of such a matrix, the [sourced equation at a point](Derivations/Backreaction.lean#L84-L89) fixes this matrix and the scalar curvature. The [unit static cylinder](Derivations/Backreaction.lean#L181-L208) realizes an exact example.

On the [moving lift of two adjacent modes](Derivations/GravityFlow.lean#L642-L648), an extension of step 6 keeps its operator relations and subtracts a correction from the timelike Ricci measurement. For a fixed timelike Ricci measurement $X$ and scale $k$, [the correction is $c=X+3k^2$](Derivations/StepSixMatter.lean#L47-L50). At one event, [every value of $c$ occurs](Derivations/StepSixMatter.lean#L81-L87) as the algebraic curvature varies with the recovered matrix and all relative observer measurements held fixed.

Across the moving family, require the correction to tend to zero with measured energy **uniformly over observers**. This [fixes the correction to the energy](Derivations/StepSixMatter.lean#L298-L304) and is [equivalent to the sourced equation with unit coupling](Derivations/StepSixMatter.lean#L308-L319) in the magnetic normalization. [Two paths to zero energy](docs/StepSixMatter.md) explain why uniformity matters.

## Verification

Use Git, [elan](https://github.com/leanprover/elan) and about 16 GB of memory. Lean 4.35.0 and the [Mathlib manifest](lake-manifest.json) pin the build. The two-thread setting matches continuous integration. The cache command fetches compiled dependencies for a fresh checkout.

```sh
export LEAN_NUM_THREADS=2
lake run cacheDeps
lake run verify
```

Each proof file is a Lean module. A module name follows its file path, so `Physics/Cascade/Gauge.lean` is `Physics.Cascade.Gauge`. The `Physics/` directory holds the mathematical core. `Physics/Cascade/` is the path for the six corollaries and related proofs. `Bridge/` proves equivalence with the standalone statement. `Derivations/` and `Reflection/` contain the additional results.

A `public import` makes the imported interface available to clients. An `import all` gives the importing module access to implementation details of the named module. The proof of `Physics.oneLaw` uses the independent formulation and the bridge.

For the common law, determination and limits, use `lake build +Solution:olean +Limits:olean`. This builds 80 project modules and leaves the additional results in `Derivations/` and `Reflection/` for their own targets.

For one result, build just its module and dependencies. For example, `lake build +Derivations.Entries:olean` checks the subsets of the six steps and the count of 128 first entries per scale. `lake build +Derivations.StepSixMatter:olean` checks the moving observer comparison. The optional `lake env lean -j1 --run Replay.lean --step-six` replays those 26 results and their dependencies.

For all further results, use `lake build +Derivations:olean +Reflection.Consolidation:olean`. After both builds, `lake env lean --run Replay.lean --inventory` counts the declarations and files used by the proof terms. Use `lake run verify` for the full kernel replay.

The full verifier builds the library, checks the statements in [Checks.lean](Checks.lean) and follows declaration types and bodies. It replays the proofs and dependencies in an empty Lean kernel. It checks the individual fields of the determination and the independence of `Physics.oneLaw` and `Physics.determination` from the derivation and reflection modules. It follows every name in the [statement of the six steps and the assembly equations](Determination.lean#L534-L537) and [stops](Replay.lean#L546-L555) if one leads to $\mathrm{MU}$, or to the determined pair, table or law. It allows only `propext`, `Classical.choice` and `Quot.sound`.

For each [selected theorem](Replay.lean#L702-L716), the kernel accepts the original proof, rejects it as a proof of `False` and rejects a proof that references a missing declaration. The list includes [all 32 quantum source proofs](Replay.lean#L36-L53), [the entry counts and measurement results](Replay.lean#L56-L80), [the reconstruction and thermal results](Replay.lean#L105-L114), [the 26 observer comparison results](Replay.lean#L83-L92) and [the 51 thermal reconstruction results](Replay.lean#L130-L156).

The [continuous integration workflow](.github/workflows/verify.yml) runs the full verifier on pushes to `main`, on pull requests into `main` and on manual dispatch. The [MIT license](LICENSE) covers this formalization.
