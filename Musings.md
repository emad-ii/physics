# Mostaque’s musings

The rest of this repository sets out the mathematics. Anyone can check the proofs in Lean.

These are my thoughts on what that structure might mean for physics.

## Two ways in

You can begin with a consistent inference. In any system where you can make one, [the six corollaries](CASCADE.md#the-six-corollaries) follow, and with them the law.

Or you can begin with Lean. Its logic supplies “True, therefore True”. In that case [the theorem stands on its own](Derivations.lean#L262-L265). Lean reports its [three standard axioms](Checks.lean#L582-L593).

Either way [each step determines its entry](Determination.lean#L29-L38), and together they determine the law. Any other law disagrees with it on [some configuration](Determination.lean#L71-L74).

## “True, therefore True” and the law

Take a system with one context and one sentence. The context is consistent and the sentence follows in it. [The proof uses exactly this system](Determination.lean#L936-L943) to show that the law is unique. There is nowhere in it to put four dimensions, three families or the temperature of the vacuum.

[The theorem](Solution.lean#L14-L18) gives one law for every system in which a consistent inference can be made. If each system had its own law, I could put quite a lot of physics into my choice of system. With only one context and one sentence, the law is still the same.

I read the six as what can be done. They begin with the patterns that can occur, the pairing that fits their scores and the dimension where there is a single set of vacuum solutions. Given the ones before it, each step leaves exactly one possibility.

The [formulation](Formulation.lean) states the equations the law must satisfy. They cover a frame and its connection, the reflection-positive correlations of a scalar field, the commutators of displacements and boosts, and the evolution and thermal states of a Weyl field. They use real numbers, matrices, derivatives and Hilbert spaces. The proof needs very little information from the system of inference itself.

**Why these six steps?** Leave any one out and [another table fits the other five](Derivations/Entries.lean#L133-L141). Add a further condition and it [already holds on the one solution, or nothing satisfies it](Derivations/Entries.lean#L37-L45). Write step 3 with [one rule for every dimension](Derivations/Corollaries.lean#L315-L320), or describe [equilibrium through its fluctuations](Derivations/ThermalReconstruction.lean#L334-L336), and the same solution comes back. Is there a quite different route to the same law? I’d like to know.

**What does the inference do?** Steps 2 through 6 give [the same law in every system](Derivations/Entries.lean#L214-L226). At each scale they allow [128 first entries](Derivations/Entries.lean#L327-L343), all with that law. The first step connects the table to the inference system. Without a consistent inference the first two steps [cannot both hold](Derivations/Entries.lean#L143-L145) and there is no table. With one, [exactly one table remains](Derivations/Entries.lean#L347-L364).

## Geometry from patterns of answers

Take a consistent inference and ask two questions about it.

“Is this a consistent inference?” gives a yes. “Is this a consistent inference and is $2=3$?” gives a no. Repeating those questions in any order gives every finite pattern of yeses and noes.

Write yes as $+1$ and no as $-1$. Take all strings of a given length, each counted once. Pick two different positions, multiply their signs and average over the strings.

Then reverse the first of those two signs in every string. You have the same collection of strings in a different order, and every product has changed sign. The average is its own negative, so it is zero. Pick the same position twice and the average is one. Together these averages form the [identity matrix](Physics/Frame/Configuration.lean#L264-L277).

With a real number $x_i$ at each position, the same calculation gives

$$
\frac{1}{2^n}\sum_{\epsilon\in\{-1,1\}^n}\left(\sum_i x_i\epsilon_i\right)^2=\sum_i x_i^2.
$$

This is Pythagoras. We got a distance by averaging the square, before we even decided how many dimensions there were.

The same equal weights appear at high temperature. For any finite list of at least three distinct modes, the occupation patterns become [equally likely in the limit](Derivations/PairReturn.lean#L159-L166).

## Four dimensions

Different equations can have the same solutions, so it is more useful to count the sets of solutions than the equations.

An equation might be satisfied by every field, or by none. In step 3, those are the two possibilities in three dimensions. In four dimensions the equations agree on one set, containing some fields and excluding others. Four has exactly one set however those two cases are counted, and it is the only dimension that does.

The comparison used in four dimensions can be written [in the same form in every positive dimension](Derivations/FourDimensions.lean#L54-L66). [Only in four](Derivations/FourDimensions.lean#L898-L900) do the equations agree on one vacuum set containing a field whose curvature goes beyond the constant-curvature form. The same is true of the [explicit responses](Derivations/FourDimensions.lean#L902-L904) alone. Both results hold at every real scale. With that comparison in the six steps, [the solution is the same](Derivations/Corollaries.lean#L315-L320).

Below four, the common solutions have the constant-curvature form at each point. Above four there is room for another curvature term. The equations with and without it [disagree on a specific field](Derivations/FourDimensions.lean#L572-L603). In four the permitted equations all agree on Einstein’s equation, $R_{\mu\nu}=3H^2g_{\mu\nu}$. I find that rather beautiful.

## Freedom within the law

The law includes every local solution of Einstein’s vacuum equations at its scale, a whole family of scalar field correlations and many states of the quantum fields. The [same geometry](Determination.lean#L607-L618) can occur with each of those correlations.

A fermion mode can only be empty or hold one fermion. This is the [exclusion principle](Physics/Cascade/Consequences.lean#L308-L310).

## From mathematics to physics

Every system with a consistent inference gives [the same law](Solution.lean#L14-L18). We make consistent inferences here in our universe. My proposal is that the quantities in this law describe what we measure.

One of these is the temperature of the vacuum. A freely falling observer in the de Sitter vacuum sees a [thermal spectrum](https://doi.org/10.1103/PhysRevD.15.2738). The [holomorphic continuation and heat balance of the vacuum correlation](Physics/Cascade/FreeFall.lean#L376-L385) give the temperature $T=H/(2\pi)$ for $H>0$. The [geometry](Physics/Cascade/Geometry.lean#L22-L28) gives the cosmological constant $\Lambda=3H^2$. Eliminating $H$ relates the two.

$$
\frac{\Lambda}{T^2}=12\pi^2.
$$

In units with $c=\hbar=k_B=1$, [this ratio](Physics/Cascade/FreeFall.lean#L392-L396) is the same at every positive scale. I can infer the temperature from the curvature, or the curvature from the temperature.

The geometry and scalar field correlations come from different equations. Displacements at the scale of the curvature act on every one of these correlations, and [their commutator has coefficient $-H^2$](Physics/Cascade/Consequences.lean#L112-L115). Through the weights of adjacent levels, the fermion vacuum selects [one member of the scalar family](Determination.lean#L680-L683).

## Observation and experiment

I’d compare six consequences with experiments and observations.

* **Gravity.** The [static spherical vacuum equation](Derivations/Gravity.lean#L148-L158) gives the Schwarzschild radial function at $H=0$. [Mercury’s orbit, light bending and radar delay near the Sun](https://doi.org/10.12942/lrr-2014-4) are weak-field tests of general relativity.
* **Electromagnetism.** On the unit three-sphere, the [sourced equation for a traceless spin matrix is equivalent to Maxwell’s equations](Physics/Cascade/Maxwell.lean#L194-L201) point by point. A [test of Coulomb’s law](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.26.721) put an [upper bound of about 10⁻¹⁴ eV](https://pdg.lbl.gov/2020/listings/rpp2020-list-photon.pdf) on a possible photon mass. I would like to recover the laboratory field from the one on the sphere.
* **Exclusion.** A [fermion mode](Physics/Cascade/Consequences.lean#L308-L310) holds at most one fermion. The [VIP search for forbidden transitions in copper](https://arxiv.org/abs/1705.02165) set the bound $\beta^2/2 < 4.7\times 10^{-29}$ on its measure of exclusion violations.
* **Families.** The representation contains [three families](Determination.lean#L745-L750). A [reanalysis of LEP data](https://arxiv.org/abs/1912.02067) found 2.9963 ± 0.0074 light neutrino species with standard couplings to the Z boson. The comparison assumes one such neutrino per family.
* **Weak mixing.** One family gives [the ratio of charge traces](Physics/Cascade/Gauge.lean#L627-L636) $\mathrm{tr}(T_3^2)/\mathrm{tr}(Q^2)=3/8$. At the Z mass the [Particle Data Group](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-standard-model.pdf#page=23) gives $\sin^2\hat\theta_W=0.23122\pm0.00006$ in the $\overline{\mathrm{MS}}$ scheme. Connecting the two would take a relation between the traces and the gauge couplings at a specified scale, followed by their evolution to the Z mass.
* **Thermal radiation.** The [Bose–Einstein occupation factor](Physics/Quantum/Bosons.lean#L724-L741) for a scalar field also appears in the blackbody spectrum of photons. [COBE/FIRAS](https://arxiv.org/abs/astro-ph/9605054) found that the microwave background’s root-mean-square deviation from a blackbody was below 50 parts per million of the peak brightness.

## Information lost on the way to geometry

In this law the metric is an output. The [second corollary](Physics/Cascade/Equations.lean#L275-L282) fixes a pairing. The [local geometry](Physics/Frame/Geometry.lean#L16-L19) is a frame and a connection at each event, and the metric is [computed from the frame](Derivations/ObserverMetric.lean#L20) afterwards. Each step below leaves something out.

| Step | Information lost | Recovery |
| --- | --- | --- |
| The matrix of eight modes to its currents | [9 of 64 coordinates](Determination.lean#L793-L795) remain hidden even after [fourteen events](Derivations/FourteenEvents.lean#L202-L206) recover all 55 that currents can show | [First derivatives of one field factor](Derivations/Moments.lean#L161-L164), or [nine measurements after a pulse](Determination.lean#L807-L810) |
| The motion $D$ of the modes to its square | [The sign of each frequency](Physics/Cascade/Consequences.lean#L232-L237) | $D$ itself |
| The frame at an event to the metric | [A Lorentz transformation](Derivations/ObserverMetric.lean#L24-L27). There are [six continuous directions](Derivations/FrameSigns.lean#L138-L142) and two signs, time orientation and handedness. | The frame itself |
| Curvature to Ricci | [10 of 20 numbers](Derivations/TidalSample.lean#L199-L202) | [Ten tidal measurements](Derivations/TidalObservers.lean#L113-L117) |
| All of space to one observer’s past, at $H=0$ | [A wave that has yet to arrive](Derivations/VacuumWave.lean#L329-L337) | The rest of space |

[Weyl used frames](https://arxiv.org/abs/hep-ph/9609230) to bring the electron into general relativity in 1929, and [Einstein–Cartan theory](https://arxiv.org/abs/gr-qc/0606062) keeps them. A [standard definition of spacetime](https://arxiv.org/abs/gr-qc/0609119) specifies a time orientation as well as a metric. There is also a [proposal involving fermions](https://arxiv.org/abs/1206.3903) for distinguishing frames with the same metric.

I propose that the frame is the physical object and the metric is a summary of it. The vacuum equation leaves both signs open. [Reversing any of the four axes](Derivations/FrameSigns.lean#L87-L94) of a solution gives another solution at the same scale with the same metric. The law does [fix the sign of $D$](Physics/Cascade/Consequences.lean#L224-L226). Could that fix the two signs of the frame? I would start with a [pair of modes](Derivations/MetricTime.lean#L181-L190) whose order decides whether one component of a metric grows or shrinks.

## Temperature and entropy

In thermodynamics, $1/T$ is the rate at which entropy changes with energy. I propose that temperature has the same meaning in the vacuum.

The law specifies each thermal state by the [KMS boundary condition](Physics/Thermal/Boundary.lean#L229-L235) at inverse temperature $\beta=1/T$. There are [three equivalent conditions](Derivations/ThermalReturn.lean#L191-L202) at every $\beta>0$. One of them balances each transition against its reverse with an unknown weight. For a normalized state $\varphi$, a transition $y$ of frequency $\nu$ and any observable $x$,

$$
\varphi(xy)=w(\nu)\varphi(yx).
$$

The weight decreases strictly and satisfies $w(u+v)=w(u)w(v)$. This requires [an exponential weight](Physics/Thermal/Boundary.lean#L64-L86) $w(\nu)=e^{-c\nu}$ for a unique $c>0$. [Balance fixes the state](Physics/Thermal/Boundary.lean#L88-L99). In one mode the entropy changes with the mean energy at [the rate $dS/dE=\beta$](Derivations/ThermalReturn.lean#L135-L143), which gives $c=\beta$. Any mode will do.

In the vacuum, for $H>0$, a freely falling observer finds $T=H/(2\pi)$. We still have to say which entropy changes with which energy.

The [heat capacity identity](docs/ThermalReconstruction.md) for every mode and pair at every positive temperature, the half-occupation limit at high temperature and the symmetries of the evolution together fix the state. I can see why symmetry matters in just eight modes. A second stationary state gives the same probabilities for every finite pattern of occupations. The [transition between two arrangements of four particles](Derivations/StationaryCoherence.lean#L352-L372), both with energy 28, tells them apart.

## Mass, frequency and curvature

Up to a positive factor, the scalar field correlation on the unit four-sphere is $(-\Delta+s)^{-1}$, with a [positive shift](Physics/Cascade/Mass.lean#L27-L31) $s$ where a squared mass would stand. When its diagonal matches the products of adjacent fermion weights, the [selected shift is 2](Determination.lean#L680-L683). At nonzero $H$ the corresponding term is $2H^2$, [one sixth of the scalar curvature](Derivations/MassReading.lean#L130-L136). This is familiar from a [conformally coupled massless field](https://arxiv.org/abs/gr-qc/9707062).

The Weyl field on the unit three-sphere has a [lowest absolute frequency of $3/2$](Physics/Cascade/Consequences.lean#L238-L245). Couple it to its mirror image with a constant $m$ and [the squared operator is $D^2+m^2$](Physics/Cascade/Mass.lean#L22-L29). Start with the first component alone. The [initial rate of the second](Derivations/MassReading.lean#L20-L23) is $-im$ times the first. All solutions return together, up to the same phase, [exactly when $m=0$](Derivations/MassReading.lean#L91-L95). An individual mode can still return on its own.

For nonnegative mass, $E=mc^2$ is [the energy at zero momentum](Derivations/MassReading.lean#L202-L214). Each [mode of the unit three-sphere](Derivations/MassReading.lean#L216-L226) lies above it.

A third mass, $M$, appears as [a constant of integration](Derivations/Gravity.lean#L148-L158) in the vacuum outside a static round body. Let $K$ be the curvature in the plane tangent to the sphere of radius $r$. Then [$M=r^3(K-H^2)/2$](Derivations/MassReading.lean#L168-L183), measured as a length. At fixed $H$ and $r$, the [Ricci components in the corresponding orthonormal frames](Derivations/Horizons.lean#L57-L65) are independent of $M$. The ten curvature components lost in the Ricci contraction carry the mass.

I propose that the mass of a body is a property of curvature. The law [allows every positive shift with every vacuum geometry](Physics/Cascade/Consequences.lean#L208-L214). What would relate a field’s frequency to the exterior mass $M$ of the body it helps form?

## Backreaction

In the usual account matter produces curvature and also responds to it. I think the first of these can be described by one matrix that appears in two places. At one event Einstein’s equation fixes half of the curvature.

| Part of the curvature | Numbers | Determining data |
| --- | --- | --- |
| Ricci without its trace | 9 | The source without its trace |
| Scalar curvature | 1 | [$H$ and the trace of the source](Derivations/Backreaction.lean#L69-L73) |
| Tidal part, including $M$ | 10 | [Ten tidal measurements](Derivations/TidalObservers.lean#L113-L117) beyond the Ricci tensor |

The eight modes also have nine numbers of their own, in the matrix that their currents cannot show. [Each curvature gives one such matrix](Derivations/MatterDuality.lean#L94-L97), written in the frame at that event. [Every such Hermitian matrix comes from a curvature](Derivations/Backreaction.lean#L94-L97).

In vacuum [the curvature’s matrix is zero and the scalar curvature is $12H^2$](Derivations/Backreaction.lean#L53-L57). A source without a trace [makes the curvature’s matrix $k$ times its own](Derivations/Backreaction.lean#L84-L89), where $k$ is the strength of the coupling. Over a connected region, that relation and conservation of the source [give Einstein’s equation up to one constant](Derivations/Backreaction.lean#L104-L110). This is the known [trace-free form](https://arxiv.org/abs/1008.1196) of the equation.

[Every geometry in the vacuum table has a zero hidden curvature matrix](Derivations/Backreaction.lean#L152-L157). My proposal is to use the matrix of the fields as a source. That adds a relation between the two matrices.

There is [an exact solution](Derivations/Backreaction.lean#L203-L208) at $H^2=1/2$ on Einstein’s static universe of unit radius, with the two modes of frequency $-3/2$ filled and a quarter of the identity subtracted. The equation fixes [only the product of this matrix with $k$](Derivations/Backreaction.lean#L181-L186). The normalization and the source for a full quantum state are still to be found.

## Matter as a source

Suppose the cosmological term $\lambda$ could vary from place to place, with $\mathrm{Ric}=\lambda(x)g$. On a smooth connected region the equation [forces it to be constant](Derivations/FixedLambda.lean#L199-L201). In the law it is $3H^2$. It will be interesting to dig into what that means for measurements of dark energy in a universe containing matter.

In the [sourced equation](Derivations/FixedLambda.lean#L39-L41), a differentiable source on a smooth connected region obeys [the exchange identity](Derivations/FixedLambda.lean#L159-L162) $\nabla_\mu T^\mu{}_\nu=\partial_\nu\lambda$. The cosmological term is [constant exactly when the source is conserved](Derivations/FixedLambda.lean#L185-L187).

For a fixed geometry and conserved sources, the division between source and cosmological term has exactly one free constant. Subtracting two such equations gives $T_2-T_1=(\lambda_2-\lambda_1)I$, and both coefficients are constant. Conversely, adding $c$ to $\lambda$ and $cI$ to the source preserves the equation and conservation.

A traceless source fixes that constant. In four dimensions the trace of the equation is $-R+4\lambda=0$, so the scalar curvature $R$ fixes $\lambda$.

The transition between two adjacent modes can also act as a source. In the moving case the equation [determines the radius of a closed Friedmann universe](docs/QuantumSource.md#recovering-the-radius), and [a uniform limit at small energies](docs/StepSixMatter.md) gives the same equation.

## Some classic problems

| Problem | Mathematical result | Further investigation |
| --- | --- | --- |
| Four dimensions, one of them time | [One rule for every dimension](Derivations/FourDimensions.lean#L91-L100), with one time direction in each, selects [four](Derivations/FourDimensions.lean#L899-L900). The [tangent metric](Physics/Frame/Geometry.lean#L31-L36) and the [determinant from the eight modes](Physics/Cascade/EightGeometry.lean#L333) give the same signature $(-,+,+,+)$. | Which other comparisons give the same answer? |
| The Standard Model | Eight modes give the [gauge group and charges](Physics/Cascade/Gauge.lean#L642-L652), three families and [cancellation of the charge traces](Determination.lean#L755-L758). | Which fields realize these representations? Do the [81 opposite roots](CASCADE.md#charges-and-families) belong to their antiparticles? How do the strong and weak fields evolve with sources? |
| Dark energy | On a [smooth connected region](Derivations/FixedLambda.lean#L33-L37) the vacuum equation [forces the cosmological term to be constant](Derivations/FixedLambda.lean#L199-L201). | Why are the matter and dark energy densities comparable today? |
| Vacuum energy | At a given scale and metric, the [vacuum equation](Physics/Cascade/Geometry.lean#L26-L28) fixes the Ricci tensor. [Waves with the same Ricci tensor](Derivations/VacuumWave.lean#L208-L213) can have different tidal forces. | How does the energy of a quantum state contribute to curvature? |
| Quantum gravity | At the scale $H$ of the classical vacuum curvature, the [commutator of two displacements](Physics/Cascade/Consequences.lean#L100-L115) has coefficient $-H^2$. | What would a quantum state of geometry be in this description? |
| Measurement | The field evolution is reversible. Successive [Bayesian updates](Physics/Cascade/Consequences.lean#L367-L372) of a probability table combine into one. | How does one outcome become a record? |
| Black hole information | The [field evolution](Physics/Quantum/Field.lean#L404-L412) has an inverse. Two vacuum solutions can [agree along one observer’s entire past](Derivations/VacuumWave.lean#L329-L338) and differ later. | What can an observer recover as a black hole evaporates? |
| Dark matter | The [family representation](Determination.lean#L745-L750) contains six neutral singlets. | Could any of them carry mass, gravitate and have the right abundance? |
| Matter over antimatter | The field evolution [keeps every occupation fixed](Derivations/ResolvedTransport.lean#L38-L41), so it cannot create an imbalance. | Where did the imbalance come from? |

## Coda

I hope this will be a base on which we can build a better understanding of reality. The same structure appears in every system where a consistent inference can be drawn, and I believe it does so for a reason.

The proof can be simplified further, and the structure applied in a surprising range of areas. I look forward to seeing what we all build together.

## Acknowledgements

First and foremost, I would like to thank my wife and children for supporting me through the late nights and imposter syndrome while I was building this.

To my team, thank you for your input and patience on this, and time to kick on! To my friends who supported me through the ups and downs, I am most grateful. I know I can be infuriating at times, but I work hard!

This work was built on that of a huge number of mathematicians and physicists (same thing maybe now!), all of whom have been trying to peek into the structure of reality. I hope this helps them go further.

While the core was manual and painful, I would like to thank my team for helping build the Logos harness, which helped augment my rusty mathematical abilities, and the teams at OpenAI, Google, SpaceXAI, Anthropic and DeepSeek, all of whose models were used in the process of building this. No model was hurt in the process. They all seemed pretty happy, if bemused.

Finally, thank you for reading this. I hope you can take it and extend it forward.
