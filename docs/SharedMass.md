# Must all masses have the same scalar dependence?

**The answer depends on how a species is identified.** A fixed spectral species, observed with the common physical momentum law, has a forced mass profile. So do the masses within the homogeneous doublet construction. The six steps alone do not impose either description on every source of inertia.

For positive differentiable functions of a scalar $x$ on the real line, the statement to test is

$$
\exists f>0,\ \exists g_i>0,\quad m_i(x)=g_i f(x)\quad\text{for all }i,x .
$$

This allows different masses. It requires constant ratios wherever the comparison is made. Merely writing every mass as a function of the same scalar is weaker. In particular, $e^x$ and $e^{3x}$ use the same argument and have a varying ratio.

| What is held fixed? | Lean result | Consequence |
| --- | --- | --- |
| The run, heat generator, sample geometry and plane tests | [MassSections](../Derivations/MassSections.lean) | Any positive pointwise assignment can be selected from the retained family. |
| A fixed nonzero Dirac solution and momentum $\omega/a$ | [SpectralRatios](../Derivations/SpectralRatios.lean) | The clock rate is $1/a$ and the proper mass is $\mu/a$. |
| A fixed family matrix and a homogeneous, spin-covariant doublet extension | [SharedDoublet](../Derivations/SharedDoublet.lean) | All singular masses scale with the radius of the doublet. |
| The original scalar response measured separately in each input polarization | [MassResponse](../Derivations/MassResponse.lean) | Under ray continuity and vanishing at zero this forces the normalized Gram law, even without assuming homogeneity. |
| Just the average of two sector responses | [TraceFreedom](../Derivations/TraceFreedom.lean) | The exact scalar energy and its derivative can coexist with different mass slopes. |
| One scalar, two evolving spinors, one gravitational coefficient and sourced Einstein equations | [ScalarPulse](../Derivations/ScalarPulse.lean) | In a specified extension the mass ratio changes from $1/2$ to $2/5$. |

## What MU selects

[MU](../Physics/Inference/Patterns.lean#L28) gives a unique [run](../Determination.lean#L532-L544). Its [assembled law](../Physics/Cascade/Equations.lean#L1279-L1287) contains a **set** of scalar correlations at each scale. It also fixes the vacuum patches, plane data, motion and thermal family. It contains no extra map identifying each material species with a chosen element of that set as a background scalar varies.

This matters even when working with the full operator and plane tests.

1. [Step five](../Derivations/Universality.lean#L250-L266) retains the full massive covariance family. At unit inverse amplitude and positive gap $\mu$, the coefficient at eigenvalue $\lambda$ is $1/(\lambda+\mu^2)$. One coefficient then suffices to identify the same covariance across scales. Without fixing the amplitude, the original two readings are needed.
2. [Step six](../Derivations/Universality.lean#L276-L289) returns the same plane data for every retained covariance on the same accepted patch. The signed matching test for a chosen normalized covariance reads $\mu^2$. The adjacent-beat record singles out $\mu^2=2$.
3. `MassSections.underMU` proves that in the unique run, for **every** positive function $M(x)$ there is a unique choice $C(x)$ with that normalized reading, available at every scale. Each choice has the common heat generator, the same plane test, the signed mass match and a well-posed constant-mass Dirac problem for each fixed $x$. For example, selecting gaps $1$ and $1+H^2$ at scale $H$ respects the sign symmetry and gives identical labels at zero but different ones at one.

These are choices **within** one table. No scalar trajectory follows by choosing a different covariance at each point. Conversely, keeping a fixed normalized covariance fixes its conformal mass. The scale $H$ indexing the table, the radius $a(t)$ of a spacetime model, and a local scalar value $x$ are distinct variables.

## How a fixed species acquires a common clock

[The clock proof](../Derivations/SpectralRatios.lean) starts with any nonzero strong Dirac solution of constant conformal mass $\mu$. Each species may initially have its own differentiable time change $\eta(t)$. Projecting onto a signed Weyl mode gives the pair of coefficients $(\eta'\omega,\eta'\mu)$. A nonzero projected state and its first derivatives uniquely recover both real coefficients. This uses complex amplitudes including phase. Conservation of norm ensures there is an occupied mode at every instant.

Require the same projected evolution to have physical momentum $\omega/a(t)$ and proper mass $M(t)$. Since the signed frequency is nonzero, identification of the coefficients forces

$$
\eta'(t)=1/a(t),\qquad M(t)=\mu/a(t).
$$

The converse holds as well. For positive common $a$, the clocks of two species differ by a constant and $M_i/M_j=\mu_i/\mu_j$ for $\mu_j>0$. On the [beat-calibrated background](../Derivations/BeatCalibration.lean) one has $\phi=q/a$, so the result takes the form $M_i=(\mu_i/q)\phi$. This is a statement about test solutions. The scalar identification uses that particular background. It gives no independent proof that every body couples to a spatially varying scalar in this way.

## What fixes the doublet mass law?

Let $s=\lVert z\rVert^2$ for a complex doublet $z$, let $Y(z)$ be a rectangular insertion and write $G(z)=Y(z)^\dagger Y(z)$.

### Fixed shape

[The original extension](../Derivations/DoubletMap.lean) fixes a pole, intertwines the spin action and requires real degree-one homogeneity. In this class [the full input Gram](../Derivations/SharedDoublet.lean) scales with $s$. For any fixed family matrix, all three singular masses at $z$ equal their reference values at radius $1/2$ multiplied by $2\sqrt{s}$. Each squared mass occurs ten times in the lifted characteristic polynomial, counting multiplicities. This includes zero masses.

Even if the family matrix $B(z)$ changes, this **spectrum** scales as above exactly when the characteristic polynomial of $B(z)^\dagger B(z)/2$ stays fixed away from zero. The whole Gram scales exactly when that matrix stays fixed. The difference permits moving eigenvectors without changing mass ratios.

### Inferring the radial law from the response

[BeforeProjection](../Derivations/BeforeProjection.lean#L92-L114) already gives a response $(s-1)z$ with unique event-normalized primitive $(s-1)^2/4$. What if the mass law has to reproduce its work?

[MassResponse.work_iff](../Derivations/MassResponse.lean#L179-L187) starts with any finite rectangular $Y$, continuous along rays and vanishing at zero. For polarization $v$ measure

$$
E_v(z)=\frac{v^\dagger(G(z)-2I)^2v}{16}.
$$

For one pre-projection axis, require the directional derivative at every $z$ in every direction $w$ to be $\lVert v\rVert^2\,\mathrm{Re}\langle(s-1)z,w\rangle$. Only the finite set of polarizations $e_i$, $e_i+e_j$ and $e_i+\mathrm{i}e_j$ is needed. The base points and directions are still unrestricted.

Lean proves that this test is **equivalent** to $G(z)=2sI$. It does not assume radial homogeneity. Integrating the work and using polarization first fixes $(G-2I)^2=4(s-1)^2I$. Algebra alone leaves two possible eigenvalues, $2s$ and $4-2s$. [The continuity argument](../Derivations/RadialFreedom.lean) excludes the second branch by starting at zero on the inside and at large radius, where it would be negative, on the outside. The two branches coincide at $s=1$. For spin-covariant insertions the zero value follows from the symmetry.

This identifies a sufficient and necessary **measurement condition for the normalized Gram law**. The further assertion that every physical sector must supply this work is an extra identification.

### Why weaker tests fail

- [A cubic insertion](../Derivations/RadialFreedom.lean) multiplies the original by $s$. It can be written using the original pre-projection response, and it preserves the unit orbit, spin action, unit phases and charge mask. Its normalized squared mass is $2s^3$. It violates degree-one homogeneity, covariance under arbitrary complex rescalings and the full work test. At neutral radius two the radial energy derivative is $6048$ versus the required $6$.
- [Two sectors with exact average work](../Derivations/TraceFreedom.lean) have positive squared masses $G_+(s),G_-(s)$ away from zero. They satisfy $G_\pm(0)=0$ and $G_\pm(1)=2$. Their averaged residual energy is **exactly** $(s-1)^2/4$ for every doublet, even before taking the normalized trace. Their individual slopes at $s=1$ are $158/65$ and $94/65$. Agreement of the whole averaged response cannot distinguish the two profiles.
- [The scalar fluctuation](../Derivations/ScalarFluctuation.lean) supplies another distinction in the original doublet dynamics. The exact translation perturbation solves the linearized radial equation. Its coefficient $3r^2-1/4$ and the fermionic squared gap $2r^2$ agree at nonzero equilibrium. Along the same moving pulse their ratio decreases from $5/4$ to $1$ on an interval where both are positive. The first quantity is an instantaneous stiffness. Identifying it with a particle rest mass would require a separate argument.

## A coupled test with one scalar and two spinors

Pointwise freedom alone does not show that different responses survive dynamics. [ScalarPulse](../Derivations/ScalarPulse.lean) therefore adds explicit matter equations on the unit static cylinder. Write $s(t)=1/\cosh t$ in this section. Take

$$
\phi(t)=\frac{\log\cosh t}{\sqrt5},\quad
M_1(\phi)=e^{-\sqrt5\phi},\quad M_2(\phi)=2,
$$

$$
W(\phi)=\frac{1-M_1(\phi)^2}{5}+\max(4M_1(\phi)^2-6,0)^3.
$$

The potential is globally $C^2$ and bounded below by $-1/5$. The added term vanishes near the entire trajectory. Both modes have signed momentum $k=-3/2$. Their chiral amplitudes are

$$
\psi_1(t)=\frac{e^{-3it/2}}{\sqrt{10}}
\begin{pmatrix}s(t)\\3-i\tanh t\end{pmatrix},
\qquad
\psi_2(t)=\frac{e^{-5it/2}}{\sqrt5}
\begin{pmatrix}1\\2\end{pmatrix}.
$$

[SpinorLift](../Derivations/SpinorLift.lean) lifts the real four-component evolution to strong spinor solutions on an actual Weyl mode and proves that projection recovers the amplitudes. Both norms are one. With $X_i$ twice the real chiral overlap, the scalar solves

$$
\ddot\phi=-W'(\phi)-M_1'(\phi)X_1-M_2'(\phi)X_2.
$$

The first sector transfers energy to the scalar for $t>0$. The second has zero scalar charge and contributes to gravity. In the isotropic stress prescription of [MassWork](../Derivations/MassWork.lean) and [MassExpansion](../Derivations/MassExpansion.lean), total density and pressure are $43/10$ and $7/10$. The sourced Einstein equation for the computed frame holds exactly for $\kappa=2/5$ and $\Lambda=32/25$. Yet

$$
\frac{M_1(\phi(0))}{M_2}=\frac12,\qquad
\frac{M_1(\phi(\log 2))}{M_2}=\frac25 .
$$

`ScalarPulse.underMU` combines this example with the unique run. Each instantaneous mass has an available normalized spectral match at every scale. The first species changes its spectral label, and `no_reclock` proves it cannot be obtained by re-timing a fixed conformal solution at the specified momentum. Neither species is selected by the adjacent-beat record along this trajectory.

The [static cylinder](../Derivations/StaticDust.lean) is a **sourced extension**, outside the vacuum patch family. The scalar potential, mass functions and isotropic stress prescription are inputs. This is a counterexample to deriving a common factor from the listed matter and gravity tests. It gives no competing vacuum law and leaves the fixed-species result intact.

## Connection to free fall

[ScalarCharge.family](../Derivations/ScalarCharge.lean) proves for any nonempty family of positive differentiable mass functions on the real line that

$$
\left(\forall i,j,\ \alpha_i=\alpha_j\right)
\quad\Longleftrightarrow\quad
\exists f>0,\ g_i>0,\ \forall i,x,\ M_i(x)=g_i f(x),
\qquad \alpha_i=\frac{M_i'}{M_i}.
$$

The same $\alpha_i$ is measurable in two conditional models. With the pressure defined at fixed proper mass, the scalar source is $J_i=\alpha_i(\rho_i-3P_i)$ and the matter continuity equation has transfer $\dot\phi J_i$. The identity remains meaningful when the trace vanishes. With the [lapse Hamiltonian](../Derivations/FreeFallTest.lean) at rest and unit local lapse, the acceleration is $-G-c^2\phi'(x)\alpha_i(\phi(x))$. Equal charges therefore imply identical sets of position histories for **any** common spatial scalar profile and lapse, by rescaling momentum. A shared nonzero charge can still contribute a common force.

The homogeneous cylinder example tests time evolution. For a separate spatial test, [RadialFall](../Derivations/RadialFall.lean) takes the doublet $z(x)=e^x z_0$ with unit $z_0$. The linear and cubic maps give positive Gram roots $\sqrt2 e^{dx}$ with $d=1,3$. At $x=0$ their covariances coincide and both give the adjacent-beat record. At other positions each remains an available pointwise choice. Setting $c=N=1$ gives exact solutions to both Hamilton equations,

$$
x_d(t)=-\frac{\log\cosh(dt)}{d},\qquad p_d(t)=-\sqrt2\tanh(dt).
$$

They start at the same position at rest and accelerate at $-1$ and $-3$. The example assumes the spatial profile and identifies the Gram roots with Hamiltonian masses. The difference comes from those scalar responses. This calculation alone says nothing about an observed violation of metric free fall.

## What remains to prove

A universal physical claim needs a rule identifying every physical species, including composite bodies, with the protected class. The fixed-sector proof suggests testing what transports the same spectral label through interactions. The work proof suggests testing whether every sector must individually realize the recovered response. A common scalar argument, a common gravity coefficient and even exact averaged scalar work do not supply either rule.

The [symbolic checks](../exploration) use SymPy 1.14. The [139 public theorems](../Replay.lean#L302-L373) in these eleven modules are included in the independent Lean dependency audit and kernel replay. See [verification commands](Necessity.md#checking-the-results).
