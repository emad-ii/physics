# The transition probability fixes the radius at unit magnetic normalization

Two adjacent Weyl modes of a [solution](../Derivations.lean#L253-L260) give two intensities, $q$ and $q^2$, from one transition probability $q$. For the moving family below, the mixed Einstein equation singles out the square.

The [six corollaries](../CASCADE.md#the-six-corollaries) give the vacuum solutions. For the [mixed Einstein equation](../Derivations/QuantumSource.lean#L154-L158), take the stress of a unit magnetic triad with intensity $\alpha q+\beta q^2$, where the two constants are not both zero. For a moving transition with the diagonal Ricci tensor of a closed FLRW geometry, the equation forces $\alpha=0$ and determines the positive radius at every time.

## Two measurements of one signal

Let $a_i,a_j$ lower two modes whose gaps differ by one and put $X=a_i^\dagger a_j$. Let $P$ and $A$ be the [projections](../Derivations/GravityFlow.lean#L33-L38) onto eigenvalue $1$ of $i(X-X^\dagger)$ and $X+X^\dagger$. Hold $P$ fixed and evolve the signal projection $A$ with the field flow to the [clock angle](../Derivations/Settling.lean#L39-L40) $\arctan\sinh(Ht)$. The [operator identities](../Derivations/QuantumSource.lean#L31-L37) hold before taking expectations.

$$
P A^2 P=qP,\qquad (P A P)^2=q^2P,\qquad
P A(1-P) A P=q(1-q)P.
$$

Squaring the signal first gives $q$. Restricting it to the probe first and then squaring gives $q^2$. At every finite time [their difference](../Derivations/QuantumSource.lean#L74-L78) is strictly positive on the probe subspace.

For Fermi odds $x,y$, the [probe expectation](../Derivations/ThermalProbe.lean#L53-L57) is $(x+y)/(2(1+x)(1+y))$. Its [positivity](../Derivations/ThermalProbe.lean#L75-L78) permits conditioning at every positive temperature. Division by that expectation leaves [the same intensity](../Derivations/QuantumSource.lean#L62-L64) at every temperature. The probe stays fixed as the signal evolves. By itself, the [equilibrium expectation](../Derivations/QuantumSource.lean#L89-L93) of a single observable evolving under its own flow is constant in time.

## Recovering the radius

Let $t$ be proper time. The [clock and adjacent pair](../Derivations/GravityFlow.lean#L184-L210) give

$$
q(t)=\frac{1}{1+\exp(mt)},\qquad q'=-mq(1-q),\qquad m=2\delta H,\quad \delta=\pm1.
$$

Here $H$ sets the clock rate. The index `h` of the underlying field can be any real number. Take $m\ne0$ and constant real coefficients $\alpha,\beta$, at least one nonzero. Use the [mixed source](../Derivations/QuantumSource.lean#L113-L122)

$$
T^a{}_b=F\,\mathrm{diag}(-3,1,1,1)/2,\qquad F=\alpha q+\beta q^2.
$$

The coefficients include the coupling. The tensor multiplying $F$ is the stress of a unit magnetic triad. For the square, the three measured magnetic fields give this stress component by component.

Start with an arbitrary [positive twice differentiable radius](../Derivations/InverseSource.lean#L27-L34) $a$ on the real line. Specify the diagonal mixed Ricci components of a closed Friedmann–Lemaître–Robertson–Walker geometry with spatial curvature normalized to $+1$. Write $b=a'/a$, $z=a^{-2}$ and $L=\Lambda^2$ in the notation of `recoverScale`. The coefficient of the metric is $3L$. Requiring the sourced equation at every event gives

$$
b^2+z=L+F/2,\qquad b'+b^2=L-F/2.
$$

Differentiating the first equation and using $z'=-2bz$ gives $F'=-4bF$. Since $q>0$, this yields a [constraint valid even at zeros of the intensity](../Derivations/SourceEvolution.lean#L33-L35).

$$
4(\alpha+\beta q)b=m(1-q)(\alpha+2\beta q).
$$

A second differentiation eliminates $b$. The resulting [quartic](../Derivations/SourceEvolution.lean#L61-L68) vanishes throughout $0<q<1$. Five exact evaluations determine the coefficients needed in the proof. The alternative $\alpha=-m^2/2$ requires $b^2+z=0$ at $q=1/2$, contradicting $z>0$. The [inverse theorem](../Derivations/InverseSource.lean#L77-L85) gives

$$
\alpha=0,\qquad \beta=m^2/2,\qquad L=m^2/4,\qquad
z=(m^2/2)q,\qquad b=m(1-q)/2.
$$

At [unit magnetic normalization](../Derivations/InverseSource.lean#L92-L95), $\beta=1$, this fixes $H^2=L=1/2$ and $a^{-2}=q$. The [existence proof](../Derivations/InverseSource.lean#L103-L109) constructs from every solution a pair and one regular cylinder that satisfy the full mixed equation, including its off-diagonal components, at every positive temperature.

### Reconstruction in a given frame

On the [projected frame](../Derivations/GravityFlow.lean#L243-L250), [two events with distinct probabilities](../Derivations/QuantumSource.lean#L206-L211) suffice. The fit is equivalent to $H^2=L=1/2$, $\alpha=0$ and $\beta=1$. At [zero clock rate on that frame](../Derivations/QuantumSource.lean#L239-L245), $q=1/2$ throughout. The fit is then equivalent to $L=1/4$ and $2\alpha+\beta=2$. Only one linear combination of the two weights is fixed.

## Keeping the temperature dependence

A second calculation starts from the eight-mode thermal covariance $C$. For inverse temperature $\beta_{\mathrm{th}}>0$ write $f_g=(1+\exp(\beta_{\mathrm{th}}g))^{-1}$ and $\Delta=f_{3/2}-f_{5/2}>0$. Among scalar subtractions, [being hidden from the currents](../Derivations/ThermalSource.lean#L54-L56) fixes $C_0=C-\mathrm{tr}(C)I/8$. The [signed contrast](../Derivations/ThermalSource.lean#L45-L46) has six entries $-\Delta/4$ and two entries $3\Delta/4$. Multiplying by the chosen redshift factor $z^2$ gives [first moments](../Derivations/ThermalSource.lean#L137-L141) with intensity $\Delta z^2$.

On the moving [projected geometry](../Derivations/ThermalSource.lean#L160-L165) the fit requires $H^2=L=1/2$ and $\kappa\Delta=1$. Since $\Delta$ tends to zero at high temperature, the [required coupling](../Derivations/ThermalSource.lean#L176) varies across the family. On a [local vacuum solution](../Derivations/ThermalSource.lean#L191-L197) with nonzero redshift, the comparison forces the coupling and the metric shift both to vanish.

At the calibrated clock rate, multiply every frame vector by a constant $c>0$. In [the rescaled frame](../Derivations/ThermalGeometry.lean#L34-L43) proper time is $p_0/c$ and $z=c^2 q(p_0)$. Curvature scales by $c^2$ and the proposed source by $c^4$. At each event the [exact condition](../Derivations/ThermalGeometry.lean#L85-L91) becomes

$$
L=c^2/2,\qquad \kappa\Delta c^2=1.
$$

For unit coupling $c=1/\sqrt{\Delta}$. This gives a [regular Levi-Civita geometry for each state](../Derivations/ThermalGeometry.lean#L123-L132), using temperature in the units of the original field flow.

## Verification

From the repository root, build the two endpoints and replay all 32 public theorems of the six modules with their dependencies. The [full verifier](../CASCADE.md#verification) includes the same proofs and controls.

```sh
lake run cacheDeps
lake build +Derivations.InverseSource:olean +Derivations.ThermalGeometry:olean
lake env lean -j1 --run Replay.lean --quantum-source
```
