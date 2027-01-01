# Which mass results are necessary?

An `Entailment.run` fixes the original comparison data. A theorem about every run can still quantify over an extra matter law, a metric on the gauge coordinates or a prescribed background. To test necessity, keep the run fixed where possible, identify those additional choices and vary them. A counterexample within an extension tests the stated assumptions of that extension. It leaves uniqueness of the original run intact.

| Question | What is forced | What remains a choice |
| --- | --- | --- |
| Do bodies fall together? | Nonzero normalized dust follows geodesics under the sourced Einstein equation with constant $\Lambda$. In the lapse model equal release readings everywhere are equivalent to proportional mass profiles. | The source law, common metric coupling and spatial dependence of each species' mass |
| Does a gap persist? | A sub-barrier energy bound protects the gap in the fixed potential. A settling solution under the hypotheses below has $\lvert\phi_\infty\rvert=1$. | The potential law, initial data, background and convergence |
| Why three different family masses? | The original normalized pole gives three equal squared masses. Charge compatibility alone permits arbitrary triples after changing the pole. | The family matrices and their relative basis |
| Is the coupled scalar potential bounded below? | Infinitely many $C^2$ completions preserve both exact solutions. Global analyticity and exact agreement along either trajectory preclude a lower bound. | Regularity away from the sampled values and dynamical stability |
| Is the weak mixing angle fixed? | The unweighted signed-kernel trace gives $3/8$. Equal coupled trace norms turn it into a mixing fraction. | How the kinetic terms are normalized across the colour and weak blocks |

## 1. Three tests of the equivalence principle

### Dust motion

[We start with stress conservation](../Derivations/DustMotion.lean). On a smooth patch, assume a constant cosmological term and a source of the form $T^i{}_j=\rho u^i u_j$ in the sourced Einstein equation. For differentiable density and velocity with $u\cdot u=-1$, the contracted identity gives

$$
0=\nabla_i T^i{}_j=u_j\nabla_i(\rho u^i)+\rho u^i\nabla_i u_j .
$$

The acceleration is orthogonal to $u$. Contracting with $u$ therefore gives continuity. Wherever $\rho\ne0$ the remaining equation is $\nabla_u u=0$. `DustMotion.geodesic` derives both equations without supplying a trajectory. For conserved perfect-fluid stress, `euler` gives $(\rho+P)a_j=-\nabla^\perp_j P$. A pressure gradient can move the fluid away from geodesic motion. Conservation of a total stress need not give separate conservation for each interacting species.

The [static unit cylinder](../Derivations/StaticDust.lean) realizes these hypotheses. Allowing the cosmological term and dust density to vary at first, the equation and future normalization force $\Lambda=1$, $\rho=2$ and the comoving velocity in the chosen units. `StaticDust.joint` includes a unique all-time integral curve through every chart event for that velocity field.

### Passive and inertial response

[The particle test](../Derivations/FreeFallTest.lean) uses the existing dispersion relation with a specified static lapse in one spatial dimension,

$$
\mathcal H(x,p)=N(x)c\sqrt{p^2+m^2c^2}+U(x).
$$

At release from rest use $N=1$, $N'=G/c^2$ and $U'=F$. The derivative of velocity with respect to momentum is $1/m$. The spatial derivative of energy is $mG+F$. Hamilton's momentum equation gives the derivative of Hamiltonian velocity as $-G-F/m$. The gravitational contribution cancels the inertial coefficient because the lapse multiplies the whole local energy.

There is a stronger test with $U=0$ and differentiable positive proper mass $M(x)$. Under **both** Hamilton equations, `profile_release` gives

$$
x''=-G-c^2\frac{M'(x)}{M(x)} .
$$

For two species $M,B$ compare the local release formulas at every point with the same gravitational gradient. Equality is equivalent to $(M/B)'=0$ and hence to $M=kB$ for a single positive constant $k$ on the real line. This is `universal_iff`. It concerns the readings, without assuming a release trajectory exists through every point.

The converse has content at all velocities. Replacing $(B,p)$ by $(kB,kp)$ scales the Hamiltonian and its position derivative by $k$ while preserving velocity. `transport` maps solutions of both Hamilton equations in this way. `histories` and `same_fall` give identical sets of position histories, for any common lapse. Thus species can share a varying mass factor and fall together while **both** experience an extra acceleration. Agreement with the pure metric release value $-G$ additionally requires the local mass gradient to vanish.

The original general particle Hamiltonian permits a potential $BGx$ independent of inertial mass. `arbitrary` gives actual trajectories released from the same point at rest with acceleration $-(B/m)G$ for any ratio. This tests the freedom of an external potential. It does not identify every such potential with gravity.

[Shared mass profiles](SharedMass.md) tests whether the required proportionality follows from MU. It separates fixed spectral species, individual doublet responses and more general couplings to one scalar. The last case includes two explicit spinor solutions with a varying mass ratio in a sourced spacetime.

### Active gravitational mass

[The spherical calculation](../Derivations/ActiveMass.lean) uses areal radius and the static curvature form. With $\Lambda=3H^2$ the $00$ equation is equivalent to

$$
\frac{d}{dr}\left[\frac r2(1-F(r)-H^2r^2)\right]=\frac{\kappa}{2}\rho(r)r^2.
$$

With $F$ continuous to the centre, the enclosed quantity tends to zero there. Under the differentiability and integrability hypotheses in `exterior`, matching $F(R)$ to $1-2M/R-H^2R^2$ is equivalent to $M=\int_0^R \kappa\rho r^2/2\,dr$. For positive shell density and $0<F<1$ away from the centre, the proper-volume integral in the same units has the extra factor $1/\sqrt F$ and is strictly larger.

For $F=1-r^2$, $H^2=1/3$, $\kappa=1$, $\rho=2$ and $0<R<1$, the surface test gives $M=R^3/3$ and zero exterior slope at $R$. This checks the radial boundary value and exterior derivative. A complete spacetime junction and an independent inertial mass of the entire body remain open. The integral comparison alone cannot establish or refute equality of total active and inertial masses.

## 2. Persistent proper mass

[The moving scalar](../Derivations/PersistentMass.lean) obeys a damped equation with curvature shift $3/(4a^2)$. With the quadratic coefficient fixed to one, the energy

$$
E=\frac{\dot\phi^2}{2}+\frac{(\phi^2-1)^2}{4}+\frac{3\phi^2}{8a^2}
$$

is nonincreasing during expansion. Initial $E<1/4$ excludes a whole neighbourhood of zero. If $a\to\infty$, $\dot a/a$ has a finite limit and $\phi$ converges, `selection` proves $\dot\phi\to0$ and $\phi_\infty^2=1$. Consequently $m_W^2\to g^2/4$ and $m_Z^2\to(g^2+g'^2)/4$ in the specified gauge model. An exactly constant nonzero field cannot solve this equation across a change in radius.

Two explicit histories on $a^2=3/4+(3t/8)^2$ separate a single mass reading from its persistence. With the fixed coefficient, $\phi=(3t/8)/a$ tends to one. With the coefficient $1/a^2$, $\phi=5/(8a)$ tends to zero. They agree at $t=5/3$ with opposite velocity signs. The histories use different laws and different initial velocities. They provide no failure of initial-value uniqueness.

For a normalized evolving chiral pair with a positive initial energy margin, positive proper mass $m$ and nondecreasing $am\to\infty$, `cold` proves $a^3\rho/m\to L$ with $0<L\le1$ and $P/\rho\to0$. On the falling branch one can have $am=2$ and exactly $a^4\rho=5/2$. The scale factor is prescribed here and the test pair does not feed back into the scalar.

### A separate coupled solution using the beat mass

[BeatCalibration](../Derivations/BeatCalibration.lean) connects the adjacent-beat record of **every run** to a coupled example with conformal mass $\mu=\sqrt 2$, proper mass $g\phi=\mu/a$ and a signed Weyl mode of frequency $-3/2$. For the specified normalization, potential and ansatz $a=\sqrt b\cosh t$, $\phi=q/a$, the coefficient equations have a unique solution with $u>0$,

$$
u=g^2=\sqrt{\frac{11\sqrt{17}}{140}},\qquad
b=\frac{5u}{\sqrt{17}},\qquad
q=\frac{\sqrt2}{g},\qquad
\kappa=u(1-b)=u-\frac{11}{28}.
$$

Here $g$ denotes the scalar coupling. No equation identifies it with the weak gauge coupling. `joint` combines the beat record, spinor, driven scalar and sourced Einstein response on the round frame with the stipulated isotropic stress. This is an existence result with a decaying proper mass. The coefficient calculation selects values **inside this ansatz**.

## 3. Family masses and mixing

[FamilyMass](../Derivations/FamilyMass.lean) uses the normalized signed contraction $A$ and the stationary neutral doublet of length $1/2$. At the original pole the input Gram is $I/2$. Among the deformations $A(Y\otimes I_5)$, preserving that pole forces $Y=I$. Three families alone therefore give no hierarchy here.

If the pole is relaxed, the family matrix commutes with transformations on the five gauge slots and passes the existing charge test. The family Gram is $Y^\dagger Y/2$. Given any three nonnegative masses and any unitary basis, `freedom` realizes the specified Gram, and `fullSpectrum` gives the full characteristic polynomial $\prod_f(X-m_f^2)^{10}$. `underMU` exhibits this freedom alongside the unique run. The extension changes the contraction, while keeping the run fixed.

- For two sectors even fixed spectra leave a relative basis free. The same two mass lists $(1,2,3)$ and $(2,3,4)$ give commutator determinants $0$ and $22400i/3$. The latter excludes a simultaneous real basis. This algebraic invariant alone does not identify physical mixing angles or a measured CP asymmetry.
- Commuting with all six family orders forces a repeated eigenvalue. Preserving the transported lines as well gives a scalar Gram. A nondegenerate hierarchy requires information that distinguishes the families.

The charge and Gram tests leave open a complete interacting Yukawa theory, including a rule connecting cubic weights to $Y$.

## 4. Completing the scalar potential

[StablePotential](../Derivations/StablePotential.lean) proves the original and beat-calibrated field squares are bounded by $40/7$ and $56/11$. Both stay below six. For every $c\ge1$ define

$$
V_c(x)=x^2-\frac{11}{160}x^4+c\max(x^2-6,0)^3.
$$

These functions are globally $C^2$, satisfy $V_c(x)\ge x^2/2$, grow to infinity and have a unique stationary point at the minimum $x=0$. The value and force along each trajectory agree exactly with the original quartic. `original_joint` and `beat_joint` retain the coupled solutions. The second derivatives at the respective bounces are $-19/7$ and $-11/5$. Boundedness of the potential leaves perturbative stability of the motions open.

A globally real analytic potential agreeing even in **value** along either trajectory must agree on an interval and hence everywhere with the original quartic. `analytic_unbounded` and `polynomial_unbounded` rule out a bounded-below completion at that regularity with those exact samples. Changing the trajectory or allowing approximate agreement changes the problem.

## 5. What selects a dimensionless ratio?

[FamilyTrace](../Derivations/FamilyTrace.lean) computes the unweighted trace of $(aT_3+bY)^2$ on all 51 signed-kernel coordinates for every matching. The result is $6a^2+10b^2$. Equal coupled trace norms give $3g^2=5g'^2$, equivalently $\sin^2\theta_W=3/8$ for $g>0$. Arbitrary family Gram weights acting uniformly on each complete $10$ or $\bar5$ preserve this relation, provided at least one Gram is nonzero.

Two tests distinguish weaker assumptions.

1. With positive weights depending on integral hypercharge, weighted trace balance realizes exactly $0<\sin^2\theta_W<9/10$. Doubling just the weight at $6Y=6$ gives $6/19$.
2. [KineticNormalization](../Derivations/KineticNormalization.lean) builds a positive quadratic form invariant under all recovered block unitaries. It scales the hypercharge line and its trace-orthogonal complement independently before taking the squared norm. At the **same run, scale and temperature**, varying these two weights permits every $0<\sin^2\theta_W<1$ with normalized neutral axes and even $g^2+g'^2=1$.

In that two-weight family, equality of a mixed-slot difference length with a weak-slot difference length is equivalent to the $3/8$ value under normalization. More generally, if all ten differences of the five coordinate vectors have common squared length $d>0$ in a quadratic form, `all_pairs` gives squared neutral lengths $d/4$ and $5d/12$. Equal coupled lengths then force $3/8$. The recovered block symmetry does not require those cross-block equalities. There is no calculation here of running couplings or a low-energy experimental value.

## Checking the results

Run the [exact SymPy experiments](../exploration) with SymPy 1.14, then run the independent Lean verifier.

```sh
set -e
for script in exploration/*.py
do
  python3 "$script"
done
lake run verify
```

The [163 public theorems](../Replay.lean#L217-L300) in these ten modules enter both the dependency inventory and the kernel controls. The scripts supply no Lean axioms. The [earlier calculations](MassAndGravity.md) cover the original coupled solution, matter exchange, clocks and the four-mode Bell test.
