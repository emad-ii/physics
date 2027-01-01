# What mass measures

A nonzero spectral gap can describe a particle that dilutes exactly like radiation. The decisive question here is **which clock holds the coupling fixed**. The conformal clock measures the coupling $a m$. The proper clock measures $m$. An energy-transfer term appears when the field generating the gap moves.

[The exact solution](../Derivations/MassCosmos.lean) is a useful starting point. It makes one scalar, one doubled Weyl mode and one time-dependent frame solve the coupled equations together. The equations extend the cascade by specifying a volume, an isotropic stress and a scalar interaction. The six entries and the vacuum law remain unchanged.

## Three measurements

| Quantity | How it is measured | What the identification requires |
| --- | --- | --- |
| Signed Dirac coupling | The other chiral component starts moving at rate $-imx$ from data $(x,0)$. The squared frequency is $\omega^2+m^2$ in the same clock. | The rate is sensitive to the relative chiral convention. Energy levels alone lose the sign. |
| Scalar covariance shift $s$ | Invert a scalar covariance eigenvalue and subtract the spatial contribution in the specified normalization. | [SignedMass.Match](../Derivations/SignedMass.lean) supplies a comparison with a Dirac level. The adjacent-beat test then gives $m^2=s=2$. The curvature reading of that shift is also available. |
| Exterior gravitational mass $M$ | The static spherical solution has the term $-2M/r$ in its metric function. The tidal part carries $M$ at fixed Ricci tensor. | Relating $M$ to a material body would require an interior solution and matching at its boundary. |

See [MassReading](../Derivations/MassReading.lean), [the doubled block](../Physics/Cascade/Mass.lean) and [the adjacent-beat comparison](../Derivations/BeatMass.lean). All numerical coefficients below use the indicated dimensionless normalizations.

## A changing radius

Take $a>0$, comoving momentum $k$, proper momentum $p=k/a$ and volume $a^3$. In a two-component mode write $\psi=(A+iB,C+iD)$. Put

$$
X=2(AC+BD),\qquad Y=2(AD-BC),\qquad Z=A^2+B^2-C^2-D^2.
$$

$X$ measures real chiral overlap, $Y$ measures the other phase component and $Z$ measures the occupation difference. For $N=\|\psi\|^2$, [MassWork](../Derivations/MassWork.lean) proves $X^2+Y^2+Z^2=N^2$ and conservation of $N$ under

$$
i\dot\psi =
\begin{pmatrix}p&m\\m&-p\end{pmatrix}\psi,
\qquad E=pZ+mX,\qquad \rho=E/a^3.
$$

The phase terms cancel in $\dot E=\dot p Z+\dot m X$. In particular,

$$
\frac{d}{dt}(aE)=\frac{d}{dt}(am)\,X.
$$

If this block is separately conserved, $\dot\rho+3(\dot a/a)(\rho+P)=0$. The theorem `trace_iff` gives the equivalent condition

$$
\dot a\,a^3(\rho-3P)=(\dot a\,m+a\dot m)X.
$$

At $\dot a=0$ this identity cannot determine $P$. At $X=0$ the mass term can be invisible even for nonzero $m$.

| Assumptions | Result |
| --- | --- |
| A strong solution of the existing constant-$\mu$ conformal Dirac equation and a clock $\dot\eta=1/a$ | [MassClock.dirac_radiation](../Derivations/MassClock.lean) projects every mode to $p=\omega/a$, $m=\mu/a$ and proves $a^4\rho$ constant. Separate conservation gives $3P=\rho$ where $\dot a\ne0$. |
| Constant proper $m$, pressure $P=pZ/(3a^3)$ | [MassExpansion](../Derivations/MassExpansion.lean) proves conservation and $\rho-3P=mX/a^3$, even at a turning radius. |
| The preceding fixed-mass evolution for all times with $N(0)=1$, $k\ge0$, $\dot a\ge0$, $a\to\infty$ and $E(0)>k/a(0)$ | The theorem `cold` gives $a^3\rho\to L>0$ and $P/\rho\to0$. The proof bounds $E$ between the monotone quantities $E-p$ and $E+p$. It does not assume an instantaneous eigenstate. |

The late-time result is conditional on a trajectory with those properties. The explicit solution below has a varying proper mass and energy exchange.

## The tenth gravitational component

In the orthonormal frame set $T=\kappa\,\mathrm{diag}(\rho,P,P,P)$ with signature $(-,+,+,+)$. This is an isotropic source prescription. The pressure is the spatial mean. The construction does not derive a local stress tensor for an arbitrary spinor from an action.

For algebraic curvature, [MassTrace.test](../Derivations/MassTrace.lean) proves that the Einstein response equals $T$ exactly when both of the following readings hold, with $\Lambda=3H^2$.

$$
\mathrm{recover}(R)=\frac{\kappa(\rho+P)}{2}\,\mathrm{slow},
\qquad
\mathrm{tr}(\mathrm{Ric})=12H^2+\kappa(\rho-3P).
$$

Here `slow` is the existing [hidden matrix](../Derivations/Backreaction.lean). Every such pair of readings occurs for some algebraic curvature at an event. With fixed proper mass the scalar excess is $\kappa mX/a^3$. This supplies the missing tenth component **for this class of sources**.

For the [stationary Maxwell–Dirac pair](../Derivations/MassivePair.lean) the unit-momentum profile has $Z=1$ and $X=m$. The chosen single-profile stress gives $\rho=1+m^2$, $P=1/3$. Consequently, for $\kappa\ne0$ the squared coupling can be read without knowing the common normalization,

$$
m^2 = \frac{\mathrm{tr}(\mathrm{Ric})-12H^2}{3\,\mathrm{response}_{11}}.
$$

On the unit static cylinder that source fits exactly when $\kappa=6/(4+3m^2)$ and $H^2=(2+m^2)/(4+3m^2)$. The adjacent-beat match selects $\kappa=3/5$ and $H^2=2/5$ in this test. Counting more profiles rescales the coefficient. The comparison does not identify this source with all matter in the vacuum law.

## Exchange and common coupling

Let $m=g\phi$ for a homogeneous real field with canonical energy $\dot\phi^2/2+V(\phi)$ and pressure $\dot\phi^2/2-V(\phi)$. Keep the block pressure $pZ/(3a^3)$. [MassExchange](../Derivations/MassExchange.lean) proves that the block gains energy at rate $J=g\dot\phi X/a^3$ after dilution is accounted for. Where $\dot\phi\ne0$, total conservation forces

$$
\ddot\phi+3(\dot a/a)\dot\phi+V'(\phi)=-gX/a^3.
$$

At zero scalar velocity conservation alone leaves the acceleration open. For a driven field the two residuals are $J$ and $-J$. Constant gravitational coefficients $c,d$ therefore give a conserved weighted total exactly when $(c-d)J=0$. The theorem `gravitating` obtains $c=d$ from the Friedmann constraint near a transfer event and the acceleration equation at that event.

[CommonCoupling](../Derivations/CommonCoupling.lean) proves the corresponding statement for mixed stress tensors on a smooth patch. A connected network of independently realizable pair exchanges propagates equality of coefficients. A single many-sector cancellation need not isolate each pair. The cylinder test splits a magnetic stress using complementary occupation probabilities. Its moving split fixes both coefficients and the stationary split fixes only their sum. Realizing all physical sectors as such a connected network remains open.

## An exact joint solution

[MassGeometry.Scale.shape](../Derivations/MassGeometry.lean) differentiates the connection of the round spatial chart for any positive $C^2$ radius. [MassCosmos.joint](../Derivations/MassCosmos.lean) specializes the frame and solves the matter equations on it. In proper time take

$$
a=\sqrt{7/10}\cosh t,\qquad \phi=2/a,\qquad g=1,\qquad
V(\phi)=\phi^2-\frac{11}{160}\phi^4.
$$

With $\eta=\arctan(\sinh t)/\sqrt{7/10}$ the state has amplitudes $(2,1)e^{-5i\eta/2}/\sqrt5$ in the positive momentum convention. Lean obtains the signed Weyl frequency $-3/2$, uses the exchanged coordinates $(1,2)$ and proves the original strong equation with conformal coupling $2$. This example uses a different gap from the adjacent-beat match.

The transfer is $-8\dot a/(5a^5)$ and vanishes exactly at the bounce $t=0$. Total density and pressure are $6/a^2$ and $-2/a^2$. The theorem `einstein` evaluates the response of the actual Levi-Civita curvature at every event. For this trajectory it agrees with the independently weighted sources **if and only if** $H^2=1$ and $c=d=3/20$. Here $H$ labels the constant cosmological term. The time-dependent expansion rate is $\dot a/a$.

The [symbolic search](../exploration/mass_cosmos.py) fits coefficients in a specified family of potentials and radii. It also finds a decoupled branch. Lean checks the displayed solution and uniqueness of the three gravitational readings for its fixed profile. The chosen potential is unbounded below at large field. This example establishes existence within the model and leaves stability and selection of the potential open.

## Gauge masses and the vacuum Bell test

- [ElectroweakMass](../Derivations/ElectroweakMass.lean) uses the charge matrix recovered from thermal correlations. For a neutral doublet, the specified kinetic term and positive couplings $g,g'$, the squared masses are $g^2v^2/4$ twice, $(g^2+g'^2)v^2/4$ once and zero once. The null direction acts by electric charge. Equal generator traces in the stated normalization select $\sin^2\theta=3/8$. Without this condition every mixing fraction strictly between zero and one remains possible, and every strictly ordered pair of positive squared masses is attainable at the unit background.
- [MassScale](../Derivations/MassScale.lean) compares static equilibria assuming the spin Laplacian scales as $R^{-2}$. Keeping the original potential gives $v^2=\max(1-3/(4R^2),0)$. Scaling its quadratic coefficient as $R^{-2}$ gives $v=1/(2R)$. Both agree at $R=1$. Only the first keeps a positive limiting gauge mass. Dynamical tracking of the equilibria is a separate question.
- [VacuumBell](../Derivations/VacuumBell.lean) constructs four binary observables from four modes with a particle–hole choice. The two wings commute. Outcomes outside each one-excitation sector receive $+1$ and remain in the average. The CHSH score is $1+\sqrt2>2$. No common probability space with bounded, factorized local responses reproduces those four correlations. The mode split supplies no spacelike localization theorem for detectors.

## Further tests

[Which mass results are necessary?](Necessity.md) gives the dust and particle free-fall proofs, the exterior mass comparison and the moving-field tests. It also constructs bounded-below potentials preserving both coupled solutions, and checks what the family spectrum and weak mixing angle require.

## Reproduce the checks

Use Python with SymPy 1.14 for the exact algebra checks in [exploration](../exploration). Lean runs independently of Python.

```sh
set -e
for script in exploration/*.py
do
  python3 "$script"
done
lake run verify
```

The verifier includes [the original 111 public theorems](../Replay.lean#L158-L215) in the dependency audit and kernel controls. The seven challenge statements are unchanged.
