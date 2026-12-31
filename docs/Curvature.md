# Spatial derivatives determine curvature evolution in vacuum

[The six corollaries](../CASCADE.md#the-six-corollaries) · [`Derived.curvature`](../Derivations.lean#L75-L78) · [Changes of observer](Observers.md)

In vacuum, the spatial derivatives of curvature fix its covariant time derivative wherever the required derivatives exist. An incoming wave shows why an observer’s entire past on one line can still leave the next measurement undetermined.

| Operation | Information lost | Recovery |
| --- | --- | --- |
| Take the equal-event current of the eight modes | Nine real coordinates of a Hermitian coefficient | [Spatial covariant derivatives of both field factors at one event](../Derivations/FibreDynamics.lean#L29) |
| Replace a frame at a point by its metric | The Lorentz frame | [An observer and spatial axes](Observers.md#the-information-lost-in-a-metric) |
| Contract the four-dimensional curvature to Ricci | Ten independent Weyl components | Ten tidal measurements |

## Twenty measurements

In an orthonormal frame of signature $(-,+,+,+)$, set $v=(\cosh s,\sinh s\,n)$ for unit spatial $n$. The tidal form $J_{ij}(v)=R_{iajb}v^av^b$ [annihilates $v$](../Derivations/TidalScan.lean#L39) and [has Lorentz trace](../Derivations/TidalScan.lean#L25) $\mathrm{Ric}(v,v)$. Keep the original axes for all components.

[One finite set of measurements](../Derivations/TidalObservers.lean#L113) recovers an algebraic curvature tensor at **any** common rapidity $s\ne0$.

| Measurement | Entries | Count |
| --- | --- | ---: |
| Ricci | One rest value and [nine changes of observer](Observers.md#nine-differences-and-one-absolute-value) | 10 |
| Tidal form at rest | $11,12,13,22,23$ | 5 |
| Boost along $e_1$ | $22,23$ | 2 |
| Boost along $e_2$ | $33,31$ | 2 |
| Boost along $e_3$ | $11$ | 1 |

Ricci and the first five tidal entries fix the even part of each boosted measurement. The odd part has factor $\sinh s\cosh s$, so [one boost](../Derivations/TidalObservers.lean#L84) recovers its coefficient. Dividing by this factor magnifies measurement errors at small rapidities. The [algebraic inverse](../Derivations/TidalSample.lean#L211) then yields the entire tensor. For [local solutions of Einstein’s vacuum equations at the same scale](../Derivations/TidalObservers.lean#L125), Ricci is already fixed. The ten tidal entries alone determine curvature.

## From spatial derivatives to time derivatives

Let $E_i$ be the moving frame, $[E_i,E_j]=c_{ij}{}^mE_m$ and $(A_i)^a{}_b=\eta^{aa}\Gamma_{iba}$ with no sum over $a$. The curvature matrices are

$$
F_{ij}=E_i A_j-E_j A_i+[A_i,A_j]-c_{ij}{}^m A_m.
$$

For a regular frame with its Levi-Civita connection, assume that the [first derivative of each connection coefficient is differentiable at the event](../Derivations/ConnectionIdentity.lean#L84). Differentiating the expression for $F$ gives the [connection identity](../Derivations/ConnectionIdentity.lean#L231). Vanishing torsion then gives the [differential Bianchi identity](../Derivations/BianchiEvolution.lean#L19) for $N_{e;abij}=(\nabla_e R)_{abij}$,

$$
N_{e;abij}+N_{i;abje}+N_{j;abei}=0.
$$

For spatial $i,j$ define

$$
L_{abij}=-N_{i;abj0}-N_{j;ab0i},\qquad
C_{ij}=\sum_{s=1}^3L_{sisj},\qquad P=\sum_{i=1}^3 C_{ii},\qquad
m_i=\sum_{s=1}^3L_{s0si}.
$$

The right sides use only spatial derivatives. The cyclic identity fixes $N_{0;abij}=L_{abij}$. Pair exchange leaves six entries, the symmetric matrix $X_{ij}=N_{0;0i0j}$.

### The six remaining rates

Let $D$ be the three-by-three matrix recovered from the nine null measurements of Ricci. Use the [skew matrix](../Derivations/Stress.lean#L26) $[p]$ with $[p]_{12}=p_3$, $[p]_{23}=p_1$ and $[p]_{31}=p_2$. With $G_{ab}=\Gamma_{0ab}$, define

$$
W_{ij}=G_{ij}-i[G_{0\bullet}]_{ij},\qquad
\Delta=E_0D-WD-DW^\dagger.
$$

[The connection on the nine coordinates](../Derivations/HiddenConnection.lean#L111) gives $\Delta=D(N_0)$. Before imposing a field equation, [the moving-frame identities](../Derivations/CurvatureDynamics.lean#L73) give

$$
\begin{aligned}
4\,\mathrm{Im}\,\Delta_{ij}&=[m]_{ij},\\
X_{ij}&=C_{ij}-\tfrac12P\delta_{ij}-4\,\mathrm{Re}\,\Delta_{ij},\\
E_0\,\mathrm{Scal}&=2P+8\,\mathrm{Re}\,\mathrm{tr}\,\Delta.
\end{aligned}
$$

To see the last identity, put $Q=\mathrm{Ric}(N_0)$ and $S=\mathrm{tr}_\eta Q$. Then $Q_{ij}=C_{ij}-X_{ij}$, $Q_{00}=\mathrm{tr}\,X$ and $P=S+2Q_{00}$. Taking the spatial trace of the formula for $X$ gives the stated rate. The [absolute scalar value](Observers.md#energy-and-scalar-curvature) still uses a rest measurement.

With spatial derivatives fixed, [the six real entries](../Derivations/HiddenTransport.lean#L104) determine the remaining tidal rates and conversely. At the level of first derivatives satisfying the algebraic and cyclic identities, [every symmetric increment](../Derivations/HiddenTransport.lean#L161) $U$ of those entries is realized by changing $X$ by $-4U$.

### Vacuum evolution

On a local vacuum solution $\mathrm{Ric}=3H^2g$. [Covariant differentiation](../Derivations/CurvatureJet.lean#L176) gives $\nabla\,\mathrm{Ric}=0$. Hence [$\Delta=0$ and $P=0$](../Derivations/CurvatureDynamics.lean#L90), so $X=C$. The three spatial derivatives [determine all twenty components of the covariant time derivative](../Derivations/BianchiEvolution.lean#L66). The same calculation gives the [source-free divergence equation](../Derivations/BianchiEvolution.lean#L51). For each spatial derivative, [ten tidal measurements suffice](../Derivations/CurvatureDynamics.lean#L108).

## The light cone and the two polarizations

Put $N_e=w_eK$ in the homogeneous derivative equations for a nonzero covector $w$. Transversality and the cyclic equation imply $w^2K=0$. Every nonzero null $w$ has a nonzero solution $K$. [The field determinant](../Derivations/ModeReading.lean#L25) gives the same characteristic condition,

$$
\exists K\ne0\text{ solving the symbol}
\iff
\det(\mathrm{EightEvent.tangent}(w))=-w_0^2+w_1^2+w_2^2+w_3^2=0.
$$

At each such $w$ the [polarization space](../Derivations/Polarization.lean#L250) has real dimension two. Ricci vanishes on each mode. The electric part $K_{0i0j}$ [determines the mode at fixed $w$](../Derivations/ModeReading.lean#L71). For $w=dt-dz$ the [field encoding](../Derivations/ModeReading.lean#L44) is

$$
\frac14
\begin{pmatrix}p&q&0\\q&-p&0\\0&0&0\end{pmatrix}.
$$

A [passive rotation of the transverse axes](../Derivations/ModeReading.lean#L100) through $\theta$ sends $p+iq$ to $e^{-2i\theta}(p+iq)$. Separating the two field times by $\tau$ gives a [phase $e^{5i\tau/2}$](../Derivations/ModeReading.lean#L54). The profile in chart time can vary independently of this phase.

## An exact incoming wave

At $H=0$ let $u=t-z$ and choose any two real $C^2$ profiles $A,B$. The [metric](../Derivations/VacuumWave.lean#L219)

$$
g=\eta+\big[A(u)(x^2-y^2)+2B(u)xy\big]\,du^2
$$

is an [exact vacuum solution](../Derivations/VacuumWave.lean#L249) on the whole chart. On the central line $(t,0,0,0)$ the frame is the identity, the connection vanishes and the two [tidal measurements](../Derivations/VacuumWave.lean#L283) are $-A(t)$ and $-B(t)$. The [covariant derivative](../Derivations/WaveSymbol.lean#L120) follows directly from the profiles.

* With $A(u)=-au$ and $B(u)=-bu$, the curvature at the origin vanishes while its two [tidal rates](../Derivations/VacuumWave.lean#L311) are arbitrary. For example, $R_{0101}=a(t-z)$ gives $\partial_t R_{0101}=-\partial_z R_{0101}=a$. More generally [any two axial modes](../Derivations/WaveSymbol.lean#L146) $K,N$ occur as $R=K+(t-z)N$.
* Compare flat space with $B=0$ and $A(u)=0$ for $u\le0$, $A(u)=\exp(-1/u)$ for $u>0$. The [two solutions](../Derivations/VacuumWave.lean#L331) agree in frame, connection and curvature on the entire half-space $t-z\le0$. At every positive time they differ in the first tidal measurement on the central line.

The common boundary is null. On the slice $t=0$ the wave is already present at negative $z$. That spatial information is missing from the observer’s past along the line.
