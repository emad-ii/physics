# Ten observer measurements recover a symmetric tensor

[The six corollaries](../CASCADE.md#the-six-corollaries) · [`Derived.observers`](../Derivations.lean#L72-L74) · [Curvature and waves](Curvature.md)

Keep the metric and the event fixed. Measure one scalar with a rest observer and nine boosted observers. The nine differences recover the trace-free part of a symmetric tensor. The rest value supplies the last component.

Three independent variables enter the calculation.

| Variable | Changing quantities | Fixed quantities |
| --- | --- | --- |
| Rapidity $s$ | The observer | The event, metric and tensor |
| Separation of field times | The two arguments of a field correlation | The initial coefficient |
| Chart time $t$ | The transition probability and its frame | The two modes, their order and the clock |

## The information lost in a metric

At one event let $F$ carry internal vectors to coordinate vectors. The pairing on the tangent axes gives $\eta=\mathrm{diag}(-1,1,1,1)$ and hence

$$
g_F(v,w)=\eta(F^{-1}v,F^{-1}w),\qquad
g_F=g_{F'}\iff F^{-1}F'\in O(1,3).
$$

[Two frames give the same metric](../Derivations/ObserverMetric.lean#L26) exactly when a Lorentz transformation relates them. In a unit spatial direction $n$, [the boost generator](../Derivations/ObserverMetric.lean#L130) comes from the first three boost matrices of the pairing. The boost carries the time axis to $u_n(s)=(\cosh s,\sinh s\,n)$ and [preserves the metric](../Derivations/ObserverMetric.lean#L98).

For a symmetric tensor $B$ measure $L_n(s)=B(u_n(s),u_n(s))$. Write $c=\cosh s$, $h=\sinh s$ and sum over spatial indices. Then

$$
L_n(s)-B_{00}=hc\,P(n)+h^2Q(n),\qquad
P(n)=2B_{0i}n_i,\qquad Q(n)=B_{00}+B_{ij}n_in_j.
$$

The [first two derivatives](../Derivations/ObserverData.lean#L75) at rest are $P(n)$ and $2Q(n)$. Their sum with weights $1$ and $1/2$ is the [measurement in a null direction](../Derivations/ObserverData.lean#L81),

$$
L'_n(0)+\tfrac12 L''_n(0)=B((1,n),(1,n)).
$$

## Nine differences and one absolute value

Fix **any** $s\ne0$. Take the six signed axes and the three directions $n_{ij}=(3e_i+4e_j)/5$ for $i<j$. Set $V(n)=L_n(s)-L_n(0)$. The [finite inverse](../Derivations/ObserverInverse.lean#L46) gives

$$
P(n)=\frac{\sum_i n_i[V(e_i)-V(-e_i)]}{2hc},\qquad
B((1,n),(1,n))=\frac{V(n)-h(c-h)P(n)}{h^2}.
$$

Two symmetric tensors give the same nine differences [exactly when they differ by a multiple of the metric](../Derivations/ObserverInverse.lean#L68). The [rest value](../Derivations/ObserverInverse.lean#L91) fixes that multiple. For $B=\mathrm{Ric}$ this recovers all ten Ricci components. The [tidal measurements](Curvature.md#twenty-measurements) give the rest of the curvature.

For the field, let $M$ be a Hermitian coefficient hidden from the currents. Its [unique symmetric trace-free first moment](../Derivations/Stress.lean#L115) is a tensor $T$. Apply the same nine differences to $T$. The [field inverse](../Derivations/ObserverResponse.lean#L26) recovers $M$. For any algebraic curvature $R$, the differences measured on its Ricci tensor [agree with those on $T$](../Derivations/ObserverResponse.lean#L42) exactly when the coefficient recovered from $R$ equals $M$.

### The matrix behind the nine measurements

The three slopes $p_i=L'_{e_i}(0)$ give the mixed components. Let $A$ be the symmetric matrix with $n^\top A n=L''_n(0)$ on unit directions. The axes give $A_{ii}$ and the oblique directions give

$$
A_{ij}=\frac{25L''_{n_{ij}}(0)-9A_{ii}-16A_{jj}}{24}.
$$

Substitution in [the null inverse](../Derivations/NullInverse.lean#L34) with the [orientation of the spatial axes](../Derivations/Stress.lean#L26) gives the three-by-three matrix

$$
D=\tfrac18\left(A-\tfrac12\,\mathrm{tr}(A)I_3+i\,C(p)\right),\qquad
C(p)=\begin{pmatrix}0&p_3&-p_2\\-p_3&0&p_1\\p_2&-p_1&0\end{pmatrix}.
$$

Its three imaginary skew entries, five real trace-free entries and one trace account for all nine coordinates. The corresponding eight-mode coefficient is $K(D)$.

## Energy and scalar curvature

When the field and Ricci differences agree, let $E$ be the thermal expectation of the quadratic operator with coefficient $M$, [divided by its temperature factor](../Derivations/ThermalTrace.lean#L73-L79). It equals $T_{00}$ at every temperature. Put $C=\mathrm{Ric}_{00}+3k^2$ at comparison scale $k$. The [sum of the three second derivatives](../Derivations/ObserverData.lean#L98) and the [response identity](../Derivations/ObserverResponse.lean#L63) give

$$
\sum_{i=1}^3 L''_{e_i}(0)=8E=2(\mathrm{Scal}+4\,\mathrm{Ric}_{00}),
$$

$$
\mathcal E_k=\mathrm{Ric}-\tfrac12\,\mathrm{Scal}\,g+3k^2g
=T+(C-E)g,\qquad \mathrm{tr}_g\mathcal E_k=4(C-E).
$$

If the base observer measures $-3k^2$, then $C=0$ and the response trace is $-4E$. If the base observer and all nine boosted observers measure $-3k^2$, the nine differences vanish and the rest value fixes $\mathrm{Ric}=3k^2g$. The converse holds as well. With the regularity and Levi-Civita conditions, these [ten equalities at every event](../Derivations/ObserverInverse.lean#L133) characterize the local solutions of Einstein’s vacuum equations.

## Two modes and the direction of time

Take two modes with gaps differing by one, a clock $H$ and a comparison scale $k$. Their order fixes $m=\pm2H$. Put $q(t)=(1+e^{mt})^{-1}$ and $W=q-2H^2q(1-q)$. On $\mathbb R^4$ the transition frame has metric $-dt^2+4(dx^2+dy^2+dz^2)/[q(t)(1+x^2+y^2+z^2)^2]$, and $L_n$ now measures its Ricci tensor. The [moving observer formula](../Derivations/ObserverResponse.lean#L113) is

$$
L_n(s)+3k^2=3[k^2-H^2(1-q^2)]+2W\sinh^2s.
$$

At [$H=k=0$](../Derivations/ObserverResponse.lean#L157) the right side is $\sinh^2s$, which vanishes only at rest. At [$H=k=1/\sqrt{2}$](../Derivations/ObserverResponse.lean#L145) it is $q^2(3/2+2\sinh^2s)$, strictly positive at every finite time.

[Reversing the order of the modes](../Derivations/MetricTime.lean#L182) reverses the rate in the same solution. At $t=0$ the two rates $m$ and $-m$ give the same metric and mixed Einstein tensor. At the spatial origin one metric component is $A_m(t)=4(1+e^{mt})$. Its initial derivative is $4m$. In the given proper-time coordinate, [its value and derivative at any time](../Derivations/MetricTime.lean#L120) fix the entire history,

$$
m=\frac{A'_m(t)}{A_m(t)-4},\qquad
A_m(t+u)=4+[A_m(t)-4]\exp\left(\frac{A'_m(t)}{A_m(t)-4}u\right).
$$

On this transition let $T$ be the trace-free part of the response. The full mixed response is conserved. With $E=3W/2$ and $C=3[k^2-H^2(1-q^2)]$, the [gradient of the residual](../Derivations/MetricTime.lean#L338) gives the [exact correction](../Derivations/MetricTime.lean#L287)

$$
\nabla_\mu T^\mu{}_\nu-\partial_\nu E=-\partial_\nu C
=\begin{cases}
\tfrac32 m^3q^2(1-q),&\nu=0,\\
0,&\nu=1,2,3.
\end{cases}
$$

Here derivatives are taken along the moving frame axes. At finite time the correction vanishes in the time direction [exactly when $H=0$](../Derivations/MetricTime.lean#L357).
