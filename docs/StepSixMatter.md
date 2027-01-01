# A uniform limit fixes the matter correction in step 6

On the moving lift of two adjacent modes, let $E$ be the energy an observer measures and $c$ the correction to the timelike Ricci measurement. If $c$ tends to zero with $E$ uniformly over events and observers, then $c=E$ at every energy. On this family the uniform limit is equivalent to the [sourced equation with unit coupling](../Derivations/StepSixMatter.lean#L308-L319).

The [original step 6](../CASCADE.md#the-six-corollaries) describes vacuum geometries. The extension replaces the timelike measurement $X$ by $X-c$. It keeps the coefficient and all ordered lifts, with the same freedom to choose a local scale.

## One event leaves one number free

Let $k$ label the coefficient and planes. Step 6 allows a local scale $\ell$. One scalar field correlation in the table fixes $-\ell^2=-k^2$ through the bracket. With the [operator relations](../Derivations/StepSixMatter.lean#L41-L50) in place,

$$
X-c=-3\ell^2 \quad\Longleftrightarrow\quad c=X+3k^2 .
$$

Fix a matrix $M$ hidden from the currents, its measured tensor $T$ and the scale $k$. [Every real value of $c$ occurs](../Derivations/StepSixMatter.lean#L81-L87) for an algebraic curvature with that same recovered matrix. All nine relative observer measurements still agree with those of $T$ at every nonzero rapidity. The trace of the response is $4(c-T_{00})$. Once the matrix agrees, setting $c=T_{00}$ is [equivalent to the whole sourced equation](../Derivations/StepSixMatter.lean#L101-L105) at that event.

## Two ways to approach zero energy

Start with a solution at any law label $h$. Choose adjacent modes, a nonzero clock parameter $H$ and the [operator lift](../Derivations/GravityFlow.lean#L642-L648). The lift specifies the time axis, oriented spatial action on the measured two-forms and Levi-Civita connection. The transition probability $z=q(t)$ covers $(0,1)$. An observer of rapidity $s$ gives $u=\sinh^2s$, ranging over $[0,\infty)$.

The [timelike measurements](../Derivations/StepSixMatter.lean#L169-L173) and the energy of the [magnetic triad](../Derivations/StepSixMatter.lean#L125-L131) give

$$
\begin{aligned}
c &= 3(k^2-H^2+H^2z^2)+2\big[z^2+(1-2H^2)z(1-z)\big]u,\\
E &= z^2(3/2+2u).
\end{aligned}
$$

The condition [`Stable`](../Derivations/StepSixMatter.lean#L249-L254) requires that for each $\varepsilon>0$, one $\delta>0$ works for all events and observers. Whenever $E<\delta$, the correction satisfies $|c|<\varepsilon$.

| As $z\to0^+$ | Energy | Limit of $c$ |
| --- | --- | --- |
| Rest, $u=0$ | $3z^2/2$ | $3(k^2-H^2)$ |
| Increasing boost, $u=1/z$ | $3z^2/2+2z$ | $3(k^2-H^2)+2(1-2H^2)$ |

Both energies tend to zero. The first path forces $k^2=H^2$. The second forces $H^2=1/2$. Substitution gives $c=E$ everywhere. Conversely, this equality gives the uniform limit with $\delta=\varepsilon$. For each [fixed finite rapidity](../Derivations/StepSixAlgebra.lean#L198-L205) the limit holds for every $H$ when $k=H$. The second path distinguishes the clock magnitudes by letting the rapidity grow.

The [scale calculation](../Derivations/StepSixMatter.lean#L258-L263) and the [energy identity](../Derivations/StepSixMatter.lean#L298-L304) use the observer measurements. The [tensor equation on this family](../Derivations/GravityFlow.lean#L285-L291) selects the same scales. The law supplies both [a lift satisfying the identity](../Derivations/StepSixMatter.lean#L347-L354) and [lifts violating uniform stability](../Derivations/StepSixMatter.lean#L332-L336). The magnetic normalization sets the coupling to one.

## Three other ways to specify the data

* **A common function of energy.** At $(z,u)=(1/2,0)$ and $(1/4,9/4)$ the [two energies](../Derivations/StepSixAlgebra.lean#L35-L38) both equal $3/8$. The corrections differ by $9(1-2H^2)/8$. A common rule $c=f(E)$ therefore fixes $H^2=1/2$. All readings together give [the affine rule](../Derivations/StepSixMatter.lean#L230-L234) $f(x)=x+3(k^2-H^2)$ for $x>0$. Requiring $f(0)=0$ [allows a jump](../Derivations/StepSixAlgebra.lean#L158-L161). [Continuity at zero](../Derivations/StepSixMatter.lean#L239-L245) fixes the offset to zero.
* **Unknown density and pressure.** Let the rest density $D(z)$ be positive and the pressure ratio $p/\rho=b-1$ constant with $b>0$. A common function of $D(z)(1+bu)$ [forces](../Derivations/StepSixMatter.lean#L200-L207) $b=4/3$, $H^2=1/2$ and $aD(z)=3z^2/2$ for some gain $a>0$. Each event fixes an affine rule on a half-line of energies. The overlapping half-lines [fix a common slope and intercept](../Derivations/StepSixAlgebra.lean#L94-L110).
* **Rest measurements.** At $k=H$ the [rest correction](../Derivations/StepSixMatter.lean#L373-L377) is $3H^2q^2$. All clocks have $q(0)=1/2$, so the same instantaneous probability [permits different corrections](../Derivations/StepSixMatter.lean#L408-L412). The time derivative [recovers the correction](../Derivations/StepSixMatter.lean#L426-L430) as $3(q')^2/[4(1-q)^2]$. At one rest event, equality with the normalized energy is [equivalent to matching the scalar spectrum](../Derivations/StepSixMatter.lean#L388-L393).

## Lean

`lake build +Derivations.StepSixMatter:olean` builds both modules and their dependencies. The command for kernel replay is `lake env lean -j1 --run Replay.lean --step-six`. It checks the nine observer proofs against the [five excluded dependencies](../Replay.lean#L95-L102) and replays [all 26 results](../Replay.lean#L83-L92) with their dependencies in an empty kernel.
