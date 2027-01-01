# Finite return of the score reflection

This is a separate, conditional calculation related to
[`Reflection/Return.lean`](../Reflection/Return.lean). Rather than assuming a
specific integral coordinate lattice, ask for the orbit of one nonzero block
indicator to be finite under a coordinate sign reversal followed by the score
reflection.

In width \(n=k+l\), with \(k,l>0\), let \(R(x)=x-2\bar x\mathbf 1\) be the
score reflection and let \(S_k\) reverse the first \(k\) coordinates. On the
two-dimensional space of vectors constant on each block, \(RS_k\) acts by

\[
T_c=\begin{pmatrix}c&-(1-c)\\1+c&c\end{pmatrix},
\qquad c=\frac{2k}{n}-1.
\]

This calculation also applies to a signed exchange of the two reversed
coordinates when \(k=2\), since their values agree on this subspace. The sign
flip and signed exchange are different on the full coordinate space; the
three-step return below concerns the block indicator, not every vector.
The trace is \(2c=4k/n-2\) and the determinant is one.

Start with block values \((1,0)\). Since \(T_c\) is injective, a finite
orbit is equivalent to a positive return time. Choose a complex number
\(w\) with \(w^2=c^2-1\). Then
\(z=c+w\), \(z'=c-w\) satisfy \(zz'=1\).
The linear functional \(L(a,b)=(1+c)a+wb\) intertwines \(T_c\) with
multiplication by \(z\). Because \(L(1,0)=1+c\ne 0\), positive return implies
\(z^m=1\) for some \(m>0\). Both \(z\) and \(z'\) are therefore algebraic
integers. Their sum, \(2c\), is rational and hence integral.

In particular,

\[
n\mid 4k.
\]

For \(n>4\), reversing two coordinates gives \(n=8\); in that case the
indicator returns after three applications. A single reversal would require
\(n\mid4\) and is therefore incompatible with finite return above four.

The argument is an instance of the algebraic-integer obstruction used in
Niven's theorem (Mathlib: `Mathlib.NumberTheory.Niven`). It is not a new
claim about the physical universe, nor a derivation of finite return from
consistent inference. Finiteness and the choice of allowed reversals
remain explicit hypotheses. It gives an alternative criterion to the
coordinate-integrality condition in the existing return calculation.

## Verification

The new file is imported by the existing reflection consolidation and
its full-coordinate results are registered for kernel replay.

```sh
lake build +Reflection.FiniteOrbit:olean
lake run verify
```

The reduction and return criterion have also been checked with exact rational
arithmetic for every nonempty two-block split at widths 2 through 32. These
finite tests supplement, not replace, the Lean proof.
