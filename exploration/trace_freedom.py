"""Rotating two centered Gram values preserves their mean squared deviation."""
from sympy import Matrix, Rational, diff, eye, simplify, sqrt, symbols

s = symbols("s", nonnegative=True)
t = s/(4*(1+s))
P = Matrix([[1-t**2, 2*t], [-2*t, 1-t**2]])/(1+t**2)
assert (P.T*P-eye(2)).applyfunc(simplify).is_zero_matrix
one = Matrix([1, 1])
G = 2*(one+(s-1)*P*one)
D = 16+32*s+17*s**2
F = [8+34*s+23*s**2, 24+34*s+7*s**2]
for g,f in zip(G,F):
    assert D.is_positive and f.is_positive
    assert simplify(g-2*s*f/D) == 0
    assert g.subs(s,0) == 0 and g.subs(s,1) == 2
    assert simplify(sqrt(f/D)**2 * (2*s) - g) == 0
assert simplify(sum((g-2)**2/16 for g in G)/2-(s-1)**2/4) == 0
assert simplify(G[0]-G[1]-32*s*(s**2-1)/D) == 0
assert [diff(g,s).subs(s,1) for g in G] == [Rational(158,65),Rational(94,65)]
print("Averaged primitive is exact. The two squared masses have slopes 158/65 and 94/65.")
