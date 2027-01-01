"""Test two insertions on the same normalized pole, then factor the quartic."""
from sympy import I, Matrix, diag, eye, expand, simplify, symbols, zeros

x, y, u, v, a, b, d, e, c, h = symbols("x y u v a b d e c h", real=True)
z = Matrix([x+I*y, u+I*v])
w = Matrix([a+I*b, d+I*e])

def Q(p):
    return Matrix([[p[0], -p[1].conjugate()], [p[1], p[0].conjugate()]])

def size(p):
    return (p.H*p)[0].expand()

def cubic(p):
    return size(p)*Q(p)

def check(M):
    assert M.applyfunc(expand) == zeros(*M.shape)

# Q carries the two spin slots. The signed map contributes a further factor 2.
s = size(z)
check(Q(z).H*Q(z)-s*eye(2))
check(cubic(z).H*cubic(z)-s**3*eye(2))
check(cubic(z)-Q(z+(s-1)*z))
check(cubic(Q(w)*z)-size(w)*Q(w)*cubic(z))
phase = c+I*h
check(cubic(phase*z)-(c**2+h**2)*cubic(z)*diag(phase,phase.conjugate()))
check(cubic(c*z)-c**3*cubic(z))
assert 2*s**3 != 2*s and (s**3-1)**2 != (s-1)**2
assert [(r, (2*r**6)//(2*r**2)) for r in [1, 2]] == [(1, 1), (2, 16)]
print("Common unit orbit, spin and unit-phase covariance. Squared mass ratios 1 and 16.")

# Test the exact factorization for an arbitrary Hermitian Gram, before any
# assumption of proportionality or homogeneity. On the unwanted branch the
# second factor is singular. On the ordinary branch its determinant is
# (4*S - 4)^n, separated from zero on each side of the unit sphere.
S = symbols("S", real=True)
G = Matrix([[x, u+I*v], [u-I*v, y]])
Id = eye(2)
check((G-2*Id)**2 - 4*(S-1)**2*Id - (G-2*S*Id)*(G+(2*S-4)*Id))
for rank in range(3):
    D = diag(*([2*S]*rank+[4-2*S]*(2-rank)))
    check((D-2*Id)**2 - 4*(S-1)**2*Id)
    assert simplify((D+(2*S-4)*Id).det() - ((4*S-4)**2 if rank == 2 else 0)) == 0
print("The quartic forces a determinant dichotomy away from S=1.")
