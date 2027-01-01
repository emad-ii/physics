"""Exact exploratory check of the doublet mass form. Run with Python and SymPy.

This script uses the Hermitian convention, in which the common factor i in
the infinitesimal gauge action drops out of the squared norm. The scalar has
real kinetic normalization 1/2, so a neutral field of length v gives mass
squared from the Hessian of 1/2 times that squared norm. Couplings are free.
"""
import sympy as sp

g, gp, v = sp.symbols("g gprime v", positive=True)
x, y, w, b = sp.symbols("W1 W2 W3 B", real=True)
Y = sp.diag(-2, -2, -2, 3, 3) / 6
Q = sp.diag(-1, -1, -1, 3, 0) / 3
weak = sp.Matrix([[w, x - sp.I*y], [x + sp.I*y, -w]]) / 2
generator = g * sp.diag(sp.zeros(3), weak) + gp * b * Y
field = sp.Matrix([0, 0, 0, 0, v])
delta = generator * field
energy = sp.expand((delta.H * delta)[0] / 2)
mass = sp.hessian(energy, (x, y, w, b))
assert sp.simplify(energy - v**2*(g**2*(x**2+y**2)+(g*w-gp*b)**2)/8) == 0

length = sp.sqrt(g**2 + gp**2)
rotation = sp.diag(sp.eye(2), sp.Matrix([[g, gp], [-gp, g]]) / length)
assert sp.simplify(rotation.T * rotation) == sp.eye(4)
eigenvalues = sp.simplify(rotation.T * mass * rotation)
assert eigenvalues == sp.diag(g**2, g**2, g**2+gp**2, 0) * v**2 / 4
assert mass.rank() == 3
photon = generator.subs(dict(zip((x, y, w, b), rotation.col(3))))
assert sp.simplify(photon - (g*gp/length)*Q) == sp.zeros(5)

# Trace normalization gives an extra restriction, absent from diagonalization.
sin_sq = gp**2 / length**2
assert sp.simplify(sin_sq - sp.Rational(3, 8) - (5*gp**2-3*g**2)/(8*length**2)) == 0
assert sin_sq.subs(gp, g) == sp.Rational(1, 2)
assert sin_sq.subs(gp, 2*g) == sp.Rational(4, 5)
# Static scalar equation in the specified spin background, a separate test.
radial = sp.diff((v**2-1)**2/4 + sp.Rational(3, 8)*v**2, v)
assert sp.factor(radial - v*(v**2-sp.Rational(1, 4))) == 0
print("Mass form:", sp.factor(2*energy))
print("Squared masses:", list(eigenvalues.diagonal()))
print("Photon generator:", sp.factor(g*gp/length), "times Q")
print("Static radial equation:", sp.factor(radial), "= 0")
