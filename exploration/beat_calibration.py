"""Exact calibration checks for BeatCalibration.lean. Run using SymPy 1.14."""
from sympy import Matrix, Poly, Rational, atan, cosh, diff, expand, simplify, sinh
from sympy import solve, sqrt, symbols, trigsimp, zeros

z, x, b, c, d, L, D, u = symbols("z x b c d L D u", positive=True)
R = sqrt(17)
k, mu, E = Rational(3, 2), sqrt(2), R/2
g = sqrt(u)
q = mu/g
X, Z = mu/E, k/E

# The eigenvector is written here with positive momentum. The Lean proof uses
# the actual signed mode -3/2 and exchanges the left and right entries.
K = Matrix([[k, mu], [mu, -k]])
state = Matrix([E+k, mu])/sqrt(2*E*(E+k))
swap = Matrix([[0, 1], [1, 0]])
signed = Matrix([[-k, mu], [mu, k]])
assert signed*swap == swap*K
assert simplify(K*state-E*state) == zeros(2, 1)
assert simplify(state.dot(state)-1) == 0
assert simplify(2*state[0]*state[1]-X) == 0
assert simplify(state[0]**2-state[1]**2-Z) == 0

# z = 1/a, a = sqrt(b) cosh(t), u = g^2, L = Lambda/3.
phi, h2 = q*z, 1-b*z**2
V = x**2-D*x**4
rho, P = E*z**4, k*Z*z**4/3
kin = h2*phi**2/2
s, p = kin+V.subs(x, phi), kin-V.subs(x, phi)
residuals = [
    -(b*z**2+2*h2)*phi + diff(V, x).subs(x, phi) + g*X*z**3,
    3*(h2+z**2-L)-c*rho-d*s,
    2*(b*z**2-z**2)+c*(rho+P)+d*(s+p),
]
eqs = [e for f in residuals for e in Poly(expand(f), z).coeffs()]
solutions = solve(eqs, [D, b, c, d, L], dict=True)
assert len(solutions) == 1
sol = solutions[0]
expected = {D: 7*u**2/(8*R), b: 5*u/R, c: u*(1-5*u/R), d: u*(1-5*u/R), L: 1}
assert all(simplify(sol[key]-value) == 0 for key, value in expected.items())
assert all(simplify(f.subs(sol)) == 0 for f in residuals)
assert simplify((s+rho).subs(sol)-3*z**2/u) == 0
assert simplify((p+P).subs(sol)+z**2/u) == 0

# Hold the potential of MassCosmos fixed.
u0 = sqrt(11*R/140)
assert simplify(sol[D].subs(u, u0)-Rational(11, 160)) == 0
assert 0 < sol[b].subs(u, u0) < 1
assert 0 < g.subs(u, u0) < 1
assert sol[c].subs(u, u0) > Rational(3, 20)
assert sol[c].subs(u, 1) < 0
t = symbols("t", real=True)
a = sqrt(b)*cosh(t)
theta = E*atan(sinh(t))/sqrt(b)
assert trigsimp(diff(theta, t)-E/a) == 0
f = q/a
v = diff(f, t)
scalar = diff(v, t)+3*diff(a, t)*v/a+diff(V, x).subs(x, f)+g*X/a**3
assert simplify(trigsimp(scalar).subs(sol)) == 0
assert simplify(trigsimp(g*v*X/a**3 + 4*diff(a, t)/(R*a**5))) == 0
for label, expr in [("g", g), ("q", q), ("b", sol[b]), ("kappa", sol[c])]:
    print(label, expr.subs(u, u0).evalf(12))
