"""Exact checks for the two chiral amplitudes in a changing volume a**3.
Run with Python and SymPy. No fitting or unit-dependent numerical inputs.
"""
from sympy import Matrix, Rational, diff, eye, factor, simplify, symbols

a, k, m, da, dm, P, rho, K, kap = symbols("a k m da dm P rho K kap", real=True)
A, B, C, D = symbols("A B C D", real=True)
p, H = k/a, da/a
block = Matrix([[p, m], [m, -p]])
assert simplify(block**2 - (p**2 + m**2)*eye(2)) == Matrix.zeros(2)
tangent = {a: da, m: dm, A: p*B+m*D, B: -p*A-m*C,
           C: m*B-p*D, D: -m*A+p*C}


def rate(f):
    return factor(sum(diff(f, s)*v for s, v in tangent.items()))


X, Y = 2*(A*C+B*D), 2*(A*D-B*C)
Z, N = A*A+B*B-C*C-D*D, A*A+B*B+C*C+D*D
E = p*Z + m*X
density = E/a**3
assert rate(N) == 0
assert factor(X**2 + Y**2 + Z**2 - N**2) == 0
assert all(factor(rate(f)-g) == 0 for f, g in [(X, -2*p*Y),
           (Y, 2*p*X-2*m*Z), (Z, 2*m*Y), (E, -H*p*Z+dm*X)])
assert factor((p*p+m*m)*N*N-E*E - (p*X-m*Z)**2 - (p*p+m*m)*Y*Y) == 0
print("Chiral block, norm, all three bilinears, energy rate and spectral bound passed")

# The pressure is an unknown in the continuity equation. Keep da = 0 in the identity.
balance = rate(density) + 3*H*(density+P)
assert factor(a**4*balance - (rate(a*m)*X-da*a**3*(density-3*P))) == 0
for mass_rate, pressure in [(0, p*Z/(3*a**3)), (-H*m, density/3)]:
    assert factor(balance.subs({P: pressure, dm: mass_rate})) == 0
assert factor(rate(a**4*density) - rate(a*m)*X) == 0
assert factor(rate(E-p).subs(dm, 0) - H*p*(1-Z)) == 0
assert factor(rate(E+p).subs(dm, 0) + H*p*(1+Z)) == 0
print("Trace from d(a*m), fixed and inverse-radius gaps, comoving energy bounds passed")

# At the unit-radius stationary pair, Z = 1 and X = m, without normalizing each mode.
assert factor((E - (1+m*m)).subs({a: 1, k: 1}) - (Z-1) - m*(X-m)) == 0
profile = {a: 1, k: 1, B: 0, D: 0, m: 2*A*C}
assert factor((density - 3*p*Z/(3*a**3) - m**2).subs(profile)) == 0
# Conservation and the acceleration equation propagate the Friedmann integration constant.
h = symbols("h", real=True)
tangent.update({a: a*h, rho: -3*h*(rho+P), h: K/a**2-kap*(rho+P)/2})
assert rate(h**2 + K/a**2 - kap*rho/3) == 0
print("Unit stationary trace and Friedmann first integral passed")

# Einstein response, both indices down in the orthonormal frame.
U, V, L = symbols("U V L", real=True)
metric = Matrix.diag(-1, 1, 1, 1)
fluid = kap*Matrix.diag(rho, P, P, P)
trace = (metric*fluid).trace()
assert factor(trace-kap*(3*P-rho)) == 0
slow = Matrix.diag(3, 1, 1, 1)/2
assert simplify(fluid - trace*metric/4 - kap*(rho+P)*slow/2) == Matrix.zeros(4)
ricci = Matrix.diag(-3*U, U+2*V, U+2*V, U+2*V)
response = ricci + (3*L-(metric*ricci).trace()/2)*metric
assert simplify(response.subs({V: L+kap*rho/3,
                U: L-kap*(rho+3*P)/6})-fluid) == Matrix.zeros(4)
# Unit static balanced pair and its unique coefficients.
data = {rho: 1+m*m, P: Rational(1, 3), kap: 6/(4+3*m*m),
        L: (2+m*m)/(4+3*m*m)}
assert simplify((response.subs({U: 0, V: 1})-fluid).subs(data)) == Matrix.zeros(4)
print("Trace-free slow matrix, fluid Friedmann equations and unit calibration passed")
