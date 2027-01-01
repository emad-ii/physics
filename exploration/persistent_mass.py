"""Exact checks for a homogeneous real scalar on a prescribed expansion."""
from sympy import Rational as Q, cos, diff, factor, limit, log, oo, simplify, sin, sqrt, symbols

t, c, b, a, phi, v, h = symbols("t c b a phi v h", positive=True)
shift = Q(3, 4) / a**2
energy = v**2/2 + (phi**2 - 1)**2/4 + shift*phi**2/2
acc = -3*h*v - (phi**2 - 1 + shift)*phi
rate = diff(energy, a)*h*a + diff(energy, phi)*v + diff(energy, v)*acc
assert simplify(rate + h*(3*v**2 + shift*phi**2)) == 0

radius = sqrt(Q(3, 4) + (c*t)**2)
fixed, scaled = c*t/radius, b/radius


def residual(f, m):
    return factor(diff(f, t, 2) + 3*diff(radius, t)/radius*diff(f, t)
                  + (f**2 - m + shift.subs(a, radius))*f)


assert residual(fixed, 1) == 0
other = residual(scaled, radius**-2)
assert simplify(other - b*(b**2 - c**2 - Q(1, 4))/radius**3) == 0
choice = {c: Q(3, 8), b: Q(5, 8)}
assert other.subs(choice) == 0
assert (fixed - scaled).subs(choice).subs(t, Q(5, 3)) == 0
assert limit(fixed, t, oo) == 1
assert limit(scaled, t, oo) == 0
print("Energy derivative", factor(rate))
print("Fixed residual", residual(fixed, 1), "Scaled residual", other)
print("Matching time", (b/c).subs(choice), "Late amplitudes", 1, 0)

# The pressure estimate uses the monotonicity of E/m - k/(a*m).
k, m, da, dm, Z, Y = symbols("k m da dm Z Y", real=True)
q = k/(a*m)
rate = -2*(k/a)*Y + 2*q*m*Y + (Z - 1)*(diff(q, a)*da + diff(q, m)*dm)
assert simplify(rate - k*(da*m + a*dm)*(1-Z)/(a*m)**2) == 0

# An explicit normalized pair at k = 3/2 with conformal mass 2.
phase = Q(5, 2)/c * log(c*t + radius)
assert simplify(diff(phase, t) - Q(5, 2)/radius) == 0
A, B = 2*cos(phase)/sqrt(5), -2*sin(phase)/sqrt(5)
C, D = A/2, B/2
p, mu = Q(3, 2)/radius, 2/radius
for f, df in zip((A, B, C, D), (p*B+mu*D, -p*A-mu*C, mu*B-p*D, -mu*A+p*C)):
    assert simplify(diff(f, t) - df) == 0
X, Z = 2*(A*C+B*D), A**2+B**2-C**2-D**2
assert simplify((p*Z + mu*X)*radius) == Q(5, 2)
print("Test pair: a times energy =", Q(5, 2))
