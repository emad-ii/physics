"""Static homogeneous doublet with the spin Laplacian scaled by R⁻²."""
from sympy import Rational, diff, factor, limit, oo, simplify, solve, sqrt, symbols

R, v, m, g, gp = symbols("R v m g gp", positive=True)
lap_cost = Rational(3, 4) / R**2
q = v**2
energy = (1 - 2*m*q + q**2)/4 + lap_cost*q/2
force = factor(diff(energy, v))
assert simplify(force - v*(q - m + lap_cost)) == 0
target = m - lap_cost
assert simplify(energy - (1 - target**2 + (q - target)**2)/4) == 0

fixed = sqrt(target.subs(m, 1))
threshold, = solve(target.subs(m, 1), R)
assert threshold == sqrt(3)/2 and fixed.subs(R, 1) == Rational(1, 2)
assert limit(fixed, R, oo) == 1
scaled = sqrt(target.subs(m, 1/R**2))
assert scaled == 1/(2*R) and limit(scaled, R, oo) == 0
print("Radial derivative", force)
print("Fixed coefficient, R >", threshold, "gives v =", fixed)
print("Scaled coefficient gives v =", scaled)
for term in [g**2/4, (g**2 + gp**2)/4]:
    assert limit(fixed**2 * term, R, oo) == term
    assert limit(scaled**2 * term, R, oo) == 0
    print("Squared mass limits", term, "and", 0)
