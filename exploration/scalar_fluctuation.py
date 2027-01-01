"""Original doublet pulse, its time-translation variation and the signed Gram gap."""
from sympy import Rational, symbols, diff, cosh, sqrt, simplify, trigsimp, exp, log

t, x = symbols("t x", real=True)
half = Rational(1, 2)
force = (x**2 - half**2)*x
radial = sqrt(2)/(2*cosh(t/2))
velocity = diff(radial, t)
stiffness = diff(force, x)
gap = 2*x**2
assert simplify(stiffness-gap-(x**2-half**2)) == 0
assert trigsimp(diff(radial, t, 2) + force.subs(x, radial)) == 0
assert trigsimp(diff(velocity, t, 2) + stiffness.subs(x, radial)*velocity) == 0
assert diff(velocity, t).subs(t, 0) == -sqrt(2)/8

ratio = simplify((stiffness/gap).subs(x, radial))
assert trigsimp(ratio-(3*half-cosh(t/2)**2/4)) == 0
assert ratio.subs(t, 0) == Rational(5, 4)
crossing = 2*log(1+sqrt(2))
assert simplify(radial.rewrite(exp).subs(t, crossing) - half) == 0
assert simplify(ratio.rewrite(exp).subs(t, crossing) - 1) == 0
assert simplify(velocity.rewrite(exp).subs(t, crossing) + sqrt(2)/8) == 0
print("Pulse stiffness to Gram ratio falls from 5/4 to 1, with nonzero crossing speed.")
