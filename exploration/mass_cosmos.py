"""Solve for a closed homogeneous solution in a specified ansatz, then recheck it."""
from sympy import Matrix, Poly, Rational as Q, atan, cosh, diff, expand, simplify
from sympy import sinh, solve, sqrt, symbols, trigsimp

# a = sqrt(b) cosh(t), phi = 2/a, V(x) = W*x**2 + D*x**4, k=3/2, g=1.
# z denotes 1/a, h=a'/a, h**2 = 1-b*z**2, h' = b*z**2.
z, b, x, W, D, c, d, L = symbols("z b x W D c d L", real=True)
V = W*x**2 + D*x**4
h2 = 1-b*z**2
phi = 2*z
E = Q(5, 2)
pair = Matrix([2, 1])/sqrt(5)
block = Matrix([[Q(3, 2), 2], [2, -Q(3, 2)]])
assert simplify(block*pair - E*pair) == Matrix.zeros(2, 1)
# The vacuum basis supplies the negative Weyl frequency. Swap the two components.
swap = Matrix([[0, 1], [1, 0]])
signed = Matrix([[-Q(3, 2), 2], [2, Q(3, 2)]])
assert signed*swap == swap*block
assert simplify(signed*swap*pair - E*swap*pair) == Matrix.zeros(2, 1)
X, Z = 2*pair[0]*pair[1], pair[0]**2-pair[1]**2
rho, P = E*z**4, Z*z**4/2
kin = h2*phi**2/2
s = kin + V.subs(x, phi)
p = kin - V.subs(x, phi)
# c and d are independent constant source coefficients, L is Lambda/3.
residuals = [-(b*z**2+2*h2)*phi + diff(V, x).subs(x, phi) + X*z**3,
             3*(h2+z**2-L)-c*rho-d*s, 2*(b*z**2-z**2)+c*(rho+P)+d*(s+p)]
eqs = [e for f in residuals for e in Poly(expand(f), z).all_coeffs()]
solutions = solve(eqs, [W, D, c, d, L, b], dict=True)
print("Coefficient solutions including degenerate couplings", solutions)
physical = [u for u in solutions if u.get(c, 0) > 0 and u.get(d, 0) > 0]
assert physical == [{W: 1, D: -Q(11, 160), c: Q(3, 20), d: Q(3, 20),
                     L: 1, b: Q(7, 10)}]
sol = physical[0]
assert simplify((rho+s).subs(sol) - 6*z**2) == 0
assert simplify((P+p).subs(sol) + 2*z**2) == 0

t = symbols("t", real=True)
a = sqrt(sol[b])*cosh(t)
theta = E*atan(sinh(t))/sqrt(sol[b])
assert trigsimp(diff(theta, t)-E/a) == 0
assert simplify(diff(a, t, 2)-a) == 0
assert trigsimp(diff(a, t)**2 - a**2 + sol[b]) == 0
f = 2/a
v = diff(f, t)
assert trigsimp(diff(v, t) + 3*diff(a, t)*v/a + diff(V, x).subs(sol).subs(x, f)
                + X/a**3) == 0
assert trigsimp(v*X/a**3 + 8*diff(a, t)/(5*a**5)) == 0
print("Closed scale, phase, scalar source, energy, pressure and transfer passed")
