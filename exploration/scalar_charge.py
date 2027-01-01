"""Scalar force, stress trace and local release in the same normalization."""
from sympy import symbols, Function, diff, simplify, expand
x = symbols("x", real=True)
M, B = [Function(name, positive=True)(x) for name in ("M","B")]
a, c = symbols("a c", positive=True)
G, p, X, Z, v = symbols("G p X Z v", real=True)
rho = (p*Z+M*X)/a**3
P = p*Z/(3*a**3)
J = diff(M,x)*X/a**3
alpha = diff(M,x)/M
assert simplify(J-alpha*(rho-3*P))==0
assert simplify(diff(M/B,x)-(M/B)*(alpha-diff(B,x)/B))==0
assert simplify((-G-c**2*alpha+G)*(rho-3*P)+c**2*J)==0
# The continuity equation uses the actual matter energy and momentum rates.
u,Y = symbols("u Y", real=True)
rate = (-u*p*Z/a + p*2*M*Y + diff(M,x)*v*X - M*2*p*Y)/a**3 - 3*u*rho/a
assert expand(rate+3*u*(rho+P)/a-v*J)==0
print("Scalar source / trace = logarithmic mass derivative where the trace is nonzero.")
