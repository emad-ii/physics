"""Read the two generator coefficients from a single occupied Weyl mode."""
from sympy import I, Matrix, eye, simplify, symbols

A, B, C, D, p, m, mu, nu, eta, k = symbols("A B C D p m mu nu eta k", real=True)
a, q = symbols("a q", positive=True)
state = Matrix([A + I*B, C + I*D])
spin = -I * Matrix([[p, m], [m, -p]]) * state
jet = Matrix([x for z in spin for x in z.as_real_imag()])
cols = jet.jacobian([p, m])
N = A**2+B**2+C**2+D**2
assert simplify(cols.T*cols - N*eye(2)) == Matrix.zeros(2)
assert simplify(cols.T*jet - N*Matrix([p, m])) == Matrix.zeros(2, 1)

# The time change gives (eta * k, eta * mu).  Compare with (k/a, m).
# Dividing by N needs occupation, and recovering eta also needs k != 0.
def at(x, y):
    return jet.subs({p:x, m:y})

diff = at(eta*k, eta*mu) - at(k/a, m)
assert simplify(cols.T*diff - N*Matrix([k*(eta-1/a), eta*mu-m])) == Matrix.zeros(2, 1)
assert simplify(diff.subs({eta:1/a, m:mu/a})) == Matrix.zeros(4, 1)
assert simplify(diff.subs({k:0, m:eta*mu})) == Matrix.zeros(4, 1)
assert simplify(diff.subs({A:0, B:0, C:0, D:0})) == Matrix.zeros(4, 1)
assert simplify((mu/a)*(nu/q) - (mu/q)*(nu/a)) == 0
print("The occupied jet determines both coefficients. Nonzero Weyl frequency fixes clock and mass.")
