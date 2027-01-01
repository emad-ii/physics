"""Lift a chiral pair to a normalized signed mode with arbitrary m(t)."""
from sympy import I, Matrix, symbols, zeros, eye, kronecker_product, simplify, sqrt

A,B,C,D,p,m = symbols("A B C D p m", real=True)
a,b = A+I*B,C+I*D
w = Matrix([a,b])
velocity = Matrix([p*B+m*D+I*(-p*A-m*C),m*B-p*D+I*(-m*A+p*C)])
block = Matrix([[p,m],[m,-p]])
assert (velocity+I*block*w).expand() == zeros(2,1)

# A non-coordinate complex eigenvector. The lift only uses normalization
# and its signed eigenvalue, so the complementary eigenvalue is arbitrary.
q = symbols("q",real=True)
u = Matrix([1, I, 2-I])/sqrt(7)
H = p*u*u.H+q*(eye(3)-u*u.H)
W = kronecker_product(eye(2),u)
full = Matrix.vstack(Matrix.hstack(H,m*eye(3)),Matrix.hstack(m*eye(3),-H))
assert simplify(W.H*W) == eye(2)
assert simplify(W.H*W*w-w) == zeros(2,1)
assert simplify(W*velocity+I*full*W*w) == zeros(6,1)
assert simplify(W.H*full-block*W.H) == zeros(2,6)
print("Lift, projection and instantaneous evolution agree at arbitrary signed frequency and mass.")
