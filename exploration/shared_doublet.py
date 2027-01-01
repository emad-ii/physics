"""A single homogeneous doublet with fixed family couplings."""
from sympy import I, Matrix, Rational, diag, eye, kronecker_product, simplify, sqrt, symbols

a, b, c, d, t = symbols("a b c d t", real=True)
u, v = a + I*b, c + I*d
Q = Matrix([[u, -v.conjugate()], [v, u.conjugate()]])
size = a*a + b*b + c*c + d*d
assert (Q.H * Q).expand() == size * eye(2)
assert Q.subs({a:0, b:0, c:0, d:0}) == Matrix.zeros(2)
assert (Q.subs({a:t*a, b:t*b, c:t*c, d:t*d})-t*Q).expand() == Matrix.zeros(2)

# A†A = 2 I reduces the family input Gram to 2 Y†Y times the spin Gram.
Y = Matrix(3, 3, symbols("y:9", complex=True))
gram = Y.H * Y / 2
lifted = kronecker_product(gram, eye(5), eye(2))
full = kronecker_product(2*Y.H*Y, eye(5), (Q.H*Q).expand())
assert (full - 4*size*lifted).expand().is_zero_matrix
assert full.subs({a:0, b:0, c:Rational(1,2), d:0}) == lifted

# The same unitary family rotation diagonalizes every magnitude and orientation.
m = symbols("m:3", nonnegative=True)
U = eye(3)+(I-1)*Matrix.ones(3)/3
assert (U.H * U).expand() == eye(3)
W = sqrt(2)*diag(*m)*U.H
ref = W.H * W / 2
assert (U.H * (4*size*ref) * U - diag(*((2*sqrt(size)*mi)**2 for mi in m))).expand().is_zero_matrix
assert (4*size*ref).subs({a:0,b:0,c:0,d:0}).is_zero_matrix
r = symbols("r", positive=True)
assert simplify(4*r*r*gram/(4*r*r)-gram).is_zero_matrix
print("All 30 squared masses scale by four times the doublet size, including at zero.")

# A change of output frame can preserve the input Gram even when Y varies.
assert ((U*Y).H*(U*Y)-Y.H*Y).expand().is_zero_matrix
# Input rotation preserves the spectrum yet can change the matrix.
D = diag(1, 2, 3)
assert (U.H*D*D*U).charpoly().as_expr().expand() == (D*D).charpoly().as_expr()
assert ((U.H*D*D*U).expand() - D*D).is_zero_matrix is False
print("Equal full Grams are stronger than equal lists of masses.")

# A nonzero common multiplier transports and reflects equality of spectra.
x = symbols("x")
P = (D*D).charpoly(x).as_expr()
P_r = (4*r**2*D*D).charpoly(x).as_expr()
assert simplify(P_r-(4*r**2)**3*P.subs(x,x/(4*r**2))) == 0
assert simplify(P-P_r.subs(x,4*r**2*x)/(4*r**2)**3) == 0
assert kronecker_product(4*r**2*D*D,eye(10)).charpoly(x).as_expr() == (P_r**10).expand()
print("A nonzero common scaling and tenfold lift preserve spectral information.")
