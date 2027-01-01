"""Directional work on probes of a finite Hermitian matrix recovers the mass Gram."""
from sympy import I, Matrix, diff, expand, eye, simplify, symbols

# Generic doublet z and variation w, written in four real coordinates.
z = Matrix(symbols("z:4", real=True))
w = Matrix(symbols("w:4", real=True))
v = Matrix(symbols("v:2", complex=True))
s = z.dot(z)
t = symbols("t", real=True)
u = z+t*w
energy = (u.dot(u)-1)**2/4
response = ((s-1)*z).dot(w)
assert expand(diff(energy,t).subs(t,0)-response) == 0
G = 2*u.dot(u)*eye(2)
residual = (G-2*eye(2))**2
reading = (v.H*residual*v)[0]/16
weight = (v.H*v)[0]
assert simplify(reading-weight*energy) == 0
assert simplify(diff(reading,t).subs(t,0)-weight*response) == 0
# At the zero doublet the residual is 4I, which fixes the integration constant.
assert (v.H*(4*eye(2))*v)[0]/16 == weight/4

# The one- and two-slot probes recover every Hermitian entry.
a,b,c,d = symbols("a b c d", real=True)
M = Matrix([[a,b+I*c],[b-I*c,d]])
e,f = eye(2).columnspace()
def measure(x):
    return (x.H*M*x)[0].expand()
assert measure(e)==a and measure(f)==d
assert simplify((measure(e+f)-measure(e)-measure(f))/2-b)==0
assert simplify((measure(e)+measure(f)-measure(e+I*f))/2-c)==0

# The homogeneous and cubic examples agree on the unit orbit but have
# different directional work. Checking only basis vectors misses off-diagonals.
R = symbols("R",real=True)
linear = (R**2-1)**2/4
cubic = (R**6-1)**2/4
assert diff(linear,R).subs(R,1)==diff(cubic,R).subs(R,1)==0
assert diff(linear,R).subs(R,2)==6
assert diff(cubic,R).subs(R,2)==6048
print("Directional work, zero calibration and real/imaginary polarization checks passed.")
