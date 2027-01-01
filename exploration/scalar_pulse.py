"""An exact two-sector test with one scalar and a sourced round cylinder."""
from sympy import (I, Matrix, Rational as Q, cosh, diff, exp, log, simplify,
                   sqrt, symbols, tanh, conjugate, trigsimp)

t, x = symbols('t x', real=True)
p = Q(3,2)
s = 1/cosh(t)
T = tanh(t)
phi = log(cosh(t))/sqrt(5)
mass = exp(-sqrt(5)*x)
V = (1-mass**2)/5
velocity = diff(phi,t)
assert simplify(mass.subs(x,phi)-s)==0

def check(y):
    assert simplify(trigsimp(y.rewrite(exp))) == 0, y

def mode(u,v,m):
    # Swap left and right so that the signed momentum is -3/2.
    z = Matrix([v,u])
    H = Matrix([[-p,m],[m,p]])
    for residual in I*z.diff(t)-H*z:
        check(residual)
    check((z.H*z)[0]-1)
    X = conjugate(u)*v+conjugate(v)*u
    P = p*(conjugate(u)*u-conjugate(v)*v)/3
    E = (z.H*H*z)[0]
    check(diff(E,t)-diff(m,t)*X)
    return X,E,P

phase = exp(-I*p*t)/sqrt(10)
X,E,P = mode((3-I*T)*phase,s*phase,s)
phase2 = exp(-I*5*t/2)/sqrt(5)
Y,F,B = mode(2*phase2,phase2,Q(2))
for actual,expected in [(X,3*s/5),(E,p+3*s**2/10),(P,Q(1,2)-s**2/10),
                        (F,Q(5,2)),(B,Q(3,10))]:
    check(actual-expected)

check(diff(velocity,t)+diff(V,x).subs(x,phi)+diff(mass,x).subs(x,phi)*X)
rho = E+F+velocity**2/2+V.subs(x,phi)
pressure = P+B+velocity**2/2-V.subs(x,phi)
check(rho-Q(43,10))
check(pressure-Q(7,10))
kap = Q(2,5)
Lambda = Q(32,25)
check(Lambda-3+kap*rho)
check(Lambda-1-kap*pressure)
check(diff(rho,t))
assert s.subs(t,0)==1 and simplify(s.subs(t,log(2)))==Q(4,5)
print("Two normalized signed modes, scalar acceleration, transfer, conserved stress and all cylinder components agree.")
print("The mass ratio is 1/2 at zero and 2/5 at log(2).")

# Keep the coupled pulse while bounding the scalar potential globally.
u = symbols("u", nonnegative=True)
tail = ((4*u-6)**3)
assert tail.subs(u,Q(3,2)) == diff(tail,u).subs(u,Q(3,2)) == diff(tail,u,2).subs(u,Q(3,2)) == 0
# For u=M²≥2, 4u-6≥u. For u≤2 the original term is at least -1/5.
assert ((1-u)/5+u**3+Q(1,5)).subs(u,u+2).expand().is_nonnegative
print("The C² continuation V+max(4M²−6,0)³ preserves the pulse and is bounded below.")
