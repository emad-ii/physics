"""Normalized retained shifts, fixed versus varying labels and exact free fall."""
import sympy as s

x, t, H = s.symbols("x t H", real=True)
m, b, a, k = s.symbols("m b a k", positive=True)
z = s.symbols("z", nonnegative=True)
# Real spectral line and recovery from its two modes at 0 and a positive value.
C = lambda lam, mass: 1 / (lam + mass**2)
assert s.simplify(1/C(k, m) - 1/C(0, m) - k) == 0
assert s.simplify(C(0, m)/C(0, b) - (b/m)**2) == 0
assert s.simplify(C(z, s.sqrt(2)) - 1/(z+2)) == 0
assert s.simplify((m/a)/(b/a) - m/b) == 0
print("Equal normalized zero modes fix the positive gap. Common conversion preserves ratios.")

# Unit lapse and c=1. Compare a fixed mass and exponential response to x.
q, p = s.symbols("q p", real=True)
def exact(mass, path, mom):
    h = s.sqrt(p**2 + mass**2)
    sub = {q: path, p: mom}
    for lhs in (s.diff(h,p).subs(sub)-s.diff(path,t),
                s.diff(h,q).subs(sub)+s.diff(mom,t), h.subs(sub)-mass.subs(q,0)):
        assert s.simplify(s.trigsimp(lhs.subs(s.tanh(t),s.sinh(t)/s.cosh(t)))) == 0, lhs
    assert path.subs(t,0)==0 and mom.subs(t,0)==0
    assert s.diff(path,t).subs(t,0)==0
    return s.diff(path,t,2).subs(t,0)

assert exact(m, s.Integer(0), s.Integer(0)) == 0
assert exact(m*s.exp(q), -s.log(s.cosh(t)), -m*s.tanh(t)) == -1
print("Frozen and exponential profiles agree at release, then accelerate at 0 and -1.")
# A scalar sector label may also use an even function of the curvature scale.
assert s.simplify(C(0, m*(1+H**2))/C(0, m)-(1+H**2)**(-2)) == 0

# Doublet z = exp(x) * origin. Linear and cubic insertions differ away
# from the event orbit. Solve the two exact Hamiltonian flows.
beta = s.symbols("beta", positive=True)
assert exact(m*s.exp(beta*q), -s.log(s.cosh(beta*t))/beta, -m*s.tanh(beta*t)) == -beta
r = s.exp(x)
assert s.simplify((s.sqrt(2)*r)**2 - 2*r**2) == 0
assert s.simplify((s.sqrt(2)*s.exp(3*x))**2 - 2*(r**2)**3) == 0
for d in (1,3):
    assert exact(s.sqrt(2)*s.exp(d*q), -s.log(s.cosh(d*t))/d, -s.sqrt(2)*s.tanh(d*t)) == -d
print("Linear and cubic on the same ray have release accelerations -1 and -3.")
