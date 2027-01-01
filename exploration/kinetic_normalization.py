"""Neutral kinetic metrics with independent hypercharge normalization."""
from sympy import Matrix, Rational, simplify, symbols, eye, diag, zeros, sqrt
from itertools import combinations
Y = diag(-2,-2,-2,3,3)
T = diag(0,0,0,1,-1)/2
a,b,g,h = symbols('a b g h',positive=True)
def project(M):
    return (Y*M).trace()*Y/30
def length(M):
    V = a*M + (b-a)*project(M)
    return simplify((V.H*V).trace())

assert project(Y)==Y and project(T)==zeros(5)
assert length(g*T)==a**2*g**2/2 and length(h*Y/6)==5*b**2*h**2/6
for i,j in combinations(range(5),2):
    e = eye(5)
    D = diag(*(e[:,i]-e[:,j]))
    expected = 2*a*a if Y[i,i]==Y[j,j] else (7*a*a+5*b*b)/6
    assert simplify(length(D) - expected)==0
assert length(g*T).subs(a,sqrt(2)/g)==1
assert simplify(length(h*Y/6).subs(b,sqrt(Rational(6,5))/h)-1)==0
print("Every coupling pair admits a positive metric. A mixed slot exchange tests a=b.")

d = symbols("d:5")
c = symbols("c")
G = Matrix(5,5,lambda i,j: d[i] if i==j else (d[i]+d[j]-c)/2)
for M in [T,Y/6]:
    x = Matrix(list(M.diagonal()))
    assert simplify((x.T*G*x)[0] - c*(x.T*x)[0]/2)==0
assert simplify((T*T).trace()/((T*T).trace()+(Y*Y).trace()/36))==Rational(3,8)
print("Common length on all slot differences forces the trace ratio on the two axes.")
