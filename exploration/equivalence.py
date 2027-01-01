"""Local checks for conserved dust, passive response and the spherical mass."""
from sympy import Function, Matrix, diff, expand, simplify, sqrt, symbols

# A freely chosen orthonormal frame jet. Gamma[i,j,k] is skew in j,k.
rho = symbols("rho")
u = symbols("u:4")
dr = symbols("dr:4")
du = Matrix(4, 4, lambda i,j: symbols(f"d{i}u{j}"))
sg = [-1,1,1,1]
J = range(4)


def gamma(i,j,k):
    if j==k:
        return 0
    return (1 if j<k else -1)*symbols(f"G{i}{min(j,k)}{max(j,k)}")


def derivative(i,f):
    return diff(f,rho)*dr[i]+sum(diff(f,u[k])*du[i,k] for k in J)


T = Matrix(4,4,lambda i,j: rho*u[i]*sg[j]*u[j])
flow = sum(derivative(i,rho*u[i])+sum(sg[i]*gamma(i,k,i)*rho*u[k]
           for k in J) for i in J)
n = sum(sg[i]*u[i]**2 for i in J)
acc = [sum(u[i]*(sg[j]*du[i,j] - sum(gamma(i,j,k)*u[k] for k in J))
           for i in J) for j in J]
for j in J:
    divergence = sum(derivative(i,T[i,j])+sum(sg[i]*gamma(i,k,i)*T[k,j]
                 -sg[k]*gamma(i,j,k)*T[i,k] for k in J) for i in J)
    assert expand(divergence - flow*sg[j]*u[j] - rho*acc[j])==0
assert expand(2*sum(u[j]*acc[j] for j in J)-sum(u[i]*derivative(i,n) for i in J))==0
print("Dust divergence splits into transport and acceleration.")

m,c = symbols("m c", positive=True)
x,p,G,F,Mp,t = symbols("x p G F Mp t", real=True)
energy = c*sqrt(p**2+(m*c)**2)
H = (1+G*x/c**2)*energy+F*x
accel = diff(H,p,x)*diff(H,p)-diff(H,p,p)*diff(H,x)
assert simplify(accel.subs({x:0,p:0})+G+F/m)==0
assert simplify(diff(H,x).subs({p:0,F:0})-m*G)==0
trajectory = -Mp*G*t**2/(2*m)
momentum = -Mp*G*t
assert simplify(m*diff(trajectory,t)-momentum)==0
assert simplify(diff(momentum,t)+diff(p**2/(2*m)+Mp*G*x,x))==0
print("Metric redshift gives mass-independent release. Independent potentials allow different falls.")

r=symbols("r",positive=True)
h,kappa,M = symbols("h kappa M")
f=Function("f")(r)
mass=r*(1-f-h**2*r**2)/2
response=(1-f-r*diff(f,r))/r**2-3*h**2
assert simplify(diff(mass,r)-r**2*response/2)==0
assert simplify(mass.subs(f,1-2*M/r-h**2*r**2)-M)==0
uniform=1-(h**2+kappa*rho/3)*r**2
assert simplify(response.subs(f,uniform).doit()-kappa*rho)==0
assert simplify(mass.subs(f,uniform)-kappa*rho*r**3/6)==0
print("The 00 response integrates to the exterior mass, including the constant-density calibration.")

# Euler projection for a pressure gradient. Contracted conservation gives flow=u.P.
P = symbols("P:4")
dP = sum(u[j]*P[j] for j in J)
assert expand(sum(u[j]*(P[j]+dP*sg[j]*u[j]) for j in J) - (1+n)*dP)==0
print("Pressure force projects to the rest space.")

# Static dust on the unit round space and a static Kottler exterior.
R = symbols("R",positive=True)
fi = 1-r**2
fe = 1-2*(R**3/3)/r-r**2/3
assert simplify(fe.subs(r,R)-fi.subs(r,R))==0
assert simplify(diff(fe,r).subs(r,R))==0
assert simplify((1-fi-r*diff(fi,r))/r**2-1)==2
assert simplify((1-fe-r*diff(fe,r))/r**2-1)==0
assert simplify(-diff(fi,r)/(2*r)-fi*(r/fi)/r)==0
assert simplify(r**2/sqrt(fi)-r**2-r**4/(sqrt(fi)*(1+sqrt(fi))))==0
print("Surface lapse and slope agree. Proper-volume energy exceeds the mass integral for 0 < R < 1.")

# Vary the local rest mass in space. Test the full Hamiltonian vector field.
A = symbols("A", positive=True)
n = Function("N")(x)
mass = Function("m", positive=True)(x)
other = Function("b", positive=True)(x)
def model(M):
    return n*c*sqrt(p**2+(M*c)**2)

def release(M):
    v = diff(model(M), p)
    force = -diff(model(M), x)
    return simplify((diff(v,x)*v+diff(v,p)*force).subs(p,0)
                    .subs(diff(n,x),G/c**2).subs(n,1))

assert simplify(model(A*mass).subs(p,A*p)-A*model(mass)) == 0
assert simplify(diff(model(A*mass),p).subs(p,A*p)-diff(model(mass),p)) == 0
assert simplify(diff(model(A*mass),x).subs(p,A*p)-A*diff(model(mass),x)) == 0
assert simplify(release(mass)+G+c**2*diff(mass,x)/mass) == 0
assert simplify((release(mass)-release(other))*mass/other +
                c**2*diff(mass/other,x)) == 0
print("Common mass profiles up to scale give identical trajectories and release accelerations.")
