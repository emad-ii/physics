"""Check the Einstein static unit cylinder in mixed components with SymPy."""

from sympy import Matrix, diag, eye, simplify, solve, symbols, zeros


def check():
    lam, rho, pressure = symbols("Lambda rho P", real=True)
    eta = diag(-1, 1, 1, 1)
    ricci = diag(0, 2, 2, 2)
    lhs = ricci + (lam - ricci.trace() / 2) * eye(4)
    rest = Matrix([1, 0, 0, 0])

    def dust(u):
        return rho * u * u.T * eta

    assert (rest.T * eta * rest)[0] == -1
    assert solve(list(lhs - dust(rest)), [lam, rho], dict=True) == [{lam: 1, rho: 2}]
    assert solve(list(lhs), [lam], dict=True) == []
    fluid = pressure * eye(4) + dust(rest).subs(rho, rho + pressure)
    assert solve(list(lhs - fluid), [lam, rho], dict=True) == [
        {lam: 1 + pressure, rho: 2 - pressure}
    ]

    # The time component of a normalized timelike vector cannot vanish.
    # The mixed time-space equations then force every spatial stress to vanish.
    u = Matrix(symbols("u0:4", real=True))
    residual = lhs - dust(u)
    for i in range(1, 4):
        assert simplify(u[0] * (residual[i, i] - (lam - 1)) - u[i] * residual[0, i]) == 0
    for velocity in (rest, -rest):
        assert (lhs - dust(velocity)).subs({lam: 1, rho: 2}) == zeros(4)

    # All connection coefficients involving the comoving velocity vanish.
    x = (0, *symbols("x1:4", real=True))

    def gamma(i, j, k):
        return int(i == j != 0) * x[k] - int(i == k != 0) * x[j]

    for i in range(4):
        for j in range(4):
            assert gamma(i, 0, j) == gamma(i, j, 0) == gamma(0, i, j) == 0
    t = symbols("t", real=True)
    p = Matrix(symbols("p0:4", real=True))
    curve = p + t * rest
    assert curve.subs(t, 0) == p and curve.diff(t) == rest
    assert curve.diff(t, 2) == zeros(4, 1)
    print("Static unit cylinder. Lambda = 1, dust density = 2, no vacuum solution.")


if __name__ == "__main__":
    check()
