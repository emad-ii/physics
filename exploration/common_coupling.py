"""Exact checks for Derivations/CommonCoupling.lean. Run with Python and SymPy.

The two sectors are defined by splitting the magnetic triad stress of the
static unit cylinder with complementary CAR probabilities. This tests the
effect of the split and makes no microscopic source postulate.
"""

from sympy import Matrix, Rational, diag, diff, exp, eye, simplify, solve, symbols, zeros


def check():
    a, b, lam, j = symbols("a b Lambda J", real=True)
    assert (Matrix([[a, b]]) * Matrix([j, -j]))[0].expand() == ((a - b) * j).expand()

    # Connected exchanges AB and BC have precisely the common coefficients.
    exchange = Matrix([[1, -1, 0], [0, 1, -1]])
    assert exchange.nullspace() == [Matrix([1, 1, 1])]

    t, rate = symbols("t rate", real=True)
    q = 1 / (1 + exp(rate * t))
    reverse = q.subs(rate, -rate)
    assert simplify(q + reverse - 1) == 0
    assert simplify(diff(q, t) + rate * q * (1 - q)) == 0

    # Mixed Einstein tensor at zero cosmological term on the static unit cylinder.
    ricci = diag(0, 2, 2, 2)
    einstein = ricci - ricci.trace() * eye(4) / 2
    stress = diag(-3, 1, 1, 1) / 2
    A, B = q * stress, reverse * stress
    assert (A + B - stress).applyfunc(simplify) == zeros(4)

    # Connection terms cancel for spatially isotropic diagonal tensors here.
    # Gamma[i,k,l] = delta_space[i,k] x[l] - delta_space[i,l] x[k].
    x = (0, *symbols("x1:4", real=True))
    signs = (-1, 1, 1, 1)

    def gamma(i, k, l):
        return int(i == k != 0) * x[l] - int(i == l != 0) * x[k]

    def divergence(T):
        def component(col):
            correction = sum(
                signs[i] * gamma(i, k, i) * T[k, col]
                - signs[k] * gamma(i, col, k) * T[i, k]
                for i in range(4) for k in range(4)
            )
            assert simplify(correction) == 0
            return diff(T[0, col], t)

        return Matrix([component(col) for col in range(4)])

    current = divergence(A)
    assert (current + divergence(B)).applyfunc(simplify) == zeros(4, 1)
    assert current.subs(t, 0) == Matrix([3 * rate / 8, 0, 0, 0])
    assert (divergence(a * A + b * B) - (a - b) * current).applyfunc(simplify) == zeros(4, 1)

    residual = einstein + lam * eye(4) - a * A - b * B
    # At zero rate only the sum of coefficients is fixed.
    static = solve(list(residual.subs(rate, 0)), [lam, b], dict=True)
    assert static == [{lam: Rational(3, 2), b: 2 - a}]

    # For nonzero rate, conservation forces equality. Solve every component.
    moving = solve([a - b, *residual.subs(t, 0)], [lam, a, b], dict=True)
    assert moving == [{lam: Rational(3, 2), a: 1, b: 1}]
    assert residual.subs(moving[0]).applyfunc(simplify) == zeros(4)
    print("Exact checks passed. Nonzero rate fixes both coefficients to one.")
    print("At rest their sum is two. In both cases Lambda = 3/2.")


if __name__ == "__main__":
    check()
