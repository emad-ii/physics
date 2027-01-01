"""Exact four-mode CHSH calculation. Run with Python 3 and SymPy.

The vacuum occupation convention is <f f†> = 1 for a positive frequency
and zero for a negative frequency. The two wings are commuting even mode
algebras. The experiment does not assume they have spacelike support.
"""
from itertools import product

from sympy import Matrix, eye, Rational, simplify, sqrt, zeros


def lowering(i):
    """Fermionic lowering operator in the binary occupation basis."""
    a = zeros(16)
    for n in range(16):
        if n & (1 << i):
            a[n ^ (1 << i), n] = (-1) ** bin(n % (1 << i)).count("1")
    return a


def exact(matrix):
    return matrix.applyfunc(simplify)


def wing(a, b):
    """Projector on one excitation, Z and X, extended by zero."""
    n, m = a.H * a, b.H * b
    return n + m - 2 * n * m, n - m, a.H * b + b.H * a


def main():
    ident = eye(16)
    # Modes 0,1 are positive-frequency and 2,3 negative-frequency.
    vacuum = ident[:, 12]
    p, q, m, n = map(lowering, range(4))

    def mean(op):
        return simplify((vacuum.H * op * vacuum)[0])

    for f, value in zip([p, q, m, n], [1, 1, 0, 0]):
        assert mean(f * f.H) == value

    # Balanced mixing of one positive and one negative mode in each pair.
    a, b, c, d = [f / sqrt(2) for f in (p + m, q + n, p - m, q - n)]
    mixed = [a, b, c, d]
    for i, j in product(range(4), repeat=2):
        f, g = mixed[i], mixed[j]
        assert f * g.H + g.H * f == int(i == j) * ident
        assert f * g + g * f == zeros(16)

    left, z, x = wing(a, b)
    right, u, v = wing(c, d)
    # Keep all trials. A wing with zero or two excitations returns +1.
    A = [ident - left + z, ident - left + x]
    B = [ident - right - (u + v) / sqrt(2), ident - right - (u - v) / sqrt(2)]
    for op in A + B:
        assert op.H == op
        assert exact(op * op) == ident

    prob = {}
    for i, j in product(range(2), repeat=2):
        assert exact(A[i] * B[j] - B[j] * A[i]) == zeros(16)
        for s, t in product([-1, 1], repeat=2):
            value = mean((ident + s * A[i]) * (ident + t * B[j])) / 4
            assert value >= 0
            prob[i, j, s, t] = value
        assert simplify(sum(prob[i, j, s, t] for s, t in product([-1, 1], repeat=2))) == 1
        for s in [-1, 1]:
            assert simplify(sum(prob[i, j, s, t] for t in [-1, 1])) == Rational(2 + s, 4)
            assert simplify(sum(prob[i, j, t, s] for t in [-1, 1])) == Rational(2 + s, 4)

    chsh = A[0] * (B[0] + B[1]) + A[1] * (B[0] - B[1])
    classical = max(abs(i * (k + l) + j * (k - l))
                    for i, j, k, l in product([-1, 1], repeat=4))
    assert classical == 2
    assert mean(left * right) == Rational(1, 2)
    assert mean(chsh) == 1 + sqrt(2) > classical
    print("Joint one-excitation weight:", mean(left * right))
    print("Correlation matrix:", Matrix(2, 2, lambda i, j: mean(A[i] * B[j])))
    print("CHSH:", mean(chsh), "> classical bound", classical)


if __name__ == "__main__":
    main()
