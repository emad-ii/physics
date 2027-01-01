"""Exact checks on family freedom at the stationary neutral doublet.

Run with Python 3 and SymPy. The family matrix Y is an additional input.
The normalized signed map has A†A = 2I, and the doublet chart contributes
I/4 at radius 1/2. Thus the modified input Gram on the family factor is
Y†Y/2. No equality between the cubic channel weights and Y is assumed.
"""

from itertools import product

from sympy import I, diag, eye, kronecker_product, ones, simplify, sqrt, symbols


def clean(m):
    return m.applyfunc(simplify)


def gram(y):
    return clean(y.H * y / 2)


def witness(m, u):
    return sqrt(2) * diag(*m) * u.H


def main():
    # Check the actual five weights and all 16 charge-reversing partners.
    q = (-1, -1, -1, 3, 0)
    h = (-2, -2, -2, 3, 3)
    channels = {}
    for x in product((0, 1), repeat=5):
        if sum(x) % 2:
            continue
        z = tuple(1 - xi if i < 4 else xi for i, xi in enumerate(x))
        assert sum(a * (b + c) for a, b, c in zip(q, x, z)) == 0
        assert sum(a * (b + c) for a, b, c in zip(h, x, z)) == (3 if x[4] else -3)
        pair = tuple(sorted(sum(a * b for a, b in zip(h, y)) for y in (x, z)))
        channels[pair] = channels.get(pair, 0) + 1
    assert channels == {(-4, 1): 6, (1, 2): 6, (-3, 6): 2, (-3, 0): 2}

    ident, j = eye(3), ones(3)
    assert gram(ident) == ident / 2
    # Permutations alone preserve a double eigenvalue. Gram lines remove
    # the off-diagonal term as well.
    a, b, t = symbols("a b t", real=True)
    h0 = (a - b) * ident + b * j
    # EightBridge.slot i j k = 2 - [i, -i-j, j][k] mod 3.
    orders = {tuple((2 - k) % 3 for k in (i, -i-j, j))
              for i, j in product(range(3), repeat=2) if i != j}
    assert len(orders) == 6
    for p in orders:
        mat = ident[:, list(p)]
        assert h0 * mat == mat * h0
    assert simplify((t * ident - h0).det() - (t - a + b)**2 * (t - a - 2*b)) == 0
    proj = diag(1, 0, 0)
    assert (proj * h0 - h0 * proj)[0, 1] == b

    m = symbols("m:3", nonnegative=True)
    u = ident + (I - 1) * j / 3
    assert clean(u.H * u) == ident
    assert clean(u.H * gram(witness(m, u)) * u) == diag(*(x*x for x in m))
    # Same two nondegenerate spectra with aligned or complex relative basis.
    left = gram(witness((1, 2, 3), ident))
    aligned = gram(witness((2, 3, 4), ident))
    mixed = gram(witness((2, 3, 4), u))
    assert clean(u.H * mixed * u) == aligned
    assert left * aligned == aligned * left
    det = simplify((left * mixed - mixed * left).det())
    assert det == 22400 * I / 3
    # The 5 gauge slots and 2 chart columns survive the family change.
    # Pull the normalized pole Gram 2I through Y and apply chart Gram I/4.
    y = witness((2, 3, 4), u)
    enlarged = kronecker_product(y, eye(5))
    full = kronecker_product(enlarged.H * (2 * eye(15)) * enlarged, eye(2) / 4)
    assert clean(full) == kronecker_product(mixed, eye(10))
    print("Charge channels:", channels)
    print("Undeformed squared masses:", tuple(gram(ident).diagonal()))
    print("Equal spectra, commutator determinants:", 0, det)


if __name__ == "__main__":
    main()
