"""Exact neutral charge forms for the 10, dual five and two singlets.
Run with Python 3 and SymPy. Weights are constant on gauge multiplets.
"""

from itertools import combinations

from sympy import I, Matrix, Rational, diag, factor, kronecker_product, simplify, symbols


def main():
    # Entries are (2 T3, 6 Y) on each fundamental gauge slot.
    five = [(0, -2)] * 3 + [(1, 3), (-1, 3)]
    ten = [(t + u, y + z) for (t, y), (u, z) in combinations(five, 2)]
    dual = [(-t, -y) for t, y in five]
    rows = (ten + dual + [(0, 0)] * 2) * 3
    assert len(rows) == 51
    q, u, d, l, e = symbols("q u d l e", positive=True)
    w = {1: q, -4: u, 2: d, -3: l, 6: e, 0: 1}
    charges = Matrix([[Rational(t, 2), Rational(y, 6)] for t, y in rows])
    form = charges.T * diag(*(w[y] for _, y in rows)) * charges
    tw, hy = form[0, 0], form[1, 1]
    assert form[0, 1] == form[1, 0] == 0
    assert factor(3*hy - 5*tw - 3*(4*u + d + 3*e - 7*q - l)) == 0
    assert simplify(form.subs({u: q, e: q, d: l}) - (3*q + l)*diag(3, 5)/2) == Matrix.zeros(2)
    # Independent family matrices constant across each complete representation.
    x, z = Matrix([[1, I, 0], [0, 2, 1], [1, 1, 3]]), diag(0, 1, 4)
    a, b = symbols("a b", real=True)
    ans = 0
    for multiplet, y in ((ten, x), (dual, z)):
        gen = diag(*(a*t/2 + b*h/6 for t, h in multiplet))
        ans += kronecker_product(y.H * y, gen**2).trace()
    scale = (3*(x.H*x).trace() + (z.H*z).trace()) / 6
    assert simplify(ans - scale * (3*a**2 + 5*b**2)) == 0
    ratio = tw/(tw + hy)
    counter = {q: 1, u: 1, d: 1, l: 1, e: 2}
    assert form.subs(counter) == diag(6, 13)
    assert ratio.subs(counter) == Rational(6, 19)
    s = symbols("s", positive=True)
    t = (9 - 10*s)/16
    assert simplify(ratio.subs({q: 1, u: t, d: t, l: t, e: t*(19 - 16*s)/(6*s)}) - s) == 0
    print("Weighted (T3,Y) trace matrix:", form)
    print("Complete multiplets:", form.subs({u: q, e: q, d: l}))
    print("Double the weight of 6Y = 6:", form.subs(counter), "ratio", ratio.subs(counter))


if __name__ == "__main__":
    main()
