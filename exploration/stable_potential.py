"""Exact checks for the bounded extensions in Derivations/StablePotential.lean.

The matching equations concern the field values on each trajectory.
Bounded potential energy alone implies no dynamical stability result.
"""

from sympy import Rational, diff, expand, limit, oo, simplify, sqrt, symbols


def check():
    x, y, c = symbols("x y c", real=True)
    base = x**2 - 11 * x**4 / 160
    outside = base + c * (x**2 - 6)**3
    # Match the value, force and second derivative at both joins.
    for order in range(3):
        delta = diff(outside - base, x, order)
        for root in (sqrt(6), -sqrt(6)):
            assert simplify(delta.subs(x, root)) == 0

    # The first integral gives a² >= b. These are the exact peak field squares.
    R = sqrt(17)
    u = sqrt(11 * R / 140)
    b = 5 * u / R
    original = 4 / Rational(7, 10)
    beat = simplify((2 / u) / b)
    assert original == Rational(40, 7) < 6
    assert beat == Rational(56, 11) < 6

    # On 0 <= x² <= 6, base >= x²/2. For y = x² - 6 >= 0,
    # give certificates in nonnegative powers on [0,1] and [1,infinity).
    assert expand(160 * (base - x**2 / 2) - x**2 * (14 + 11 * (6 - x**2))) == 0
    residue = expand(160 * (outside - x**2 / 2).subs(x**2, y + 6))
    assert expand(residue - (21 + 52 * (1 - y) + 11 * (1 - y**2) + 160 * c * y**3)) == 0
    assert expand(residue - (84 + 52 * (y**3 - y) + 11 * (y**3 - y**2)
                             + (160 * (c - 1) + 97) * y**3)) == 0
    # The slope has the sign of x, while the curvature stays negative at the bounces.
    slope = (diff(outside, x) / x).expand().subs(x**2, y + 6)
    certificate = (1 - 11 * y / 2)**2 + 3 + (240 * c - Rational(121, 4)) * y**2
    assert expand(40 * (slope - Rational(1, 4)) - certificate) == 0
    curvature = diff(base, x, 2)
    assert curvature.subs(x**2, original) == -Rational(19, 7)
    assert curvature.subs(x**2, beat) == -Rational(11, 5)
    assert limit(outside.subs(c, 1), x, oo) == oo
    assert limit(base, x, oo) == -oo
    assert simplify((outside.subs(c, 2) - outside.subs(c, 1)).subs(x, 3)) == 27
    print("Both field ranges lie inside the common interval, peak squares 40/7 and 56/11.")
    print("C² matching and the global lower bound V(x) >= x²/2 checked for c >= 1.")


if __name__ == "__main__":
    check()
