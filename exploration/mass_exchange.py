"""Exact algebra for Derivations/MassExchange.lean, using proper time."""

from sympy import Function, Rational, cos, diff, log, simplify, sin, solve, sqrt, symbols


def check():
    t, k, g, c, d, K, kappa = symbols("t k g c d K kappa", real=True)
    a, phi, X, Y, Z = (Function(x)(t) for x in ("a", "phi", "X", "Y", "Z"))
    V = Function("V")
    m = g * phi
    v = diff(phi, t)
    H = diff(a, t) / a
    rho = (k / a * Z + m * X) / a**3
    pressure = k / a * Z / (3 * a**3)
    scalar = v**2 / 2 + V(phi)
    scalar_pressure = v**2 / 2 - V(phi)
    current = g * v * X / a**3
    moments = {diff(X, t): -2 * k / a * Y, diff(Z, t): 2 * m * Y}

    def residual(r, p):
        return (diff(r, t) + 3 * H * (r + p)).subs(moments)

    assert simplify(residual(rho, pressure) - current) == 0
    acceleration = diff(v, t)
    driven = -3 * H * v - diff(V(phi), phi) - g * X / a**3
    total = residual(rho + scalar, pressure + scalar_pressure)
    assert simplify(total - v * (acceleration - driven)) == 0
    (solution,) = solve(total, acceleration)
    assert simplify(solution - driven) == 0
    weighted = residual(c * rho + d * scalar, c * pressure + d * scalar_pressure)
    assert simplify(weighted.subs(acceleration, driven) - (c - d) * current) == 0

    # The Friedmann constant is propagated under the acceleration equation.
    rate = K / a**2 - kappa * (rho + scalar + pressure + scalar_pressure) / 2
    constraint = H**2 + K / a**2 - kappa * (rho + scalar) / 3
    derivative = diff(constraint, t).subs(moments).subs(acceleration, driven)
    assert simplify(derivative.subs(diff(a, t, 2), a * (rate + H**2))) == 0

    # The same calculation reverses for independently weighted sources.
    wr = c * rho + d * scalar
    wp = c * pressure + d * scalar_pressure
    wrate = K / a**2 - (wr + wp) / 2
    weighted_constraint = H**2 + K / a**2 - wr / 3
    change = diff(weighted_constraint, t).subs(moments).subs(acceleration, driven)
    change = change.subs(diff(a, t, 2), a * (wrate + H**2))
    assert simplify(3 * change + (c - d) * current) == 0

    # A normalized nonzero-momentum solution in a prescribed a(t) = t.
    t = symbols("t", positive=True)
    k = Rational(3, 2)
    field = 2 / t
    phase = Rational(5, 2) * log(t)
    C, D = cos(phase) / sqrt(5), -sin(phase) / sqrt(5)
    A, B = 2 * C, 2 * D
    overlap = 2 * (A * C + B * D)
    imbalance = A**2 + B**2 - C**2 - D**2
    assert simplify(A**2 + B**2 + C**2 + D**2 - 1) == 0
    assert simplify(diff(A, t) - (k / t * B + field * D)) == 0
    assert simplify(diff(B, t) + (k / t * A + field * C)) == 0
    assert simplify(diff(C, t) - (field * B - k / t * D)) == 0
    assert simplify(diff(D, t) + (field * A - k / t * C)) == 0
    potential = 3 * field**4 / 80
    force = diff(potential, t) / diff(field, t)
    assert simplify(diff(field, t, 2) + 3 / t * diff(field, t) + force + overlap / t**3) == 0
    assert simplify(diff(field, t) * overlap / t**3 + 8 / (5 * t**5)) == 0
    matter = (k / t * imbalance + field * overlap) / t**3
    total_density = matter + diff(field, t)**2 / 2 + potential
    assert simplify(total_density - 51 / (10 * t**4)) == 0
    print("Scalar source, exchange, common coupling and Friedmann propagation verified.")
    print("Expanding example has transfer -8/(5t^5) and total density 51/(10t^4).")


if __name__ == "__main__":
    check()
