"""Evaluate the independent-tape benchmark and candidate adaptive FORS bounds for SHAKE-128s."""

from argparse import ArgumentParser
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import comb

D = Decimal
lo = Context(prec=280, rounding=ROUND_FLOOR)
hi = Context(prec=280, rounding=ROUND_CEILING)


def pow_nat(base, exponent, ctx):
    result = D(1)
    while exponent:
        if exponent % 2:
            result = ctx.multiply(result, base)
        base = ctx.multiply(base, base)
        exponent //= 2
    return result


def coverage(signatures):
    """Outward-rounded inclusion-exclusion over the fourteen target leaf positions."""
    lower = upper = D(0)
    for j in range(15):
        # This rational is exactly representable at the chosen precision.
        denominator = (2**63) * 4096**j
        numerator = denominator - 4096**j + 4095**j
        base = lo.divide(D(numerator), D(denominator))
        assert base == hi.divide(D(numerator), D(denominator))
        c = D(comb(14, j))
        a = lo.multiply(c, pow_nat(base, signatures, lo))
        b = hi.multiply(c, pow_nat(base, signatures, hi))
        if j % 2:
            lower, upper = lo.subtract(lower, b), hi.subtract(upper, a)
        else:
            lower, upper = lo.add(lower, a), hi.add(upper, b)
    return max(D(0), lower), min(D(1), upper)


def bits(probability):
    return -hi.divide(hi.ln(probability), hi.ln(D(2)))


def sqrt_upper(value):
    # Decimal square root rounds to nearest. The next representable value encloses it above.
    return hi.next_plus(hi.sqrt(value))


def coverage_envelope(gamma, query_count, occupied_charge, tau):
    initial = hi.add(hi.divide(hi.multiply(D(2), gamma), tau), occupied_charge)
    rate = hi.add(hi.multiply(D(query_count), sqrt_upper(D(12))), D(1))
    root = hi.add(sqrt_upper(initial), hi.multiply(rate, sqrt_upper(tau)))
    return hi.multiply(root, root)


def best_dyadic(gamma, query_count, occupied_charge):
    return min(
        (coverage_envelope(gamma, query_count, occupied_charge, hi.divide(D(1), D(2**exponent))),
         exponent)
        for exponent in range(1, 241)
    )


def print_frontier(gamma):
    signatures, nonces = 2**64, D(2**128)
    print("log2(qH)  -log2(tau)  occupancy_bits  coverage_bits  "
          "-log2(amortized_tau)  amortized_coverage_bits")
    for lg_q in (48, 52, 56, 60, 64):
        q = 2**lg_q
        occupied = hi.divide(D(5 * signatures * (q + 2)), nonces)
        amortized = hi.divide(D(5 * q), nonces)
        bound, tau = best_dyadic(gamma, q, occupied)
        refined_bound, refined_tau = best_dyadic(gamma, q, amortized)
        print(lg_q, tau, f"{bits(occupied):.3f}", f"{bits(min(D(1), bound)):.3f}",
              refined_tau, f"{bits(min(D(1), refined_bound)):.3f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--frontier", action="store_true",
                        help="compare the conditional FORS envelopes at the signing cap")
    args = parser.parse_args()
    assert coverage(0) == (0, 0)
    assert coverage(1) == (lo.divide(D(1), D(2**231)),) * 2
    # Independently condition on how many of two challenges hit the target instance.
    theta = Fraction(1, 2**63)
    match = Fraction(1, 4096)
    exact = (2*theta*(1-theta)*match**14
             + theta**2*(1-(1-match)**2)**14)
    lower, upper = coverage(2)
    assert Fraction(lower) <= exact <= Fraction(upper)
    if args.frontier:
        print_frontier(coverage(2**64)[1])
        raise SystemExit
    print("log2(signatures) log2(hash calls) -log2(Gamma) search_bits reprogram_bits capped_total_bits")
    for lg_p in (16, 32, 48, 64):
        p = 2**lg_p
        lower, gamma = coverage(p)
        assert lower > 0 and hi.divide(gamma, lower) < D("1.0000000000000001")
        for lg_q in (32, 48, 64):
            q = 2**lg_q
            search = hi.multiply(D(16*(q+1)**2), gamma)
            S = p*q + p*(p-1)//2 + 1
            repro = hi.divide(D(32*S), D(2**128))
            total = min(D(1), hi.add(search, repro))
            print(lg_p, lg_q, *(f"{bits(x):.3f}" for x in (gamma, search, repro, total)))
