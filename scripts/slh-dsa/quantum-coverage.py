"""Evaluate the proved SHAKE-128s bound and the independent-disclosure benchmark."""

from argparse import ArgumentParser
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import comb, factorial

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


def poisson_moment(degree, mean):
    """Compute a raw Poisson moment from the Stirling numbers of the second kind."""
    stirling = [1]
    for _ in range(degree):
        stirling = [0] + [
            stirling[k - 1] + k * value
            for k, value in enumerate(stirling[1:] + [0], start=1)
        ]
    return sum(value * mean**k for k, value in enumerate(stirling))


def fraction_upper(value):
    return hi.divide(D(value.numerator), D(value.denominator))


def closed_bound(query_count, signatures, kappa=Fraction(1)):
    """Evaluate the FORS and total upper bounds in slhDsa_qrom_sufCma_le_closed_kappa.

    At the default concavity kappa = 1 this is slhDsa_qrom_sufCma_le_closed.
    """
    assert 0 < kappa <= 1
    denominator = D(2**128)
    q = D(query_count)
    # kappaReserve kappa = 1 + (1 + kappa)^2 / kappa; the guard charge keeps the factor 5.
    kappa_reserve = fraction_upper(1 + (1 + kappa)**2 / kappa)
    spread = fraction_upper(1 + kappa)
    live_reserve = hi.divide(hi.multiply(kappa_reserve, q), denominator)
    reserve = hi.divide(hi.multiply(D(5), q), denominator)
    gamma = hi.divide(D(poisson_moment(14, 2)), D(2**168))
    aux = hi.add(hi.multiply(spread, gamma),
                 hi.divide(hi.multiply(kappa_reserve, q), D(2**219)))
    rate = hi.add(hi.multiply(q, sqrt_upper(hi.multiply(D(6), spread))), D(1))
    live_root = hi.add(sqrt_upper(live_reserve), hi.multiply(rate, sqrt_upper(aux)))
    guard = hi.add(hi.divide(D(2), D(2**60)), reserve)
    fors = hi.add(hi.multiply(live_root, live_root), guard)

    query_root = hi.divide(hi.multiply(D(2), q), D(2**64))
    verify = hi.divide(D(3929), denominator)
    structural_root = hi.add(query_root, sqrt_upper(verify))
    structural = hi.multiply(structural_root, structural_root)
    aliases = hi.divide(D(signatures + 1), denominator)
    residual = hi.add(hi.add(fors, structural), hi.add(verify, aliases))
    joint = hi.add(sqrt_upper(residual), query_root)
    setup = hi.add(hi.divide(D(1), denominator), hi.divide(D(1), D(2**165)))
    return fors, hi.add(hi.multiply(joint, joint), setup)


def print_frontier(signatures, kappa):
    print("hash_calls  FORS_bits  total_bits")
    for lg_q in (32, 36, 40, 44, 48, 52, 56, 60, 64):
        q = 2**lg_q
        fors, total = closed_bound(q, signatures, kappa)
        print(q, f"{bits(min(D(1), fors)):.3f}", f"{bits(min(D(1), total)):.3f}")


def print_shrincs():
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


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--queries", type=int, default=2**48, help="direct hash query cap")
    parser.add_argument("--signatures", type=int, default=2**64, help="classical signing cap")
    parser.add_argument("--kappa", type=Fraction, default=Fraction(1),
                        help="FORS score concavity in (0, 1], for example 1/4096")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--frontier", action="store_true",
                      help="evaluate the proved closed form at several query caps")
    mode.add_argument("--shrincs", action="store_true",
                      help="show the separate SHRINCS Theorem F.3 comparison")
    args = parser.parse_args()
    if args.queries < 0 or not 0 <= args.signatures <= 2**64:
        parser.error("require nonnegative queries and 0 <= signatures <= 2^64")
    if not 0 < args.kappa <= 1:
        parser.error("require 0 < kappa <= 1")
    assert coverage(0) == (0, 0)
    assert coverage(1) == (lo.divide(D(1), D(2**231)),) * 2
    # Independently condition on how many of two challenges hit the target instance.
    theta = Fraction(1, 2**63)
    match = Fraction(1, 4096)
    exact = (2*theta*(1-theta)*match**14
             + theta**2*(1-(1-match)**2)**14)
    lower, upper = coverage(2)
    assert Fraction(lower) <= exact <= Fraction(upper)
    assert poisson_moment(14, 2) == 20732504062
    overflow = Fraction(2**104, factorial(41))
    assert overflow < Fraction(1, 2**60)
    if args.shrincs:
        print_shrincs()
    elif args.frontier:
        print_frontier(args.signatures, args.kappa)
    else:
        _, gamma = coverage(args.signatures)
        fors, total = closed_bound(args.queries, args.signatures, args.kappa)
        print(f"Direct hash calls: {args.queries}")
        print(f"Classical signing requests: {args.signatures}")
        if args.kappa != 1:
            print(f"FORS score concavity: {args.kappa}")
        if gamma > 0:
            print(f"Independent-disclosure coverage: 2^-{bits(gamma):.5f}")
        else:
            print("Independent-disclosure coverage: 0")
        print(f"Ideal load overflow bound at signing cap 2^64: 2^-{bits(fraction_upper(overflow)):.5f}")
        print(f"Proved FORS envelope with the uniform moment bound: 2^({-bits(fors):.5f})")
        print(f"Closed-form strong-forgery bound: 2^({-bits(total):.5f})")
