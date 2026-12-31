"""Coefficient targets for a depth-sensitive SHAKE-128s QROM bound at shallow depth caps.

Run with `python3 -I scripts/slh-dsa/category1-shallow-depth.py [--attacks]`. It loads
`category1-cost.py` from its own directory and recomputes every number below from it.

Units: Q counts calls to the game's XOR oracle (points), R counts nonempty batches
(rounds), each call is charged (g, d) = half a clean phase step, N = 2^128,
x = R*Q/N. Budgets W(D): literal NIST 2^157/D, modeled half-success AES (power-of-two
partitions, `aes_half_success`) and the any-partition AES estimate (`aes_half_success_any`).
Q = floor(W/g), R = min(Q, floor(D/d)).

The projected bound is (sqrt A + sqrt((J + c_F)(1 + nu) x))^2 + 2^-128 + 2^-165, where A
collects the non-RQ terms of `additive_terms`. Table 1 divides the ceiling on the RQ
coefficient by (1 + nu), so its `c_max(A)` column compares with J + c_F, not with the
serial total (J + c_F)(1 + nu). Table 4 recomputes Q, R, x and A as the gate budget grows
and reports the largest budget at which the projected bound stays below one half.
"""

from argparse import ArgumentParser
from math import log2, pi, sqrt
from pathlib import Path
from runpy import run_path

CALC = Path(__file__).with_name("category1-cost.py")
costs = run_path(str(CALC))
N = costs["N"]
EPS = 2.0**-128
S = 2**64
KAPPA = 2.0**-10
VERIFIER = 3929

# Serial Route J constants (`Quantum/Serial/Constants.lean` in the serial PR stack, #1499).
J_SERIAL = 4 + (sqrt(2) + 2 * sqrt(EPS))**2 / (1 - EPS)          # averagedChargeCoefficient, #1495
GAMMA = 20732504062 / 2**168                                     # forsMoment
CF_KAPPA = 6 * (1 + KAPPA) * GAMMA * 2**128                      # FORS charge coefficient
NU = 4 / (2**8 * J_SERIAL)                                        # message-cell factor
# Closed theorem on main: (sqrt12*Q+1)^2 * 2*Gamma -> 24*Gamma*N per R*Q/N.
CF_CLOSED = 24 * GAMMA * 2**128
SERIAL_TOTAL = (J_SERIAL + CF_KAPPA) * (1 + NU)
GENERIC_HYBRID = 4.0          # (1 + 2 sqrt(RQ))^2 / |Y| from ParallelPreimage / ParallelSearch
GROVER_HALF = 8 / pi**2       # partition Grover at half success, call units
GROVER_SLOPE = 1.0            # small-angle slope sin^2(sqrt x)/x -> 1, call units


def harmonic(n):
    # H_n <= ln n + 1 is enough for a diagnostic.
    from math import log
    return log(n) + 1 if n > 0 else 0.0


def kappa_reserve(k):
    return 1 + (1 + k)**2 / k


def additive_terms(Q, R, per_round_live=True, per_instance=False):
    """Non-RQ terms of a projected parallel form of the serial Route J bound.

    Per-rank terms of `forsTerm` are charged per round (`per_round_live`) or per point.
    Q^2 terms become R*Q, Q^3 terms become R*Q^2. `per_instance` applies the
    2^-63 per-instance moment reduction proposed in the design doc.
    """
    psi = 3 * EPS * Q                                   # (transition + release) * Q
    reference = (2 * VERIFIER + 1) * EPS + (S + 1) * EPS + psi + 2 * sqrt(psi)
    steps = (R + 1) if per_round_live else (Q + 1)
    guard = steps * (kappa_reserve(KAPPA) * EPS * harmonic(Q) + 2.0**-91)
    variance = 6 * (1 + KAPPA) * R * Q * 2 * 2.0**-147     # 2*sqrt(Var) <= 2^-146
    cubic = 6 * (1 + KAPPA) * R * Q * kappa_reserve(1) * 2.0**-91 * Q * EPS
    if per_instance:
        cubic *= 2.0**-63
    load = 2 * 2.0**-60 + 5 * Q * EPS
    return {
        "reference": reference,
        "guard_live": guard,
        "variance": variance,
        "cubic_occupancy": cubic,
        "load": load,
    }


def ceiling(x, additive):
    setup = EPS + 2.0**-165
    room = sqrt(0.5 - setup) - sqrt(additive)
    return max(0.0, room)**2 / x if room > 0 else 0.0


def projected_bound(W, g, d, depth_bits):
    """Projected parallel form of the serial bound at gate budget W, per-round live terms."""
    Q = W // g
    R = min(Q, 2**depth_bits // d)
    x = R * Q / N
    A = sum(additive_terms(Q, R).values())
    return (sqrt(A) + sqrt(SERIAL_TOTAL * x))**2 + EPS + 2.0**-165


def largest_budget_log2(g, d, depth_bits, start_log2):
    """Largest log2 W, to about 1e-9 bits, with the projected bound below one half."""
    lo, hi = start_log2 - 64.0, start_log2 + 64.0
    assert projected_bound(int(2**lo), g, d, depth_bits) < 0.5
    assert projected_bound(int(2**hi), g, d, depth_bits) >= 0.5
    while hi - lo > 1e-9:
        mid = (lo + hi) / 2
        if projected_bound(int(2**mid), g, d, depth_bits) < 0.5:
            lo = mid
        else:
            hi = mid
    return lo


def budgets(depth_bits):
    return {
        "NIST": 2**(157 - depth_bits),
        "AES_half": costs["aes_half_success"](2**depth_bits),
        "AES_any": costs["aes_half_success_any"](2**depth_bits),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--attacks", action="store_true",
                        help="recompute the WOTS multi-target attack deltas (slow)")
    parser.add_argument("--depth-log2", type=int, action="append")
    args = parser.parse_args()
    depths = args.depth_log2 or [40, 64, 96]
    charges = {k: costs["query_charge"](*v) for k, v in costs["circuit_prices"]().items()}

    print("Constants")
    print(f"  serial J = 4 + (sqrt2 + 2 sqrt eps)^2/(1-eps) = {J_SERIAL:.6f}")
    print(f"  FORS charge c_F(kappa=2^-10) = {CF_KAPPA:.5f};  closed-form 24*Gamma*N = {CF_CLOSED:.5f}")
    print(f"  serial total (J + c_F)(1 + nu) = {SERIAL_TOTAL:.4f}")
    print(f"  generic parallel hybrid = {GENERIC_HYBRID};  Grover half-success 8/pi^2 = {GROVER_HALF:.4f};"
          f"  Grover small-angle slope = {GROVER_SLOPE}")
    print()
    print("Table 1. Points, rounds and coefficient ceilings (a = 0 and a = projected additive terms)")
    hdr = (f"{'price':30} {'lgD':>3} {'budget':>8} {'lg W':>8} {'lg Q':>7} {'lg R':>6} {'lg x':>7}"
           f" {'c_max a=0':>10} {'A (lg)':>7} {'c_max(A)':>9} {'J_max(cF)':>9} {'serial':>7} {'Ainst lg':>8} {'c_max(Ai)':>9}")
    print(hdr)
    rows = []
    for label, (g, d) in charges.items():
        for db in depths:
            for name, W in budgets(db).items():
                Q = W // g
                R = min(Q, 2**db // d)
                x = R * Q / N
                terms = additive_terms(Q, R)
                A = sum(terms.values())
                c0 = ceiling(x, 0.0)
                cA = ceiling(x, A) / (1 + NU)
                jmax = cA - CF_KAPPA
                verdict = "fits" if SERIAL_TOTAL < ceiling(x, A) else "fails"
                Ai = sum(additive_terms(Q, R, per_instance=True).values())
                cAi = ceiling(x, Ai) / (1 + NU)
                rows.append((label, db, name, W, Q, R, x, c0, A, cA, terms))
                print(f"{label:30} {db:3d} {name:>8} {log2(W):8.3f} {log2(Q):7.3f} {log2(R):6.2f}"
                      f" {log2(x):7.3f} {c0:10.4g} {log2(A):7.1f} {cA:9.4g} {jmax:9.4g} {verdict:>7}"
                      f" {log2(Ai):8.1f} {cAi:9.4g}")
    print()
    print("Table 2. Additive (non-RQ) terms in log2, AES_half budget, Song price unless noted.")
    print("  Q-form = per-point live terms and Q^3 kept as R*Q^2 without the per-instance moment.")
    print(f"{'price':30} {'lgD':>3} {'live/pt':>8} {'live/rd':>8} {'RQ^2 occ':>9} {'occ/inst':>9}"
          f" {'closedOcc':>9} {'variance':>9} {'5Q/N':>7} {'ref':>7}")
    for label, (g, d) in charges.items():
        for db in depths:
            W = budgets(db)["AES_half"]
            Q = W // g
            R = min(Q, 2**db // d)
            pt = additive_terms(Q, R, per_round_live=False)
            rd = additive_terms(Q, R)
            inst = additive_terms(Q, R, per_instance=True)
            closed_occ = 60 * R * Q * Q / 2**219
            print(f"{label:30} {db:3d} {log2(pt['guard_live']):8.2f} {log2(rd['guard_live']):8.2f}"
                  f" {log2(rd['cubic_occupancy']):9.2f} {log2(inst['cubic_occupancy']):9.2f}"
                  f" {log2(closed_occ):9.2f} {log2(rd['variance']):9.2f} {log2(5 * Q * EPS):7.2f}"
                  f" {log2(rd['reference']):7.2f}")
    print()
    print("Table 3. Serial (Q^2) form at the same budgets: ceiling on c for c*Q^2/N.")
    for label, (g, d) in charges.items():
        for db in depths:
            W = budgets(db)["NIST" if db < 96 else "AES_half"]
            Q = W // g
            print(f"  {label:30} lgD={db:3d} lg(Q^2/N)={log2(Q * Q / N):8.3f}"
                  f"  c_max={0.5 / (Q * Q / N):.3e}")
    print()
    print("Table 4. Headroom of the projected bound with J + c_F = "
          f"{J_SERIAL + CF_KAPPA:.5f}, per-round live terms.")
    print("  coef = log2(c_max(A) / (J + c_F)) at the budget; W* = largest budget with the bound below 1/2,")
    print("  recomputing Q, R, x and A at each budget; work = log2(W*/W). Negative values mean the bound fails.")
    print(f"{'price':30} {'lgD':>3} {'budget':>8} {'lg W':>8} {'coef':>8} {'lg W*':>9} {'work':>8}")
    for label, (g, d) in charges.items():
        for db in depths:
            for name, W in budgets(db).items():
                Q = W // g
                R = min(Q, 2**db // d)
                x = R * Q / N
                A = sum(additive_terms(Q, R).values())
                cA = ceiling(x, A) / (1 + NU)
                coef = log2(cA / (J_SERIAL + CF_KAPPA)) if cA > 0 else float("-inf")
                star = largest_budget_log2(g, d, db, log2(W))
                print(f"{label:30} {db:3d} {name:>8} {log2(W):8.3f} {coef:8.4f} {star:9.4f}"
                      f" {star - log2(W):8.4f}")
    if args.attacks:
        print()
        print("Table 5. Attack work relative to each budget (log2 work/budget; negative = attack fits).")
        print(f"{'price':30} {'lgD':>3} {'unique':>8} {'WOTS_T ph':>10} {'T':>3} {'WOTS_T full':>11}"
              f"   (columns: vs NIST / vs AES_half)")
        steps = costs["circuit_prices"]()
        for label, (sg, sd) in steps.items():
            for db in depths:
                b = budgets(db)
                D = 2**db
                uniq = costs["unique_mark_work"](D, sg, sd)
                multi, T = costs["best_multi_target"](D, sg, sd, False)
                full, _ = costs["best_multi_target"](D, sg, sd, True)

                def rel(w):
                    return f"{log2(w / b['NIST']):+.2f}/{log2(w / b['AES_half']):+.2f}"
                print(f"{label:30} {db:3d} {rel(uniq):>13} {rel(multi):>13} {T:>3} {rel(full):>13}")


if __name__ == "__main__":
    main()
