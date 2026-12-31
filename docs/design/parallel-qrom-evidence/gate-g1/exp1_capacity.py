"""Per-cell projector capacity versus marked fraction, and batch disjointification.

The batch argument needs, for one phase cell U_c (c != 0) and a marked value set B
of proportion beta = |B|/M,
    ||L_B U_c (1 - L_B)||^2 <= 6 beta                                       (cap)
(a corollary of the Lean lemma phaseCell_weighted_le with w = 1_B), and for a
product of phase cells on distinct cells with per-cell marked sets B_j,
    ||P U (1 - P)||^2 <= sum_j ||L_j U_j (1 - L_j)||^2,  P = 1 - prod_j (1 - L_j)
(the CFHL 5.17 disjointification).  Check both: (cap) exhaustively over all B for
M <= 12 and on random/structured B for M up to 64; disjointification on random
instances with distinct per-cell sets.
"""

import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import g1lib as g  # noqa: E402


def main():
    rng = np.random.default_rng(7)
    print("(cap) max over B, c != 0 of cap^2 / (6 beta), by |B|")
    print(" M   |B|=1   |B|=2   |B|=3   max-any   (argmax |B|)")
    for M in (2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 24, 32, 64):
        best_by = {}
        if M <= 12:
            subsets = (B for b in range(1, M + 1) for B in itertools.combinations(range(M), b))
        else:
            subsets = [tuple(sorted(rng.choice(M, size=b, replace=False)))
                       for b in list(range(1, 6)) * 40 + [M // 4, M // 2, M - 1] * 5]
            subsets += [tuple(range(b)) for b in range(1, 6)]
            subsets += [tuple(range(0, M, s)) for s in (2, 4, 8) if M % s == 0]
        for B in subsets:
            beta = len(B) / M
            for c in range(1, M):
                r = g.projector_capacity_sq(M, c, B) / (6 * beta)
                if r > best_by.get(len(B), (0,))[0]:
                    best_by[len(B)] = (r, B, c)
        overall = max(best_by.items(), key=lambda kv: kv[1][0])
        row = " ".join(f"{best_by[b][0]:7.4f}" if b in best_by else "     - " for b in (1, 2, 3))
        print(f"{M:3d} {row}   {overall[1][0]:7.4f}   ({overall[0]})", flush=True)

    print("\ndisjointification ||P U (1-P)||^2 / sum_j cap_j^2 (distinct per-cell sets)")
    worst = 0
    for trial in range(400):
        M = int(rng.choice([3, 4, 5, 6]))
        m = 2 if M > 4 else int(rng.choice([2, 3]))
        Bs = [tuple(sorted(rng.choice(M, size=int(rng.integers(1, M)), replace=False)))
              for _ in range(m)]
        chars = [int(rng.integers(0, M)) for _ in range(m)]
        ops = [g.phase_cell(M, c) for c in chars]
        U = g.full_matrix(ops, M)
        inds = []
        for B in Bs:
            v = np.zeros(M + 1)
            v[list(B)] = 1
            inds.append(v)
        P = 1 - g.axis_indicator([1 - v for v in inds], M, m)
        lhs = np.linalg.norm((P[:, None] * U) * (1 - P)[None, :], 2) ** 2
        rhs = sum(g.projector_capacity_sq(M, c, B) if c % M else 0.0 for c, B in zip(chars, Bs))
        if rhs > 0:
            worst = max(worst, lhs / rhs)
        else:
            assert lhs < 1e-12
    print(f"  max ratio over 400 random instances: {worst:.4f}  (must be <= 1)")


if __name__ == "__main__":
    main()
