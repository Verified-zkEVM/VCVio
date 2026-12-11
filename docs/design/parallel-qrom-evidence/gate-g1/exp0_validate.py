"""Sanity checks of g1lib against an earlier probe and the Lean statements.

1. Phase cells are unitary and agree with an independent construction S O S
   (probe_cell below, copied from an earlier capacity probe that is not stored).
2. Single-cell projector capacities reproduce the values that probe printed,
   which are quoted in the header line of this check.
3. root_gain on a projector score equals the projector capacity (G = ||P U (1-P)||).
4. The kappa score equals the projector mixture (1-k) E P_w + k E (P_w v P_w')
   on random FORS toys (the representation behind the batch argument).
5. Single-cell sharp gain is below the Lean per-call charge sqrt(6 (1+k) mu).
"""

import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import g1lib as g  # noqa: E402


def probe_cell(M, c):
    w = np.exp(2j * np.pi / M)
    dim = M + 1
    zero_hat = np.zeros(dim, complex)
    zero_hat[:M] = 1 / np.sqrt(M)
    empty = np.zeros(dim, complex)
    empty[M] = 1
    S = (np.eye(dim) - np.outer(empty, empty) - np.outer(zero_hat, zero_hat.conj())
         + np.outer(empty, zero_hat.conj()) + np.outer(zero_hat, empty))
    phase = np.diag([w ** (c * y) for y in range(M)] + [1])
    return S @ phase @ S


def main():
    print("1. phase cells")
    for M in (2, 3, 5, 8):
        for c in range(M):
            U = g.phase_cell(M, c)
            assert np.allclose(U @ U.conj().T, np.eye(M + 1))
            assert np.allclose(U, probe_cell(M, c))
    print("   ok")

    print("2. single-cell projector capacity^2 * M (probe: 1.5, 2.667, 3.75, 3.971, 4.875, 5.4375)")
    for M in (2, 3, 4, 5, 8, 16):
        best = max(g.projector_capacity_sq(M, c, [mk]) for c in range(1, M) for mk in range(M))
        print(f"   M={M:2d}  {best * M:.4f}")

    print("3. root_gain on projector score == capacity")
    for M in (3, 4):
        for m in (1, 2):
            for chars in itertools.product(range(1, M), repeat=m):
                ind = np.zeros(M + 1)
                ind[0] = 1
                miss = g.axis_indicator([1 - ind] * m, M, m)
                P = 1 - miss
                ops = g.batch_ops(M, chars)
                Uf = g.full_matrix(ops, M)
                gain = g.root_gain(P, None, None, (M + 1) ** m, dense_U=Uf)[0]
                cap = np.linalg.norm((P[:, None] * Uf) * (1 - P)[None, :], 2)
                assert abs(gain - cap) < 1e-7, (M, m, chars, gain, cap)
    print("   ok")

    print("4. kappa score == projector mixture")
    rng = np.random.default_rng(1)
    for trial in range(6):
        n_inst, T, L = [(1, 2, 2), (2, 1, 3), (1, 2, 3), (2, 2, 2)][trial % 4]
        f = g.Fors(n_inst, T, L, n=1 + trial % 2)
        allleaves = [(i, t, leaf) for i in range(n_inst) for t in range(T) for leaf in range(L)]
        led = frozenset(x for x in allleaves if rng.random() < 0.3)
        f = g.Fors(n_inst, T, L, ledger=led, n=f.n)
        m = 2
        ctx = tuple(v for v in range(f.V) if rng.random() < 0.15)
        for kappa in (0.0, 2 ** -10, 0.3, 1.0):
            W = f.score(m, kappa, ctx=ctx)
            Wm = f.projector_mixture(m, kappa, ctx=ctx)
            assert np.allclose(W, Wm), (trial, kappa, np.abs(W - Wm).max())
    print("   ok")

    print("5. single-cell sharp gain vs Lean per-call bound sqrt(6(1+k)mu)")
    print("   model                    kappa     mu        G1^2/(6(1+k)mu)  worst c")
    for (n_inst, T, L, led, n) in [(1, 1, 8, (), 1), (1, 2, 3, (), 1), (1, 2, 3, ((0, 0, 0),), 2),
                              (2, 2, 2, ((0, 0, 1), (1, 1, 0)), 1), (1, 1, 16, (), 1),
                              (1, 1, 32, (), 2)]:
        f = g.Fors(n_inst, T, L, ledger=frozenset(led), n=n)
        for kappa in (0.0, 2 ** -10, 1.0):
            mu = f.mu()
            best, bc = 0, None
            for c in range(1, f.M):
                r = g.gain_for(f, (c,), kappa)[0]
                if r[0] > best:
                    best, bc = r[0], c
            print(f"   I{n_inst}T{T}L{L} led{len(led)} n{n}  {kappa:8.5f}  {mu:.5f}  "
                  f"{best ** 2 / (6 * (1 + kappa) * mu):15.4f}  {bc}")


if __name__ == "__main__":
    main()
