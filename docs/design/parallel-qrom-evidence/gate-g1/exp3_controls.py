"""Full control-register batches: superposed/entangled controls and repeated addresses.

k query slots over X addresses, phase picture.  Control basis states are tuples
((x_1, c_1), ..., (x_k, c_k)) with c_i in Z_M (c_i = 0 is an idle slot).  The batch
is block diagonal: on control tuple s it applies U_s = (x)_x U_{sum_{i: x_i = x} c_i}
to the X database cells (repeated addresses add characters; a zero sum is the
identity).  The score is 1_ctrl (x) W(D) [(x) 1_workspace].  We compute the exact
worst-case root gain over ALL joint states of control (x) database (x) optional
workspace qubit, without using the block structure, and compare it with
  * max over control tuples s of the fixed-control gain G(U_s), and
  * the analytic batch bound sqrt(6 (1+kappa) mu m_max), m_max = max_s #addresses
    with nonzero grouped character (<= min(k, X)).
Equality G_full = max_s G(U_s) is the reduction used in RESULT.md.
"""

import itertools
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import g1lib as g  # noqa: E402


def run(model, kappa, X, k, workspace=False, ctx=()):
    M = model.M
    W = model.score(X, kappa, ctx=ctx)
    dD = (M + 1) ** X
    ctrls = list(itertools.product(itertools.product(range(X), range(M)), repeat=k))
    groups = {}
    for idx, s in enumerate(ctrls):
        gc = [0] * X
        for (x, c) in s:
            gc[x] = (gc[x] + c) % M
        groups.setdefault(tuple(gc), []).append(idx)
    Us = {gc: g.full_matrix(g.batch_ops(M, gc), M) for gc in groups}
    C = len(ctrls)
    E = 2 if workspace else 1
    dim = C * dD * E
    Wfull = np.repeat(np.tile(W, C), E)

    def apply(v, adj=False):
        v = v.reshape(C, dD, E)
        out = np.empty_like(v)
        for gc, idx in groups.items():
            U = Us[gc].conj().T if adj else Us[gc]
            out[idx] = np.einsum("ij,cjE->ciE", U, v[idx])
        return out.reshape(-1)

    t0 = time.time()
    Gfull = g.root_gain(Wfull, apply, lambda v: apply(v, True), dim)[0]
    per = {}
    for gc in groups:
        per[gc] = g.root_gain(W, None, None, dD, dense_U=Us[gc])[0]
    best_gc = max(per, key=per.get)
    mmax = max(sum(1 for c in gc if c) for gc in groups)
    bound = np.sqrt(6 * (1 + kappa) * model.mu() * mmax)
    return Gfull, per[best_gc], best_gc, bound, mmax, dim, time.time() - t0


def main():
    cases = [
        ("spiky M=3 mark1", g.Fors(1, 1, 3, ledger=frozenset({(0, 0, 1)}), n=1)),
        ("spiky M=4 mark1", g.Fors(1, 1, 4, ledger=frozenset({(0, 0, 1)}), n=1)),
        ("proj M=4 mark1", g.Fors(1, 1, 4, ledger=frozenset({(0, 0, 1)}), n=0)),
        ("flat M=3", g.Fors(1, 1, 3, n=1)),
        ("fors I1T2L2 m1", g.Fors(1, 2, 2, ledger=frozenset({(0, 0, 1)}), n=1)),
        ("spiky M=3 mark0", g.Fors(1, 1, 3, ledger=frozenset({(0, 0, 0)}), n=1)),
        ("proj M=4 mark0", g.Fors(1, 1, 4, ledger=frozenset({(0, 0, 0)}), n=0)),
    ]
    print("case           kappa    X k ws  dim      G_full    max_s G(U_s)  diff       "
          "bound    G_full/bound  worst grouped chars")
    for name, model in cases:
        for kappa in (2.0 ** -10, 1.0):
            for (X, k, ws) in ((2, 2, False), (2, 2, True), (2, 3, False), (3, 2, False),
                               (1, 3, False)):
                if (X * model.M) ** k * (model.M + 1) ** X * (2 if ws else 1) > 300_000:
                    continue
                Gf, Gs, gc, bd, mmax, dim, secs = run(model, kappa, X, k, ws)
                print(f"{name:13s} {kappa:8.5f} {X} {k} {int(ws)}  {dim:7d}  {Gf:.6f}  "
                      f"{Gs:.6f}      {Gf - Gs:+.1e}  {bd:.5f}  {Gf / bd:.4f}        {gc}"
                      f"  ({secs:.0f}s)", flush=True)


if __name__ == "__main__":
    main()
