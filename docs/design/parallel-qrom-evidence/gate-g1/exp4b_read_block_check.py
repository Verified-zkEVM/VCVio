"""Per-block check of the Lean read lemma (unionKappaScore_sign_read_le) for the FORS I1T2L3
case, other cell held at a fixed classical content, as the lemma is stated.  Resolves the
r* = 1921 row of exp4_read.out as a tolerance artifact (true per-block max r* = 1024.745 <
kappaReserve = 1027)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import g1lib as g
kappa = 2.0 ** -10
f = g.Fors(1, 2, 3, ledger=frozenset({(0, 0, 1), (0, 1, 1)}), n=1)
M, V = f.M, f.V
S = g.cell_vectors(M)
res = g.kappa_reserve(kappa)
post = {v: f.with_ledger(f.leaves_of(v), 0) for v in range(V)}
Wpre = f.score(2, kappa).reshape(M + 1, M + 1)      # [cell0, cell1]
worst = (0, None)
for d1 in range(M + 1):
    # post score of the other cell (cell1 eligible, cell0 not) after reading value val at cell0
    F = np.zeros(M + 1)
    for val in range(M + 1):
        vv = 0 if val == M else val
        sc = post[vv % V].score(2, kappa, elig=[False, True]).reshape(M + 1, M + 1)
        F[val] = sc[0, d1]        # cell0 content irrelevant (ineligible)
    R = S @ np.diag(F) @ S
    Wd = Wpre[:, d1]
    Fill = np.ones(M + 1)
    Fill[M] = 0
    # sharp r: generalized max of (R - diag W) over diag Fill
    A = R - np.diag(Wd)

    def top(r):
        return np.linalg.eigvalsh(A - r * np.diag(Fill))[-1]
    lo, hi = 0, 1
    while top(hi) > 1e-12:
        hi *= 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if top(mid) > 1e-12:
            lo = mid
        else:
            hi = mid
    w, Vv = np.linalg.eigh(A - res * np.diag(Fill))
    if hi > worst[0]:
        worst = (hi, d1, w[-1], Vv[:, -1])
    print("d1", d1, "r*", round(hi, 3), "top(A - res*Fill)", w[-1], "F", np.round(F, 4), "W", np.round(Wd, 4))
r, d1, t, v = worst
print("worst d1", d1, "r*", r, "violation", t)
print("vector", np.round(v, 4))
print("filled mass", (np.abs(v[:M])**2).sum(), "empty", abs(v[M])**2)
