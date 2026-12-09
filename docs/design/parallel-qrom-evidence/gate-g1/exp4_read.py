"""Batch followed by one honest signing read; occupancy tracked separately.

State on m batch cells (all eligible, unsigned frame) at horizon n+1 and ledger d.
After the batch U, the signer reads a fresh address a, uniform over N_addr = m + E
addresses (the m batch cells plus E untouched empty cells).  Reading cell j:
decompress (S_j), read the value y (an empty decompressed content reads the fallback
0, as readBranch 0 does), recompress; disclose parse(y), so the ledger becomes
d + leaves(parse y), horizon n, and j leaves the eligible set.  As a quadratic form
on the post-batch state this is  R_j = S_j diag(F_j) S_j  with
F_j(D) = kappaScore(u_{n, d + parse(D_j)}(D_{-j})).  Reading an untouched empty
cell gives R_e = diag(E_y kappaScore(u_{n, d + parse y}(D))).

Checks:
 (read)  R_j <= W_{n+1} + kappaReserve(kappa) Filled_j   (unionKappaScore_sign_read_le),
         reported as the sharp reserve r*_j = min r with R_j <= W_{n+1} + r Filled_j;
         R_e <= W_{n+1} (no charge).
 (occ)   max eig (U^H O U - O) where O = number of filled batch cells; = m.
 (comp)  composite root gain across batch + read,
         Gc = max sqrt(<U psi, R_tot U psi>) - sqrt(<psi, W_{n+1} psi>),
         R_tot = (sum_j R_j + E R_e) / N_addr, against the batch bound
         sqrt(6(1+k) mu_{n+1} m) and the linear read charge.
"""

import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import g1lib as g  # noqa: E402


def read_forms(model, m, kappa):
    """W_{n+1}, list of (S_j, F_j), R_e (diag) for the model at horizon model.n."""
    M = model.M
    assert model.n >= 1
    W = model.score(m, kappa)
    S = g.cell_vectors(M)
    post = {}
    for v in range(model.V):
        pm = model.with_ledger(model.leaves_of(v), model.n - 1)
        post[v] = pm
    # F_j: value of cell j selects the post model; other cells scored, j ineligible
    Fs = []
    for j in range(m):
        F = np.zeros((M + 1) ** m)
        shape = (M + 1,) * m
        Fr = F.reshape(shape)
        elig = [i != j for i in range(m)]
        for val in range(M + 1):
            vv = (0 if val == M else val) % model.V       # fallback 0 for empty
            sc = post[vv].score(m, kappa, elig=elig).reshape(shape)
            idx = [slice(None)] * m
            idx[j] = val
            Fr[tuple(idx)] = sc[tuple(idx)]
        Fs.append(F)
    Re = np.zeros((M + 1) ** m)
    for y in range(M):
        Re += post[y % model.V].score(m, kappa) / M
    return W, S, Fs, Re


def dense_Rj(S, F, j, M, m):
    Sj = g.full_matrix([S if i == j else None for i in range(m)], M).real
    return Sj @ np.diag(F) @ Sj


def filled_diag(j, M, m):
    v = np.ones(M + 1)
    v[M] = 0
    return g.axis_indicator([v if i == j else np.ones(M + 1) for i in range(m)], M, m)


def sharp_reserve(R, W, Fd):
    """min r >= 0 with R - W - r diag(Fd) <= 0 (bisection on the top eigenvalue)."""
    tol = 1e-9   # relative to O(1) entries; rounding in S F S is ~1e-13 (exp4b_read_block_check)

    def top(r):
        return np.linalg.eigvalsh(R - np.diag(W) - r * np.diag(Fd))[-1]
    if top(0.0) <= tol:
        return 0.0
    lo, hi = 0.0, 1.0
    while top(hi) > tol:
        hi *= 2
        if hi > 1e7:
            return float("inf")
    for _ in range(60):
        mid = (lo + hi) / 2
        if top(mid) > tol:
            lo = mid
        else:
            hi = mid
    return hi


def dense_root_gain(A, Wd):
    """max sqrt(<v,A v>) - sqrt(<v,W v>) over unit v, A Hermitian PSD, W diagonal."""
    import math
    def ev(t):
        if math.isinf(t):
            P0 = Wd <= 1e-15
            if not P0.any():
                return -1.0, None
            sub = A[np.ix_(P0, P0)]
            w, V = np.linalg.eigh(sub)
            v = np.zeros(A.shape[0], complex)
            v[P0] = V[:, -1]
        else:
            w, V = np.linalg.eigh(A - t * np.diag(Wd))
            v = V[:, -1]
        x = np.real(np.vdot(v, A @ v))
        y = np.real(np.vdot(v, Wd * v))
        return np.sqrt(max(x, 0)) - np.sqrt(max(y, 0)), v
    cache = {t: ev(t) for t in list(np.concatenate([[0.0], np.logspace(-2, 6, 17)])) + [math.inf]}
    tb = max(cache, key=lambda t: cache[t][0])
    if 0 < tb < math.inf:
        lo, hi = math.log(tb) - 0.6, math.log(tb) + 0.6
        for _ in range(14):
            a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            fa, fb = ev(math.exp(a)), ev(math.exp(b))
            cache[math.exp(a)], cache[math.exp(b)] = fa, fb
            if fa[0] > fb[0]:
                hi = b
            else:
                lo = a
        tb = max(cache, key=lambda t: cache[t][0])
    return cache[tb]


def main():
    cases = [
        ("flat M=4 n+1=2", g.Fors(1, 1, 4, n=2)),
        ("spiky M=4 n+1=2", g.Fors(1, 1, 4, ledger=frozenset({(0, 0, 1)}), n=2)),
        ("flat M=8 n+1=2", g.Fors(1, 1, 8, n=2)),
        ("spiky M=8 n+1=1", g.Fors(1, 1, 8, ledger=frozenset({(0, 0, 1)}), n=1)),
        ("fors I1T2L2 n+1=2", g.Fors(1, 2, 2, ledger=frozenset({(0, 0, 1)}), n=2)),
        ("fors I1T2L3 n+1=1", g.Fors(1, 2, 3, ledger=frozenset({(0, 0, 1), (0, 1, 1)}), n=1)),
        ("fors I2T2L2 n+1=2", g.Fors(2, 2, 2, ledger=frozenset({(0, 0, 1)}), n=2)),
    ]
    only = sys.argv[1] if len(sys.argv) > 1 else None
    mmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    if only:
        cases = [c for c in cases if c[0].startswith(only)]
    rng = np.random.default_rng(5)
    print("case               kappa    m  reserve  r*_max  R_e<=W  dOcc  mu      "
          "Gbatch  bound   Gc(E=0) Gc(E=4m) readExcess/(r O/N) worst chars")
    for name, model in cases:
        M = model.M
        for kappa in (2.0 ** -10, 1.0):
            for m in range(1, mmax + 1):
                dim = (M + 1) ** m
                if dim > 1400:
                    continue
                W, S, Fs, Re = read_forms(model, m, kappa)
                Rjs = [dense_Rj(S, F, j, M, m) for j, F in enumerate(Fs)]
                Fds = [filled_diag(j, M, m) for j in range(m)]
                rstar = max(sharp_reserve(R, W, Fd) for R, Fd in zip(Rjs, Fds))
                re_ok = np.all(Re <= W + 1e-12)
                mu = model.mu()
                reserve = g.kappa_reserve(kappa)
                tuples = list(itertools.product(range(1, M), repeat=m))
                if len(tuples) > 8:
                    tuples = [tuples[i] for i in rng.choice(len(tuples), 8, replace=False)]
                best = None
                for chars in tuples:
                    U = g.full_matrix(g.batch_ops(M, chars), M)
                    occ = sum(Fds)
                    dOcc = np.linalg.eigvalsh(U.conj().T @ np.diag(occ) @ U - np.diag(occ))[-1]
                    Gb = dense_root_gain(U.conj().T @ (W[:, None] * U), W)[0]
                    out = []
                    for E in (0, 4 * m):
                        N = m + E
                        Rtot = (sum(Rjs) + E * np.diag(Re)) / N
                        # composite root gain: <U psi, Rtot U psi> vs <psi, W psi>
                        A = U.conj().T @ Rtot @ U
                        A = (A + A.conj().T) / 2
                        Gc, vbest = dense_root_gain(A, W)
                        # composite budget at the maximizer: (sqrt L0 + K sqrt m)^2 + r O'/N
                        L0 = np.real(np.vdot(vbest, W * vbest))
                        Uv = U @ vbest
                        Lpost = np.real(np.vdot(Uv, W * Uv))
                        Lfin = np.real(np.vdot(Uv, Rtot @ Uv))
                        Opost = np.real(np.vdot(Uv, occ * Uv))
                        K = np.sqrt(6 * (1 + kappa) * mu)
                        charge = reserve * Opost / N
                        lhs = Lfin
                        rhs = (np.sqrt(L0) + K * np.sqrt(m)) ** 2 + charge
                        assert lhs <= rhs + 1e-10, (name, kappa, m, chars, E, lhs, rhs)
                        excess = max(Lfin - Lpost, 0) / charge if charge > 0 else 0.0
                        out.append((Gc, excess))
                    rec = (Gb, dOcc, out, chars)
                    if best is None or Gb > best[0]:
                        best = rec
                Gb, dOcc, out, chars = best
                bound = np.sqrt(6 * (1 + kappa) * mu * m)
                print(f"{name:18s} {kappa:8.5f} {m}  {reserve:7.1f}  {rstar:6.3f}  "
                      f"{str(bool(re_ok)):6s}  {dOcc:4.2f}  {mu:.4f}  {Gb:.4f}  {bound:.4f}  "
                      f"{out[0][0]:.4f}  {out[1][0]:.4f}  {max(o[1] for o in out):.4f}"
                      f"             {chars}", flush=True)


if __name__ == "__main__":
    main()
