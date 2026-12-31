"""Exact worst-case batch gain of the FORS live score versus width.

For a fixed phase-control tuple the batch acts as U = (x)_j U_{c_j} on the m distinct
addresses with nontrivial grouped character.  By the reduction in RESULT.md
(control register, workspace, untouched cells and repeated slots all enter only
through Minkowski sums of fixed-control blocks), the worst case of the root gain
    G = max_psi  sqrt(<U psi, W U psi>) - sqrt(<psi, W psi>)     (unit psi)
over arbitrary entangled database states for the worst character tuple is the
batch constant K_F(m).  We compute G exactly (convex joint-range boundary search),
and report
    rL = G^2 / (6 (1+kappa) mu m)      (vs the serial Lean charge, per slot)
    rS = G^2 / (m G1max^2)             (vs the sharp single-call worst case)
    rO = G^2 / sum_j G1(c_j)^2         (vs each slot's own sharp single value)
Usage: exp2_batch.py FAMILY [MAXDIM] [NAME]
NAME restricts the run to one series of the family, for example "proj M=64". The
skipped series still advance the random stream of candidate tuples, so the selected
series sees the same candidates as in a run of the whole family.
Appends JSON lines to exp2_<family>.jsonl in the current directory.
"""

import itertools
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import g1lib as g  # noqa: E402

KAPPA_SMALL = 2.0 ** -10


def families():
    F = {}
    # 1-local projector, single marked view (horizon 0, ledger covers view 1, so a
    # character can put phase -1 on the mark: the near-6 beta single-cell case).
    F["proj"] = [(f"proj M={M}", g.Fors(1, 1, M, ledger=frozenset({(0, 0, 1)}), n=0), [0.0], ())
                 for M in (8, 16, 32, 64)]
    # Flat weights: one fresh disclosure, empty ledger, views = values.
    F["flat"] = [(f"flat M={M}", g.Fors(1, 1, M, n=1), [KAPPA_SMALL, 1.0], ())
                 for M in (8, 16, 32)]
    # Spike plus flat background: view 1 already covered, one more disclosure.
    F["spiky"] = [(f"spiky M={M}", g.Fors(1, 1, M, ledger=frozenset({(0, 0, 1)}), n=1),
                   [KAPPA_SMALL, 1.0], ()) for M in (8, 16, 32)]
    # FORS structure: two trees, view (1,1) covered, leaf-sharing neighbours.
    F["fors"] = [
        (f"fors I1T2L{L}", g.Fors(1, 2, L, ledger=frozenset({(0, 0, 1), (0, 1, 1)}), n=1),
         [0.0, KAPPA_SMALL, 1.0], ()) for L in (3, 4, 5, 6)] + [
        ("fors I2T2L2 n2", g.Fors(2, 2, 2, ledger=frozenset({(0, 0, 1), (1, 1, 0)}), n=2),
         [0.0, KAPPA_SMALL, 1.0], ()),
        ("fors I1T3L2 n1", g.Fors(1, 3, 2, ledger=frozenset({(0, 0, 1), (0, 1, 1)}), n=1),
         [0.0, KAPPA_SMALL, 1.0], ())]
    # Context: other eligible cells already record views, so u is mid-range.
    F["ctx"] = [
        (f"flat-ctx M={M} s={s}", g.Fors(1, 1, M, n=1), [KAPPA_SMALL, 1.0], tuple(range(1, 1 + s)))
        for M, s in ((16, 4), (16, 8), (32, 16))] + [
        (f"spiky-ctx M={M} s={s}", g.Fors(1, 1, M, ledger=frozenset({(0, 0, 1)}), n=1),
         [KAPPA_SMALL, 1.0], tuple(range(2, 2 + s))) for M, s in ((16, 4), (16, 8), (32, 8))]
    # Saturated small-M families, to large m (illustrates the bias of pitfall 1).
    F["sat"] = [(f"sat-proj M={M}", g.Fors(1, 1, M, ledger=frozenset({(0, 0, 1)}), n=0), [0.0], ())
                for M in (2, 3, 4)] + [
        (f"sat-flat M={M}", g.Fors(1, 1, M, n=1), [KAPPA_SMALL, 1.0], ()) for M in (2, 3)]
    return F


def char_tuples(M, m, single, rng, prev_best=None, dim=0):
    nz = list(range(1, M))
    if (M - 1) ** m <= 64:
        return [tuple(t) for t in itertools.product(nz, repeat=m)]
    cstar = max(single, key=single.get)
    order = sorted(single, key=single.get, reverse=True)
    cands = {tuple([cstar] * m), tuple((1 + j) % M or 1 for j in range(m)),
             tuple(cstar if j % 2 == 0 else (M - cstar) for j in range(m)),
             tuple(order[j % len(order)] for j in range(m))}
    if M % 2 == 0:
        cands.add(tuple([M // 2] * m))
    if prev_best is not None:
        for c in order[:3]:
            cands.add(tuple(prev_best) + (c,))
    nrand = 40 if (m == 2 and dim <= 5000) else (6 if dim <= 100_000 else 1)
    for _ in range(nrand):
        cands.add(tuple(int(x) for x in rng.choice(nz, size=m)))
    if m == 2 and (M - 1) ** 2 <= 300:
        cands |= {tuple(t) for t in itertools.product(nz, repeat=2)}
    return sorted(cands)


def skip_series(M, kappas, maxdim, rng):
    """Consume the random draws that a full run of one series would make."""
    single = {c: 0.0 for c in range(1, M)}
    for _ in kappas:
        m = 1
        while (M + 1) ** (m + 1) <= maxdim or m == 1:
            m += 1
            if (M + 1) ** m > maxdim:
                break
            char_tuples(M, m, single, rng, None, (M + 1) ** m)


def main():
    fam = sys.argv[1]
    maxdim = int(sys.argv[2]) if len(sys.argv) > 2 else 400_000
    only = sys.argv[3] if len(sys.argv) > 3 else None
    out = open(f"exp2_{fam}.jsonl", "a")
    rng = np.random.default_rng(11)
    for name, model, kappas, ctx in families()[fam]:
        M = model.M
        if only is not None and name != only:
            skip_series(M, kappas, maxdim, rng)
            continue
        mu = model.mu()
        for kappa in kappas:
            # sharp single-call gains per character
            single = {}
            for c in range(1, M):
                single[c] = g.gain_for(model, (c,), kappa, ctx=ctx)[0][0]
            g1 = max(single.values())
            m = 1
            prev_best = [max(single, key=single.get)]
            while (M + 1) ** (m + 1) <= maxdim or m == 1:
                m += 1
                if (M + 1) ** m > maxdim:
                    break
                t0 = time.time()
                W = model.score(m, kappa, ctx=ctx)
                best = None
                for chars in char_tuples(M, m, single, rng, prev_best, (M + 1) ** m):
                    res, _ = g.gain_for(model, chars, kappa, ctx=ctx, W=W)
                    if best is None or res[0] > best[0][0]:
                        best = (res, chars)
                (G, x, y, t, psi), chars = best
                prev_best = list(chars)
                own = sum(single[c] ** 2 for c in chars)
                rec = dict(family=fam, name=name, M=M, m=m, kappa=kappa, mu=mu, ctx=len(ctx),
                           G=G, x=x, y=y, t=t, chars=list(chars), G1=g1,
                           rL=G ** 2 / (6 * (1 + kappa) * mu * m), rS=G ** 2 / (m * g1 ** 2),
                           rO=G ** 2 / own, sat=6 * (1 + kappa) * mu * m,
                           secs=time.time() - t0)
                if m == 2:
                    rec1 = dict(rec, m=1, G=g1, x=None, y=None, t=None,
                                chars=[max(single, key=single.get)],
                                rL=g1 ** 2 / (6 * (1 + kappa) * mu), rS=1.0, rO=1.0,
                                sat=6 * (1 + kappa) * mu, secs=0)
                    out.write(json.dumps(rec1) + "\n")
                out.write(json.dumps(rec) + "\n")
                out.flush()
                print(f"{name:22s} k={kappa:.5f} m={m} G^2={G * G:.5f} rL={rec['rL']:.4f} "
                      f"rS={rec['rS']:.4f} rO={rec['rO']:.4f} sat={rec['sat']:.3f} "
                      f"y={y:.2e} chars={chars} ({rec['secs']:.0f}s)", flush=True)


if __name__ == "__main__":
    main()
