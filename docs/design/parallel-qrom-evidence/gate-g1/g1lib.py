"""Shared model for the G1 batch FORS live-score experiment.

Compressed-oracle toy, phase picture.  A cell holds a value y in Z_M or the empty
symbol (index M).  The phase cell for a character c is U_c = S O_c S, where O_c
multiplies |y> by w^(c y), fixes |empty>, and S = 1 - 2 a a^T (a = (|empty> -
|0hat>)/sqrt 2) swaps |empty> with the uniform vector |0hat>.  A width-k batch with
fixed phase controls acts on the m distinct addresses with nontrivial grouped
characters as the tensor product of their phase cells (repeated slots add their
characters).

FORS toy score (mirrors HashSig/.../Fors/Scores/{Potential,Union,UnionQuery}.lean):
  views v = (instance i, leaf l_t for each of T trees); V = I L^T views,
  parse(y) = y mod V (M = r V, r = dilution).
  ledger d = set of disclosed (instance, tree, leaf).
  completionPotential(v, n, d) = P(n future independent uniform digests, together
  with d, disclose every leaf of v).
  unionProbability(S, n, d) = P(some view of S is covered at the horizon)  (threshold
  tau = 2 of liveFactor never fires, so it is omitted).
  live score of a database D = kappaScore(kappa, unionProbability(eligibleViews D)),
  kappaScore(k, u) = (1 + k) u - k u^2.
  mu = meanCandidatePotential = E_y completionPotential(parse y).
Serial per-call law (unionKappaScore_compressedOracle_mean_le):
  sqrt(Lambda') <= sqrt(Lambda) + sqrt(6 (1 + kappa) mu t).
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh


# ---------------------------------------------------------------- cell operators

def cell_vectors(M):
    a = np.zeros(M + 1)
    a[M] = 1.0
    a[:M] -= 1.0 / np.sqrt(M)
    a /= np.sqrt(2.0)
    S = np.eye(M + 1) - 2.0 * np.outer(a, a)
    return S


def phase_cell(M, c):
    S = cell_vectors(M)
    ph = np.ones(M + 1, complex)
    ph[:M] = np.exp(2j * np.pi * c * np.arange(M) / M)
    U = S @ np.diag(ph) @ S
    return U


def kappa_score(kappa, u):
    return (1.0 + kappa) * u - kappa * u * u


def kappa_reserve(kappa):
    return 1.0 + (1.0 + kappa) ** 2 / kappa


# ---------------------------------------------------------------- tensor helpers

def apply_axis(psi, op, axis, M, m):
    """Apply an (M+1)x(M+1) operator on one axis of a flat m-cell vector."""
    d = M + 1
    A = d ** axis
    B = d ** (m - axis - 1)
    out = op @ psi.reshape(A, d, B)
    return out.reshape(-1)


def apply_ops(psi, ops, M, m):
    for j, op in enumerate(ops):
        if op is not None:
            psi = apply_axis(psi, op, j, M, m)
    return psi


def full_matrix(ops, M):
    U = np.ones((1, 1), complex)
    for op in ops:
        U = np.kron(U, op if op is not None else np.eye(M + 1))
    return U


def axis_indicator(vec_per_axis, M, m):
    """Outer product (as a flat array) of per-axis vectors of length M+1."""
    out = np.ones(1)
    for v in vec_per_axis:
        out = np.multiply.outer(out, v).reshape(-1)
    return out


# ---------------------------------------------------------------- FORS toy

@dataclass
class Fors:
    inst: int
    T: int
    L: int
    r: int = 1
    ledger: frozenset = frozenset()
    n: int = 1
    _cache: dict = field(default_factory=dict, repr=False)

    @property
    def V(self):
        return self.inst * self.L ** self.T

    @property
    def M(self):
        return self.r * self.V

    def view(self, v):
        i, rest = divmod(v, self.L ** self.T)
        leaves = []
        for _ in range(self.T):
            rest, leaf = divmod(rest, self.L)
            leaves.append(leaf)
        return i, tuple(leaves)

    def leaves_of(self, v):
        i, ls = self.view(v)
        return {(i, t, leaf) for t, leaf in enumerate(ls)}

    def with_ledger(self, extra, n):
        return Fors(self.inst, self.T, self.L, self.r, frozenset(self.ledger | set(extra)), n)

    def future_masks(self):
        """Distinct covered-view masks C_omega with probabilities (n uniform draws)."""
        key = ("masks",)
        if key in self._cache:
            return self._cache[key]
        V = self.V
        leafsets = [self.leaves_of(v) for v in range(V)]
        acc = {}
        # group draws as multisets (order does not matter for coverage)
        for combo in itertools.combinations_with_replacement(range(V), self.n):
            # multinomial count of orderings
            cnt = math.factorial(self.n)
            for _, g in itertools.groupby(combo):
                cnt //= math.factorial(len(list(g)))
            disc = set(self.ledger)
            for v in combo:
                disc |= leafsets[v]
            mask = tuple(leafsets[v] <= disc for v in range(V))
            acc[mask] = acc.get(mask, 0) + cnt
        total = V ** self.n
        out = [(np.array(mk, bool), c / total) for mk, c in acc.items()]
        self._cache[key] = out
        return out

    def pi(self):
        p = np.zeros(self.V)
        for mk, w in self.future_masks():
            p += w * mk
        return p

    def mu(self):
        return float(self.pi().mean())

    def value_mask(self, view_mask):
        """Per-value indicator of length M+1 (empty -> 0)."""
        out = np.zeros(self.M + 1)
        out[: self.M] = np.tile(view_mask, self.r)
        return out

    def union_prob(self, m, elig, ctx):
        """u(D) on m cells as a flat array; ctx = set of views recorded elsewhere."""
        dim = (self.M + 1) ** m
        u = np.zeros(dim)
        for mk, w in self.future_masks():
            if any(mk[v] for v in ctx):
                u += w
                continue
            ind = self.value_mask(mk)
            miss = axis_indicator([1.0 - ind if e else np.ones(self.M + 1) for e in elig],
                                  self.M, m)
            u += w * (1.0 - miss)
        return u

    def score(self, m, kappa, elig=None, ctx=()):
        elig = [True] * m if elig is None else elig
        return kappa_score(kappa, self.union_prob(m, elig, ctx))

    def projector_mixture(self, m, kappa, elig=None, ctx=()):
        """(1 - kappa) E P_w + kappa E (P_w or P_w') ; equals the kappa score."""
        elig = [True] * m if elig is None else elig
        masks = self.future_masks()
        dim = (self.M + 1) ** m

        def proj(mk):
            if any(mk[v] for v in ctx):
                return np.ones(dim)
            ind = self.value_mask(mk)
            miss = axis_indicator([1.0 - ind if e else np.ones(self.M + 1) for e in elig],
                                  self.M, m)
            return 1.0 - miss

        out = np.zeros(dim)
        for mk, w in masks:
            out += (1 - kappa) * w * proj(mk)
        for (mk, w), (mk2, w2) in itertools.product(masks, masks):
            out += kappa * w * w2 * proj(mk | mk2)
        return out


# ---------------------------------------------------------------- optimization

def projector_capacity_sq(M, c, marked_values):
    """||L U_c (1 - L)||^2 for one cell, L = projector on filled values in the set."""
    U = phase_cell(M, c)
    Ld = np.zeros(M + 1)
    Ld[list(marked_values)] = 1.0
    A = (Ld[:, None] * U) * (1.0 - Ld)[None, :]
    return float(np.linalg.norm(A, 2) ** 2)


def top_eig(Hop, dim, v0=None, dense=None):
    if dense is not None:
        w, V = np.linalg.eigh(dense)
        return w[-1], V[:, -1]
    op = LinearOperator((dim, dim), matvec=Hop, dtype=complex)
    w, V = eigsh(op, k=1, which="LA", v0=v0, tol=1e-11, ncv=min(dim - 1, 24),
                 maxiter=20000)
    return w[0], V[:, 0]


def root_gain(Wa, apply_U, apply_Uh, dim, Wb=None, dense_U=None, tgrid=None,
              refine=True, verbose=False):
    """max over unit psi of sqrt(<U psi, Wa U psi>) - sqrt(<psi, Wb psi>).

    Wa, Wb are diagonal (flat arrays); Wb defaults to Wa.  The set
    {(<A>, <B>)} is convex (Hausdorff-Toeplitz for two Hermitian forms), so the
    maximum of sqrt(x) - sqrt(y) lies on the boundary traced by the top
    eigenvectors of  U^H Wa U - t Wb,  t >= 0.  Search t on a log grid and refine.
    Returns (gain, x, y, t, psi).
    """
    Wb = Wa if Wb is None else Wb
    if dense_U is not None:
        AtA = dense_U.conj().T @ (Wa[:, None] * dense_U)
        AtA = (AtA + AtA.conj().T) / 2
    if tgrid is None:
        tgrid = np.concatenate([[0.0], np.logspace(-2, 6, 33), [math.inf]])
    cache = {}
    state = {"v0": None}

    def evaluate(t):
        if t in cache:
            return cache[t]
        if math.isinf(t):
            # restriction to ker(Wb): the y = 0 face of the joint numerical range
            P0 = (Wb <= 1e-15).astype(float)
            if P0.sum() == 0:
                cache[t] = (-1.0, 0.0, 0.0, t, None)
                return cache[t]
            if dense_U is not None:
                _, v = top_eig(None, dim, dense=P0[:, None] * AtA * P0[None, :])
            else:
                def H(x):
                    x = np.asarray(x).reshape(-1)
                    return P0 * apply_Uh(Wa * apply_U(P0 * x))
                _, v = top_eig(H, dim, v0=None)
            v = P0 * v
            v = v / np.linalg.norm(v)
        elif dense_U is not None:
            _, v = top_eig(None, dim, dense=AtA - t * np.diag(Wb))
        else:
            def H(x, t=t):
                x = np.asarray(x).reshape(-1)
                return apply_Uh(Wa * apply_U(x)) - t * (Wb * x)
            _, v = top_eig(H, dim, v0=state["v0"])
            state["v0"] = v
        Uv = dense_U @ v if dense_U is not None else apply_U(v)
        x = float(np.real(np.vdot(Uv, Wa * Uv)))
        y = float(np.real(np.vdot(v, Wb * v)))
        g = math.sqrt(max(x, 0)) - math.sqrt(max(y, 0))
        cache[t] = (g, x, y, t, v)
        return cache[t]

    best = max((evaluate(t) for t in tgrid), key=lambda r: r[0])
    if refine and 0 < best[3] < math.inf:
        lo, hi = math.log(best[3]) - 0.6, math.log(best[3]) + 0.6
        gr = (math.sqrt(5) - 1) / 2
        a, b = hi - gr * (hi - lo), lo + gr * (hi - lo)
        fa, fb = evaluate(math.exp(a))[0], evaluate(math.exp(b))[0]
        for _ in range(18):
            if fa > fb:
                hi, b, fb = b, a, fa
                a = hi - gr * (hi - lo)
                fa = evaluate(math.exp(a))[0]
            else:
                lo, a, fa = a, b, fb
                b = lo + gr * (hi - lo)
                fb = evaluate(math.exp(b))[0]
        best = max(cache.values(), key=lambda r: r[0])
    return best


def batch_ops(M, chars):
    return [phase_cell(M, c) if c % M else None for c in chars]


def gain_for(model: Fors, chars, kappa, elig=None, ctx=(), W=None, dense_limit=150):
    M = model.M
    m = len(chars)
    dim = (M + 1) ** m
    if W is None:
        W = model.score(m, kappa, elig, ctx)
    ops = batch_ops(M, chars)
    opsh = [None if o is None else o.conj().T for o in ops]
    if dim <= dense_limit:
        Uf = full_matrix(ops, M)
        res = root_gain(W, None, None, dim, dense_U=Uf)
    else:
        res = root_gain(W, lambda v: apply_ops(v, ops, M, m),
                        lambda v: apply_ops(v, opsh, M, m), dim)
    return res, W
