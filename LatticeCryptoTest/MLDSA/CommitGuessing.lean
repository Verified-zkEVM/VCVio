/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R, Devon Tuma
-/

module
public import LatticeCrypto.MLDSA.CommitGuessing

/-!
# Tests for the ML-DSA commitment-guessing bound

- `prEvent_commit_eq_le_ofReal` has the form of the commitment-guessing hypothesis of
  `FiatShamirWithAbort.euf_cma_to_nma_of_good_hvzk` at `identificationSchemeShort` and at
  `identificationSchemeFull`, which run the commitment of `identificationScheme`.
- At ML-DSA-44 the bound is below `2^-117` for lawful primitives and a key with a unit entry.
- The count of raw samples at the edges: one sample with no components, none of width zero.
- Row `i` of `Â·y` is the inverse transform of a sum over the columns, with no transform laws.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto MLDSA

namespace MLDSA.CommitGuessingTest

variable {p : Params} (prims : Primitives p) (nttOps : NTTRingOps)

example [DecidableEq prims.High] [NeZero p.gamma1]
    (hlaws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (pk : PublicKey p prims) (sk : SecretKey p) (i : Fin p.k) (j₀ : Fin p.l)
    (hA : IsUnit (nttOps.fromHat (((prims.expandA pk.rho).get i).get j₀)))
    (cm : Commitment p prims) :
    Pr{let x ← Prod.fst <$> (identificationSchemeShort p prims nttOps).commit pk sk}[x = cm] ≤
      ENNReal.ofReal (((2 * p.gamma2 + 1 : ℕ) / (2 * p.gamma1 : ℕ) : ℝ) ^ ringDegree) :=
  prEvent_commit_eq_le_ofReal prims nttOps hlaws hq pk sk i j₀ hA cm

example [DecidableEq prims.High] [NeZero p.gamma1]
    (hlaws : prims.Laws nttOps) (hq : 2 * p.gamma1 < modulus)
    (fpk : FullPublicKey p prims) (sk : SecretKey p) (i : Fin p.k) (j₀ : Fin p.l)
    (hA : IsUnit (nttOps.fromHat (((prims.expandA fpk.pk.rho).get i).get j₀)))
    (cm : Commitment p prims) :
    Pr{let x ← Prod.fst <$> (identificationSchemeFull p prims nttOps).commit fpk sk}[x = cm] ≤
      ENNReal.ofReal (((2 * p.gamma2 + 1 : ℕ) / (2 * p.gamma1 : ℕ) : ℝ) ^ ringDegree) :=
  prEvent_commit_eq_le_ofReal prims nttOps hlaws hq fpk.pk sk i j₀ hA cm

example (prims : Primitives mldsa44) [DecidableEq prims.High]
    (hlaws : prims.Laws nttOps) (pk : PublicKey mldsa44 prims) (sk : SecretKey mldsa44)
    (i : Fin mldsa44.k) (j₀ : Fin mldsa44.l)
    (hA : IsUnit (nttOps.fromHat (((prims.expandA pk.rho).get i).get j₀)))
    (cm : Commitment mldsa44 prims) :
    Pr{let x ← Prod.fst <$> (identificationScheme mldsa44 prims nttOps).commit pk sk}[x = cm] ≤
      ENNReal.ofReal ((2 : ℝ) ^ 117)⁻¹ :=
  (prEvent_commit_eq_le_ofReal prims nttOps hlaws (by decide) pk sk i j₀ hA cm).trans
    (ENNReal.ofReal_le_ofReal commitGuessing_mldsa44_lt.le)

example (w : ℕ) : Fintype.card (BoxSample 0 w) = 1 := by simp [card_boxSample]
example (k : ℕ) : Fintype.card (BoxSample (k + 1) 0) = 0 := by simp [card_boxSample, ringDegree]
example : Fintype.card (BoxSample 1 2) = 2 ^ 256 := by simp [card_boxSample, ringDegree]

example (A : TqMatrix 1 2) (y : RqVec 2) :
    (nttOps.coeffMatVecMul A y).get 0 =
      nttOps.fromHat (nttOps.mulHat ((A.get 0).get 0) (nttOps.toHat (y.get 0)) +
        nttOps.mulHat ((A.get 0).get 1) (nttOps.toHat (y.get 1))) := by
  rw [TransformOps.coeffMatVecMul_get, Fin.sum_univ_two]

end MLDSA.CommitGuessingTest
