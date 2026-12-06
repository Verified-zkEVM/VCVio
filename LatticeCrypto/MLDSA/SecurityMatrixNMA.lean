/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLDSA.SecurityMatrix

/-!
# EUF-NMA of the explicit-matrix ML-DSA signature

`matrixSignature` is the Fiat-Shamir-with-aborts signature of `identificationSchemeMatrix`
in the plain random-oracle model for the commitment hash `H`. Its key generator
`keygenMatrix` draws the public matrix `Â` uniformly and publishes it next to the full public
key `(ρ, t₁, t₀)`. This models `ExpandA` as a random oracle whose value at the public seed is
fixed before the forger runs.

`romMainOfMatrix` turns an EUF-NMA adversary of `matrixSignature` into a forger for the
`ExpandA` random-oracle game `NMA.romNmaExperiment`: it queries `ExpandA` at the public seed
and runs the adversary on that matrix and the full public key. The two games have the same
success probability (`eufNmaAdvantage_matrixSignature_eq_romNmaAdvantage`). In the ROM game,
the first `ExpandA` query at the fresh seed draws a uniform matrix, key generation then
matches `keygenMatrix`, and the verifier reads the same matrix back from the cache
(`NMA.romNmaExperiment_evalDistEq_uniformMatrix`).

## Main results

* `eufNmaAdvantage_matrixSignature_eq_romNmaAdvantage`: the EUF-NMA advantage against
  `matrixSignature` equals the ROM EUF-NMA advantage of `romMainOfMatrix`.
* `nma_security_matrix`: the EUF-NMA advantage against `matrixSignature` is at most the
  uniform-matrix Module-LWE advantage of `NMA.distinguisherBRom` plus the uniform-matrix
  SelfTargetMSIS advantage of `NMA.extractorCRom`, both run on `romMainOfMatrix`.
-/

public section

open OracleComp OracleSpec ENNReal
open LatticeCrypto

namespace MLDSA

variable (p : Params) (prims : Primitives p) (nttOps : NTTRingOps)
  [DecidableEq prims.High] [NeZero p.gamma1]

/-- The Fiat-Shamir-with-aborts signature of the explicit-matrix identification scheme, with
`H` a random oracle. Key generation draws a uniform public matrix. -/
noncomputable abbrev matrixSignature (M : Type) (maxAttempts : ℕ) :=
  FiatShamirWithAbort.inROM (identificationSchemeMatrix p prims nttOps)
    (matrixRelation p prims nttOps) M maxAttempts

variable {M : Type} {maxAttempts : ℕ}

/-- The forger for the `ExpandA` random-oracle game built from an EUF-NMA adversary of
`matrixSignature`. On the full public key it queries `ExpandA` at the public seed `ρ`, then runs
the adversary on the resulting matrix and the full public key. The adversary's uniform and `H`
queries are lifted into the three-oracle family. -/
def romMainOfMatrix
    (adv : SignatureAlg.EufNmaAdversary (matrixSignature p prims nttOps M maxAttempts)) :
    FullPublicKey p prims → OracleComp (NMA.RomSpec p prims M)
      (M × Option (Commitment p prims × Response p prims)) :=
  fun fpk => do
    let aHat ← HasQuery.query (spec := NMA.ExpandASpec p) fpk.pk.rho
    liftComp (adv.main ⟨aHat, fpk⟩) (NMA.RomSpec p prims M)

/-- `romMainOfMatrix` queries `ExpandA` at the public seed, then runs the adversary on the
answer and the full public key. -/
theorem romMainOfMatrix_apply
    (adv : SignatureAlg.EufNmaAdversary (matrixSignature p prims nttOps M maxAttempts))
    (fpk : FullPublicKey p prims) :
    romMainOfMatrix p prims nttOps adv fpk = (do
      let aHat ← HasQuery.query (spec := NMA.ExpandASpec p) fpk.pk.rho
      liftComp (adv.main ⟨aHat, fpk⟩) (NMA.RomSpec p prims M)) := by
  unfold romMainOfMatrix; rfl

/-- Key generation of `matrixSignature` is `keygenMatrix`, lifted into the signature's
oracle family. -/
theorem matrixSignature_keygen :
    (matrixSignature p prims nttOps M maxAttempts).keygen =
      liftM (keygenMatrix p prims nttOps) := by
  rw [← matrixRelation_gen]
  rfl

/-- Verification of `matrixSignature` rejects `none` without a query. On
`some (commitment, response)` it queries `H` and checks the response at the matrix in the
public key. -/
theorem matrixSignature_verify (pk : MatrixPublicKey p prims) (msg : M)
    (σ : Option (Commitment p prims × Response p prims)) :
    (matrixSignature p prims nttOps M maxAttempts).verify pk msg σ =
      NMA.verifyAtMatrix p prims nttOps pk.aHat pk.fpk.pk msg σ :=
  (NMA.verifyAtMatrix_eq_fiatShamirWithAbort_verify p prims nttOps _ _ _ pk pk.aHat pk.fpk.pk
    rfl msg σ).symm

/-- **EUF-NMA against the explicit-matrix signature is the `ExpandA` random-oracle game.** The
advantage of `adv` equals the ROM EUF-NMA advantage of `romMainOfMatrix adv`. Both games
draw a uniform matrix, generate short keys at it and verify at it. In the ROM game every
`ExpandA` lookup at the public seed returns the matrix that key generation already drew. Once
those lookups are resolved, the games differ only in the order of independent samples
(`NMA.romNmaExperiment_evalDistEq_uniformMatrix`). Besides the
instances that define the signature, only `[DecidableEq M]` is assumed; the hash runtime
needs it. -/
theorem eufNmaAdvantage_matrixSignature_eq_romNmaAdvantage [DecidableEq M]
    (adv : SignatureAlg.EufNmaAdversary (matrixSignature p prims nttOps M maxAttempts)) :
    SignatureAlg.eufNmaAdvantage (FiatShamirWithAbort.runtime M) adv =
      NMA.romNmaAdvantage p prims nttOps (romMainOfMatrix p prims nttOps adv) := by
  unfold romMainOfMatrix
  rw [NMA.romNmaAdvantage_def, (NMA.romNmaExperiment_evalDistEq_uniformMatrix p prims nttOps
    (fun A fpk => adv.main ⟨A, fpk⟩)).evalDist_eq]
  change 𝒟[NMA.simulateToProbComp p prims (SignatureAlg.eufNmaExperiment adv)] {true} = _
  simp only [SignatureAlg.eufNmaExperiment, matrixSignature_keygen, matrixSignature_verify,
    NMA.simulateToProbComp_liftM_bind, keygenMatrix, bind_assoc, pure_bind]

/-- **EUF-NMA security of the explicit-matrix ML-DSA signature.** For every EUF-NMA adversary
`adv` of `matrixSignature`, the uniform-matrix Module-LWE reduction
`B = NMA.distinguisherBRom (romMainOfMatrix adv)` and the uniform-matrix tailored
SelfTargetMSIS reduction `C = NMA.extractorCRom (romMainOfMatrix adv)` satisfy

  `Adv^{EUF-NMA}(adv) ≤ Adv^{MLWE}(B) + Adv^{SelfTargetMSIS}(C)`.

The proof combines `eufNmaAdvantage_matrixSignature_eq_romNmaAdvantage` with
`NMA.nma_security_rom`. Besides the instances that define the signature
(`[DecidableEq prims.High]`, `[NeZero p.gamma1]`), it assumes `[DecidableEq M]` for the hash
runtime and `[Inhabited (Commitment p prims)]`, `[Inhabited (Response p prims)]`, which the
extractor uses as defaults when the forger aborts. -/
theorem nma_security_matrix [DecidableEq M]
    [Inhabited (Commitment p prims)] [Inhabited (Response p prims)]
    (adv : SignatureAlg.EufNmaAdversary (matrixSignature p prims nttOps M maxAttempts)) :
    SignatureAlg.eufNmaAdvantage (FiatShamirWithAbort.runtime M) adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE p nttOps)
        (NMA.distinguisherBRom p prims nttOps (romMainOfMatrix p prims nttOps adv)) +
      SelfTargetMSIS.advantage (NMA.extractorCRom p prims nttOps
        (romMainOfMatrix p prims nttOps adv)) := by
  rw [eufNmaAdvantage_matrixSignature_eq_romNmaAdvantage]
  exact NMA.nma_security_rom p prims nttOps _

end MLDSA
