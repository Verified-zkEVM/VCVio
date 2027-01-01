/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.Schemes.Schnorr.SigmaProtocol
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Security
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
# Schnorr Signature via Fiat-Shamir: an end-to-end EUF-CMA proof

An end-to-end EUF-CMA reduction for the Schnorr digital signature, exercising
the main composition layers of the VCVio framework on a single concrete
scheme:

* a Σ-protocol (`VCVio/Schemes/Schnorr/SigmaProtocol.lean`),
* the generic Fiat-Shamir transform
  (`VCVio/CryptoFoundations/FiatShamir/Sigma.lean`),
* the replay-based forking lemma
  (`VCVio/CryptoFoundations/ReplayFork.lean` and
  `VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean`),
* special-soundness extraction
  (`VCVio/CryptoFoundations/SigmaProtocol.lean`),
* and the discrete-log hardness assumption
  (`VCVio/CryptoFoundations/HardnessAssumptions/DiffieHellman.lean`).

## Construction

Given `Module F G` and a base point `g : G`:

* **Key generation**: sample `sk ← $ᵗ F`, output `(pk, sk) = (sk • g, sk)`.
* **Sign**: commit `R = r • g`, hash `c = H(m, R)`, respond `z = r + c · sk`.
* **Verify**: re-derive `c = H(m, R)` via the random oracle and check
  `z • g = R + c • pk`.

## Security: the bound

Let `ε := unforgeableAdvantage (FiatShamir.runtime M) A` be the EUF-CMA advantage of an
adversary `A` making at most `qS` signing-oracle queries and `qH` random-oracle queries
against the random-oracle runtime `FiatShamir.runtime`. Define

```
ε' := ε  -  qS · (qS + qH) / |F|
```

(`ENNReal` subtraction, which truncates at zero; whenever the simulation
overhead exceeds `ε`, the bound is trivially satisfied). Then there is a DLog
reduction `B : DLogAdversary F G` such that

```
ε' · ( ε' / (qH + 1)  -  1 / |F| )   ≤   Pr[ B succeeds in dlogExperiment g ].
```

This is the Pointcheval-Stern bound with quantitative HVZK plugged in at
`ζ_zk = 0` (Schnorr has perfect HVZK) and the simulator's commit-predictability
plugged in at `β = 1/|F|` (for a fixed challenge the Schnorr simulator's
commitment is an injective image of a uniform scalar).

The security theorems assume `hg : Function.Injective (· • g : F → G)`: distinct
scalars give distinct multiples of `g`, which over a field says `g ≠ 0`. The
group `G` may be larger than the subgroup that `g` generates, as for a base
point of prime order on a curve with a cofactor.

The denominator `qH + 1` is the textbook Pointcheval-Stern denominator for a
source adversary with `qH` random-oracle queries. The reduction wraps the
adversary so that the forgery's hash point is always among the forkable
positions: it appends one explicit `(message, commit)` query for the forgery's
hash point on top of the source's `qH` queries, and applies the replay-forking
lemma at fork slot parameter `qH`. The framework's `Fork.forkPoint qH` indexes
`Fin (qH + 1)`, providing exactly enough slots for the wrapped adversary's
`qH + 1` total queries (no double-counting). As a result, the bound is
*unconditional* in `pk`: there is no remaining "verifier guesses a uniform
challenge" term that would have to be discharged separately for keys on which
verification is independent of the challenge.

## Glossary

* `signHashQueryBound oa qS qH`: the source EUF-CMA adversary `oa` issues at
  most `qS` signing-oracle queries and `qH` random-oracle queries.
* `Fork.advantage`: the managed-RO NMA advantage strengthened by the
  structural condition that the forgery's hash point appears in the live
  random-oracle log (i.e. the forking lemma can rewind it).
* `FiatShamir.runtime`: the random-oracle runtime under which the EUF-CMA
  experiment runs (caching random oracle starting from an empty cache,
  composed with public uniform sampling).

## Proof chain

`signature_euf_cma` (this file)

  ↓ instantiates

`FiatShamir.euf_cma_bound`
(`VCVio/CryptoFoundations/FiatShamir/Sigma/Security.lean`)

  ↓ composes

* `cma_to_nma_advantage_bound`: CMA → managed-RO NMA via HVZK simulation, for the
  adversary `FiatShamir.cmaToNmaAdv`
  (`Sigma/Reductions.lean` → `Sigma/Stateful/Chain.lean`);
* `nma_to_hard_relation_bound`: managed-RO NMA → witness extraction via the
  replay-forking lemma `Fork.replayForkingBound`, for the witness finder
  `FiatShamir.nmaReduction`
  (`Sigma/Reductions.lean` → `Sigma/Fork.lean` → `ReplayFork.lean`)
  and special soundness `SigmaProtocol.extract_sound_of_speciallySoundAt`.

The Schnorr-specific inputs are exactly:

* `Schnorr.sigma_speciallySound`        — the `(z₁ - z₂) · (c₁ - c₂)⁻¹`
                                          extractor;
* `Schnorr.sigma_hvzk`                  — perfect HVZK (`ζ_zk = 0`);
* `Schnorr.sigma_simCommitPredictability` — the simulator's commit is an
                                          injective image of a uniform scalar,
                                          giving `β = 1/|F|`.
-/

@[expose] public section

open OracleComp OracleSpec DiffieHellman
open scoped ENNReal

namespace Schnorr

variable (F : Type) [Field F] [SampleableType F]
variable (G : Type) [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Schnorr signature scheme: Fiat-Shamir applied to the Schnorr Σ-protocol
with the discrete-log generable relation. The construction itself does not
require a bijection between `F` and `G` via `· • g`; that hypothesis is only
needed at the security theorem `signature_euf_cma`. -/
def signature [SampleableType G] (g : G) (M : Type) :
    SignatureAlg (OracleComp (unifSpec + (M × G →ₒ F)))
      (M := M) (PK := G) (SK := F) (S := G × F) :=
  FiatShamir (Schnorr.sigma F G g) (dlogGenerable F g) M

/-- Completeness of the Schnorr signature follows from completeness of the
underlying Schnorr Σ-protocol via the generic Fiat-Shamir completeness theorem. -/
theorem signature_complete [SampleableType G] (g : G) (M : Type) :
    SignatureAlg.PerfectlyComplete
      (signature F G g M)
      (FiatShamir.runtime (Commit := G) (Chal := F) M) :=
  FiatShamir.perfectlyCorrect _ _ M (Schnorr.sigma_complete F G g)

/-- The DLog hard-relation experiment (`hardRelationExperiment` for `dlogGenerable`)
and the textbook DLog experiment (`dlogExperiment`) are the same probability when
`· • g : F → G` is injective. The factor of `g` ignored by the lifted
`fun _ pk => red pk` reduction is harmless because `dlogExperiment` re-supplies it. -/
private theorem hardRelationExperiment_dlogGenerable_eq_dlogExperiment [DecidableEq F]
    (g : G) (hg : Function.Injective (· • g : F → G))
    (red : G → ProbComp F) :
    Pr{let x ← hardRelationExperiment (dlogGenerable F g) red}[x = true] =
    Pr{let x ← dlogExperiment g (fun _ pk => red pk)}[x = true] := by
  simp [hardRelationExperiment, dlogGenerable, dlogExperiment, prEvent_norm, hg.eq_iff]

variable [DecidableEq F] [SampleableType G]

/-- DLog adversary built from a Schnorr EUF-CMA adversary: the Fiat-Shamir witness finder
`FiatShamir.cmaReduction` for the Schnorr Σ-protocol and the Schnorr HVZK simulator, run on the
challenge public key. The generator argument of `DLogAdversary` is ignored because the
reduction is specialized to `g`. -/
def dlogReduction (g : G) (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (signature F G g M)) (qH : ℕ) :
    DLogAdversary F G :=
  letI : Inhabited F := ⟨0⟩
  fun _ pk => FiatShamir.cmaReduction (Schnorr.sigma F G g) (dlogGenerable F g) M
    (Schnorr.simTranscript F G g) adv qH pk

/-- **EUF-CMA reduction for Schnorr signatures (Pointcheval-Stern).**

The bound is

```
ε' · ( ε' / (qH + 1)  -  1 / |F| )  ≤  Pr[ dlogReduction g M adv qH succeeds in dlogExperiment g ],
ε' := ε  -  qS · (qS + qH) / |F|,
```

where `ε := SignatureAlg.unforgeableAdvantage (FiatShamir.runtime M) adv` is the EUF-CMA
advantage and `qS`, `qH` upper-bound the signing-oracle and random-oracle queries. This is
the textbook Pointcheval-Stern denominator: the Fiat-Shamir reduction wraps
the source adversary so the forgery's hash point is always among the forkable
positions, and the framework's `Fork.forkPoint qH` indexing in `Fin (qH + 1)`
provides exactly the right number of slots (source-`qH` queries plus the one
appended verifier-point query). See the module docstring for the full chain.

Three Schnorr-specific facts feed in:

* `Schnorr.sigma_speciallySound` — extractor `(z₁ - z₂) · (c₁ - c₂)⁻¹`;
* `Schnorr.sigma_hvzk` — perfect HVZK, so the per-query simulation loss
  `ζ_zk` vanishes;
* `Schnorr.sigma_simCommitPredictability` — for a fixed challenge the
  simulator's commit is an injective image of a uniform scalar, giving the
  commit-collision bound `β = 1/|F|`.

The result is delivered in the textbook DLog form `dlogExperiment g (dlogReduction F G g M adv qH)`
via the conversion `hardRelationExperiment_dlogGenerable_eq_dlogExperiment`. -/
theorem signature_euf_cma [Fintype F] (g : G)
    (hg : Function.Injective (· • g : F → G))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (signature F G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := F)
      (S' := G × F) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := F) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← dlogExperiment g (dlogReduction F G g M adv qH)}[x = true] := by
  let : Inhabited F := ⟨0⟩
  have hred := FiatShamir.euf_cma_bound
    (Schnorr.sigma F G g) (dlogGenerable F g) M
    (Schnorr.sigma_speciallySound F G g)
    (Schnorr.simTranscript F G g)
    (ζ_zk := 0)
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp (Schnorr.sigma_hvzk F G g))
    (β := (Fintype.card F : ℝ≥0∞)⁻¹)
    (Schnorr.sigma_simCommitPredictability F G g hg)
    adv qS qH hQ
  simp only [mul_zero, zero_add] at hred ⊢
  exact hred.trans (le_of_eq (hardRelationExperiment_dlogGenerable_eq_dlogExperiment F G g hg
    (FiatShamir.cmaReduction (Schnorr.sigma F G g) (dlogGenerable F g) M
      (Schnorr.simTranscript F G g) adv qH)))

/-- Solving the replay inequality for the forger's advantage separates the signing
simulation loss, the challenge collision term, and the square-root loss. -/
theorem signature_euf_cma_sqrt [Fintype F] (g : G)
    (hg : Function.Injective (· • g : F → G))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (signature F G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := F)
      (S' := G × F) (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := F) M) adv ≤
      (qH + 1 : ENNReal) * FiatShamir.challengeSpaceInv F +
        ((qH + 1 : ENNReal) *
          Pr{let x ← dlogExperiment g (dlogReduction F G g M adv qH)}[x = true]) ^ (1 / 2 : ℝ) +
      ((qS : ENNReal) * (qS + qH) * ((Fintype.card F : ℝ≥0∞)⁻¹)) := by
  exact tsub_le_iff_right.mp (ENNReal.le_mul_add_rpow_of_mul_tsub_le
    (by simp) (by finiteness) (signature_euf_cma F G g hg M adv qS qH hQ))

#guard_msgs (drop info) in
#print axioms signature_euf_cma

end Schnorr
