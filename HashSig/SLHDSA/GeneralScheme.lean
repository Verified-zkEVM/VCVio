/-
Copyright (c) 2026 Quang Dao, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Alexander Hicks
-/

module
public import HashSig.SLHDSA.HypertreeGeneral
public import HashSig.SLHDSA.Scheme

/-!
# Internal SLH-DSA algorithms for arbitrary hypertree depth

Key generation computes the root of the top XMSS tree. Signing and verification
derive the FORS address and the position in the bottom layer of the hypertree from
the message digest. The algorithms use the key and signature types in `SLHDSA.Scheme`.

## Main definitions

* `SLHDSA.GeneralScheme.keygenInternal` takes three seeds and returns the public key
  first and the secret key second.
* `SLHDSA.GeneralScheme.signInternal` takes a message, secret key and randomizer input.
* `SLHDSA.GeneralScheme.verifyInternal` checks the recovered root against the public key.
* `SLHDSA.GeneralScheme.InternalAlgorithms` groups these operations for a given parameter
  set and primitive bundle.

## Main statements

`SLHDSA.GeneralScheme.verifyInternal_signInternal` proves that a signature generated
with the secret key verifies under the corresponding public key.

## References

- NIST FIPS 205, Section 9, Algorithms 18--20
-/

@[expose] public section

namespace SLHDSA.GeneralScheme

open OracleComp

/-- The canonical structured internal signature, indexed by a validated parameter set here so the
general Algorithms 18--20 can use it without defining a second representation. -/
abbrev SignatureCore (vp : ValidatedParams) (core : CorePrimitives vp.params) :=
  SLHDSA.SignatureCore vp.params core

/-- FIPS Algorithm 18: derive the public root from layer `d - 1`, tree zero. The pair is
returned as `(PK, SK)`, the repository-wide keygen convention; FIPS 205 lists `(SK, PK)`. -/
@[inline] def keygenInternalM (vp : ValidatedParams) (core : CorePrimitives vp.params)
    {m : Type → Type*} [Monad m] [HasQuery (publicHashSpec core) m]
    (skSeed : core.SkSeed) (skPrf : core.SkPrf) (pkSeed : core.PkSeed) :
    m (PublicKeyCore core × SecretKeyCore core) :=
  Scheme.Program.keygen (GeneralHypertree.rootM vp core skSeed pkSeed)
    (fun root => (⟨pkSeed, root⟩, ⟨skSeed, skPrf, pkSeed, root⟩))

/-- FIPS Algorithm 19 with the message randomizer supplied rather than derived.  `SK.prf` is
absent from the signature: the randomizer `R` is the only value `PRF_msg` contributes, so a
caller holding `R` signs from the secret seed and the public material alone. -/
@[inline] def signInternalWithRandomizerM (vp : ValidatedParams) (core : CorePrimitives vp.params)
    {m : Type → Type*} [Monad m] [HasQuery (publicHashSpec core) m]
    (msg : List Byte) (skSeed : core.SkSeed) (pkSeed : core.PkSeed) (pkRoot : core.Y)
    (R : core.Y) : m (SignatureCore vp core) :=
  Scheme.Program.sign (PublicHash.hmsg core R pkSeed pkRoot msg) (splitDigest vp.params)
    (fun parts => forsSignM core parts.md.toList skSeed pkSeed parts.forsAdrs)
    (fun parts signature => forsPkFromSigM core signature parts.md.toList pkSeed parts.forsAdrs)
    (fun parts root => GeneralHypertree.signM vp core root skSeed pkSeed parts)
    (fun forsSignature hypertreeSignature => ⟨R, forsSignature, hypertreeSignature⟩)

/-- FIPS Algorithm 19: randomized internal signing for every validated parameter set. -/
@[inline] def signInternalM (vp : ValidatedParams) (core : CorePrimitives vp.params)
    {m : Type → Type*} [Monad m] [HasQuery (publicHashSpec core) m]
    (msg : List Byte) (sk : SecretKeyCore core) (addrnd : core.Y) :
    m (SignatureCore vp core) :=
  signInternalWithRandomizerM vp core msg sk.skSeed sk.pkSeed sk.pkRoot
    (core.PRFmsg sk.skPrf addrnd msg)

/-- Algorithm 19 signs at the randomizer `PRF_msg` derives from `SK.prf` and `addrnd`.  Read in
the other direction: `SK.prf` reaches a signature only through `R`, which is what lets a
`PRF_msg` oracle be substituted for the keyed function without disturbing the rest of the
algorithm. -/
theorem signInternalM_eq_signInternalWithRandomizerM (vp : ValidatedParams)
    (core : CorePrimitives vp.params) {m : Type → Type*} [Monad m]
    [HasQuery (publicHashSpec core) m]
    (msg : List Byte) (sk : SecretKeyCore core) (addrnd : core.Y) :
    (signInternalM vp core msg sk addrnd : m (SignatureCore vp core)) =
      signInternalWithRandomizerM vp core msg sk.skSeed sk.pkSeed sk.pkRoot
        (core.PRFmsg sk.skPrf addrnd msg) := rfl

/-- FIPS Algorithm 20: recover the FORS and hypertree roots along the same typed position
trajectory used by signing. -/
@[inline] def verifyInternalM (vp : ValidatedParams) (core : CorePrimitives vp.params)
    {m : Type → Type*} [Monad m] [HasQuery (publicHashSpec core) m] [DecidableEq core.Y]
    (msg : List Byte) (sig : SignatureCore vp core) (pk : PublicKeyCore core) : m Bool :=
  Scheme.Program.verify
    (PublicHash.hmsg core sig.randomness pk.pkSeed pk.pkRoot msg) (splitDigest vp.params)
    (fun parts => forsPkFromSigM core sig.fors parts.md.toList pk.pkSeed parts.forsAdrs)
    (fun parts root => GeneralHypertree.pkFromSigM vp core root sig.hypertree pk.pkSeed parts)
    (fun root => decide (root = pk.pkRoot))

/-- Verification evaluates the digest and FORS recovery before the general hypertree verifier. -/
theorem verifyInternalM_components (vp : ValidatedParams) (core : CorePrimitives vp.params)
    {m : Type → Type*} [Monad m] [HasQuery (publicHashSpec core) m] [DecidableEq core.Y]
    (msg : List Byte) (sig : SignatureCore vp core) (pk : PublicKeyCore core) :
    verifyInternalM vp core msg sig pk = (do
      let digest ← PublicHash.hmsg core sig.randomness pk.pkSeed pk.pkRoot msg
      let parts := splitDigest vp.params digest
      let forsPk ← forsPkFromSigM core sig.fors parts.md.toList pk.pkSeed parts.forsAdrs
      GeneralHypertree.verifyM vp core forsPk sig.hypertree pk.pkSeed parts pk.pkRoot :
        m Bool) := rfl

/-! ## Naturality -/

/-- Query-preserving monad morphisms commute with general internal key generation. -/
theorem keygenInternalM_natural (vp : ValidatedParams) (core : CorePrimitives vp.params)
    {m n : Type → Type*} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [HasQuery (publicHashSpec core) m] [HasQuery (publicHashSpec core) n]
    (F : HasQuery.QueryHom (publicHashSpec core) m n)
    (skSeed : core.SkSeed) (skPrf : core.SkPrf) (pkSeed : core.PkSeed) :
    F.toMonadHom (keygenInternalM vp core skSeed skPrf pkSeed) =
      keygenInternalM vp core skSeed skPrf pkSeed := by
  simp [keygenInternalM, Scheme.Program.keygen, GeneralHypertree.rootM_natural vp core F]

/-- Query-preserving monad morphisms commute with general internal signing. -/
theorem signInternalM_natural (vp : ValidatedParams) (core : CorePrimitives vp.params)
    {m n : Type → Type*} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [HasQuery (publicHashSpec core) m] [HasQuery (publicHashSpec core) n]
    (F : HasQuery.QueryHom (publicHashSpec core) m n)
    (msg : List Byte) (sk : SecretKeyCore core) (addrnd : core.Y) :
    F.toMonadHom (signInternalM vp core msg sk addrnd) =
      signInternalM vp core msg sk addrnd := by
  simp [signInternalM, signInternalWithRandomizerM, Scheme.Program.sign,
    PublicHash.hmsg_natural core F, forsSignM_natural core F,
    forsPkFromSigM_natural core F, GeneralHypertree.signM_natural vp core F]

/-- Query-preserving monad morphisms commute with general internal verification. -/
theorem verifyInternalM_natural (vp : ValidatedParams) (core : CorePrimitives vp.params)
    {m n : Type → Type*} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [HasQuery (publicHashSpec core) m] [HasQuery (publicHashSpec core) n]
    [DecidableEq core.Y]
    (F : HasQuery.QueryHom (publicHashSpec core) m n)
    (msg : List Byte) (sig : SignatureCore vp core) (pk : PublicKeyCore core) :
    F.toMonadHom (verifyInternalM vp core msg sig pk) =
      verifyInternalM vp core msg sig pk := by
  simp [verifyInternalM_components, PublicHash.hmsg_natural core F, forsPkFromSigM_natural core F,
    GeneralHypertree.verifyM_natural vp core F]

/-! ## Fixed-answer completeness -/

/-- Arbitrary-depth internal SLH-DSA completeness for one fixed total public-hash answer
function.  Key generation, signing, FORS recovery, hypertree signing, and verification all share
the same deterministic interpretation. -/
theorem simulateQ_verifyInternalM_signInternalM_withPublicHash
    (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (answer : QueryImpl (publicHashSpec core) Id) [DecidableEq core.Y]
    (msg : List Byte) (skSeed : core.SkSeed) (skPrf : core.SkPrf)
    (pkSeed : core.PkSeed) (addrnd : core.Y) :
    simulateQ answer (do
      let (pk, sk) ← keygenInternalM vp core skSeed skPrf pkSeed
      let sig ← signInternalM vp core msg sk addrnd
      verifyInternalM vp core msg sig pk) = true := by
  simp only [keygenInternalM, Scheme.Program.keygen, signInternalM, signInternalWithRandomizerM,
    Scheme.Program.sign, verifyInternalM_components,
    simulateQ_bind, simulateQ_pure,
    GeneralHypertree.simulateQ_rootM_withPublicHash,
    simulateQ_forsSignM_withPublicHash, simulateQ_forsPkFromSigM_withPublicHash,
    GeneralHypertree.simulateQ_signM_withPublicHash,
    GeneralHypertree.simulateQ_verifyM_withPublicHash]
  exact GeneralHypertree.verify_sign vp (PublicHash.withPublicHash core answer) _ skSeed pkSeed _

/-! ## Pure deterministic interpretations -/

/-- The deterministic interpretation of `keygenInternalM` (FIPS 205 Algorithm 18), with
the public hashes computed by the functions in `prims`. -/
def keygenInternal (vp : ValidatedParams) (prims : Primitives vp.params)
    (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    PublicKeyCore prims.core × SecretKeyCore prims.core :=
  simulateQ (PublicHash.impl prims)
    (keygenInternalM vp prims.core skSeed skPrf pkSeed :
      OracleComp (publicHashSpec prims.core)
        (PublicKeyCore prims.core × SecretKeyCore prims.core))

/-- The deterministic interpretation of `signInternalM` (FIPS 205 Algorithm 19), with the
public hashes computed by the functions in `prims`. -/
def signInternal (vp : ValidatedParams) (prims : Primitives vp.params)
    (msg : List Byte) (sk : SecretKeyCore prims.core) (addrnd : prims.Y) :
    SignatureCore vp prims.core :=
  simulateQ (PublicHash.impl prims)
    (signInternalM vp prims.core msg sk addrnd :
      OracleComp (publicHashSpec prims.core) (SignatureCore vp prims.core))

/-- The deterministic interpretation of `verifyInternalM` (FIPS 205 Algorithm 20), with
the public hashes computed by the functions in `prims`. -/
def verifyInternal (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y]
    (msg : List Byte) (sig : SignatureCore vp prims.core) (pk : PublicKeyCore prims.core) : Bool :=
  simulateQ (PublicHash.impl prims)
    (verifyInternalM vp prims.core msg sig pk : OracleComp (publicHashSpec prims.core) Bool)

/-! ### Direct evaluation

The specifications interpret the oracle programs with `simulateQ`. The compiled
functions run the same programs in `Id` and answer each query directly with `prims`.
The naturality lemmas justify the three compiler substitutions.
-/

/-- `keygenInternal` run in `Id`. -/
@[inline] def keygenInternalId (vp : ValidatedParams) (prims : Primitives vp.params)
    (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    PublicKeyCore prims.core × SecretKeyCore prims.core :=
  letI := (PublicHash.impl prims).toHasQuery
  keygenInternalM vp prims.core (m := Id) skSeed skPrf pkSeed

/-- Calls of `keygenInternal` compile as calls of `keygenInternalId`. -/
@[csimp] theorem keygenInternal_eq_keygenInternalId : @keygenInternal = @keygenInternalId := by
  funext vp prims skSeed skPrf pkSeed
  let := (PublicHash.impl prims).toHasQuery
  exact keygenInternalM_natural vp prims.core
    (HasQuery.QueryHom.ofSimulateQ (m := Id)) skSeed skPrf pkSeed

/-- `signInternal` run in `Id`. -/
@[inline] def signInternalId (vp : ValidatedParams) (prims : Primitives vp.params)
    (msg : List Byte) (sk : SecretKeyCore prims.core) (addrnd : prims.Y) :
    SignatureCore vp prims.core :=
  letI := (PublicHash.impl prims).toHasQuery
  signInternalM vp prims.core (m := Id) msg sk addrnd

/-- Calls of `signInternal` compile as calls of `signInternalId`. -/
@[csimp] theorem signInternal_eq_signInternalId : @signInternal = @signInternalId := by
  funext vp prims msg sk addrnd
  let := (PublicHash.impl prims).toHasQuery
  exact signInternalM_natural vp prims.core
    (HasQuery.QueryHom.ofSimulateQ (m := Id)) msg sk addrnd

/-- `verifyInternal` run in `Id`. -/
@[inline] def verifyInternalId (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y]
    (msg : List Byte) (sig : SignatureCore vp prims.core) (pk : PublicKeyCore prims.core) : Bool :=
  letI := (PublicHash.impl prims).toHasQuery
  verifyInternalM vp prims.core (m := Id) msg sig pk

/-- Calls of `verifyInternal` compile as calls of `verifyInternalId`. -/
@[csimp] theorem verifyInternal_eq_verifyInternalId : @verifyInternal = @verifyInternalId := by
  funext vp prims _ msg sig pk
  let := (PublicHash.impl prims).toHasQuery
  exact verifyInternalM_natural vp prims.core
    (HasQuery.QueryHom.ofSimulateQ (m := Id)) msg sig pk

/-- The internal algorithms of FIPS 205 (Algorithms 18 to 20) over a bundle of primitives. -/
structure InternalAlgorithms (vp : ValidatedParams) (prims : Primitives vp.params) where
  /-- Key generation from the three seeds. -/
  keygen (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    PublicKeyCore prims.core × SecretKeyCore prims.core
  /-- Signing with the randomizer input `addrnd`. -/
  sign (msg : List Byte) (sk : SecretKeyCore prims.core) (addrnd : prims.Y) :
    SignatureCore vp prims.core
  /-- Verification. -/
  verify (msg : List Byte) (sig : SignatureCore vp prims.core) (pk : PublicKeyCore prims.core) :
    Bool

/-- `keygenInternal`, `signInternal` and `verifyInternal` in one record. -/
def internalAlgorithms (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y] : InternalAlgorithms vp prims where
  keygen := keygenInternal vp prims
  sign := signInternal vp prims
  verify := verifyInternal vp prims

/-- Interpreting the public-hash queries with the concrete primitives gives the same key pair as
internal key generation on the supplied seeds. -/
@[simp]
theorem simulateQ_keygenInternalM (vp : ValidatedParams) (prims : Primitives vp.params)
    (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    simulateQ (PublicHash.impl prims)
        (keygenInternalM vp prims.core skSeed skPrf pkSeed :
          OracleComp (publicHashSpec prims.core)
            (PublicKeyCore prims.core × SecretKeyCore prims.core)) =
      keygenInternal vp prims skSeed skPrf pkSeed := rfl

/-- Interpreting the signing queries with the concrete primitives gives the same internal
signature for the supplied message, secret key and randomizer input. -/
@[simp]
theorem simulateQ_signInternalM (vp : ValidatedParams) (prims : Primitives vp.params)
    (msg : List Byte) (sk : SecretKeyCore prims.core) (addrnd : prims.Y) :
    simulateQ (PublicHash.impl prims)
        (signInternalM vp prims.core msg sk addrnd :
          OracleComp (publicHashSpec prims.core) (SignatureCore vp prims.core)) =
      signInternal vp prims msg sk addrnd := rfl

/-- The deterministic interpretation of `signInternalWithRandomizerM`. -/
def signInternalWithRandomizer (vp : ValidatedParams) (prims : Primitives vp.params)
    (msg : List Byte) (skSeed : prims.SkSeed) (pkSeed : prims.PkSeed) (pkRoot : prims.Y)
    (R : prims.Y) : SignatureCore vp prims.core :=
  simulateQ (PublicHash.impl prims)
    (signInternalWithRandomizerM vp prims.core msg skSeed pkSeed pkRoot R :
      OracleComp (publicHashSpec prims.core) (SignatureCore vp prims.core))

/-- The deterministic signer at the randomizer `PRF_msg` derives from `SK.prf` and `addrnd`. -/
theorem signInternal_eq_signInternalWithRandomizer (vp : ValidatedParams)
    (prims : Primitives vp.params) (msg : List Byte) (sk : SecretKeyCore prims.core)
    (addrnd : prims.Y) :
    signInternal vp prims msg sk addrnd =
      signInternalWithRandomizer vp prims msg sk.skSeed sk.pkSeed sk.pkRoot
        (prims.PRFmsg sk.skPrf addrnd msg) := rfl

/-- For a prescribed message randomizer, interpreting the public-hash queries gives the
signature computed by the pure signer at that same randomizer. -/
@[simp]
theorem simulateQ_signInternalWithRandomizerM (vp : ValidatedParams)
    (prims : Primitives vp.params) (msg : List Byte) (skSeed : prims.SkSeed)
    (pkSeed : prims.PkSeed) (pkRoot : prims.Y) (R : prims.Y) :
    simulateQ (PublicHash.impl prims)
        (signInternalWithRandomizerM vp prims.core msg skSeed pkSeed pkRoot R :
          OracleComp (publicHashSpec prims.core) (SignatureCore vp prims.core)) =
      signInternalWithRandomizer vp prims msg skSeed pkSeed pkRoot R := rfl

/-- Interpreting the verifier’s public-hash queries with the concrete primitives gives the same
Boolean result as pure internal verification. -/
@[simp]
theorem simulateQ_verifyInternalM (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y]
    (msg : List Byte) (sig : SignatureCore vp prims.core) (pk : PublicKeyCore prims.core) :
    simulateQ (PublicHash.impl prims)
        (verifyInternalM vp prims.core msg sig pk :
          OracleComp (publicHashSpec prims.core) Bool) =
      verifyInternal vp prims msg sig pk := rfl

/-! ## Pure API equations

The three equations below are what a consumer of the pure interpretations rewrites with.  None of
them is available by `rfl` downstream: `keygenInternalM` and `verifyInternalM` are `do` blocks over
`publicHashSpec`, and their interpretation under `simulateQ (PublicHash.impl prims)` reduces only
once the `bind` law — and, where an `H_msg` query is made, the handler equation for it — has fired.
Each proof names the rewrites its own equation needs and no more: `verifyInternal_eq` names both,
`keygenInternal_fst` and `keygenInternal_snd` only the `bind` law, because key generation makes no
`H_msg` query at all, and `verifyInternal_eq_decide` names neither, being the previous equation
composed with `GeneralHypertree.verify_eq_decide`.  Each closes the remainder inside this module,
where the pure definitions' bodies are available.  Downstream the verification reduction is
additionally stopped inside the component loops by `Vector.ofFnM`, whose body an importer cannot
unfold. -/

/-- The public key FIPS 205 Algorithm 18 publishes: the public seed it was given, and the general
hypertree's top-layer root under the secret seed.

This is the first component of the returned pair, which this repository orders `(PK, SK)` where
FIPS 205 lists `(SK, PK)`.  The second component is stated by `keygenInternal_snd`. -/
theorem keygenInternal_fst (vp : ValidatedParams) (prims : Primitives vp.params)
    (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    (keygenInternal vp prims skSeed skPrf pkSeed).1 =
      ⟨pkSeed, GeneralHypertree.root vp prims skSeed pkSeed⟩ := by
  unfold keygenInternal keygenInternalM Scheme.Program.keygen GeneralHypertree.root
  simp only [simulateQ_bind]
  rfl

/-- The secret key FIPS 205 Algorithm 18 retains: the two secret values and the public seed it was
given, and the same top-layer root the published key carries.

This is the second component of the returned pair, stated as its own equation rather than as the
second projection of one pair equation, so either component can be rewritten on its own.  Both name
the `bind` law and no more, key generation making no `H_msg` query.

The `pkRoot` field is the *published* root, not a second computation of it: this equation and
`keygenInternal_fst` name one `GeneralHypertree.root` application, which is what lets a consumer
identify `sk.pkRoot` with `pk.pkRoot` without unfolding either side. -/
theorem keygenInternal_snd (vp : ValidatedParams) (prims : Primitives vp.params)
    (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    (keygenInternal vp prims skSeed skPrf pkSeed).2 =
      ⟨skSeed, skPrf, pkSeed, GeneralHypertree.root vp prims skSeed pkSeed⟩ := by
  unfold keygenInternal keygenInternalM Scheme.Program.keygen GeneralHypertree.root
  simp only [simulateQ_bind]
  rfl

/-- In FIPS 205 Algorithm 19 the message PRF computes `R` from `SK.prf`, the randomizer input
and the message. The digest determines the FORS indices and the position in the hypertree.
The result contains `R`, the FORS signature and the hypertree signature of the FORS public key. -/
theorem signInternal_eq (vp : ValidatedParams) (prims : Primitives vp.params) (msg : List Byte)
    (sk : SecretKeyCore prims.core) (addrnd : prims.Y) :
    signInternal vp prims msg sk addrnd =
      (let R := prims.PRFmsg sk.skPrf addrnd msg
       let parts := splitDigest vp.params (prims.Hmsg R sk.pkSeed sk.pkRoot msg)
       let fors := forsSign prims parts.md.toList sk.skSeed sk.pkSeed parts.forsAdrs
       let forsPk := forsPkFromSig prims fors parts.md.toList sk.pkSeed parts.forsAdrs
       ⟨R, fors, GeneralHypertree.sign vp prims forsPk sk.skSeed sk.pkSeed parts⟩) := by
  unfold signInternal signInternalM signInternalWithRandomizerM Scheme.Program.sign
    GeneralHypertree.sign forsPkFromSig forsSign
  simp only [simulateQ_bind, PublicHash.simulateQ_hmsg]
  rfl

/-- FIPS 205 Algorithm 20 in one equation: split the digest the signature's *own* randomizer
produces against the public key, recover the FORS public key from the FORS half of the signature at
the digest-derived FORS address, and hand that to the general hypertree verifier at the same digest.

The randomizer is the signature's own, and the public key is whatever the verifier was handed;
no honesty assumption is required.  Only the `H_msg` query is discharged by this equation — the
FORS and hypertree halves stay in their own pure interpretations, which have their own equations. -/
theorem verifyInternal_eq (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y] (msg : List Byte) (sig : SignatureCore vp prims.core)
    (pk : PublicKeyCore prims.core) :
    verifyInternal vp prims msg sig pk =
      (let parts := splitDigest vp.params (prims.Hmsg sig.randomness pk.pkSeed pk.pkRoot msg)
       GeneralHypertree.verify vp prims
         (forsPkFromSig prims sig.fors parts.md.toList pk.pkSeed parts.forsAdrs)
         sig.hypertree pk.pkSeed parts pk.pkRoot) := by
  unfold verifyInternal
  rw [verifyInternalM_components]
  unfold GeneralHypertree.verify forsPkFromSig
  simp only [simulateQ_bind, PublicHash.simulateQ_hmsg]
  rfl

/-- The same equation with the final comparison of FIPS 205 Algorithm 20 exposed: verification is
the decision of whether the recovered hypertree root is the published one.  This is
`verifyInternal_eq` composed with `GeneralHypertree.verify_eq_decide`, and it is the form a case
split on a verifying signature consumes. -/
theorem verifyInternal_eq_decide (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y] (msg : List Byte) (sig : SignatureCore vp prims.core)
    (pk : PublicKeyCore prims.core) :
    verifyInternal vp prims msg sig pk =
      (let parts := splitDigest vp.params (prims.Hmsg sig.randomness pk.pkSeed pk.pkRoot msg)
       decide (GeneralHypertree.pkFromSig vp prims
         (forsPkFromSig prims sig.fors parts.md.toList pk.pkSeed parts.forsAdrs)
         sig.hypertree pk.pkSeed parts = pk.pkRoot)) := by
  rw [verifyInternal_eq, GeneralHypertree.verify_eq_decide]

/-! ## Completeness -/

/-- **General internal SLH-DSA correctness**: every honestly generated arbitrary-depth
signature verifies for every choice of seeds, randomizer, message, and deterministic public-hash
implementation. -/
theorem verifyInternal_signInternal (vp : ValidatedParams)
    (prims : Primitives vp.params) [DecidableEq prims.Y]
    (msg : List Byte) (skSeed : prims.SkSeed) (skPrf : prims.SkPrf)
    (pkSeed : prims.PkSeed) (addrnd : prims.Y) :
    verifyInternal vp prims msg
        (signInternal vp prims msg (keygenInternal vp prims skSeed skPrf pkSeed).2 addrnd)
        (keygenInternal vp prims skSeed skPrf pkSeed).1 = true := by
  have h := simulateQ_verifyInternalM_signInternalM_withPublicHash
    vp prims.core (PublicHash.impl prims) msg skSeed skPrf pkSeed addrnd
  change ((do
    let (pk, sk) ← keygenInternal vp prims skSeed skPrf pkSeed
    let sig ← signInternal vp prims msg sk addrnd
    verifyInternal vp prims msg sig pk) : Id Bool) = true
  simpa only [simulateQ_bind, simulateQ_keygenInternalM,
    simulateQ_signInternalM, simulateQ_verifyInternalM] using h

end SLHDSA.GeneralScheme
