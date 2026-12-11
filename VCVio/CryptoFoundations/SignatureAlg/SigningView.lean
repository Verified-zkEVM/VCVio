/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.CryptoFoundations.SignatureAlg
import VCVio.OracleComp.SimSemantics.WriterT.Core

/-!
# Signing views: signers with a separate reply type

`SignatureAlg.SigningView m Request PK SK Sig Reply` is a signature scheme whose signing
algorithm returns a reply of type `Reply`, which can differ from the type `Sig` of the signatures
that verification checks. The function `readback : Reply → Option Sig` extracts the signature
from a reply, or returns `none` when the reply carries no signature. This models a signing
service that may reject a request: with `Reply = Option Sig`, the reply `none` records a
rejection. `SignatureAlg.SigningView.ofTotal alg` is an ordinary `SignatureAlg` seen as a view
with `Reply = Sig` and `readback = some`.

A client is a computation with the ambient oracles `spec` and a signing oracle. The signing
oracle logs every reply it returns, rejections included. The experiment
`SignatureAlg.SigningView.experiment` samples keys, runs the adversary as a client and verifies
its candidate `(request, sig)`. The candidate wins when it verifies and is fresh: no logged reply
for the same request reads back to the same signature. For `ofTotal alg` this is the SUF-CMA
experiment `SignatureAlg.strongUnforgeableExperiment`.

All algorithms of a view run over the same ambient oracles `spec`. A handler for these oracles is
applied afterwards to the whole run, with `simulateQ`.

## Main definitions

* `SignatureAlg.SigningView`: key generation, a signer that returns replies, verification of
  candidate signatures, and `readback`.
* `SignatureAlg.SigningView.map`: the view with each algorithm mapped along a monad morphism.
* `SignatureAlg.SigningView.ofTotal`: an ordinary signature scheme as a view.
* `SignatureAlg.SigningView.returnedPairs`, `SignatureAlg.SigningView.Fresh`: the
  request/signature pairs read back from a reply log, and freshness of a candidate.
* `SignatureAlg.SigningView.Outcome`, `SignatureAlg.SigningView.Wins`: the result of a run of
  the experiment and its win condition.
* `SignatureAlg.SigningView.signingOracle`, `SignatureAlg.SigningView.runWithSigningOracle`: the
  logged signing oracle and the run of a client with it.
* `SignatureAlg.SigningView.mapClient`: translate the ambient queries of a client by a handler.
* `SignatureAlg.SigningView.experiment`, `SignatureAlg.SigningView.winningProgram`: the
  unforgeability experiment and its win bit.

## Main statements

* `SignatureAlg.SigningView.ofTotal_winningProgram`: for an ordinary scheme, the win bit is the
  SUF-CMA experiment `SignatureAlg.strongUnforgeableExperiment`.
* `SignatureAlg.SigningView.total_fresh_iff`: for `readback = some`, freshness is the SUF-CMA
  freshness check.
* `SignatureAlg.SigningView.simulateQ_runWithSigningOracle_mapClient`,
  `SignatureAlg.SigningView.simulateQ_runWithSigningOracle`: a handler of the ambient oracles
  commutes with the logged signing oracle.
* `SignatureAlg.SigningView.runWithSigningOracle_rejectedQuery_bind`: a rejected request stays in
  the log, and the client continues with `none`.
-/

public section

open OracleSpec OracleComp

namespace SignatureAlg

universe v r idx

/-- A signature scheme whose signer returns a reply of type `Reply`, read back as a signature of
type `Sig` by `readback`. Separate reply and signature types let the signer reject a request:
with `Reply = Option Sig`, the reply `none` is a rejection. `SigningView.ofTotal` turns an
ordinary `SignatureAlg` into a view. -/
structure SigningView (m : Type → Type v) [Monad m] (Request PK SK Sig Reply : Type) where
  /-- Generate the public and secret keys. -/
  keygen : m (PK × SK)
  /-- Return a signing response, which may encode a rejected request. -/
  sign : PK → SK → Request → m Reply
  /-- Check a candidate signature directly, without converting it to a signing response. -/
  verify : PK → Request → Sig → m Bool
  /-- Extract a returned signature when the response contains one. -/
  readback : Reply → Option Sig

namespace SigningView

universe w

/-- The view with key generation, signing and verification mapped along the monad morphism
`f`. The readback is unchanged. -/
@[expose] def map {m : Type → Type v} {n : Type → Type w} [Monad m] [Monad n]
    {Request PK SK Sig Reply : Type}
    (view : SigningView m Request PK SK Sig Reply) (f : m →ᵐ n) :
    SigningView n Request PK SK Sig Reply where
  keygen := f view.keygen
  sign pk sk request := f (view.sign pk sk request)
  verify pk request signature := f (view.verify pk request signature)
  readback := view.readback

/-- The key generation of `view.map f` is `f` applied to that of `view`. -/
@[simp] theorem map_keygen {m : Type → Type v} {n : Type → Type w} [Monad m] [Monad n]
    {Request PK SK Sig Reply : Type} (view : SigningView m Request PK SK Sig Reply)
    (f : m →ᵐ n) : (view.map f).keygen = f view.keygen := rfl

/-- The signer of `view.map f` is `f` applied to that of `view`. -/
@[simp] theorem map_sign {m : Type → Type v} {n : Type → Type w} [Monad m] [Monad n]
    {Request PK SK Sig Reply : Type} (view : SigningView m Request PK SK Sig Reply)
    (f : m →ᵐ n) (pk : PK) (sk : SK) (request : Request) :
    (view.map f).sign pk sk request = f (view.sign pk sk request) := rfl

/-- The verifier of `view.map f` is `f` applied to that of `view`. -/
@[simp] theorem map_verify {m : Type → Type v} {n : Type → Type w} [Monad m] [Monad n]
    {Request PK SK Sig Reply : Type} (view : SigningView m Request PK SK Sig Reply)
    (f : m →ᵐ n) (pk : PK) (request : Request) (signature : Sig) :
    (view.map f).verify pk request signature = f (view.verify pk request signature) := rfl

/-- The readback of `view.map f` is that of `view`. -/
@[simp] theorem map_readback {m : Type → Type v} {n : Type → Type w} [Monad m] [Monad n]
    {Request PK SK Sig Reply : Type} (view : SigningView m Request PK SK Sig Reply)
    (f : m →ᵐ n) : (view.map f).readback = view.readback := rfl

variable {Request PK SK Sig Reply : Type}

/-- The request/signature pairs of a reply log, in log order: each entry whose reply reads back
to a signature gives one pair, and a reply that reads back to `none` gives none. -/
@[expose] def returnedPairs (readback : Reply → Option Sig)
    (log : QueryLog (Request →ₒ Reply)) : List (Request × Sig) :=
  log.filterMap fun entry => (readback entry.2).map fun sig => (entry.1, sig)

/-- A candidate `(request, sig)` is fresh with respect to a reply log when no logged reply for
`request` reads back to `sig`. For `readback = some` this is SUF-CMA freshness: the signing oracle
never returned the exact pair. -/
@[expose] def Fresh (readback : Reply → Option Sig) (log : QueryLog (Request →ₒ Reply))
    (candidate : Request × Sig) : Prop :=
  candidate ∉ returnedPairs readback log

/-- A pair is in `returnedPairs` exactly when some log entry has its request and a reply that
reads back to its signature. The statement needs no decidable equality on `Reply`. -/
theorem mem_returnedPairs_iff (readback : Reply → Option Sig)
    (log : QueryLog (Request →ₒ Reply)) (request : Request) (sig : Sig) :
    (request, sig) ∈ returnedPairs readback log ↔
      ∃ entry ∈ log, entry.1 = request ∧ readback entry.2 = some sig := by
  simp only [returnedPairs, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  aesop

/-- The returned pairs of two concatenated logs are the concatenation of their returned pairs. -/
@[simp] theorem returnedPairs_append (readback : Reply → Option Sig)
    (left right : QueryLog (Request →ₒ Reply)) :
    returnedPairs readback (left ++ right) =
      returnedPairs readback left ++ returnedPairs readback right := by
  simp [returnedPairs]

/-- A log has no more returned pairs than entries. -/
theorem returnedPairs_length_le (readback : Reply → Option Sig)
    (log : QueryLog (Request →ₒ Reply)) :
    (returnedPairs readback log).length ≤ log.length :=
  List.length_filterMap_le _ _

/-- With replies of type `Option Sig` and `readback = id`, a candidate is fresh when no log entry
for its request has the reply `some sig`. -/
theorem optional_fresh_iff (log : QueryLog (Request →ₒ Option Sig))
    (request : Request) (sig : Sig) :
    Fresh id log (request, sig) ↔
      ¬∃ entry ∈ log, entry.1 = request ∧ entry.2 = some sig := by
  simp only [Fresh, mem_returnedPairs_iff, id_eq]

/-- With `readback = some`, freshness is the SUF-CMA check of `SignatureAlg`:
`signingLogContains log request sig = false`. -/
theorem total_fresh_iff [DecidableEq Request] [DecidableEq Sig]
    (log : QueryLog (Request →ₒ Sig)) (request : Request) (sig : Sig) :
    Fresh some log (request, sig) ↔ signingLogContains log request sig = false := by
  have hmem : (∃ entry ∈ log, entry.1 = request ∧ entry.2 = sig) ↔
      ⟨request, sig⟩ ∈ log := by
    constructor
    · rintro ⟨entry, member, req, signed⟩
      cases entry
      cases req
      cases signed
      exact member
    · intro member
      exact ⟨⟨request, sig⟩, member, rfl, rfl⟩
  simpa only [Fresh, mem_returnedPairs_iff, Option.some.injEq,
    signingLogContains, decide_eq_false_iff_not] using not_congr hmem

/-- An ordinary signature scheme as a view: every reply is a signature, and `readback` is
`some`. -/
@[expose] def ofTotal {m : Type → Type v} [Monad m]
    (alg : SignatureAlg m Request PK SK Sig) : SigningView m Request PK SK Sig Sig where
  keygen := alg.keygen
  sign := alg.sign
  verify := alg.verify
  readback := some

/-- The result of one run of the experiment: the candidate forgery, the log of every signing
reply, and the verification result. -/
structure Outcome (Request Sig Reply : Type) where
  /-- The request and signature claimed by the adversary. -/
  forgery : Request × Sig
  /-- Every response returned by the signing service. -/
  rawLog : QueryLog (Request →ₒ Reply)
  /-- The final verifier's response. -/
  verified : Bool

/-- The win condition: the candidate verifies and is `Fresh` with respect to the reply log. -/
@[expose] def Wins (readback : Reply → Option Sig) (outcome : Outcome Request Sig Reply) : Prop :=
  outcome.verified = true ∧ Fresh readback outcome.rawLog outcome.forgery

section experiment

variable {ι : Type idx} {spec : OracleSpec ι}

/-- The signing oracle of a view under `(pk, sk)`: it answers each request with
`view.sign pk sk` and logs the request with its reply, including replies that carry no
signature. -/
@[expose] def signingOracle {spec : OracleSpec.{idx, r} ι}
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) :
    QueryImpl (Request →ₒ Reply) (WriterT (QueryLog (Request →ₒ Reply)) (OracleComp spec)) :=
  QueryImpl.withLogging ⟨view.sign pk sk⟩

/-- Run the client `body` with its ambient queries forwarded unchanged and its signing queries
answered by `view.signingOracle pk sk`. The result pairs the output with the log of every signing
reply. -/
@[expose] def runWithSigningOracle
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply) (pk : PK) (sk : SK)
    {α : Type} (body : OracleComp (spec + (Request →ₒ Reply)) α) :
    OracleComp spec (α × QueryLog (Request →ₒ Reply)) :=
  (simulateQ (spec.passthrough + view.signingOracle pk sk) body).run

/-- Translate a client: each ambient query `t` of `spec` becomes the program `impl t` over
`target`, and each signing query is forwarded unchanged. -/
@[expose] def mapClient {iota kappa Request Reply : Type}
    {spec : OracleSpec.{0, 0} iota} {target : OracleSpec.{0, 0} kappa}
    (impl : QueryImpl spec (OracleComp target)) :
    QueryImpl (spec + (Request →ₒ Reply)) (OracleComp (target + (Request →ₒ Reply))) :=
  QueryImpl.add
    ⟨fun input => simulateQ
      ⟨fun native : target.Domain =>
        (liftM ((target + (Request →ₒ Reply)).query (.inl native)) :
          OracleComp (target + (Request →ₒ Reply)) (target.Range native))⟩ (impl input)⟩
    ⟨fun request => liftM ((target + (Request →ₒ Reply)).query (.inr request))⟩

/-- Translating the ambient queries of a client by `route`, running it with the logged signing
oracle of `view` and then applying `handler` gives the same output and reply log as one logged
run in `m` in which each ambient query `t` is answered by `route t` under `handler`, and each
signing request by `view.sign pk sk` under `handler`. -/
theorem simulateQ_runWithSigningOracle_mapClient
    {iota kappa Request PK SK Sig Reply alpha : Type}
    {spec : OracleSpec.{0, 0} iota} {target : OracleSpec.{0, 0} kappa}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (route : QueryImpl spec (OracleComp target)) (handler : QueryImpl target m)
    (view : SigningView (OracleComp target) Request PK SK Sig Reply) (pk : PK) (sk : SK)
    (client : OracleComp (spec + (Request →ₒ Reply)) alpha) :
    simulateQ handler (view.runWithSigningOracle pk sk (simulateQ (mapClient route) client)) =
      (simulateQ (QueryImpl.add ((handler ∘ₛ route).liftTarget
        (WriterT (QueryLog (Request →ₒ Reply)) m))
        (QueryImpl.withLogging (spec := Request →ₒ Reply)
          ⟨fun req => simulateQ handler (view.sign pk sk req)⟩)) client).run := by
  let service := target.passthrough + view.signingOracle pk sk
  let liftNative : QueryImpl target (OracleComp (target + (Request →ₒ Reply))) :=
    ⟨fun input => liftM ((target + (Request →ₒ Reply)).query (.inl input))⟩
  have forward : service ∘ₛ liftNative =
      (QueryImpl.id' target).liftTarget (WriterT (QueryLog (Request →ₒ Reply))
        (OracleComp target)) := by
    ext input : 1
    simp [service, liftNative, QueryImpl.compose, QueryImpl.passthrough_add]
  rw [runWithSigningOracle, ← QueryImpl.simulateQ_compose]
  apply simulateQ_WriterT_compose
  intro input
  rcases input with native | req
  · change simulateQ handler (simulateQ service (simulateQ liftNative (route native))).run = _
    rw [← QueryImpl.simulateQ_compose, forward, writerT_run_simulateQ_liftTarget,
      simulateQ_id', simulateQ_map]
    rfl
  · simp [mapClient, QueryImpl.add, QueryImpl.passthrough_add, QueryImpl.compose,
      signingOracle, QueryImpl.withLogging_apply]

/-- Applying a handler `impl` to the ambient oracles of a logged run gives the logged run of the
view mapped along `impl`, with the client's ambient queries translated by `mapClient impl`. -/
theorem simulateQ_runWithSigningOracle
    {iota kappa Request PK SK Sig Reply alpha : Type}
    {spec : OracleSpec.{0, 0} iota} {target : OracleSpec.{0, 0} kappa}
    (impl : QueryImpl spec (OracleComp target))
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (pk : PK) (sk : SK) (client : OracleComp (spec + (Request →ₒ Reply)) alpha) :
    simulateQ impl (view.runWithSigningOracle pk sk client) =
      (view.map (simulateQ' impl)).runWithSigningOracle pk sk
        (simulateQ (mapClient impl) client) := by
  have routed := simulateQ_runWithSigningOracle_mapClient impl (QueryImpl.id' target)
    (view.map (simulateQ' impl)) pk sk client
  rw [simulateQ_id'] at routed
  rw [routed, runWithSigningOracle]
  apply simulateQ_WriterT_compose
  rintro (native | req)
  · simp [QueryImpl.passthrough_add, QueryImpl.add, QueryImpl.compose]
  · simp [QueryImpl.passthrough_add, QueryImpl.add, signingOracle,
      QueryImpl.withLogging_apply, map]

/-- A client that makes no query returns an empty reply log. -/
@[simp] theorem runWithSigningOracle_pure
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply) (pk : PK) (sk : SK)
    {α : Type} (value : α) :
    view.runWithSigningOracle pk sk (pure value) = pure (value, []) := rfl

/-- The reply log of `body >>= next` is the log of `body` followed by the log of `next`. -/
theorem runWithSigningOracle_bind
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply) (pk : PK) (sk : SK)
    {α β : Type} (body : OracleComp (spec + (Request →ₒ Reply)) α)
    (next : α → OracleComp (spec + (Request →ₒ Reply)) β) :
    view.runWithSigningOracle pk sk (body >>= next) = (do
      let (a, left) ← view.runWithSigningOracle pk sk body
      let (b, right) ← view.runWithSigningOracle pk sk (next a)
      return (b, left ++ right)) := by
  simp [runWithSigningOracle, WriterT.run_bind]

/-- Mapping the output of a client leaves its reply log unchanged. -/
theorem runWithSigningOracle_map
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply) (pk : PK) (sk : SK)
    {α β : Type} (f : α → β) (body : OracleComp (spec + (Request →ₒ Reply)) α) :
    view.runWithSigningOracle pk sk (f <$> body) =
      Prod.map f id <$> view.runWithSigningOracle pk sk body := by
  simp only [runWithSigningOracle, simulateQ_map, WriterT.run_map]
  rfl

/-- A single signing query returns the reply of `view.sign pk sk request` and logs it, whatever
the reply is, a rejection included. -/
theorem runWithSigningOracle_signingQuery
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply) (pk : PK) (sk : SK)
    (request : Request) :
    view.runWithSigningOracle pk sk
      (liftM ((spec + (Request →ₒ Reply)).query (.inr request))) = (do
        let reply ← view.sign pk sk request
        return (reply, [⟨request, reply⟩])) := by
  simp [runWithSigningOracle, signingOracle, QueryImpl.withLogging_apply]

/-- If `view.sign pk sk request` returns `none`, the request is logged with the reply `none` and
the client continues with `none`. -/
theorem runWithSigningOracle_rejectedQuery_bind
    (view : SigningView (OracleComp spec) Request PK SK Sig (Option Sig)) (pk : PK) (sk : SK)
    (request : Request) (rejected : view.sign pk sk request = pure none)
    {α : Type} (next : Option Sig → OracleComp (spec + (Request →ₒ Option Sig)) α) :
    view.runWithSigningOracle pk sk
      (liftM ((spec + (Request →ₒ Option Sig)).query (.inr request)) >>= next) = (do
        let (a, log) ← view.runWithSigningOracle pk sk (next none)
        return (a, ⟨request, none⟩ :: log)) := by
  rw [runWithSigningOracle_bind, runWithSigningOracle_signingQuery, rejected]
  simp

/-- The unforgeability experiment of a signing view against `adv`. It samples `(pk, sk)` with
`view.keygen`, runs `adv pk` with the ambient oracles and the logged signing oracle under
`(pk, sk)`, and verifies the candidate `(request, sig)` with `view.verify`. It returns the
`Outcome`: the candidate, the reply log and the verification result. It assumes no bound on the
adversary's queries. The win condition is applied by `SigningView.winningProgram`. -/
@[expose] def experiment (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    OracleComp spec (Outcome Request Sig Reply) := do
  let (pk, sk) ← view.keygen
  let (forgery, rawLog) ← view.runWithSigningOracle pk sk (adv pk)
  let verified ← view.verify pk forgery.1 forgery.2
  return ⟨forgery, rawLog, verified⟩

open scoped Classical in
/-- The SUF-CMA win bit of `view.experiment adv`: `true` when the candidate verifies and no
logged reply for its request reads back to its signature (`SigningView.Wins`). -/
@[expose] noncomputable def winningProgram
    (view : SigningView (OracleComp spec) Request PK SK Sig Reply)
    (adv : PK → OracleComp (spec + (Request →ₒ Reply)) (Request × Sig)) :
    OracleComp spec Bool :=
  (fun outcome => decide (Wins view.readback outcome)) <$> view.experiment adv

/-- For `ofTotal alg`, the logged run is `alg.runWithSigningOracle`, with the same output and
log. -/
theorem ofTotal_runWithSigningOracle (alg : SignatureAlg (OracleComp spec) Request PK SK Sig)
    (pk : PK) (sk : SK) {α : Type} (body : OracleComp (spec + (Request →ₒ Sig)) α) :
    (ofTotal alg).runWithSigningOracle pk sk body = alg.runWithSigningOracle pk sk body := rfl

open scoped Classical in
/-- For `ofTotal alg`, the win bit is the SUF-CMA check of
`SignatureAlg.strongUnforgeableExperiment`: the pair is not in the signing log and the candidate
verifies. -/
theorem ofTotal_decide_Wins {spec : OracleSpec.{idx, r} ι}
    (alg : SignatureAlg (OracleComp spec) Request PK SK Sig)
    (outcome : Outcome Request Sig Sig) :
    decide (Wins (ofTotal alg).readback outcome) =
      (!signingLogContains outcome.rawLog outcome.forgery.1 outcome.forgery.2 &&
        outcome.verified) := by
  rcases outcome with ⟨⟨request, sig⟩, log, verified⟩
  apply Bool.eq_iff_iff.mpr
  simp [Wins, ofTotal, total_fresh_iff, and_comm]

/-- For an ordinary scheme `alg` and every SUF-CMA adversary, the win bit of the experiment of
`ofTotal alg` is the SUF-CMA experiment `SignatureAlg.strongUnforgeableExperiment adv`. -/
theorem ofTotal_winningProgram (alg : SignatureAlg (OracleComp spec) Request PK SK Sig)
    (adv : StrongUnforgeableAdversary alg) :
    (ofTotal alg).winningProgram adv.main = strongUnforgeableExperiment adv := by
  simp only [winningProgram, experiment, map_bind, map_pure, ofTotal_decide_Wins,
    ofTotal_runWithSigningOracle, strongUnforgeableExperiment]
  rfl

end experiment

end SigningView
end SignatureAlg
