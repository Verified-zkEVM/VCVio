/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.OneTime
public import VCVio.OracleComp.QueryTracking.ResourceProfile

/-!
# Asymmetric Encryption Schemes: One-Time IND-CPA Adversary Interface

This file reifies the two procedures of a one-time IND-CPA adversary, `chooseMessages` and
`distinguish`, as an oracle interface. A reduction can then be written once as open code over
that interface, independently of any particular adversary implementation, and its use of the
adversary can be counted before the calls are instantiated by a concrete adversary.

## Main definitions

* `AsymmEncAlg.oneTimeINDCPASpec`: the oracle specification with two request constructors, one
  for each adversary procedure. Each request includes the arguments to that procedure.
* `AsymmEncAlg.OneTimeINDCPACapability`: the two procedures as capability names, with
  `AsymmEncAlg.OneTimeINDCPACapability.profileCost` charging each interface operation.
* `AsymmEncAlg.oneTimeINDCPAImpl`: the interface answered by a concrete
  `AsymmEncAlg.IND_CPA_OneTime_Adversary`.
-/

public section

open OracleSpec OracleComp

namespace AsymmEncAlg

/-- Interface operations exposed by a one-time IND-CPA adversary. -/
inductive OneTimeINDCPAOp (PK State C : Type)
  | chooseMessages (pk : PK)
  | distinguish (state : State) (c : C)

/-- Oracle interface obtained by reifying the two phases of a one-time IND-CPA adversary. -/
@[expose] def oneTimeINDCPASpec (M PK State C : Type) : OracleSpec (OneTimeINDCPAOp PK State C)
  | .chooseMessages _ => M × M × State
  | .distinguish _ _ => Bool

/-- Coarse capability names used in the structured resource profile of a reduction. -/
inductive OneTimeINDCPACapability
  | chooseMessages
  | distinguish
  deriving DecidableEq

namespace OneTimeINDCPACapability

/-- Structured resource charge assigned to each adversary-interface operation. -/
@[expose] noncomputable def profileCost {ω : Type*} [Zero ω] {PK State C : Type} :
    OneTimeINDCPAOp PK State C → ResourceProfile ω OneTimeINDCPACapability
  | .chooseMessages _ => ResourceProfile.single chooseMessages
  | .distinguish _ _ => ResourceProfile.single distinguish

end OneTimeINDCPACapability

/-- Implementation of the reified one-time IND-CPA interface using a concrete adversary. -/
@[expose, simps]
def oneTimeINDCPAImpl {m : Type → Type*} [Monad m] {M PK SK C : Type}
    {encAlg : AsymmEncAlg m M PK SK C}
    (adv : IND_CPA_OneTime_Adversary encAlg) :
    QueryImpl (oneTimeINDCPASpec M PK adv.State C) m where
  toFun
  | .chooseMessages pk => adv.chooseMessages pk
  | .distinguish st c => adv.distinguish st c

end AsymmEncAlg
