/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import Mathlib.Data.Fin.Basic

/-!
# Inputs of the keyed function in PRF-derived generalized XMSS

`Query` is the input type of one keyed function from which a PRF-derived key takes all of its
secret material: the public parameter, the chain starts, and the randomizers of the signing
retries. An `Evaluator` is such a function with a single response type, and an `Interpretation`
reads a response as a public parameter, a chain start or a randomizer.

DKKW25 (ePrint 2025/055, Remark 7) says only that the secret key of Construction 3 can be
generated with a PRF. Deriving the public parameter and the signing randomizers from the same key,
and making the public parameter part of the start and retry inputs, are choices of this
formalization. The leanSig implementation (`leanEthereum/leanSig`,
`src/signature/generalized_xmss.rs`) samples the parameter independently and applies its PRF to
`(epoch, chain)` and to `(epoch, message, attempt)`.
-/

public section
namespace GXMSS.PRFDerived
variable {Key PP H M R Response : Type} {h v : ℕ}

/-- The inputs of the keyed function: one for the public parameter, one per chain start, and one
per signing attempt. -/
inductive Query (PP M : Type) (h v : ℕ) where
  /-- The public parameter from the distinguished query. -/
  | publicSeed
  /-- A chain start indexed by the derived parameter, epoch, and chain label. -/
  | start (pp : PP) (epoch : Fin (2 ^ h)) (chain : Fin v)
  /-- A retry randomizer indexed by the parameter, epoch, message, and zero-based attempt. -/
  | retry (pp : PP) (epoch : Fin (2 ^ h)) (message : M) (attempt : ℕ)
  deriving DecidableEq

/-- A keyed function on `Query` with one response type. -/
abbrev Evaluator (Key PP M Response : Type) (h v : ℕ) :=
  Key → Query PP M h v → Response

/-- How a response is read at each of the three kinds of query. -/
structure Interpretation (PP H R Response : Type) where
  /-- Interpret the distinguished public-parameter response. -/
  publicParameter : Response → PP
  /-- Interpret a parameter-indexed chain-start response. -/
  chainStart : Response → H
  /-- Interpret a parameter-indexed retry response. -/
  retryRandomizer : Response → R

/-- The public parameter derived from the key. -/
@[expose] def publicSeed (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response) (key : Key) : PP :=
  interpretation.publicParameter (evaluate key .publicSeed)

/-- The chain starts derived from the key, at public parameter `pp`. -/
@[expose] def starts (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response) (key : Key) (pp : PP) :
    Fin (2 ^ h) → Fin v → H :=
  fun epoch chain => interpretation.chainStart (evaluate key (.start pp epoch chain))

end GXMSS.PRFDerived
