/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import Mathlib.Data.Fin.Basic

/-!
# Inputs of the keyed function in PRF-derived generalized XMSS

`Query` is the input type of one keyed function from which a PRF-derived key takes its secret
material: the chain starts and the randomizers of the signing retries. An `Evaluator` is such a
function with a single response type, and an `Interpretation` reads a response as a chain start or
a randomizer.

The public parameter is sampled independently of the key, as in DKKW25 (ePrint 2025/055,
Construction 3) and in the leanSig implementation (`leanEthereum/leanSig`,
`src/signature/generalized_xmss.rs`). DKKW25 (Remark 7) says that the secret key can be generated
with a PRF. As in leanSig, which applies its PRF to `(epoch, chain)` and to
`(epoch, message, attempt)`, the signing randomizers are derived from the same key; DKKW25 samples
them when signing.
-/

public section
namespace GXMSS.PRFDerived
variable {Key H M R Response : Type} {h v : ℕ}

/-- The inputs of the keyed function: one per chain start and one per signing attempt. -/
inductive Query (M : Type) (h v : ℕ) where
  /-- A chain start indexed by epoch and chain label. -/
  | start (epoch : Fin (2 ^ h)) (chain : Fin v)
  /-- A retry randomizer indexed by epoch, message, and zero-based attempt. -/
  | retry (epoch : Fin (2 ^ h)) (message : M) (attempt : ℕ)
  deriving DecidableEq

/-- A keyed function on `Query` with one response type. -/
abbrev Evaluator (Key M Response : Type) (h v : ℕ) :=
  Key → Query M h v → Response

/-- How a response is read at each of the two kinds of query. -/
structure Interpretation (H R Response : Type) where
  /-- Interpret a chain-start response. -/
  chainStart : Response → H
  /-- Interpret a retry response. -/
  retryRandomizer : Response → R

/-- The chain starts derived from the key. -/
@[expose] def starts (evaluate : Evaluator Key M Response h v)
    (interpretation : Interpretation H R Response) (key : Key) :
    Fin (2 ^ h) → Fin v → H :=
  fun epoch chain => interpretation.chainStart (evaluate key (.start epoch chain))

end GXMSS.PRFDerived
