/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Interval.Scheme
public import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability

/-!
# The signing interaction of the interval scheme at given key material

`viewFromKeys` runs the adversary against the signing oracle of the key pair determined by a
public seed, chain starts and fillers. `view` samples the chain starts and keeps the seed and the
fillers as arguments, which is the form a reduction uses when the fillers come from a game.
`interactionWithSecretKey_eq_viewFromKeys` expands the unforgeability interaction with its secret
key into the key samples and `viewFromKeys`, and
`map_interactionWithSecretKey_evalDistEq_view` rewrites an observation of the unforgeability
interaction and its secret key, when it reads only the seed and the fillers of the key, as an
observation of `view` at a sampled seed and sampled fillers.
-/

public section

namespace GXMSS.Interval

open GXMSS.IntervalMerkle SyncSignatureAlg OracleComp

variable {PP T X H M R : Type} {h w v : ℕ} [SampleableType H] [SampleableType R] [DecidableEq H]
  (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
  (K : ℕ) (I : NonemptyInterval (Fin (2 ^ h)))
  (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
    (GXMSS.Signature R H h v))

/-- The adversary's interaction with the signing oracle of the key pair `keys P I pp starts
fillers`, from the empty history. -/
@[expose] noncomputable def viewFromKeys (pp : PP) (starts : Fin (2 ^ h) → Fin v → H)
    (fillers : Fillers I H) :
    ProbComp (ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) :=
  (intervalScheme P enc K I).interactionWithKeys A (intervalKeys P I pp starts fillers).1
    (intervalKeys P I pp starts fillers).2

/-- The adversary's interaction at a given public seed and given fillers, with freshly sampled
chain starts. -/
@[expose] noncomputable def view (pp : PP) (fillers : Fillers I H) :
    ProbComp (ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v)) := do
  let starts ← GXMSS.sampleStarts H h v
  viewFromKeys P enc K I A pp starts fillers

/-- The unforgeability interaction with its secret key samples a seed, chain starts and fillers,
and runs `viewFromKeys` on them. -/
theorem interactionWithSecretKey_eq_viewFromKeys :
    (intervalScheme P enc K I).interactionWithSecretKey A = (do
      let pp ← P.thf.seedGen
      let starts ← GXMSS.sampleStarts H h v
      let fillers ← sampleFillers I H
      let out ← viewFromKeys P enc K I A pp starts fillers
      pure ((intervalKeys P I pp starts fillers).2, out)) := by
  simp [interactionWithSecretKey, intervalScheme, intervalKeygen, viewFromKeys, monad_norm]

/-- An observation of the secret key and the result of the unforgeability interaction that reads
only the seed and the fillers of the key has the distribution of the same observation of `view` at
a sampled seed and sampled fillers. -/
theorem map_interactionWithSecretKey_evalDistEq_view {β : Type}
    (g : PP → Fillers I H → ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
      (GXMSS.Signature R H h v) → β) :
    (fun p => g p.1.complete.seed p.1.fillers p.2) <$>
        (intervalScheme P enc K I).interactionWithSecretKey A =ᵈ (do
      let pp ← P.thf.seedGen
      let fillers ← sampleFillers I H
      let out ← view P enc K I A pp fillers
      pure (g pp fillers out)) := by
  have h : (fun p => g p.1.complete.seed p.1.fillers p.2) <$>
      (intervalScheme P enc K I).interactionWithSecretKey A = (do
        let pp ← P.thf.seedGen
        let starts ← GXMSS.sampleStarts H h v
        let fillers ← sampleFillers I H
        let out ← viewFromKeys P enc K I A pp starts fillers
        pure (g pp fillers out)) := by
    simp [interactionWithSecretKey_eq_viewFromKeys, intervalKeys, monad_norm]
  rw [h]
  refine EvalDistEq.bind_right _ fun pp => ?_
  simp only [view, bind_assoc]
  exact EvalDistEq.bind_bind_swap _ _ _

end GXMSS.Interval
