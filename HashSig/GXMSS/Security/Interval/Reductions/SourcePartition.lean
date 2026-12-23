/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.FillerGames
import HashSig.GXMSS.Interval.Completeness
import VCVio.EvalDist.ProbabilityBounds

/-!
# The four sources of a strong forgery against the interval scheme

A strongly valid forgery against the interval scheme falls into exactly one of four cases, read
off the forgery and the secret key:

* `activeMatchingEvent`: at an active epoch, it recovers the endpoint vector and the
  authentication path of the key;
* `merkleObstructionEvent`: at an active epoch its endpoint vector or path differs from the
  key's, or at an inactive epoch its digest at the frontier node differs from the filler;
* `openingEvent` for the endpoint-vector family: it opens the filler of a frontier leaf;
* `openingEvent` for the child-pair family: it opens the filler of a frontier node above the
  leaves.

`strongUnforgeableAdvantage_eq_source_partition` writes the strong unforgeability advantage as the
sum of the four probabilities over one run of the interaction, and
`strongUnforgeableAdvantage_le_source_advantages` bounds the two filler cases by the
undetectability and preimage advantages of `udAdversary` and `preAdversary`.
-/

public section

namespace GXMSS.Interval.Unforgeability

open GXMSS.IntervalMerkle GXMSS.Interval.MerkleWitnesses GXMSS.Interval GXMSS.Interval.Filler
open SyncSignatureAlg OracleSpec OracleComp TweakableHash

variable {PP T X H M R : Type} {h w v : ℕ}
  [SampleableType H] [SampleableType R] [DecidableEq H] [DecidableEq M]
  [DecidableEq (GXMSS.Signature R H h v)]
  (P : HashInstance PP T X H h w v) (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
  (K : ℕ) (I : Interval h)

/-- A strongly valid forgery at an active epoch that recovers the endpoint vector of the key and
carries the key's authentication path. -/
@[expose] def activeMatchingEvent (sk : IntervalSecretKey PP H h v I)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    Bool :=
  let (_, (e, msg, sig), _) := out
  strongValid (intervalScheme P enc K I) out &&
    match enc.encode sk.complete.seed msg sig.randomizer e with
    | none => false
    | some word =>
      decide (Epoch.IsActive I e ∧
        (sk.complete.endpoints e,
          authPath P I sk.complete.seed sk.complete.endpoints sk.fillers e) =
        (fun i => P.chain sk.complete.seed e i (word i) (2 ^ w - 1 - (word i).val) (sig.ots i),
          sig.path))

/-- A strongly valid forgery whose opening departs from the key's tree: at an active epoch its
endpoint vector or its path differs from the key's, and at an inactive epoch its digest at the
frontier node differs from the filler. -/
@[expose] noncomputable def merkleObstructionEvent (sk : IntervalSecretKey PP H h v I)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v)) :
    Bool :=
  let (_, (e, msg, sig), _) := out
  strongValid (intervalScheme P enc K I) out &&
    match enc.encode sk.complete.seed msg sig.randomizer e with
    | none => false
    | some word =>
      let ys := fun i =>
        P.chain sk.complete.seed e i (word i) (2 ^ w - 1 - (word i).val) (sig.ots i)
      if he : Epoch.IsActive I e then
        decide ((sk.complete.endpoints e,
          authPath P I sk.complete.seed sk.complete.endpoints sk.fillers e) ≠ (ys, sig.path))
      else decide (openingFrontierDigest P I sk.complete.seed e ys sig.path ≠
        sk.fillers (frontierOf I e he))

/-- For a key with the seed of the result's public key, a forgery is strongly valid exactly
when one of the four events holds, and no two of them hold together. -/
theorem strongValid_eq_source_partition (sk : IntervalSecretKey PP H h v I)
    (out : ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
    (hseed : out.1.seed = sk.complete.seed) :
    let a := activeMatchingEvent P enc K I sk out
    let m := merkleObstructionEvent P enc K I sk out
    let fv := openingEvent P enc K I .endpointVector sk.complete.seed sk.fillers out
    let fp := openingEvent P enc K I .childPair sk.complete.seed sk.fillers out
    strongValid (intervalScheme P enc K I) out = (a || m || fv || fp) ∧
      (a && m) = false ∧ (a && fv) = false ∧ (a && fp) = false ∧
      (m && fv) = false ∧ (m && fp) = false ∧ (fv && fp) = false := by
  obtain ⟨pk, ⟨e, msg, sig⟩, history⟩ := out
  dsimp only at hseed ⊢
  by_cases hv : strongValid (intervalScheme P enc K I) (pk, (e, msg, sig), history) = true
  · cases hw : enc.encode sk.complete.seed msg sig.randomizer e with
    | none =>
      have hn : strongValid (intervalScheme P enc K I) (pk, (e, msg, sig), history) = false := by
        simp [strongValid, intervalScheme, GXMSS.verify, hseed, hw]
      simp_all
    | some word =>
      by_cases he : Epoch.IsActive I e
      · simp [activeMatchingEvent, merkleObstructionEvent, openingEvent, extractFillerOpening,
          hv, hw, he]
        tauto
      · by_cases hd : openingFrontierDigest P I sk.complete.seed e
            (fun i => P.chain sk.complete.seed e i (word i) (2 ^ w - 1 - (word i).val)
              (sig.ots i)) sig.path = sk.fillers (frontierOf I e he)
        · by_cases hz : frontierLevel I e = 0
          · simp [activeMatchingEvent, merkleObstructionEvent, openingEvent,
              extractFillerOpening, openingFrontierPreimage, familyOpening, HasFamily,
              frontierOf, hv, hw, he, hd, hz]
          · simp [activeMatchingEvent, merkleObstructionEvent, openingEvent,
              extractFillerOpening, openingFrontierPreimage, familyOpening, HasFamily,
              frontierOf, hv, hw, he, hd, hz, Nat.pos_of_ne_zero hz]
        · simp [activeMatchingEvent, merkleObstructionEvent, openingEvent,
            extractFillerOpening, openingFrontierPreimage, hv, hw, he, hd]
  · have hf : strongValid (intervalScheme P enc K I) (pk, (e, msg, sig), history) = false :=
      Bool.eq_false_iff.mpr hv
    simp [activeMatchingEvent, merkleObstructionEvent, openingEvent, extractFillerOpening, hf]

variable (A : UnforgeableAdversary unifSpec (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M
  (GXMSS.Signature R H h v))

/-- The strong unforgeability advantage against the interval scheme is the sum of the
probabilities of the four events, over one run of the interaction with its secret key. -/
theorem strongUnforgeableAdvantage_eq_source_partition :
    strongUnforgeableAdvantage (intervalScheme P enc K I) ProbCompRuntime.probComp A =
      Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
          activeMatchingEvent P enc K I p.1 p.2 = true] +
        Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
          merkleObstructionEvent P enc K I p.1 p.2 = true] +
        Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
          openingEvent P enc K I .endpointVector p.1.complete.seed p.1.fillers p.2 = true] +
        Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
          openingEvent P enc K I .childPair p.1.complete.seed p.1.fillers p.2 = true] := by
  have hpart (p : IntervalSecretKey PP H h v I ×
      ExperimentResult (GXMSS.PublicKey PP H) (Fin (2 ^ h)) M (GXMSS.Signature R H h v))
      (hp : p ∈ support ((intervalScheme P enc K I).interactionWithSecretKey A)) :=
    strongValid_eq_source_partition P enc K I p.1 p.2
      (intervalConsistent_of_mem_support_intervalKeygen P I _
        ((intervalScheme P enc K I).mem_support_keygen_of_mem_support_interactionWithSecretKey
          A hp)).1
  have hsum := prEvent_eq_sum_of_support (Finset.univ : Finset (Fin 4))
    ((intervalScheme P enc K I).interactionWithSecretKey A)
    (fun p => strongValid (intervalScheme P enc K I) p.2 = true)
    (fun i p => ![activeMatchingEvent P enc K I p.1 p.2,
      merkleObstructionEvent P enc K I p.1 p.2,
      openingEvent P enc K I .endpointVector p.1.complete.seed p.1.fillers p.2,
      openingEvent P enc K I .childPair p.1.complete.seed p.1.fillers p.2] i = true)
    (fun p hp => by
      have h := hpart p hp
      simp only [Finset.mem_univ, true_and, Fin.exists_fin_succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at h ⊢
      rw [h.1]
      simp [or_assoc])
    (fun p hp i _ j _ hi hj => by
      have h := hpart p hp
      fin_cases i <;> fin_cases j <;> simp_all)
  rw [strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist, strongUnforgeableExperiment,
    ← snd_map_interactionWithSecretKey, Functor.map_map, ← prEvent_eq_evalDist_singleton,
    prEvent_map]
  simpa [Fin.sum_univ_four, add_assoc] using hsum

/-- The strong unforgeability advantage against the interval scheme is at most the probabilities
of the two cases at the key's tree, plus, for each family of frontier nodes, the undetectability
advantage of `udAdversary` and the preimage advantage of `preAdversary`. -/
theorem strongUnforgeableAdvantage_le_source_advantages [DecidableEq T] :
    strongUnforgeableAdvantage (intervalScheme P enc K I) ProbCompRuntime.probComp A ≤
      Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
          activeMatchingEvent P enc K I p.1 p.2 = true] +
        Pr{let p ← (intervalScheme P enc K I).interactionWithSecretKey A}[
          merkleObstructionEvent P enc K I p.1 p.2 = true] +
        (SM_DT_UD_Advantage (udAdversary P enc K I A .endpointVector) +
          SM_DT_PRE_Advantage (preAdversary P enc K I A .endpointVector)) +
        (SM_DT_UD_Advantage (udAdversary P enc K I A .childPair) +
          SM_DT_PRE_Advantage (preAdversary P enc K I A .childPair)) := by
  rw [strongUnforgeableAdvantage_eq_source_partition]
  gcongr
  · exact prEvent_openingEvent_le_advantages P enc K I A .endpointVector
  · exact prEvent_openingEvent_le_advantages P enc K I A .childPair

end GXMSS.Interval.Unforgeability
