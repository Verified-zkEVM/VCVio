/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.Sampling
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerAlias
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerAlias
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.OpenExperiment
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# Stock sampling and signing for the joint SHAKE comparison

The full experiment can sample the public seed, suffix tape, base table and padding
before the graph cells and slice key. Until a signing randomizer equals that key,
the stock signer and the baseline signer induce the same stopped instrument.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)
open QuantumGame RandomizerGate

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-- Seeds, raw suffix answers, programmed base table and canonical graph labels. -/
abbrev FullPatchSample (D : Finset Bytes) :=
  (Digest × Digest) × (suffixDomain D → HashOutput) ×
    (closeRandomizerDomain D → HashOutput) × (Cells × Padding)

/-- Sample independent background data first, then sample the graph cells and slice key
jointly. The entire 30-byte tape word is installed at each encoded suffix. -/
noncomputable def jointPatchedDraw (D : Finset Bytes) : ProbComp (FullPatchSample D) := do
  let seed ← $ᵗ Digest
  let tape ← $ᵗ (suffixDomain D → HashOutput)
  let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
  let padding ← $ᵗ Padding
  let ck ← $ᵗ (Cells × Digest)
  pure ((ck.2, seed), tape, replaceTableSlice (suffixEmbedding D ck.2 seed) tape table,
    (ck.1, padding))

/-- The joint sampler has the stock law even when the observer also sees the entire
suffix slice, both seeds and all graph labels. -/
theorem jointPatchedDraw_eq_stock (D : Finset Bytes) :
    jointPatchedDraw D =ᵈ (do
      let seeds ← $ᵗ (Digest × Digest)
      let p ← $ᵗ ((closeRandomizerDomain D → HashOutput) × (Cells × Padding))
      pure (seeds, p.1 ∘ suffixEmbedding D seeds.1 seeds.2, p)) := by
  classical
  let finish (seed key : Digest) (tape : suffixDomain D → HashOutput)
      (table : closeRandomizerDomain D → HashOutput) (cells : Cells) (padding : Padding) :
      ProbComp (FullPatchSample D) :=
    pure ((key, seed), tape, replaceTableSlice (suffixEmbedding D key seed) tape table,
      cells, padding)
  let bg := do
    let tape ← $ᵗ (suffixDomain D → HashOutput)
    let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
    let padding ← $ᵗ Padding
    let cells ← $ᵗ Cells
    pure (tape, table, cells, padding)
  let withKey (key seed : Digest) : ProbComp (FullPatchSample D) := do
    let tape ← $ᵗ (suffixDomain D → HashOutput)
    let table ← $ᵗ (closeRandomizerDomain D → HashOutput)
    let p ← $ᵗ (Cells × Padding)
    finish seed key tape table p.1 p.2
  have reorder (seed key : Digest) :
      (do let p ← bg; finish seed key p.1 p.2.1 p.2.2.1 p.2.2.2) =ᵈ withKey key seed := by
    simp only [bg, withKey, SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
    apply EvalDistEq.bind_right
    intro tape
    apply EvalDistEq.bind_right
    intro table
    exact EvalDistEq.bind_bind_swap _ _ _
  have move (seed : Digest) :
      (do let p ← bg; let key ← $ᵗ Digest; finish seed key p.1 p.2.1 p.2.2.1 p.2.2.2) =ᵈ
        (do let key ← $ᵗ Digest; withKey key seed) :=
    (EvalDistEq.bind_bind_swap (bg) ($ᵗ Digest) _).trans
      (EvalDistEq.bind_right _ (fun key => reorder seed key))
  have moveSeed := (EvalDistEq.bind_right ($ᵗ Digest : ProbComp Digest) move).trans
    (EvalDistEq.bind_bind_swap ($ᵗ Digest) ($ᵗ Digest) (fun seed key => withKey key seed))
  refine EvalDistEq.trans ?_ (moveSeed.trans ?_)
  · simp only [jointPatchedDraw, bg, finish, SampleableType.uniformSample_prod_eq_bind,
      bind_assoc, pure_bind]
    exact EvalDistEq.refl _
  · rw [SampleableType.uniformSample_prod_eq_bind Digest Digest]
    simp only [bind_assoc, pure_bind]
    apply EvalDistEq.bind_right
    intro key
    apply EvalDistEq.bind_right
    intro seed
    let observe (tape : suffixDomain D → HashOutput)
        (table : closeRandomizerDomain D → HashOutput) : ProbComp (FullPatchSample D) := do
      let labels ← $ᵗ (Cells × Padding)
      pure ((key, seed), tape, table, labels)
    let : MeasurableSpace (FullPatchSample D) := ⊤
    have eqm := EvalDistEq.of_evalDist_eq (evalDist_replaceSuffixSlice D key seed observe)
    simpa only [withKey, finish, observe, SampleableType.uniformSample_prod_eq_bind,
      bind_assoc, pure_bind, Function.comp_def] using eqm

/-- Averaging an arbitrary canonical payoff, including a setup-filtered payoff,
over the joint sampler preserves its mean. -/
theorem meanCanonicalMass_eq_jointPatched (D : Finset Bytes)
    (pay : Setup → (Bytes → HashOutput) → ℝ≥0∞) :
    let : MeasurableSpace (FullPatchSample D) := ⊤
    meanCanonicalMass (closeRandomizerDomain D) pay =
      ∫⁻ p, pay ⟨p.1.1, p.1.2, p.2.2.2⟩
      (extendHashTable (closeRandomizerDomain D) p.2.2.1) ∂𝒟[jointPatchedDraw D] := by
  classical
  let : MeasurableSpace (Digest × Digest) := ⊤
  let : MeasurableSpace ((closeRandomizerDomain D → HashOutput) × (Cells × Padding)) := ⊤
  intro
  rw [(jointPatchedDraw_eq_stock D).evalDist_eq, meanCanonicalMass,
    lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  refine lintegral_congr fun seeds => ?_
  rw [lintegral_evalDist_bind_of_discrete _ _ .of_discrete]
  simp

/-- Stock strong-forgery advantage is exactly the full-verifier winning mass under the
joint sampler. This equality includes every setup and needs no query budget. -/
theorem advantage_eq_jointPatchedFullWireWinMass {B : ℕ} {E : QReg}
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (hc : canonicalDomain ⊆ D) (ha : analysisDomain FIPS205.scheme a ⊆ D) :
    let : MeasurableSpace (FullPatchSample D) := ⊤
    advantage a = ∫⁻ p, fullWireWinMass a ⟨p.1.1, p.1.2, p.2.2.2⟩
      (extendHashTable (closeRandomizerDomain D) p.2.2.1) ∂𝒟[jointPatchedDraw D] :=
  (advantage_eq_mean_fullWireWinMass_of_subset a _ (hc.trans (subset_closeRandomizerDomain D))
    (ha.trans (subset_closeRandomizerDomain D))).trans
      (meanCanonicalMass_eq_jointPatched D (fullWireWinMass a))

/-- When the PRF and public seeds differ, the stock memo of the full patched table reads the
suffix tape, including its common fallback outside the finite domain. -/
theorem stockMemo_fullPatch (D : Finset Bytes) (setup : Setup)
    (different : setup.prf ≠ setup.publicSeed)
    (tape : suffixDomain D → HashOutput) (table : closeRandomizerDomain D → HashOutput) :
    stockMemo setup (extendHashTable (closeRandomizerDomain D)
      (replaceTableSlice (suffixEmbedding D setup.prf setup.publicSeed) tape table)) =
      Hashing.truncate ∘ extendHashTable (suffixDomain D) tape := by
  rw [stockMemo_eq_baseMemo setup _ different]
  funext frame
  exact congrArg Hashing.truncate
    (extendTable_replaceSuffixSlice_randomizerInput D setup.prf setup.publicSeed tape table frame)

/-- The full stock instrument stopped before its first signing alias uses the same
signing replies as the baseline open run. Direct queries still use the full patched
oracle. Equality preserves the signing ledger and every unnormalized output state. -/
theorem fullTerminal_stopBeforeSigningAlias_eq {X : Type} [Fintype X] [DecidableEq X]
    {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (address : X → Bytes) (D : Finset Bytes) (setup : Setup) (good : setup.Good)
    (tape : suffixDomain D → HashOutput) (table : closeRandomizerDomain D → HashOutput)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) :
    let base := extendHashTable (closeRandomizerDomain D) table
    let patch := extendHashTable (closeRandomizerDomain D)
      (replaceTableSlice (suffixEmbedding D setup.prf setup.publicSeed) tape table)
    let memo := Hashing.truncate ∘ extendHashTable (suffixDomain D) tape
    let publicSetup := { setup with prf := setup.publicSeed }
    let keep := fun {U : QReg} (o : L.Op U) (_ : L.Outcome o) (h : List HashOutput) => h
    let cut := x.stopBeforeQuery keep (referenceLedger X)
      (fun i _ => signingAlias memo setup.prf i) served
    fullTerminal address patch (stockMemo setup patch) setup I cut served =
      QuantumComp.runWithHistory (QReg.of Unit) keep (referenceLedger X)
        (fun o _ => (I o).frame Unit)
        (fun i E e h => (tableRuntime address (full publicSetup patch)
          (signingResult memo publicSetup (reference publicSetup h base))).queryStep i E e)
        cut served := by
  intro base patch memo publicSetup keep cut
  have hm : stockMemo setup patch = memo := stockMemo_fullPatch D setup good.1 tape table
  rw [hm, fullTerminal, QuantumRuntime.runWithRuntimeHistory_eq]
  apply QuantumComp.runWithHistory_stopBeforeQuery_eq_of_agree
  intro A i E e h hn
  cases i with
  | inl _ => rfl
  | inr request =>
    have safe (f : Bytes) (hf : request.frame = some f) : memo f ≠ setup.prf := by
      simpa [signingAlias, hf] using hn
    have sign := referenceSigningResult_eq_of_no_prf_alias setup h patch base memo request
      (fun _ out => extendTable_replaceSuffixSlice_of_not_format D _ _ tape table out) safe
    unfold signingResult at sign
    rw [drawSigningDigest_reference_eq_full setup good h patch] at sign
    have step :
        (fullRuntime address patch memo setup).step (.inr request) =
          (tableRuntime address (full publicSetup patch)
            (signingResult memo publicSetup (reference publicSetup h base))).step (.inr request) :=
      congrArg SubInstrument.pure sign
    unfold QuantumRuntime.queryStep
    rw [step]

/-- For a forgery whose parsed randomizer avoids the slice key, removing the suffix
patch preserves the full stock verifier decision and the strong freshness predicate. -/
theorem mem_fullAcceptanceEvent_iff_of_no_prf_alias {Z : QReg → Type}
    (D : Finset Bytes) (setup : Setup) (different : setup.prf ≠ setup.publicSeed)
    (tape : suffixDomain D → HashOutput) (table : closeRandomizerDomain D → HashOutput)
    (forge : (Σ u, Z u) → Game.Forgery) (fresh : (Σ u, Z u) → Prop)
    (b : List HashOutput × (Σ u, Z u))
    (safe : ∀ parsed, Signature.fromBytes? (forge b.2).signature = some parsed →
      parsed.randomizer ≠ setup.prf) :
    let base := extendHashTable (closeRandomizerDomain D) table
    let patch := extendHashTable (closeRandomizerDomain D)
      (replaceTableSlice (suffixEmbedding D setup.prf setup.publicSeed) tape table)
    b ∈ wireAcceptanceEvent forge setup fresh (fun _ => full setup patch) ↔
      b ∈ wireAcceptanceEvent forge setup fresh (fun _ => full setup base) := by
  intro base patch
  have h := HiddenVerifier.wire_verify_eq_of_no_prf_alias
    (QueryCache.ofFn fun raw => some (full setup patch raw))
    (QueryCache.ofFn fun raw => some (full setup base raw)) setup.pk
    (forge b.2).message (forge b.2).signature setup.prf setup.publicSeed different safe
    (fun input out => by
      change full setup patch input = full setup base input
      exact congrArg (setup.warm input).getD
        (extendTable_replaceSuffixSlice_of_not_format D _ _ tape table out))
  simp only [wireAcceptanceEvent, Set.mem_ofPred_eq, h]

end SLHDSA.SHAKE128s.CanonicalOverlay
