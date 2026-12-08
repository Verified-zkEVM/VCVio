/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointStock
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.StockPort
public import VCVio.Quantum.Oracle.Compressed.HistoryReadout
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.WireObservation
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Hybrid
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay
import all HashSig.SLHDSA.SHAKE128s.Quantum.Memo.RandomizerAlias

/-!
# The stock bridge: signing congruence, the stock effect and the stopped stock run

The stock game of a good setup `⟨key, seed, (c, pad)⟩` answers direct queries from the full
canonical table of a patched raw table and signs over the same full table with its stock memo.
Stopped before its first signing alias of `key`, the same run signs with the reference oracle of
the public setup `⟨seed, seed, (c, pad)⟩` over the unpatched table. This file collects the pieces
that connect the canonical stock game to the compressed-oracle stock run of `stockPort` with the
framed stock overlay.

* **Signing congruence.** A signing request whose framed message does not memoize to `key`
  (`signingAlias memo key (.inr request) = false`) reads the same digest from any two base tables
  that agree off the `PRF_msg` slice of `key` and the public seed
  (`signingResult_reference_eq_of_signingAlias_eq_false`). In particular signing over a raw table
  and over its framed patch agree there (`signingResult_reference_framedPatch_eq`). Signing reads
  the memo only at framed messages, whose leading byte is zero
  (`signingResult_eq_of_frame_memo_eq`, `signingAlias_eq_of_frame_memo_eq`).
* **The stopped stock run.** The full canonical win mass of the stock game is at most the
  acceptance mass, at the stock table, of the public-setup run stopped before the first signing
  alias of the key (`fullWireWinMass_le_stopBeforeSigningAlias`).
* **The stock effect.** On the compressed database, the stock effect of a leaf is the identity on
  stopped leaves and the readout (`readoutKraus`) of the stock acceptance predicate on live
  leaves (`stockEffect`); it is a contraction (`stockEffect_contract`). A stock acceptance needs a
  total database, and the raw table of a database reads a blank cell as zero (`databaseBase`).
* **The stock run against the compressed oracle.** Run with the stock steps of the framed stock
  overlay from the empty database, the stock effect mass is the uniform average, over base tables
  `H`, of the stopped acceptance mass of the table runtime whose direct table is the full canonical
  table of the framed patch of `H` (`stockEffectMass_eq_average`).
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame QuantumComp RandomizerGate ForsCoverage
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

/-! ## Signing congruence -/

section signing

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **Signing congruence at a non-alias request.** If the framed message of a signing request does
not memoize to `key`, then signing over two base tables that agree off the `PRF_msg` slice of `key`
and the public seed returns the same digest and reply. -/
theorem signingResult_reference_eq_of_signingAlias_eq_false (setup : Setup)
    (served : List HashOutput) (left right : Bytes → HashOutput) (memo : Bytes → Digest)
    (key : Digest) (request : Message)
    (agree : ∀ input,
      (¬ ∃ suffix, input = Hashing.randomizerInput key setup.publicSeed suffix) →
      left input = right input)
    (safe : signingAlias (X := X) memo key (.inr request) = false) :
    signingResult memo setup (reference setup served left) request =
      signingResult memo setup (reference setup served right) request := by
  have h := drawSigningDigest_eq_of_no_prf_alias
    (reference setup served left) (reference setup served right) key setup.publicSeed
    setup.pk memo request
    (fun input out => reference_eq_of_base_eq setup served left right input (agree input out))
    (fun frame hf he => by simp [signingAlias, hf, he] at safe)
  unfold signingResult
  rw [h]

/-- **Signing over a framed patch.** At a request that is not a signing alias of `key`, signing
over a raw table and over its framed patch at `key` agree. -/
theorem signingResult_reference_framedPatch_eq (setup : Setup) (served : List HashOutput)
    (tape base : Bytes → HashOutput) (memo : Bytes → Digest) (key : Digest) (request : Message)
    (safe : signingAlias (X := X) memo key (.inr request) = false) :
    signingResult memo setup
        (reference setup served (framedPatch tape key setup.publicSeed base)) request =
      signingResult memo setup (reference setup served base) request :=
  signingResult_reference_eq_of_signingAlias_eq_false setup served _ _ memo key request
    (fun _ out => framedPatch_of_not_randomizerInput tape key setup.publicSeed base out) safe

/-- Signing reads the memo only at framed messages, whose leading byte is zero. -/
theorem signingResult_eq_of_frame_memo_eq (setup : Setup) (table : Bytes → HashOutput)
    {memo memo' : Bytes → Digest} (same : ∀ frame, frame.head? = some 0 → memo frame = memo' frame)
    (request : Message) :
    signingResult memo setup table request = signingResult memo' setup table request := by
  unfold signingResult drawSigningDigest
  cases hf : request.frame with
  | none => rfl
  | some frame => simp only [Option.map_some, same frame (head?_eq_of_frame_eq_some hf)]

/-- The alias stop reads the memo only at framed messages, whose leading byte is zero. -/
theorem signingAlias_eq_of_frame_memo_eq {memo memo' : Bytes → Digest}
    (same : ∀ frame, frame.head? = some 0 → memo frame = memo' frame) (key : Digest)
    (i : (referenceSpec X).Port) :
    signingAlias memo key i = signingAlias memo' key i := by
  cases i with
  | inl _ => rfl
  | inr request =>
    simp only [signingAlias]
    cases hf : request.frame with
    | none => rfl
    | some frame => simp only [Option.map_some, same frame (head?_eq_of_frame_eq_some hf)]

end signing

/-! ## The stopped stock run -/

section stopped

variable {B : ℕ} {E : QReg}

/-- The leaves of the wire program of a stock game. -/
abbrev StockLeaf (B : ℕ) (E : QReg) :=
  QuantumComp₂.Leaf (QReg.of (Workspace B E)) (Game.Forgery × Game.SigningLog)

/-- **The full canonical win event.** The leaf's forgery is fresh against its signing log and
verifies against the full canonical table of `setup` over the raw table `base`. -/
noncomputable def fullWireEvent (setup : Setup) (base : Bytes → HashOutput) :
    Set (List HashOutput × (Σ u, StockLeaf B E u)) :=
  let e := QuantumComp₂.leafEquiv (QReg.of (Workspace B E)) (Game.Forgery × Game.SigningLog)
  wireAcceptanceEvent (fun leaf => (e.symm leaf).1) setup
    (fun leaf => Game.Fresh (e.symm leaf).2 (e.symm leaf).1) (fun _ => full setup base)

/-- Membership in the full canonical win event is the wire acceptance event of the full canonical
table, with the leaf's forgery and freshness. -/
theorem mem_fullWireEvent_iff (setup : Setup) (base : Bytes → HashOutput)
    (b : List HashOutput × (Σ u, StockLeaf B E u)) :
    b ∈ fullWireEvent setup base ↔
      b ∈ wireAcceptanceEvent
        (fun leaf => ((QuantumComp₂.leafEquiv (QReg.of (Workspace B E))
          (Game.Forgery × Game.SigningLog)).symm leaf).1) setup
        (fun leaf => Game.Fresh
          ((QuantumComp₂.leafEquiv (QReg.of (Workspace B E))
            (Game.Forgery × Game.SigningLog)).symm leaf).2
          ((QuantumComp₂.leafEquiv (QReg.of (Workspace B E))
            (Game.Forgery × Game.SigningLog)).symm leaf).1)
        (fun _ => full setup base) := by
  rw [fullWireEvent]

/-- The public setup of a setup: the PRF key replaced by the public seed. -/
@[expose] def Setup.toPublic (setup : Setup) : Setup := { setup with prf := setup.publicSeed }

/-- The public setup of `⟨key, seed, table⟩` is `⟨seed, seed, table⟩`. -/
@[simp] theorem Setup.toPublic_mk (key seed : Digest) (table : Cells × Padding) :
    (⟨key, seed, table⟩ : Setup).toPublic = ⟨seed, seed, table⟩ :=
  rfl

/-- The PRF key of the public setup is the public seed. -/
@[simp] theorem Setup.toPublic_prf (setup : Setup) : setup.toPublic.prf = setup.publicSeed :=
  rfl

/-- The public setup keeps the public seed. -/
@[simp] theorem Setup.toPublic_publicSeed (setup : Setup) :
    setup.toPublic.publicSeed = setup.publicSeed :=
  rfl

/-- The public setup keeps the cells and padding. -/
@[simp] theorem Setup.toPublic_table (setup : Setup) : setup.toPublic.table = setup.table :=
  rfl

/-- The public setup keeps the public key, which does not read the PRF key. -/
@[simp] theorem Setup.toPublic_pk (setup : Setup) : setup.toPublic.pk = setup.pk :=
  rfl

open Classical in
/-- **The stopped stock run.** For a good setup `⟨key, seed, cells⟩`, a signing tape and a table,
the full canonical win mass of the stock game (whose raw table carries the tape on the `PRF_msg`
slice of `key` and `seed` over the suffix domain) is at most the acceptance mass of the
public-setup run, stopped before the first signing request whose framed message memoizes to
`key`, in which direct queries read the full canonical table of the stock table and signing reads
the reference oracle over the unpatched table. A stopped leaf counts as accepted. -/
theorem fullWireWinMass_le_stopBeforeSigningAlias
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes) (setup : Setup)
    (good : setup.Good) (tape : suffixDomain D → HashOutput)
    (table : closeRandomizerDomain D → HashOutput) :
    let base := extendHashTable (closeRandomizerDomain D) table
    let patch := extendHashTable (closeRandomizerDomain D)
      (replaceTableSlice (suffixEmbedding D setup.prf setup.publicSeed) tape table)
    let memo := Hashing.truncate ∘ extendHashTable (suffixDomain D) tape
    fullWireWinMass a setup patch ≤
      historyEventMass (fun _ _ h => h) (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
        (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
        (fun i E e h => (tableRuntime QuantumGame.Address.bytes (full setup.toPublic patch)
          (signingResult memo setup.toPublic (reference setup.toPublic h base))).queryStep i E e)
        (acceptStopped fun b => decide (b ∈ fullWireEvent setup.toPublic patch))
        ((wireProgram (a.main (Bridge.pkMap setup.toPublic.pk)) []).stopBeforeQuery
          (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
          (fun i _ => signingAlias memo setup.prf i) [])
        [] (a.initial.prod (SubState.basis ())).matrix := by
  intro base patch memo
  let x := wireProgram (a.main (Bridge.pkMap setup.toPublic.pk)) []
  let initial := a.initial.prod (SubState.basis ())
  let R := tableRuntime (QuantumGame.Address.bytes (B := B)) (full setup patch)
    (signingResult (stockMemo setup patch) setup (full setup patch))
  let : MeasurableSpace (List HashOutput × (Σ u, StockLeaf B E u)) := ⊤
  have obs := historyEventMass_eq_outcomeMeasure (fun _ _ h => h)
    (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
    (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
    (fun i E e _ => R.queryStep i E e) (fullWireEvent setup patch) (by trivial) x [] initial
  have stopped := historyEventMass_le_stopBeforeQuery (fun _ _ h => h)
    (referenceLedger (QuantumGame.Address B)) (fun i _ => signingAlias memo setup.prf i)
    (QReg.of Unit) (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
    (fun i E e _ => R.queryStep i E e) (fun b => decide (b ∈ fullWireEvent setup patch)) x []
    initial.posSemidef
  unfold fullWireWinMass
  dsimp only
  simp only [fullTerminal]
  erw [QuantumRuntime.runWithRuntimeHistory_eq]
  refine obs.symm.le.trans (stopped.trans_eq ?_)
  simp only [historyEventMass_eq_branchWeight]
  have same := fullTerminal_stopBeforeSigningAlias_eq
    .instruments QuantumGame.Address.bytes D setup good tape table x []
  dsimp only at same
  simp only [fullTerminal] at same
  erw [QuantumRuntime.runWithRuntimeHistory_eq] at same
  exact congrArg (fun inst => DSubInstrument.branchWeight inst _ initial.matrix) same

end stopped

/-! ## The stock effect on the compressed database -/

section effect

variable {B : ℕ} {E : QReg} (D : Finset Bytes)

/-- **The raw table of a decompressed database.** A filled cell gives its answer, a blank cell the
zero answer, and an input outside the domain the stock default. On a total database this is the
raw table of its function (`databaseBase_ofFun`); the stock acceptance predicate is false on every
database with a blank cell, so the blank-cell answer never decides a stock acceptance. -/
@[expose] noncomputable def databaseBase (f : Database D DigestBits) : Bytes → HashOutput :=
  rawBase D f.lookup

/-- The raw table of a total database is the raw table of its function. -/
theorem databaseBase_ofFun (H : D → DigestBits) :
    databaseBase D (Database.ofFun H) = rawBase D H := by
  unfold databaseBase
  congr 1

/-- **Stock acceptance on a decompressed database.** The database is total and the leaf's forgery
is fresh and verifies against the full canonical table of `setup` over the framed patch, at `key`
and the public seed, of the raw table of the database. -/
def stockAccept (tape : Bytes → HashOutput) (setup : Setup) (key : Digest)
    (b : List HashOutput × (Σ u, StockLeaf B E u)) (f : Database D DigestBits) : Prop :=
  (∀ x, (f x).isSome) ∧
    b ∈ fullWireEvent setup (framedPatch tape key setup.publicSeed (databaseBase D f))

/-- Stock acceptance: the database is total and the leaf wins against the full canonical table of
the framed patch of its raw table. -/
theorem stockAccept_iff (tape : Bytes → HashOutput) (setup : Setup) (key : Digest)
    (b : List HashOutput × (Σ u, StockLeaf B E u)) (f : Database D DigestBits) :
    stockAccept D tape setup key b f ↔ (∀ x, (f x).isSome) ∧
      b ∈ fullWireEvent setup (framedPatch tape key setup.publicSeed (databaseBase D f)) := by
  rw [stockAccept]

/-- On a total database, stock acceptance is the full canonical win event over the framed patch of
the raw table of its function. -/
theorem stockAccept_ofFun (tape : Bytes → HashOutput) (setup : Setup) (key : Digest)
    (b : List HashOutput × (Σ u, StockLeaf B E u)) (H : D → DigestBits) :
    stockAccept D tape setup key b (Database.ofFun H) ↔
      b ∈ fullWireEvent setup (framedPatch tape key setup.publicSeed (rawBase D H)) := by
  simp [stockAccept, databaseBase_ofFun, Database.ofFun_apply]

open Classical in
/-- **The stock effect.** On a stopped leaf it is the identity; on a live leaf it reads the stock
acceptance predicate of the leaf from the decompressed database (`readoutKraus`), beside the leaf's
register. -/
noncomputable def stockEffect (tape : Bytes → HashOutput) (setup : Setup) (key : Digest) :
    ∀ b : List HashOutput × (Σ u, StockLeaf B E u ⊕ Unit),
      Matrix (b.2.1 × Database D DigestBits) (b.2.1 × Database D DigestBits) ℂ
  | (h, ⟨_, .inl w⟩) =>
    (1 : Matrix _ _ ℂ) ⊗ₖ readoutKraus (stockAccept D tape setup key (h, ⟨_, w⟩))
  | (_, ⟨_, .inr ()⟩) => 1

open Classical in
/-- On a live leaf, the stock effect reads the stock acceptance predicate of the leaf. -/
@[simp] theorem stockEffect_inl (tape : Bytes → HashOutput) (setup : Setup) (key : Digest)
    (h : List HashOutput) (U : QReg) (w : StockLeaf B E U) :
    stockEffect D tape setup key (h, ⟨U, .inl w⟩) =
      (1 : Matrix _ _ ℂ) ⊗ₖ readoutKraus (stockAccept D tape setup key (h, ⟨U, w⟩)) := by
  rw [stockEffect]

/-- On a stopped leaf, the stock effect is the identity. -/
@[simp] theorem stockEffect_inr (tape : Bytes → HashOutput) (setup : Setup) (key : Digest)
    (h : List HashOutput) (U : QReg) (u : Unit) :
    stockEffect (B := B) (E := E) D tape setup key (h, ⟨U, .inr u⟩) = 1 := by
  rw [stockEffect]

/-- **The stock effect is a contraction.** -/
theorem stockEffect_contract (tape : Bytes → HashOutput) (setup : Setup) (key : Digest)
    (b : List HashOutput × (Σ u, StockLeaf B E u ⊕ Unit)) :
    (1 - (stockEffect D tape setup key b)ᴴ * stockEffect D tape setup key b).PosSemidef := by
  classical
  obtain ⟨h, U, w | ⟨⟩⟩ := b
  · exact posSemidef_one_sub_one_kronecker_readoutKraus _
  · simpa [stockEffect] using PosSemidef.zero

open Classical in
/-- **The stock effect on a compressed purified state.** On the compression of a purified leaf
state `π`, the stock effect weighs each base table `H` by the trace of its diagonal block exactly
when the leaf is stopped or its forgery wins against the full canonical table of the framed patch of
`H`. -/
theorem trace_conj_stockEffect_compress_purified (tape : Bytes → HashOutput) (setup : Setup)
    (key : Digest) (b : List HashOutput × (Σ u, StockLeaf B E u ⊕ Unit))
    (π : Matrix (b.2.1 × (D → DigestBits)) (b.2.1 × (D → DigestBits)) ℂ) :
    (MatrixMap.conj (stockEffect D tape setup key b)
        ((MatrixMap.conj (compressAll D DigestBits * basisMatrix Database.ofFun)).amplifyLeft
          b.2.1 π)).trace =
      ∑ H : D → DigestBits,
        if acceptStopped (fun b => decide
            (b ∈ fullWireEvent setup (framedPatch tape key setup.publicSeed (rawBase D H)))) b
        then ((MatrixMap.conj (evalRow H)).amplifyLeft b.2.1 π).trace else 0 := by
  obtain ⟨h, U, w | ⟨⟩⟩ := b
  · rw [stockEffect, trace_conj_one_kronecker_readoutKraus_compress_purified]
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [acceptStopped_inl, decide_eq_true_eq, stockAccept_ofFun]
  · simp only [stockEffect, MatrixMap.conj_one, LinearMap.id_apply, acceptStopped_inr, ite_true]
    exact trace_amplifyLeft_conj_compress_purified π

end effect

/-! ## The stock run against the compressed oracle -/

section compressed

variable {B : ℕ} {E : QReg} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (memo : Bytes → Digest)

open Classical in
/-- **The stock effect mass is the average of the stock acceptance masses.** Run against the
compressed oracle from the empty database, with the stock steps of the framed stock overlay of a
tape and a key, the stock effect mass of a program is the uniform average, over the base tables `H`,
of the acceptance mass of the program run against the table runtime whose direct table is the full
canonical table of the framed patch of `H` and whose signing reads the reference oracle over `H`.
A stopped leaf is accepted. -/
theorem stockEffectMass_eq_average (tape : Bytes → HashOutput) (key : Digest)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root)) {A : QReg}
    (x : QuantumComp LocalSig.instruments (referenceSpec (QuantumGame.Address B))
      (fun U => StockLeaf B E U ⊕ Unit) A)
    (served : List HashOutput) (ρ : SubState A) :
    QuantumComp.historyEffectMass (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
        (QReg.of (Database D DigestBits))
        (fun o _ => (LocalSig.Interp.instruments o).frame (QReg.of (Database D DigestBits)))
        (fun i E e h => (QuantumRuntime.mk (QReg.of (Database D DigestBits))
          (SubState.basis Database.empty)
          (stockSteps D (fun x => ⟨x.bytes, inside x⟩) setup memo
            (framedStockOverlay D (fun x => ⟨x.bytes, inside x⟩) tape key setup h))).queryStep
              i E e)
        (stockEffect D tape setup key) x served
        (ρ.matrix ⊗ₖ (SubState.basis (Database.empty : Database D DigestBits)).matrix) =
      ∑ H : D → DigestBits, ((Fintype.card DigestBits : ℝ≥0∞) ^ Fintype.card D)⁻¹ *
        historyEventMass (fun _ _ h => h) (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
          (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
          (fun i E e h => (tableRuntime QuantumGame.Address.bytes
            (full setup (framedPatch tape key setup.publicSeed (rawBase D H)))
            (signingResult memo setup (reference setup h (rawBase D H)))).queryStep i E e)
          (acceptStopped fun b => decide
            (b ∈ fullWireEvent setup (framedPatch tape key setup.publicSeed (rawBase D H))))
          x served (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) := by
  have step : (fun {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
      (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (h : List HashOutput) =>
        (QuantumRuntime.mk (QReg.of (Database D DigestBits)) (SubState.basis Database.empty)
          (stockSteps D (fun x => ⟨x.bytes, inside x⟩) setup memo
            (framedStockOverlay D (fun x => ⟨x.bytes, inside x⟩) tape key setup h))).queryStep
              i E e) =
      fun {A} i E e h => (compressedRuntime D DigestBits).run₂ .instruments
        (stockPort D inside setup memo
          (framedStockOverlay D (fun x => ⟨x.bytes, inside x⟩) tape key setup) i E e h) := by
    funext A i E e h
    exact (run₂_stockPort_compressedRuntime D inside setup memo _ i E e h _ _
      (fun _ => rfl) (fun r => stockSteps_inr D _ setup memo _ r)).symm
  rw [step, historyEffectMass_compressedRuntime_eq_sum _ _ _ _ _ (stockEffect D tape setup key)
    (fun H => acceptStopped fun b => decide
      (b ∈ fullWireEvent setup (framedPatch tape key setup.publicSeed (rawBase D H))))
    (fun b π => trace_conj_stockEffect_compress_purified D tape setup key b π)]
  simp only [run₂_stockPort_framedStockOverlay D inside setup memo tape key _ _ separated]
  rfl

end compressed

end SLHDSA.SHAKE128s.CanonicalOverlay
