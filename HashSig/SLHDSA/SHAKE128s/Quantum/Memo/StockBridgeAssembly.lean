/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.StockBridge
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointAdvantage
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls

/-!
# The stock bridge

The good canonical mass is at most the key-averaged stock effect mass of the compressed stock run
with the framed stock overlay (`meanCanonical_le_stockEffectMass`). The proof has three steps.

* **The stopped classical run.** At a fixed sample, the canonical win mass is at most the stopped
  acceptance mass of the public-setup run whose direct table is the stock table
  (`fullWireWinMass_le_stopBeforeSigningAlias`). Written as `stoppedStockMass`, this mass depends
  on the memo only at framed messages, and on the signing base table only off the `PRF_msg` slice
  of the key (`stoppedStockMass_congr`).
* **Moving the unframed tape into the table.** Swapping the unframed entries of the tape with the
  unframed entries of the key's slice of the table is a measure-preserving involution
  (`unframedSwap`). After the swap, the stock table, whose whole slice carries the tape, is the
  framed patch of the swapped table, and the signing base table differs from the swapped table only
  on the slice (`sum_stoppedStockMass_replaceSlice_eq`).
* **The compressed oracle.** The average over tables of the stopped mass with the framed patch is
  the stock effect mass of the compressed run (`stockEffectMass_eq_sum`, from
  `stockEffectMass_eq_average`).

At a good key these give `sum_fullWireWinMass_le_sum_stockEffectMass`; a key whose setup is not good
carries no weight on either side. Reordering the uniform averages over the seed, the tape, the
table, the padding and the cells and key (`meanCanonicalMass_eq_jointAverage`) assembles the
bridge.
-/

public section

open Quantum OracleComp OracleSpec MeasureTheory Matrix
open scoped ENNReal Kronecker

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumGame QuantumComp RandomizerGate ForsCoverage
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

local notation "extendHashTable" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)

variable {B : ℕ} {E : QReg}

/-! ## The stopped classical stock run -/

open Classical in
/-- The acceptance mass of the wire program of `setup`, stopped before the first signing request
whose framed message memoizes to `key`, against the table runtime whose direct table is the full
canonical table of `direct` and whose signing reads the reference oracle over `sign`. A forgery is
accepted against the full canonical table of `direct`, and a stopped leaf is accepted. -/
noncomputable def stoppedStockMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (setup : Setup) (memo : Bytes → Digest) (key : Digest) (direct sign : Bytes → HashOutput) :
    ℝ≥0∞ :=
  historyEventMass (fun _ _ h => h) (referenceLedger (QuantumGame.Address B)) (QReg.of Unit)
    (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
    (fun i E e h => (tableRuntime QuantumGame.Address.bytes (full setup direct)
      (signingResult memo setup (reference setup h sign))).queryStep i E e)
    (acceptStopped fun b => decide (b ∈ fullWireEvent setup direct))
    ((wireProgram (a.main (Bridge.pkMap setup.pk)) []).stopBeforeQuery (fun _ _ h => h)
      (referenceLedger (QuantumGame.Address B)) (fun i _ => signingAlias memo key i) [])
    [] (a.initial.prod (SubState.basis ())).matrix

/-- **Congruence of the stopped stock run.** The stopped stock mass reads the memo only at framed
messages, and the signing base table only off the `PRF_msg` slice of the key and the public
seed. -/
theorem stoppedStockMass_congr (a : Adversary B E (PublicKeyCore FIPS205.core)) (setup : Setup)
    {memo memo' : Bytes → Digest} (same : ∀ frame, frame.head? = some 0 → memo frame = memo' frame)
    (key : Digest) (direct : Bytes → HashOutput) {sign sign' : Bytes → HashOutput}
    (agree : ∀ input,
      (¬ ∃ suffix, input = Hashing.randomizerInput key setup.publicSeed suffix) →
      sign input = sign' input) :
    stoppedStockMass a setup memo key direct sign =
      stoppedStockMass a setup memo' key direct sign' := by
  have stop : (fun (i : (referenceSpec (QuantumGame.Address B)).Port) (_ : List HashOutput) =>
      signingAlias memo key i) = fun i _ => signingAlias memo' key i := by
    funext i _
    exact signingAlias_eq_of_frame_memo_eq same key i
  have steps : (fun {A : QReg} (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
      (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E) (h : List HashOutput) =>
        (tableRuntime QuantumGame.Address.bytes (full setup direct)
          (signingResult memo setup (reference setup h sign))).queryStep i E e) =
      fun {A} i E e h => (tableRuntime QuantumGame.Address.bytes (full setup direct)
          (signingResult memo' setup (reference setup h sign))).queryStep i E e := by
    funext A i E e h
    rw [show signingResult memo setup (reference setup h sign) =
      signingResult memo' setup (reference setup h sign) from
        funext fun request => signingResult_eq_of_frame_memo_eq setup _ same request]
  unfold stoppedStockMass
  rw [stop, steps, historyEventMass_eq_branchWeight, historyEventMass_eq_branchWeight]
  have same := runWithHistory_stopBeforeQuery_eq_of_agree (fun _ _ h => h)
    (referenceLedger (QuantumGame.Address B)) (fun i _ => signingAlias memo' key i)
    (QReg.of Unit) (fun o _ => (LocalSig.Interp.instruments o).frame Unit)
    (queryStep₀ := fun i E e h => (tableRuntime QuantumGame.Address.bytes (full setup direct)
      (signingResult memo' setup (reference setup h sign))).queryStep i E e)
    (queryStep₁ := fun i E e h => (tableRuntime QuantumGame.Address.bytes (full setup direct)
      (signingResult memo' setup (reference setup h sign'))).queryStep i E e)
    (fun i E e h hn => by
      cases i with
      | inl _ => rfl
      | inr request =>
        have step : (tableRuntime (QuantumGame.Address.bytes (B := B)) (full setup direct)
              (signingResult memo' setup (reference setup h sign))).step (.inr request) =
            (tableRuntime (QuantumGame.Address.bytes (B := B)) (full setup direct)
              (signingResult memo' setup (reference setup h sign'))).step (.inr request) :=
          congrArg SubInstrument.pure
            (signingResult_reference_eq_of_signingAlias_eq_false setup h sign sign' memo' key
              request agree hn)
        unfold QuantumRuntime.queryStep
        rw [step])
    (wireProgram (a.main (Bridge.pkMap setup.pk)) []) []
  exact congrArg (fun inst => DSubInstrument.branchWeight inst _ _) same

/-! ## The unframed swap -/

section swap

variable (D : Finset Bytes) (key seed : Digest)

open Classical in
/-- Swap the unframed entries of a suffix tape with the unframed entries of the `PRF_msg` slice of
`key` and `seed` in a table. A suffix is framed when its leading byte is zero. -/
noncomputable def unframedSwapFun
    (p : (suffixDomain D → HashOutput) × (closeRandomizerDomain D → HashOutput)) :
    (suffixDomain D → HashOutput) × (closeRandomizerDomain D → HashOutput) :=
  (fun s => if s.1.head? = some 0 then p.1 s else p.2 (suffixEmbedding D key seed s),
    replaceTableSlice (suffixEmbedding D key seed)
      (fun s => if s.1.head? = some 0 then p.2 (suffixEmbedding D key seed s) else p.1 s) p.2)

/-- The unframed swap is an involution. -/
theorem unframedSwapFun_involutive : Function.Involutive (unframedSwapFun D key seed) := by
  classical
  rintro ⟨tape, table⟩
  refine Prod.ext (funext fun s => ?_) (funext fun x => ?_)
  · by_cases hs : s.1.head? = some 0 <;> simp [unframedSwapFun, hs]
  · by_cases hx : x ∈ Set.range (suffixEmbedding D key seed)
    · obtain ⟨s, rfl⟩ := hx
      by_cases hs : s.1.head? = some 0 <;> simp [unframedSwapFun, hs]
    · simp [unframedSwapFun, replaceTableSlice_of_not_mem _ _ _ hx]

/-- **The unframed swap**, as a permutation of tape and table pairs. -/
noncomputable def unframedSwap :
    Equiv.Perm ((suffixDomain D → HashOutput) × (closeRandomizerDomain D → HashOutput)) :=
  (unframedSwapFun_involutive D key seed).toPerm

/-- The swapped tape agrees with the tape at every framed suffix. -/
theorem extendTable_unframedSwap_fst
    (p : (suffixDomain D → HashOutput) × (closeRandomizerDomain D → HashOutput))
    {message : Bytes} (h : message.head? = some 0) :
    extendHashTable (suffixDomain D) (unframedSwap D key seed p).1 message =
      extendHashTable (suffixDomain D) p.1 message := by
  classical
  by_cases hm : message ∈ suffixDomain D
  · simp [unframedSwap, unframedSwapFun, OracleComp.extendTable, hm, h]
  · simp [OracleComp.extendTable, hm]

/-- Off the `PRF_msg` inputs of `key` and `seed`, the swapped table reads as the table. -/
theorem extendTable_unframedSwap_snd
    (p : (suffixDomain D → HashOutput) × (closeRandomizerDomain D → HashOutput)) {input : Bytes}
    (h : ¬ ∃ suffix, input = Hashing.randomizerInput key seed suffix) :
    extendHashTable (closeRandomizerDomain D) (unframedSwap D key seed p).2 input =
      extendHashTable (closeRandomizerDomain D) p.2 input :=
  extendTable_replaceSuffixSlice_of_not_format D key seed _ p.2 h

/-- **The stock table after the swap.** The table whose `PRF_msg` slice carries the tape is the
framed patch, by the swapped tape, of the swapped table. -/
theorem framedPatch_unframedSwap
    (p : (suffixDomain D → HashOutput) × (closeRandomizerDomain D → HashOutput)) :
    framedPatch (extendHashTable (suffixDomain D) (unframedSwap D key seed p).1) key seed
        (extendHashTable (closeRandomizerDomain D) (unframedSwap D key seed p).2) =
      extendHashTable (closeRandomizerDomain D)
        (replaceTableSlice (suffixEmbedding D key seed) p.1 p.2) := by
  classical
  funext input
  by_cases hf : framedKeyInput key seed input
  · obtain ⟨message, rfl, hm⟩ := hf
    rw [framedPatch_randomizerInput _ _ _ _ hm, extendTable_unframedSwap_fst D key seed p hm,
      extendTable_replaceSuffixSlice_randomizerInput]
  · rw [framedPatch_of_not_framedKeyInput _ _ _ _ hf]
    by_cases hr : ∃ suffix, input = Hashing.randomizerInput key seed suffix
    · obtain ⟨message, rfl⟩ := hr
      have hm : message.head? ≠ some 0 := fun hm => hf ⟨message, rfl, hm⟩
      rw [unframedSwap, Function.Involutive.coe_toPerm, unframedSwapFun,
        extendTable_replaceSuffixSlice_randomizerInput,
        extendTable_replaceSuffixSlice_randomizerInput]
      by_cases hs : message ∈ suffixDomain D
      · simp [OracleComp.extendTable, hs, hm]
      · simp [OracleComp.extendTable, hs]
    · rw [extendTable_unframedSwap_snd D key seed p hr,
        extendTable_replaceSuffixSlice_of_not_format D key seed _ _ hr]

end swap

/-! ## Moving the unframed tape into the table -/

/-- **The swapped stopped stock run.** The stopped stock run with the stock table, whose `PRF_msg`
slice of `key` carries the tape, and the signing base table has the same mass as the stopped stock
run, after the unframed swap, with the framed patch of the swapped table and the swapped table. -/
theorem stoppedStockMass_unframedSwap (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes) (setup : Setup) (key : Digest)
    (p : (suffixDomain D → HashOutput) × (closeRandomizerDomain D → HashOutput)) :
    stoppedStockMass a setup (Hashing.truncate ∘ extendHashTable (suffixDomain D) p.1) key
        (extendHashTable (closeRandomizerDomain D)
          (replaceTableSlice (suffixEmbedding D key setup.publicSeed) p.1 p.2))
        (extendHashTable (closeRandomizerDomain D) p.2) =
      stoppedStockMass a setup (Hashing.truncate ∘ extendHashTable (suffixDomain D)
          (unframedSwap D key setup.publicSeed p).1) key
        (framedPatch (extendHashTable (suffixDomain D) (unframedSwap D key setup.publicSeed p).1)
          key setup.publicSeed
          (extendHashTable (closeRandomizerDomain D) (unframedSwap D key setup.publicSeed p).2))
        (extendHashTable (closeRandomizerDomain D) (unframedSwap D key setup.publicSeed p).2) := by
  rw [framedPatch_unframedSwap]
  exact stoppedStockMass_congr a setup
    (fun frame h => congrArg Hashing.truncate
      (extendTable_unframedSwap_fst D key setup.publicSeed p h).symm)
    key _ (fun input h => (extendTable_unframedSwap_snd D key setup.publicSeed p h).symm)

/-- **The stopped stock sum after the swap.** Summed over tapes and tables, the stopped stock run
with the stock table and the signing base table has the mass of the stopped stock run with the
framed patch of the table and the table. -/
theorem sum_stoppedStockMass_replaceSlice_eq (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes) (setup : Setup) (key : Digest) :
    ∑ tape : suffixDomain D → HashOutput, ∑ table : closeRandomizerDomain D → HashOutput,
      stoppedStockMass a setup (Hashing.truncate ∘ extendHashTable (suffixDomain D) tape) key
        (extendHashTable (closeRandomizerDomain D)
          (replaceTableSlice (suffixEmbedding D key setup.publicSeed) tape table))
        (extendHashTable (closeRandomizerDomain D) table) =
    ∑ tape : suffixDomain D → HashOutput, ∑ table : closeRandomizerDomain D → HashOutput,
      stoppedStockMass a setup (Hashing.truncate ∘ extendHashTable (suffixDomain D) tape) key
        (framedPatch (extendHashTable (suffixDomain D) tape) key setup.publicSeed
          (extendHashTable (closeRandomizerDomain D) table))
        (extendHashTable (closeRandomizerDomain D) table) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  simp only [stoppedStockMass_unframedSwap a D setup key]
  exact Equiv.sum_comp (unframedSwap D key setup.publicSeed) (fun p =>
    stoppedStockMass a setup (Hashing.truncate ∘ extendHashTable (suffixDomain D) p.1) key
      (framedPatch (extendHashTable (suffixDomain D) p.1) key setup.publicSeed
        (extendHashTable (closeRandomizerDomain D) p.2))
      (extendHashTable (closeRandomizerDomain D) p.2))

/-! ## The stock effect mass -/

open Classical in
/-- **The stock effect mass at a key.** At the public setup `⟨seed, seed, (cells, pad)⟩` of the key
`ck = (cells, key)` and a suffix tape, the effect mass of the wire program, stopped before the first
signing request whose framed message memoizes to `key`, run against the compressed oracle from the
empty database with the stock steps of the framed stock overlay of the tape, under the stock
effect. The stock effect is the identity on a leaf stopped at a signing alias, so that leaf's mass
counts in full. -/
@[expose] noncomputable def stockEffectMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ closeRandomizerDomain D)
    (tape : suffixDomain D → HashOutput) (seed : Digest) (pad : Padding) (ck : Cells × Digest) :
    ℝ≥0∞ :=
  QuantumComp.historyEffectMass (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
    (QReg.of (Database (closeRandomizerDomain D) DigestBits))
    (fun o _ => (LocalSig.Interp.instruments o).frame
      (QReg.of (Database (closeRandomizerDomain D) DigestBits)))
    (fun i E e h => (QuantumRuntime.mk (QReg.of (Database (closeRandomizerDomain D) DigestBits))
      (SubState.basis Database.empty)
      (stockSteps (closeRandomizerDomain D) (fun x => ⟨x.bytes, inside x⟩)
        (⟨seed, seed, (ck.1, pad)⟩ : Setup)
        (Hashing.truncate ∘ extendHashTable (suffixDomain D) tape)
        (framedStockOverlay (closeRandomizerDomain D) (fun x => ⟨x.bytes, inside x⟩)
          (extendHashTable (suffixDomain D) tape) ck.2 ⟨seed, seed, (ck.1, pad)⟩ h))).queryStep
            i E e)
    (stockEffect (closeRandomizerDomain D) (extendHashTable (suffixDomain D) tape)
      ⟨seed, seed, (ck.1, pad)⟩ ck.2)
    ((wireProgram (a.main (Bridge.pkMap (⟨seed, seed, (ck.1, pad)⟩ : Setup).pk)) []).stopBeforeQuery
      (fun _ _ h => h) (referenceLedger (QuantumGame.Address B))
      (fun i _ => signingAlias (Hashing.truncate ∘ extendHashTable (suffixDomain D) tape)
        ck.2 i) [])
    [] (a.initial.prod (SubState.basis (Database.empty :
      Database (closeRandomizerDomain D) DigestBits))).matrix

/-- **The stock effect mass as a table average.** For a publicly separated setup, the stock effect
mass at a key is the uniform average, over the tables of the closed randomizer domain, of the
stopped stock mass whose direct table is the framed patch of the table by the tape and whose
signing reads the table. -/
theorem stockEffectMass_eq_sum (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ closeRandomizerDomain D)
    (tape : suffixDomain D → HashOutput) (seed : Digest) (pad : Padding) (ck : Cells × Digest)
    (separated : ¬ HashSeparation.Possible
      (seed, (⟨seed, seed, (ck.1, pad)⟩ : Setup).pk.root)) :
    stockEffectMass a D inside tape seed pad ck =
      ∑ table : closeRandomizerDomain D → HashOutput,
        (Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
          stoppedStockMass a ⟨seed, seed, (ck.1, pad)⟩
            (Hashing.truncate ∘ extendHashTable (suffixDomain D) tape) ck.2
            (framedPatch (extendHashTable (suffixDomain D) tape) ck.2 seed
              (extendHashTable (closeRandomizerDomain D) table))
            (extendHashTable (closeRandomizerDomain D) table) := by
  have card : ((Fintype.card DigestBits : ℝ≥0∞) ^ Fintype.card (closeRandomizerDomain D))⁻¹ =
      (Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ := by
    rw [Fintype.card_fun (α := closeRandomizerDomain D), Fintype.card_congr bitsEquiv, Nat.cast_pow]
  unfold stockEffectMass
  rw [SubState.matrix_prod, stockEffectMass_eq_average (closeRandomizerDomain D) inside
    ⟨seed, seed, (ck.1, pad)⟩ _ _ ck.2 separated, card]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) bitsEquiv.symm) _ _ fun H => ?_
  have raw : rawBase (closeRandomizerDomain D) H =
      extendHashTable (closeRandomizerDomain D)
        (Equiv.arrowCongr (Equiv.refl _) bitsEquiv.symm H) := by
    rw [rawBase]
    rfl
  unfold stoppedStockMass
  rw [raw, SubState.matrix_prod]

/-! ## The stock bridge -/

/-- **The stock bridge at a good key.** At a good setup `⟨key, seed, (cells, pad)⟩`, the uniform
average, over suffix tapes and tables, of the full canonical win mass at the table whose `PRF_msg`
slice of the key carries the tape is at most the uniform average over suffix tapes of the stock
effect mass. -/
theorem sum_fullWireWinMass_le_sum_stockEffectMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) (D : Finset Bytes)
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ closeRandomizerDomain D)
    (seed : Digest) (pad : Padding) (ck : Cells × Digest)
    (good : (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good) :
    ∑ tape : suffixDomain D → HashOutput,
      (Fintype.card (suffixDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
        ∑ table : closeRandomizerDomain D → HashOutput,
          (Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
            fullWireWinMass a ⟨ck.2, seed, (ck.1, pad)⟩ (extendHashTable (closeRandomizerDomain D)
              (replaceTableSlice (suffixEmbedding D ck.2 seed) tape table)) ≤
      ∑ tape : suffixDomain D → HashOutput,
        (Fintype.card (suffixDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
          stockEffectMass a D inside tape seed pad ck := by
  have swap := sum_stoppedStockMass_replaceSlice_eq a D ⟨seed, seed, (ck.1, pad)⟩ ck.2
  dsimp only at swap
  refine (Finset.mul_sum ..).symm.trans_le ((mul_le_mul_right ?_ _).trans_eq (Finset.mul_sum ..))
  calc ∑ tape : suffixDomain D → HashOutput, ∑ table : closeRandomizerDomain D → HashOutput,
        (Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
          fullWireWinMass a ⟨ck.2, seed, (ck.1, pad)⟩ (extendHashTable (closeRandomizerDomain D)
            (replaceTableSlice (suffixEmbedding D ck.2 seed) tape table))
      ≤ ∑ tape : suffixDomain D → HashOutput, ∑ table : closeRandomizerDomain D → HashOutput,
          (Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
            stoppedStockMass a ⟨seed, seed, (ck.1, pad)⟩
              (Hashing.truncate ∘ extendHashTable (suffixDomain D) tape) ck.2
              (extendHashTable (closeRandomizerDomain D)
                (replaceTableSlice (suffixEmbedding D ck.2 seed) tape table))
              (extendHashTable (closeRandomizerDomain D) table) := by
        gcongr with tape _ table _
        unfold stoppedStockMass
        exact fullWireWinMass_le_stopBeforeSigningAlias a D _ good tape table
    _ = ∑ tape, stockEffectMass a D inside tape seed pad ck := by
        simp only [← Finset.mul_sum]
        rw [swap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun tape _ => ?_
        rw [stockEffectMass_eq_sum a D inside tape seed pad ck good.2, Finset.mul_sum]

/-- Reorder a fourfold finite sum. -/
private theorem sum_sum_sum_sum_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → ℝ≥0∞) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ z, ∑ w, ∑ x, ∑ y, f x y z w :=
  calc ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ x, ∑ z, ∑ y, ∑ w, f x y z w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ w, ∑ y, f x y z w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ w, ∑ y, f x y z w := Finset.sum_comm
    _ = ∑ z, ∑ w, ∑ x, ∑ y, f x y z w := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

open Classical in
/-- **The stock bridge.** The good canonical mass over the closed randomizer domain is at most the
average, over the public seed, the padding and a suffix tape, of the stock effect masses at the
good keys, weighted uniformly over the cells and the key. -/
theorem meanCanonical_le_stockEffectMass (a : Adversary B E (PublicKeyCore FIPS205.core))
    (D : Finset Bytes)
    (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ closeRandomizerDomain D) :
    let : MeasurableSpace Digest := ⊤
    let : MeasurableSpace Padding := ⊤
    let : MeasurableSpace (suffixDomain D → HashOutput) := ⊤
    meanCanonicalMass (closeRandomizerDomain D)
        (fun setup base => if setup.Good then fullWireWinMass a setup base else 0) ≤
      ∫⁻ seed, ∫⁻ pad, ∫⁻ tape, ∑' ck : Cells × Digest,
        (if (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good then
          (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹ else 0) *
          stockEffectMass a D inside tape seed pad ck
        ∂𝒟[$ᵗ (suffixDomain D → HashOutput)] ∂𝒟[$ᵗ Padding] ∂𝒟[$ᵗ Digest] := by
  intro _ _ _
  let : MeasurableSpace (closeRandomizerDomain D → HashOutput) := ⊤
  rw [meanCanonicalMass_eq_jointAverage]
  refine lintegral_mono fun seed => ?_
  simp only [lintegral_evalDist_eq_tsum, SampleableType.prEvent_uniformSample_eq_singleton,
    tsum_fintype]
  calc _ = ∑ tape : suffixDomain D → HashOutput, ∑ table : closeRandomizerDomain D → HashOutput,
        ∑ pad : Padding, ∑ ck : Cells × Digest, (Fintype.card Padding : ℝ≥0∞)⁻¹ *
          ((if (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good then
            (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹ else 0) *
          ((Fintype.card (suffixDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
            ((Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
              fullWireWinMass a ⟨ck.2, seed, (ck.1, pad)⟩
                (extendHashTable (closeRandomizerDomain D)
                  (replaceTableSlice (suffixEmbedding D ck.2 seed) tape table))))) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tape _ => Finset.sum_congr rfl fun table _ =>
          Finset.sum_congr rfl fun pad _ => Finset.sum_congr rfl fun ck _ => ?_
        split_ifs <;> ring
    _ = ∑ pad : Padding, (Fintype.card Padding : ℝ≥0∞)⁻¹ * ∑ ck : Cells × Digest,
          (if (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good then
            (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹ else 0) *
          ∑ tape : suffixDomain D → HashOutput,
            (Fintype.card (suffixDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
              ∑ table : closeRandomizerDomain D → HashOutput,
                (Fintype.card (closeRandomizerDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
                  fullWireWinMass a ⟨ck.2, seed, (ck.1, pad)⟩
                    (extendHashTable (closeRandomizerDomain D)
                      (replaceTableSlice (suffixEmbedding D ck.2 seed) tape table)) := by
        rw [sum_sum_sum_sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ pad : Padding, (Fintype.card Padding : ℝ≥0∞)⁻¹ * ∑ ck : Cells × Digest,
          (if (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good then
            (Fintype.card Cells : ℝ≥0∞)⁻¹ * (Fintype.card Digest : ℝ≥0∞)⁻¹ else 0) *
          ∑ tape : suffixDomain D → HashOutput,
            (Fintype.card (suffixDomain D → HashOutput) : ℝ≥0∞)⁻¹ *
              stockEffectMass a D inside tape seed pad ck := by
        refine Finset.sum_le_sum fun pad _ =>
          mul_le_mul_right (Finset.sum_le_sum fun ck _ => ?_) _
        split_ifs with good
        · exact mul_le_mul_right
            (sum_fullWireWinMass_le_sum_stockEffectMass a D inside seed pad ck good) _
        · simp only [zero_mul, le_refl]
    _ = _ := by
        refine Finset.sum_congr rfl fun pad _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun tape _ => Finset.sum_congr rfl fun ck _ => ?_
        ring

end SLHDSA.SHAKE128s.CanonicalOverlay
