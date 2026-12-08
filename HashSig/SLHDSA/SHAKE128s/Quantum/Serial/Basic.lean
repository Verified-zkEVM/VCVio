/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.StockBridgeAssembly
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjectedCharges
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Projected

/-!
# The serial bound: the runs of one adversary

The serial strong-forgery bound for SHAKE-128s compares, for one adversary, the stock run of its
wire program with the projected reference over the compressed database of the closed randomizer
domain of its forgery frames. This file fixes the objects that the comparison shares.

* `Serial.domain`, `Serial.suffixes` and `Serial.address`: the database domain, the signing tape
  domain and the direct addresses inside the database domain.
* `Serial.program` and `Serial.start`: the wire program at a public key and the joint initial
  state with the empty database.
* `Serial.setup`: the public setup of cells and padding, whose PRF seed is the public seed.
* `Serial.memo`: the signing memo of a suffix tape, the truncation of its raw table `Serial.tape`.
* `Serial.keyWeight` and `Serial.cut`: the uniform weight of a good key and the wire program
  stopped before a signing alias of the key.
* `Serial.deferred` and `Serial.fixedRun`: the deferred projected run from the empty nonce cache
  and the projected run with a complete memo.
* `Serial.projectedLeafState`: the leaf states of the projected reference on the stopped program.
-/

public section

open Quantum Matrix OracleComp
open scoped ENNReal ComplexOrder

namespace SLHDSA.SHAKE128s.CanonicalOverlay.Serial

open QuantumGame QuantumComp QuantumRuntime ForsCoverage RandomizerGate
open SLHDSA.SHAKE128s.CanonicalGraph (Cells Padding)

variable {B : ℕ} {E : QReg} (a : Adversary B E (PublicKeyCore FIPS205.core))

/-- The database domain: the closed randomizer domain of the forgery frames of the adversary. -/
noncomputable abbrev domain : Finset Bytes := closeRandomizerDomain (forgeryFrameDomain a)

/-- The signing tape domain: the suffixes of the forgery frames of the adversary. -/
noncomputable abbrev suffixes : Finset Bytes := suffixDomain (forgeryFrameDomain a)

/-- Every direct address lies in the database domain. -/
theorem mem_domain (x : QuantumGame.Address B) : x.bytes ∈ domain a :=
  subset_closeRandomizerDomain _ (Address.mem_forgeryFrameDomain a x)

/-- A direct address as a cell of the database domain. -/
@[expose] noncomputable def address (x : QuantumGame.Address B) : domain a :=
  ⟨x.bytes, mem_domain a x⟩

/-- The wire program of the adversary at a public key. -/
@[expose] noncomputable def program (pk : PublicKey) :
    QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) (StockLeaf B E)
      (QReg.of (Workspace B E)) :=
  wireProgram (a.main (Bridge.pkMap pk)) []

/-- The joint initial state of the adversary and the empty database. -/
@[expose] noncomputable def start :=
  (a.initial.prod (SubState.basis (Database.empty : Database (domain a) DigestBits))).matrix

/-- The joint initial state is positive semidefinite. -/
theorem start_posSemidef : (start a).PosSemidef := SubState.posSemidef _

/-- The public setup at cells `c` and padding `pad`, with the PRF seed equal to the public
seed. -/
@[expose] def setup (seed : Digest) (pad : Padding) (c : Cells) : Setup := ⟨seed, seed, (c, pad)⟩

/-- The raw signing table of a suffix tape. -/
@[expose] noncomputable def tape (t : suffixes a → HashOutput) : Bytes → HashOutput :=
  extendTable (R := fun _ : Bytes => HashOutput) (suffixes a) t

/-- The signing memo of a suffix tape. -/
@[expose] noncomputable def memo (t : suffixes a → HashOutput) : Bytes → Digest :=
  Hashing.truncate ∘ tape a t

/-- The uniform weight of one cell assignment. -/
@[expose] noncomputable def cellWeight : ℝ≥0∞ := (Fintype.card Cells : ℝ≥0∞)⁻¹

open Classical in
/-- The uniform weight of a cell assignment and key whose setup is good, and zero otherwise. -/
@[expose] noncomputable def keyWeight (seed : Digest) (pad : Padding) (ck : Cells × Digest) :
    ℝ≥0∞ :=
  if (⟨ck.2, seed, (ck.1, pad)⟩ : Setup).Good then
    cellWeight * (Fintype.card Digest : ℝ≥0∞)⁻¹ else 0

/-- The wire program at the public key of `ck`, stopped before the first signing request whose
framed message memoizes to the key of `ck`. -/
@[expose] noncomputable def cut (memo : Bytes → Digest) (seed : Digest) (pad : Padding)
    (ck : Cells × Digest) :
    QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B))
      (fun U => StockLeaf B E U ⊕ Unit) (QReg.of (Workspace B E)) :=
  (program a (setup seed pad ck.1).pk).stopBeforeQuery (fun _ _ h => h)
    (referenceLedger (QuantumGame.Address B)) (fun i _ => signingAlias memo ck.2 i) []

/-- The leaf states of the projected reference with the memo `memo` on the stopped program of
`ck`. -/
@[expose] noncomputable def projectedLeafState (memo : Bytes → Digest) (seed : Digest)
    (pad : Padding) (ck : Cells × Digest) (b : List HashOutput × (Σ U, StockLeaf B E U ⊕ Unit)) :
    Matrix (b.2.1 × Database (domain a) DigestBits) (b.2.1 × Database (domain a) DigestBits) ℂ :=
  (projectedHistoryRun (domain a) (address a) (setup seed pad ck.1) memo
    LocalSig.Interp.instruments (cut a memo seed pad ck) []).branch b (start a)

/-- The deferred projected run of the wire program at cells `c`, from the empty nonce cache,
ledger and database, drawing the signing nonces of the suffixes at their first request. -/
@[expose] noncomputable def deferred (seed : Digest) (pad : Padding) (c : Cells)
    (stop : List HashOutput → Bool) (charge : NonceCache → ProjectedWeight B (domain a))
    (finish : ∀ U, StockLeaf B E U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database (domain a) DigestBits))
        (U × QReg.of (Database (domain a) DigestBits)) ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  deferredProjectedRun (domain a) (address a) (suffixes a) (setup seed pad c) stop charge finish
    (program a (setup seed pad c).pk) (fun _ => none) [] (start a)

/-- The projected run of the wire program at cells `c` with the complete nonce cache of `memo`. -/
@[expose] noncomputable def fixedRun (seed : Digest) (pad : Padding) (memo : Bytes → Digest)
    (c : Cells) (stop : List HashOutput → Bool) (charge : NonceCache → ProjectedWeight B (domain a))
    (finish : ∀ U, StockLeaf B E U → NonceCache → List HashOutput →
      Matrix (U × QReg.of (Database (domain a) DigestBits))
        (U × QReg.of (Database (domain a) DigestBits)) ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  deferredProjectedRun (domain a) (address a) ∅ (setup seed pad c) stop charge finish
    (program a (setup seed pad c).pk) (NonceCache.ofMemo memo) [] (start a)

/-- The FreshCoveredDigest mass of the projected run at cells `c` with the memo `memo`. -/
@[expose] noncomputable def freshCoveredMass (seed : Digest) (pad : Padding)
    (memo : Bytes → Digest) (c : Cells) : ℝ≥0∞ :=
  fixedRun a seed pad memo c (fun _ => false) (fun _ _ _ _ => 0)
    (fun U y _ h ρ => freshCoveredFinish (domain a) (setup seed pad c) U y h ρ)

/-- Publicly separated cells: the public seed and root cannot encode a structural address. -/
@[expose] def Separated (seed : Digest) (pad : Padding) (c : Cells) : Prop :=
  ¬ HashSeparation.Possible (seed, (setup seed pad c).pk.root)

end SLHDSA.SHAKE128s.CanonicalOverlay.Serial
