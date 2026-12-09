/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.CryptoFoundations.MerkleTree.Unsalted.Defs
public import VCVio.Quantum.Oracle.Permutation.Commutator
public import VCVio.Quantum.VC.Merkle.SharedMultiExtractable
public import VCVio.Quantum.VC.SharedOracle

/-!
# Shared-oracle Merkle multi-extractability and sponge binding in the QRPM (Q1b)

This module connects `UnsaltedMerkle` and `Identity` commitments plus capacity-chained multi-block
sponge hashing directly to the two-sided compressed permutation oracle `cpPermOracle S` over a
unified permutation state `S` (`qrpmSpec S`) equipped with `split : S ≃ Rate × Cap`, formalizing
open lemma Q1(b) of Aria Naraghi's post-quantum soundness analysis for leanVM
(`https://ethresear.ch/t/26382`, §6; `https://github.com/aryaethn/leanvm-pq-soundness`, §7.5(b)):

* `PermMerkle.cmReadProjector`: Carolan–Majenz's assertion projectors `M_{x, a} = C_x Q_{x, a} C_x`
  (`arXiv:2609.28469`, Def. 3.5) on `PermDatabase S`, inducing the `Lossless` full-state classical
  read instrument `permFullReadStep`.
* `PermMerkle.cmDigestReadProjector`: digest-projected assertion projectors `M_{x, d}^{dig}`
  producing a `Lossless` classical digest-read instrument `permReadStep` without collapsing intra-
  digest capacity bits.
* `PermMerkle.PermIsMultiExtractableWith`: direct two-sided QRPM multi-extractability predicate
  for `cpPermOracle S` (exposing both `.forward` and `.inverse` coherent ports) and shape-dependent
  `permMerkleMultiExtract`, omitting the random-oracle `SharedOraclesCommute` requirement (which
  fails for `C_x`) and requiring `PermComBound` across both `.forward` and `.inverse` queries.
* `PermMerkle.permMerkleErrors`: shared-database QRPM error bundle including the root-count factor
  `kc` (`kc + 2` in `online` and `kc + 2 * t` in `com`, matching `sharedMerkleErrors` — use
  `kc + 1` if the statement IV sits on the same oracle/length class as the Merkle trees).
* `PermMerkle.perm_merkle_multiExtractable_target`: **open target statement (left as `sorry`)**
  for shape-dependent mixed `Id` / `Id × MT` multi-extractability directly over `cpPermOracle S`.
* `PermMerkle.spongeAbsorbBlocks` / `PermMerkle.spongeExtractBlocks` /
  `PermMerkle.perm_sponge_extract_binding_target`: explicit capacity-chained multi-block
  absorption and backwards extraction in `PermDatabase S`, with **open target statement (left as
  `sorry`)** covering Keccak-256 multi-block hashing (`4` calls for 512 B level-0 leaves, `2` calls
  for 256 B deeper leaves, and `~4.9e5` calls for the statement-IV sponge).

## Composition & cross-sponge domain separation

Stating Q1b (`split_keccak : S ≃ Rate₁ × Cap₁`, 1088/512 for Keccak-256) and Q2
(`split_duplex : S ≃ Rate₂ × Cap₂`, 1024/576 for the transcript duplex) over one unified `S`
places both constructions on the single oracle `qrpmSpec S`. In the composed end-to-end theorem
(CDHZ Theorem 11.3 in the QRPM), cross-sponge domain separation must hold between the Keccak-256
padding/zero-capacity states and the transcript duplex states so their permutation queries do not
collide outside negligible capacity hits.
-/

public section

open Matrix MeasureTheory OracleSpec Convexity
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace PermMerkle

open Quantum SharedMerkle

/-! ## CM26 classical assertion-read projectors on `PermDatabase S` -/

section Oracle

variable (S : Type) [Fintype S] [DecidableEq S]

/-- Basis projector on `PermDatabase S` testing whether `D.1 x = a`. -/
@[expose]
noncomputable def permReadProjector (x : S) (a : Option S) :
    Matrix (PermDatabase S) (PermDatabase S) ℂ :=
  diagonal fun D ↦ if D.1 x = a then 1 else 0

theorem permReadProjector_hermitian (x : S) (a : Option S) :
    (permReadProjector S x a)ᴴ = permReadProjector S x a := by
  ext D D'
  by_cases h : D = D'
  · subst h
    by_cases ha : D.1 x = a <;> simp [permReadProjector, conjTranspose_apply, ha]
  · simp [permReadProjector, conjTranspose_apply, h, Ne.symm h]

theorem permReadProjector_orthogonal (x : S) (a b : Option S) :
    permReadProjector S x a * permReadProjector S x b =
      if a = b then permReadProjector S x a else 0 := by
  rw [permReadProjector, permReadProjector, diagonal_mul_diagonal]
  ext D D'
  by_cases he : D = D' <;> by_cases hab : a = b <;>
    by_cases ha : D.1 x = a <;> by_cases hb : D.1 x = b <;>
    simp_all

theorem permReadProjector_complete (x : S) :
    ∑ a : Option S, permReadProjector S x a = 1 := by
  ext D D'
  by_cases he : D = D'
  · subst he; simp [permReadProjector, Matrix.sum_apply]
  · simp [permReadProjector, Matrix.sum_apply, he]

theorem permReadProjector_commute (x y : S) (a b : Option S) :
    permReadProjector S x a * permReadProjector S y b =
      permReadProjector S y b * permReadProjector S x a := by
  simp only [permReadProjector, diagonal_mul_diagonal, mul_comm]

/-- Carolan–Majenz assertion projector `M_{x, a} = C_x Q_{x, a} C_x` (`arXiv:2609.28469`,
Def. 3.5) on `PermDatabase S`. -/
@[expose]
noncomputable def cmReadProjector (x : S) (a : Option S) :
    Matrix (PermDatabase S) (PermDatabase S) ℂ :=
  compressPermAt S x * permReadProjector S x a * compressPermAt S x

theorem cmReadProjector_hermitian (x : S) (a : Option S) :
    (cmReadProjector S x a)ᴴ = cmReadProjector S x a := by
  simp only [cmReadProjector, conjTranspose_mul, conjTranspose_compressPermAt,
    permReadProjector_hermitian, Matrix.mul_assoc]

theorem cmReadProjector_orthogonal (x : S) (a b : Option S) :
    cmReadProjector S x a * cmReadProjector S x b =
      if a = b then cmReadProjector S x a else 0 := by
  calc cmReadProjector S x a * cmReadProjector S x b
      = compressPermAt S x * (permReadProjector S x a *
          ((compressPermAt S x * compressPermAt S x) * permReadProjector S x b)) *
          compressPermAt S x := by simp only [cmReadProjector, Matrix.mul_assoc]
    _ = compressPermAt S x * (permReadProjector S x a * permReadProjector S x b) *
          compressPermAt S x := by rw [compressPermAt_mul_self, Matrix.one_mul]
    _ = if a = b then cmReadProjector S x a else 0 := by
          rw [permReadProjector_orthogonal]
          split_ifs <;> simp [cmReadProjector]

theorem cmReadProjector_complete (x : S) :
    ∑ a : Option S, cmReadProjector S x a = 1 := by
  simp only [cmReadProjector, ← Finset.sum_mul, ← Finset.mul_sum, permReadProjector_complete,
    Matrix.mul_one, compressPermAt_mul_self]

theorem cmReadProjector_kraus_complete (x : S) :
    ∑ a : Option S, (cmReadProjector S x a)ᴴ * cmReadProjector S x a = 1 := by
  simp only [cmReadProjector_hermitian, cmReadProjector_orthogonal, ite_true]
  exact cmReadProjector_complete S x

/-- Full-state CM26 classical read on `PermDatabase S` as a `Lossless` `SubInstrument` on
`Unit × PermDatabase S` (used to verify intermediate states of multi-block sponges). -/
@[expose]
noncomputable def permFullReadStep (x : S) :
    SubInstrument (QReg.of Unit × QReg.of (PermDatabase S))
      (QReg.of Unit × QReg.of (PermDatabase S)) (Option S) :=
  (SubInstrument.ofKraus (cmReadProjector S x)
    (cmReadProjector_kraus_complete S x)).reindex
      (Equiv.uniqueProd (QReg.of (PermDatabase S)) Unit).symm
      (Equiv.uniqueProd (QReg.of (PermDatabase S)) Unit).symm

theorem lossless_permFullReadStep (x : S) : (permFullReadStep S x).Lossless := by
  have hl : (SubInstrument.ofKraus (cmReadProjector S x)
      (cmReadProjector_kraus_complete S x)).Lossless :=
    DSubInstrument.lossless_ofKraus _ _
  exact hl.reindex _ _

/-- Digest-projected CM26 assertion projector `M_{x, d}^{dig} = C_x Q_{x, dig⁻¹(d)} C_x`. -/
@[expose]
noncomputable def cmDigestReadProjector {Digest : Type} [DecidableEq Digest]
    (dig : S → Digest) (x : S) (d : Option Digest) :
    Matrix (PermDatabase S) (PermDatabase S) ℂ :=
  compressPermAt S x * diagonal (fun D ↦ if (D.1 x).map dig = d then 1 else 0) *
    compressPermAt S x

theorem cmDigestReadProjector_hermitian {Digest : Type} [DecidableEq Digest]
    (dig : S → Digest) (x : S) (d : Option Digest) :
    (cmDigestReadProjector S dig x d)ᴴ = cmDigestReadProjector S dig x d := by
  have hdiag : (diagonal (fun D : PermDatabase S ↦ if (D.1 x).map dig = d then (1 : ℂ) else 0))ᴴ =
      diagonal (fun D ↦ if (D.1 x).map dig = d then (1 : ℂ) else 0) := by
    ext D D'
    by_cases h : D = D'
    · subst h
      by_cases hd : (D.1 x).map dig = d <;> simp [conjTranspose_apply, hd]
    · simp [conjTranspose_apply, h, Ne.symm h]
  simp only [cmDigestReadProjector, conjTranspose_mul, conjTranspose_compressPermAt, hdiag,
    Matrix.mul_assoc]

theorem cmDigestReadProjector_orthogonal {Digest : Type} [DecidableEq Digest]
    (dig : S → Digest) (x : S) (d₁ d₂ : Option Digest) :
    cmDigestReadProjector S dig x d₁ * cmDigestReadProjector S dig x d₂ =
      if d₁ = d₂ then cmDigestReadProjector S dig x d₁ else 0 := by
  have hdiag :
      diagonal (fun D : PermDatabase S ↦ if (D.1 x).map dig = d₁ then (1 : ℂ) else 0) *
        diagonal (fun D ↦ if (D.1 x).map dig = d₂ then (1 : ℂ) else 0) =
        if d₁ = d₂ then
          diagonal (fun D ↦ if (D.1 x).map dig = d₁ then (1 : ℂ) else 0)
        else 0 := by
    rw [diagonal_mul_diagonal]
    ext D D'
    by_cases he : D = D' <;> by_cases heq : d₁ = d₂ <;>
      by_cases h₁ : (D.1 x).map dig = d₁ <;> by_cases h₂ : (D.1 x).map dig = d₂ <;> simp_all
  calc cmDigestReadProjector S dig x d₁ * cmDigestReadProjector S dig x d₂
      = compressPermAt S x *
          (diagonal (fun D ↦ if (D.1 x).map dig = d₁ then (1 : ℂ) else 0) *
            ((compressPermAt S x * compressPermAt S x) *
              diagonal (fun D ↦ if (D.1 x).map dig = d₂ then (1 : ℂ) else 0))) *
          compressPermAt S x := by simp only [cmDigestReadProjector, Matrix.mul_assoc]
    _ = compressPermAt S x *
          (diagonal (fun D ↦ if (D.1 x).map dig = d₁ then (1 : ℂ) else 0) *
            diagonal (fun D ↦ if (D.1 x).map dig = d₂ then (1 : ℂ) else 0)) *
          compressPermAt S x := by rw [compressPermAt_mul_self, Matrix.one_mul]
    _ = if d₁ = d₂ then cmDigestReadProjector S dig x d₁ else 0 := by
          rw [hdiag]
          split_ifs <;> simp [cmDigestReadProjector]

theorem cmDigestReadProjector_complete {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) (x : S) :
    ∑ d : Option Digest, cmDigestReadProjector S dig x d = 1 := by
  have hdiag : (∑ d : Option Digest, diagonal (fun D : PermDatabase S ↦
      if (D.1 x).map dig = d then (1 : ℂ) else 0)) = 1 := by
    ext D D'
    by_cases he : D = D'
    · subst he; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, he]
  simp only [cmDigestReadProjector, ← Finset.sum_mul, ← Finset.mul_sum, hdiag, Matrix.mul_one,
    compressPermAt_mul_self]

theorem cmDigestReadProjector_kraus_complete {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) (x : S) :
    ∑ d : Option Digest,
      (cmDigestReadProjector S dig x d)ᴴ * cmDigestReadProjector S dig x d = 1 := by
  simp only [cmDigestReadProjector_hermitian, cmDigestReadProjector_orthogonal, ite_true]
  exact cmDigestReadProjector_complete S dig x

/-- Projective classical digest read on `PermDatabase S` as a `Lossless` `SubInstrument` on
`Unit × PermDatabase S`. -/
@[expose]
noncomputable def permReadStep {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) (x : S) :
    SubInstrument (QReg.of Unit × QReg.of (PermDatabase S))
      (QReg.of Unit × QReg.of (PermDatabase S)) (Option Digest) :=
  (SubInstrument.ofKraus (cmDigestReadProjector S dig x)
    (cmDigestReadProjector_kraus_complete S dig x)).reindex
      (Equiv.uniqueProd (QReg.of (PermDatabase S)) Unit).symm
      (Equiv.uniqueProd (QReg.of (PermDatabase S)) Unit).symm

theorem lossless_permReadStep {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) (x : S) : (permReadStep S dig x).Lossless := by
  have hl : (SubInstrument.ofKraus (cmDigestReadProjector S dig x)
      (cmDigestReadProjector_kraus_complete S dig x)).Lossless :=
    DSubInstrument.lossless_ofKraus _ _
  exact hl.reindex _ _

/-- Classical digest read against a fixed permutation `φ : Equiv.Perm S`. -/
@[expose]
noncomputable def permRomReadStep {Digest : Type} (dig : S → Digest) (φ : Equiv.Perm S) (x : S) :
    SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) (Option Digest) :=
  SubInstrument.pure (some (dig (φ x)))

end Oracle

/-! ## Permutation mixed / coherent extraction & recording runtimes -/

section PermRuntimes

variable (S : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]

/-- Mixed two-sided permutation + digest-read oracle signature. -/
abbrev permMixedOracleSpec (Digest : Type) :=
  withReadSpec (qrpmSpec S) S (Option Digest)

/-- Mixed two-sided permutation + full-state read oracle signature (for multi-block sponge checks).
-/
abbrev permMixedFullOracleSpec :=
  withReadSpec (qrpmSpec S) S (Option S)

/-- Port input registers of `cpPermOracle^(Ext)`: `.inl .forward` and `.inl .inverse` on `S × S`,
and `.inr ()` on `SharedTpIC k Cm × Z`. -/
abbrev permExtIn (k : ℕ) (Cm Z : Type) [Fintype Cm] [DecidableEq Cm] [Fintype Z]
    [DecidableEq Z] : PermutationPort ⊕ Unit → QReg :=
  Sum.elim (fun _ : PermutationPort ↦ QReg.of (S × S)) fun _ ↦ QReg.of (SharedTpIC k Cm × Z)

/-- Port input registers of `cpPermOracle^(Record)`. -/
abbrev permRecIn (k : ℕ) (Cm Z Yr : Type) [Fintype Cm] [DecidableEq Cm] [Fintype Z]
    [DecidableEq Z] [Fintype Yr] [DecidableEq Yr] : (PermutationPort ⊕ Unit) ⊕ Unit → QReg :=
  Sum.elim (permExtIn S k Cm Z) fun _ ↦ QReg.of (SharedTpIC k Cm × Yr)

/-- Mixed ordinary/extraction calls (with both `.forward` and `.inverse`) and digest reads. -/
abbrev permMixedExtSpec (k : ℕ) (Cm Digest Z : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] :=
  withReadSpec (EmulatedOracle.cohSpec (permExtIn S k Cm Z)) S (Option Digest)

/-- Mixed ordinary/extraction/record calls and digest reads. -/
abbrev permMixedRecSpec (k : ℕ) (Cm Digest Z Yr : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] [Fintype Yr] [DecidableEq Yr] :=
  withReadSpec (EmulatedOracle.cohSpec (permRecIn S k Cm Z Yr)) S (Option Digest)

/-- Base compressed permutation runtime with CM26 classical digest reads. -/
@[expose, reducible]
noncomputable def permCpMixedRuntime {Digest : Type} [Fintype Digest] [DecidableEq Digest]
    (dig : S → Digest) : QuantumRuntime (permMixedOracleSpec S Digest) :=
  (compressedPermRuntime S).extend (permReadStep S dig)

/-- Base compressed permutation runtime with CM26 classical full-state reads. -/
@[expose, reducible]
noncomputable def permCpFullMixedRuntime : QuantumRuntime (permMixedFullOracleSpec S) :=
  (compressedPermRuntime S).extend (permFullReadStep S)

/-- Reference mixed runtime for a fixed permutation `φ : Equiv.Perm S`. -/
@[expose, reducible]
noncomputable def permRomMixedRuntime {Digest : Type} (dig : S → Digest) (φ : Equiv.Perm S) :
    QuantumRuntime (permMixedOracleSpec S Digest) :=
  (permutationRuntime φ).extend (permRomReadStep S dig φ)

section ExtAndRec

variable {k : ℕ} {Cm Digest Z : Type}
  [Fintype Cm] [DecidableEq Cm] [Fintype Digest] [DecidableEq Digest]
  [Fintype Z] [DecidableEq Z] [AddGroup Z] {Dm : Fin k → Type}
  (ME : SharedMultiExtractor k Cm Dm (PermDatabase S)) (code : TpDCode k Dm Z)

/-- Extend `cpPermOracle S` (retaining both `.forward` and `.inverse`) with `U_ME`. -/
@[expose]
noncomputable def permWithExtract :
    EmulatedOracle (PermutationPort ⊕ Unit) (permExtIn S k Cm Z) :=
  (cpPermOracle S).extend (fun _ ↦ sharedExtractUnitary ME code)
    fun _ ↦ sharedExtractUnitary_mem_unitaryGroup ME code

/-- Mixed runtime over `cpPermOracle S` with `.forward`/`.inverse`, `U_ME`, and digest reads. -/
@[expose, reducible]
noncomputable def permMixedExtractRuntime (dig : S → Digest) :
    QuantumRuntime (permMixedExtSpec S k Cm Digest Z) :=
  (permWithExtract S ME code).coherent.toRuntime.extend (permReadStep S dig)

variable {Yr Cell : Type} [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell]
  [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]

/-- Adjoin `SharedRecReg` initialized to `bot` onto `permWithExtract`. -/
@[expose, reducible]
noncomputable def permWithRecReg (bot : Cell) :
    EmulatedOracle (PermutationPort ⊕ Unit) (permExtIn S k Cm Z) :=
  (permWithExtract S ME code).addRegister (QReg.of (SharedRecReg k Cm Dm Cell))
    (SubState.basis (SharedRecReg.const bot))

/-- Permutation `Record(U)` over `cpPermOracle S` and `ME`. -/
@[expose]
noncomputable def permWithRecord (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    EmulatedOracle ((PermutationPort ⊕ Unit) ⊕ Unit) (permRecIn S k Cm Z Yr) :=
  (permWithRecReg S ME code bot).extend (fun _ ↦ sharedRecordUnitary U)
    fun _ ↦ sharedRecordUnitary_mem_unitaryGroup hU

/-- Permutation `Record(MultiExtract', U)` over `cpPermOracle S` and `ME`. -/
@[expose]
noncomputable def permWithRecordME (bot : Cell) (U : Matrix (Yr × Cell) (Yr × Cell) ℂ)
    (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    EmulatedOracle ((PermutationPort ⊕ Unit) ⊕ Unit) (permRecIn S k Cm Z Yr) :=
  (permWithRecReg S ME code bot).extend (fun _ ↦ sharedRecordMEUnitary ME U)
    fun _ ↦ sharedRecordMEUnitary_mem_unitaryGroup ME hU

/-- Frame a digest read past `SharedRecReg`. -/
@[expose]
noncomputable def permRecordingRead (dig : S → Digest) (x : S) :
    SubInstrument (QReg.of Unit × (QReg.of (PermDatabase S) × QReg.of (SharedRecReg k Cm Dm Cell)))
      (QReg.of Unit × (QReg.of (PermDatabase S) × QReg.of (SharedRecReg k Cm Dm Cell)))
      (Option Digest) :=
  ((permReadStep S dig x).frame (QReg.of (SharedRecReg k Cm Dm Cell))).reindex
    (Equiv.prodAssoc (QReg.of Unit) (QReg.of (PermDatabase S)) _)
    (Equiv.prodAssoc (QReg.of Unit) (QReg.of (PermDatabase S)) _)

/-- Recording runtime in `Record(U)` over `cpPermOracle S`. -/
@[expose, reducible]
noncomputable def permMixedRecordRuntime (dig : S → Digest) (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    QuantumRuntime (permMixedRecSpec S k Cm Digest Z Yr) :=
  (permWithRecord S ME code bot U hU).coherent.toRuntime.extend (permRecordingRead S dig)

/-- Recording runtime in `Record(MultiExtract', U)` over `cpPermOracle S`. -/
@[expose, reducible]
noncomputable def permMixedRecordMERuntime (dig : S → Digest) (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    QuantumRuntime (permMixedRecSpec S k Cm Digest Z Yr) :=
  (permWithRecordME S ME code bot U hU).coherent.toRuntime.extend (permRecordingRead S dig)

/-- Total ordinary permutation mass (`.forward` + `.inverse`) plus read trace in `Record(U)`. -/
@[expose]
noncomputable def permRecordVCWeight (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ) :
    ∀ p, Matrix ((permMixedRecSpec S k Cm Digest Z Yr).In p ×
      (permWithRecord S ME code bot U hU).S)
      ((permMixedRecSpec S k Cm Digest Z Yr).In p ×
      (permWithRecord S ME code bot U hU).S) ℂ → ℝ≥0∞ :=
  QuantumRuntime.withReadWeight fun _ σ ↦
    ENNReal.ofReal (MatrixMap.conj
      ((permWithRecord S ME code bot U hU).indexProj (.inl (.inl .forward))) σ).trace.re +
    ENNReal.ofReal (MatrixMap.conj
      ((permWithRecord S ME code bot U hU).indexProj (.inl (.inl .inverse))) σ).trace.re

/-- Extraction or recording index mass in `Record(U)`; reads contribute zero. -/
@[expose]
noncomputable def permRecordIndexWeight (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ)
    (i : (PermutationPort ⊕ Unit) ⊕ Unit) :
    ∀ p, Matrix ((permMixedRecSpec S k Cm Digest Z Yr).In p ×
      (permWithRecord S ME code bot U hU).S)
      ((permMixedRecSpec S k Cm Digest Z Yr).In p ×
      (permWithRecord S ME code bot U hU).S) ℂ → ℝ≥0∞
  | .inl _, σ => ENNReal.ofReal (MatrixMap.conj
      ((permWithRecord S ME code bot U hU).indexProj i) σ).trace.re
  | .inr _, _ => 0

end ExtAndRec

end PermRuntimes

/-! ## Classical digest checks and shape-dependent permutation challengers -/

section PermCalls

variable {S Digest : Type} {k : ℕ} {Cm Z : Type}
  [Fintype S] [DecidableEq S] [Fintype Digest] [DecidableEq Digest]
  [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] {Dm : Fin k → Type}

/-- Read a digest address `t : S` from the mixed permutation read port. -/
@[expose]
noncomputable def permCheckedRead (B : QReg) (t : S) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B (Option Digest) :=
  QuantumComp₂.bind (QComp.act (B := QReg.of (Unit × B))
    (SubInstrument.relabel (Equiv.uniqueProd B Unit).symm)) fun _ ↦
    QuantumComp₂.bind (QuantumComp₂.query (spec := permMixedExtSpec S k Cm Digest Z)
      (.inr t) B (Equiv.refl (Unit × B))) fun a ↦
      QuantumComp₂.bind (QComp.act (SubInstrument.relabel (Equiv.uniqueProd B Unit))) fun _ ↦
        QuantumComp₂.pure a

/-- Uniform coins plus digest-read calls over `S →ₒ Digest`. -/
@[expose]
noncomputable def permCheckedOracleImpl (B : QReg) :
    QueryImpl (unifSpec + (S →ₒ Digest))
      (OptionT (QComp (permMixedExtSpec S k Cm Digest Z) B B)) :=
  (⟨fun n ↦ OptionT.mk (some <$> QComp.coinImpl (permMixedExtSpec S k Cm Digest Z) B n)⟩ :
    QueryImpl unifSpec (OptionT (QComp (permMixedExtSpec S k Cm Digest Z) B B))) +
    (⟨fun t ↦ OptionT.mk (permCheckedRead B t)⟩ :
      QueryImpl (S →ₒ Digest) (OptionT (QComp (permMixedExtSpec S k Cm Digest Z) B B)))

/-- Run a classical verification algorithm against `permCheckedRead`. -/
@[expose]
noncomputable def permRunClassicalChecked {α : Type} (B : QReg)
    (p : OracleComp (unifSpec + (S →ₒ Digest)) α) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B (Option α) :=
  (simulateQ (permCheckedOracleImpl B) p).run

/-- Decoded output of a permutation extraction port reading. -/
@[expose]
noncomputable def permReadExtract (code : TpDCode k Dm Z) (tic : SharedTpIC k Cm) :
    (Σ i : PermutationPort ⊕ Unit, permExtIn S k Cm Z i) → Option (TpDLen k Dm tic.1)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr _, m⟩ => code.decodeAt tic.1 (m : SharedTpIC k Cm × Z).2

/-- Coherent extraction call on `⟨.inr (), (tic, 0)⟩`. -/
@[expose]
noncomputable def permExtractQuery [AddGroup Z] (code : TpDCode k Dm Z) (B : QReg)
    (tic : SharedTpIC k Cm) :
    QComp (EmulatedOracle.cohSpec (permExtIn S k Cm Z)) B B (Option (TpDLen k Dm tic.1)) :=
  QComp.callBasis (spec := EmulatedOracle.cohSpec (permExtIn S k Cm Z)) () B
    (⟨.inr (), ((tic, 0) : SharedTpIC k Cm × Z)⟩ :
      Σ i : PermutationPort ⊕ Unit, permExtIn S k Cm Z i)
    fun o _ ↦ permReadExtract code tic o

end PermCalls

section PermChallengers

variable {S Digest Msg Cm Shape Plain Stmt Z : Type} {k : ℕ}
  [Fintype S] [DecidableEq S] [Fintype Digest] [DecidableEq Digest]
  [Fintype Msg] [DecidableEq Msg] [Fintype Cm] [DecidableEq Cm]
  [Fintype Shape] [DecidableEq Shape] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (F : ShapedVCFamily k S Digest Msg Cm Shape)

/-- Run `(F.vc i σ).check cm ans pf` against `permCheckedRead`. -/
@[expose]
noncomputable def permShapedCheckAt (B : QReg) (i : Fin k) (σ : Shape) (cm : Cm)
    (ans : PartialVec (F.len i σ) Msg) (pf : F.Pf i σ) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B Bool := do
  let result ← permRunClassicalChecked B ((F.vc i σ).check cm ans pf)
  pure (result.getD false)

/-- Check all positions in `W` at dynamic shapes `σ` against `permCheckedRead`. -/
@[expose]
noncomputable def permShapedCheckAllIn (B : QReg) (W : Finset (Fin k))
    (σ : Fin k → Shape) (cm : Fin k → Cm) (ans : ∀ i, PartialVec (F.len i (σ i)) Msg)
    (pf : ∀ i, F.Pf i (σ i)) : QComp (permMixedExtSpec S k Cm Digest Z) B B Bool :=
  QComp.allIn W fun i ↦ permShapedCheckAt F B i (σ i) (cm i) (ans i) (pf i)

/-- Shape-dependent P3 challenger over `permMixedExtSpec`. -/
@[expose]
noncomputable def permShapedExtractChallenger (code : TpDCode k (ShapedDm F) Z) (hk : 1 ≤ k)
    (n : ℕ) (c : SharedExtractClaim k Cm) (B : QReg) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B Bool :=
  QuantumComp₂.bind (QuantumComp.liftOrdinary
    (permExtractQuery code B (SharedTpIC.full hk c.cm))) fun
    | none => QuantumComp₂.pure false
    | some tdm =>
      (QComp.pi fun i : Fin k ↦
        shapedOpenAt F B i (tdm i).1 (tdm i).2.1.dom (tdm i).2.2).bind fun pf ↦
        (QComp.allIn c.W fun i ↦
          permShapedCheckAt F B i (tdm i).1 (c.cm i) (tdm i).2.1 (pf i)).bind fun b ↦
          QuantumComp₂.pure (!b && decide (c.W.card ≤ n))

/-- Finishing step of the shape-dependent P4 challenger over `permMixedExtSpec`. -/
@[expose]
noncomputable def permShapedOfflineFinish {rule : ShapedRule k Cm Plain Stmt Shape}
    (ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool)
    (hk : 1 ≤ k) (qs : ℕ) (c : ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule)
    (B : QReg)
    (r : Bool × Option (TpDLen k (ShapedDm F) (TupleLen.full hk)) × Bool) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B Bool :=
  match r.2.1 with
  | none => QuantumComp₂.pure false
  | some tdm =>
    (shapedAnyMismatch B c tdm).bind fun mm ↦
      QuantumComp₂.pure (r.1 && r.2.2 && ivAccept hk c && mm &&
        decide (∑ i, (c.ans i).dom.card ≤ qs))

/-- Shape-dependent P4 challenger over `permMixedExtSpec`. -/
@[expose]
noncomputable def permShapedOfflineChallenger (rule : ShapedRule k Cm Plain Stmt Shape)
    (ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool)
    (code : TpDCode k (ShapedDm F) Z) (hk : 1 ≤ k) (qs : ℕ)
    (c : ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule) (B : QReg) :
    QComp (permMixedExtSpec S k Cm Digest Z) B B Bool :=
  (permShapedCheckAllIn F B c.W (rule.atFull c.stmt? c.cm) c.cm c.ans c.pf).bind fun b₁ ↦
    QuantumComp₂.bind (QuantumComp.liftOrdinary
      (permExtractQuery code B (SharedTpIC.full hk c.cm))) fun otdm ↦
      (permShapedCheckAllIn F B c.Wᶜ (rule.atFull c.stmt? c.cm) c.cm c.ans c.pf).bind fun b₂ ↦
        permShapedOfflineFinish F ivAccept hk qs c B (b₁, otdm, b₂)

end PermChallengers

/-! ## Permutation-database shape-dependent Merkle extractor and properties P1–P5 -/

section PermME

variable {S Digest LeafRole Msg Stmt : Type} {k plainLen dmax : ℕ}

/-- View a partial permutation database `D : PermDatabase S` as a partial digest table
`S → Option Digest` through `dig : S → Digest`. -/
@[expose]
def digestTable (dig : S → Digest) (D : PermDatabase S) : S → Option Digest :=
  fun x ↦ (D.apply x).map dig

/-- Shape-dependent schedule over `PermDatabase S`: `hasTree` and `depth` at position `i` depend
only on statement metadata `Option Stmt` (extracted from position `0` in `PermDatabase S` by
`ivExtract`), strictly earlier commitments `pre`, and current plain scalars. Position `0` does not
depend on `stmt?`. -/
structure PermRoundShapeRule (S Digest Msg Stmt : Type) (k plainLen dmax : ℕ) where
  /-- Whether round `i` carries a Merkle root. -/
  hasTree : Option Stmt → (i : Fin k) → (Fin i.1 → RoundCm Msg Digest plainLen) →
    (Fin plainLen → Msg) → Bool
  /-- Tree depth at round `i` when `hasTree = true`. -/
  depth : Option Stmt → (i : Fin k) → (Fin i.1 → RoundCm Msg Digest plainLen) →
    (Fin plainLen → Msg) → ℕ
  /-- Every active tree depth is bounded by `dmax`. -/
  depth_le : ∀ stmt? i pre plain, hasTree stmt? i pre plain = true →
    depth stmt? i pre plain ≤ dmax
  /-- Position `0`'s tree presence does not depend on `stmt?`. -/
  hasTree0_indep : ∀ (hk : 0 < k) s₁ s₂ pre plain,
    hasTree s₁ ⟨0, hk⟩ pre plain = hasTree s₂ ⟨0, hk⟩ pre plain
  /-- Position `0`'s depth does not depend on `stmt?`. -/
  depth0_indep : ∀ (hk : 0 < k) s₁ s₂ pre plain,
    depth s₁ ⟨0, hk⟩ pre plain = depth s₂ ⟨0, hk⟩ pre plain
  /-- Extract statement metadata from position `0`'s commitment in `PermDatabase S`. -/
  ivExtract : RoundCm Msg Digest plainLen → PermDatabase S → Option Stmt

namespace PermRoundShapeRule

/-- Convert a `PermRoundShapeRule` into `RoundShape dmax`. -/
@[expose]
def toShape (rule : PermRoundShapeRule S Digest Msg Stmt k plainLen dmax)
    (stmt? : Option Stmt) (i : Fin k) (pre : Fin i.1 → RoundCm Msg Digest plainLen)
    (plain : Fin plainLen → Msg) : RoundShape dmax :=
  let ht := rule.hasTree stmt? i pre plain
  let d := min (rule.depth stmt? i pre plain) dmax
  (ht, ⟨d, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- Forgetful projection to `Quantum.ShapedRule`. -/
@[expose]
def toShapedRule (rule : PermRoundShapeRule S Digest Msg Stmt k plainLen dmax) :
    ShapedRule k (RoundCm Msg Digest plainLen) (Fin plainLen → Msg) Stmt (RoundShape dmax) where
  plainOf := Prod.fst
  shapeAt := rule.toShape

end PermRoundShapeRule

/-- Statement-IV binding contract for `PermRoundShapeRule`: whenever `digestTable dig D` is
collision-free, `ivValid` accepts `(stmt?, ans₀)`, and position `0`'s check passes in
`digestTable dig D`, `rule.ivExtract cm₀ D` recovers `stmt?`. -/
@[expose]
def PermRoundIVSound [DecidableEq S] [DecidableEq Digest] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding S LeafRole Unit Msg Digest) (role : Fin k → LeafRole)
    (dig : S → Digest) (rule : PermRoundShapeRule S Digest Msg Stmt k plainLen dmax)
    (ivValid : ∀ (_hk : 1 ≤ k) (_stmt? : Option Stmt) (_cm₀ : RoundCm Msg Digest plainLen)
      (σ₀ : RoundShape dmax), PartialVec (roundLenOf plainLen σ₀) Msg → Bool) : Prop :=
  ∀ (hk : 1 ≤ k) (D : PermDatabase S), digestTable dig D ∈ UnsaltedMerkle.collisionFree →
    ∀ (stmt? : Option Stmt) (cm₀ : RoundCm Msg Digest plainLen)
      (ans₀ : PartialVec (roundLenOf plainLen
        (rule.toShapedRule.atFull stmt? (fun _ ↦ cm₀) ⟨0, hk⟩)) Msg)
      (pf₀ : RoundPf Digest (rule.toShapedRule.atFull stmt? (fun _ ↦ cm₀) ⟨0, hk⟩)),
      ivValid hk stmt? cm₀ (rule.toShapedRule.atFull stmt? (fun _ ↦ cm₀) ⟨0, hk⟩) ans₀ = true →
      roundCheckOn enc role ⟨0, hk⟩ _ (digestTable dig D) cm₀ ans₀ pf₀ = true →
      rule.ivExtract cm₀ D = stmt?

/-- Shape-dependent shared-database unsalted Merkle + identity extractor reading directly from
`PermDatabase S` via `digestTable dig D`. -/
@[expose]
def permMerkleMultiExtract [DecidableEq S]
    [Zero Digest] [Fintype Digest] [LinearOrder Digest] [DecidableEq Digest]
    [Fintype Msg] [LinearOrder Msg] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding S LeafRole Unit Msg Digest)
    (role : Fin k → LeafRole) (dig : S → Digest)
    (rule : PermRoundShapeRule S Digest Msg Stmt k plainLen dmax) :
    SharedMultiExtractor k (RoundCm Msg Digest plainLen)
      (ShapedDm (roundShapedFamily (Y := Digest) (Msg := Msg) k plainLen dmax enc role))
      (PermDatabase S) where
  extract tic D i := by
    let j : Fin k := Fin.castLE tic.1.len_le i
    let stmt? := rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D
    let σ := rule.toShapedRule.atTuple stmt? tic i
    refine ⟨σ, ?_⟩
    change PartialVec (roundLenOf plainLen σ) Msg × RoundTd Digest σ
    unfold roundLenOf RoundTd
    split_ifs with ht
    · let ext := UnsaltedMerkle.extract enc (role j) σ.2.1 (tic.2 i).2 (digestTable dig D)
      let m : PartialVec (plainLen + 2 ^ σ.2.1) Msg :=
        Fin.addCases (fun a ↦ some ((tic.2 i).1 a)) ext.1
      exact (m, ((), ext.2))
    · exact (fun a ↦ some ((tic.2 i).1 a), ())

/-- The shape-dependent permutation-database Merkle multi-extractor satisfies
`SharedMultiExtractor.Admissible` (`prefix_eq`). -/
theorem permMerkleMultiExtract_admissible [DecidableEq S]
    [Zero Digest] [Fintype Digest] [LinearOrder Digest] [DecidableEq Digest]
    [Fintype Msg] [LinearOrder Msg] [DecidableEq Msg]
    (enc : MerkleTreeHashing.QueryEncoding S LeafRole Unit Msg Digest)
    (role : Fin k → LeafRole) (dig : S → Digest)
    (rule : PermRoundShapeRule S Digest Msg Stmt k plainLen dmax) :
    (permMerkleMultiExtract enc role dig rule).Admissible where
  prefix_eq _ _ _ _ _ := rfl

end PermME

/-- Output register for permutation P2 query commutation. -/
abbrev PermComOut (S : Type) (k : ℕ) (Cm Z : Type) [Fintype S] [DecidableEq S]
    [Fintype Cm] [DecidableEq Cm] [Fintype Z] [DecidableEq Z] (Env : QReg) : QReg :=
  QReg.of (((S × S) × (SharedTpIC k Cm × Z)) × Env)

/-- Output register for permutation P2 digest-read commutation. -/
abbrev PermReadComOut (k : ℕ) (Cm Z : Type) [Fintype Cm] [DecidableEq Cm]
    [Fintype Z] [DecidableEq Z] (Env : QReg) : QReg :=
  QReg.of ((SharedTpIC k Cm × Z) × Env)

section PermProperties

variable (S : Type) {k : ℕ} {Digest Msg Z : Type}
  [Fintype S] [DecidableEq S] [AddCommGroup S]
  [Fintype Digest] [DecidableEq Digest]
  [Fintype Z] [DecidableEq Z] [AddGroup Z]

/-- **Perm P1**: two-sided `cpPermOracle` with CM26 digest reads simulates the uniform random
permutation mixed runtime within `κsim t`. -/
@[expose]
def PermMixedSimulates (dig : S → Digest) (κsim : ℕ → ℝ≥0∞) : Prop :=
  SimulatesQRPM.{v, w} S (compressedPermRuntime S) κsim ∧
  ∀ (t : ℕ) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v} (permMixedOracleSpec S Digest) W A)
    (f : (Σ u, W u) → Bool) (ρ : SubState A), x.IsTotalQueryBound t →
    (permCpMixedRuntime S dig).evalDistMap .instruments x ρ f {true} ≤
        mixedLawWith (StdSimplex.barycenter : StdSimplex ℝ (Equiv.Perm S))
          (fun φ ↦ permRomMixedRuntime S dig φ) .instruments x ρ (fun _ ↦ f) {true} + κsim t ∧
      mixedLawWith (StdSimplex.barycenter : StdSimplex ℝ (Equiv.Perm S))
          (fun φ ↦ permRomMixedRuntime S dig φ) .instruments x ρ (fun _ ↦ f) {true} ≤
        (permCpMixedRuntime S dig).evalDistMap .instruments x ρ f {true} + κsim t

variable {Cm : Type} [Fintype Cm] [DecidableEq Cm] {Dm : Fin k → Type}
  (ME : SharedMultiExtractor k Cm Dm (PermDatabase S)) (code : TpDCode k Dm Z)

/-- Commutation defect `U_ME cpO_p − cpO_p U_ME` for `p ∈ {.forward, .inverse}`. -/
@[expose]
noncomputable def permComDefect (p : PermutationPort) (Env : QReg) :
    Matrix (PermComOut S k Cm Z Env × QReg.of (PermDatabase S))
      (PermComOut S k Cm Z Env × QReg.of (PermDatabase S)) ℂ :=
  onFactor (slotSnd₃ (S × S) (SharedTpIC k Cm × Z) Env (PermDatabase S))
      (sharedExtractUnitary ME code) *
    onFactor (slotFst₃ (S × S) (SharedTpIC k Cm × Z) Env (PermDatabase S))
      ((cpPermOracle S).U p) -
  onFactor (slotFst₃ (S × S) (SharedTpIC k Cm × Z) Env (PermDatabase S))
      ((cpPermOracle S).U p) *
    onFactor (slotSnd₃ (S × S) (SharedTpIC k Cm × Z) Env (PermDatabase S))
      (sharedExtractUnitary ME code)

/-- Squared query commutation defect in `permMixedExtractRuntime` for port `p`. -/
@[expose]
noncomputable def permComError (dig : S → Digest) (p : PermutationPort) {A Env : QReg}
    {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (permMixedExtSpec S k Cm Digest Z) A
      (PermComOut S k Cm Z Env) α) (ρ : SubState A) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (permComDefect S ME code p Env *
    (show Matrix (PermComOut S k Cm Z Env × QReg.of (PermDatabase S))
        (PermComOut S k Cm Z Env × QReg.of (PermDatabase S)) ℂ from
      ((permMixedExtractRuntime S ME code dig).jointPost₂ .instruments x ρ a).matrix) *
    (permComDefect S ME code p Env)ᴴ).trace.re

/-- Digest-read / extraction defect `J U_ME − U_ME J` using `cmDigestReadProjector`. -/
@[expose]
noncomputable def permReadComDefect (dig : S → Digest) (Env : QReg) (c : S)
    (d : Option Digest) :
    Matrix (PermReadComOut k Cm Z Env × QReg.of (PermDatabase S))
      (PermReadComOut k Cm Z Env × QReg.of (PermDatabase S)) ℂ :=
  let U := onFactor (slotFst (SharedTpIC k Cm × Z) Env (PermDatabase S))
    (sharedExtractUnitary ME code)
  let J := (1 : Matrix (PermReadComOut k Cm Z Env) (PermReadComOut k Cm Z Env) ℂ) ⊗ₖ
    cmDigestReadProjector S dig c d
  J * U - U * J

/-- Squared digest-read / extraction commutation error. -/
@[expose]
noncomputable def permReadComError (dig : S → Digest) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (permMixedExtSpec S k Cm Digest Z) A
      (PermReadComOut k Cm Z Env) α) (ρ : SubState A) (c : α → S) : ℝ≥0∞ :=
  ∑' l, ∑ d, ENNReal.ofReal (permReadComDefect S ME code dig Env (c l) d *
    (show Matrix (PermReadComOut k Cm Z Env × QReg.of (PermDatabase S))
        (PermReadComOut k Cm Z Env × QReg.of (PermDatabase S)) ℂ from
      ((permMixedExtractRuntime S ME code dig).jointPost₂ .instruments x ρ l).matrix) *
    (permReadComDefect S ME code dig Env (c l) d)ᴴ).trace.re

/-- **Perm P2**: commutation bound for `U_ME` against both `.forward` and `.inverse` of
`cpPermOracle S` and against CM26 classical digest reads. -/
@[expose]
def PermComBound (dig : S → Digest) (κcom : ℕ → ℝ≥0∞) : Prop :=
  (∀ (p : PermutationPort) (t : ℕ) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (permMixedExtSpec S k Cm Digest Z) A
      (PermComOut S k Cm Z Env) α) (ρ : SubState A),
    x.IsTotalQueryBound t → permComError S ME code dig p x ρ ≤ κcom t) ∧
  (∀ (t : ℕ) {A Env : QReg} {α : Type w}
    (x : QuantumComp₂ LocalSig.instruments.{v} (permMixedExtSpec S k Cm Digest Z) A
      (PermReadComOut k Cm Z Env) α) (ρ : SubState A) (c : α → S),
    x.IsTotalQueryBound t → permReadComError S ME code dig x ρ c ≤ κcom t)

section PermP3P4

variable {Shape Plain Stmt : Type} [Fintype Shape] [DecidableEq Shape]
  [Fintype Msg] [DecidableEq Msg]
  (F : ShapedVCFamily k S Digest Msg Cm Shape)

/-- **Perm P3**: shape-dependent multi-extraction correctness over `cpPermOracle S` (adversary with
`.forward`, `.inverse`, and extraction; verifier checking via `permCheckedRead`). -/
@[expose]
def PermExtractionCorrect (dig : S → Digest)
    (ME : SharedMultiExtractor k Cm (ShapedDm F) (PermDatabase S))
    (code : TpDCode k (ShapedDm F) Z)
    (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (hk : 1 ≤ k) (t n : ℕ) (wVC wME : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v}
      (EmulatedOracle.cohSpec (permExtIn S k Cm Z)) W A)
    (claim : ∀ u, W u → SharedExtractClaim k Cm) (ρ : SubState A),
    n ≤ k → x.IsQueryBound (fun _ ↦ t) →
    (permWithExtract S ME code).totalMass .instruments x
        (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inl .forward) +
      (permWithExtract S ME code).totalMass .instruments x
        (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inl .inverse) ≤ wVC →
    (permWithExtract S ME code).totalMass .instruments x
      (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inr ()) ≤ wME →
    (permMixedExtractRuntime S ME code dig).evalDistMap .instruments
      (experiment x.liftOrdinary fun u y ↦
        permShapedExtractChallenger F code hk n (claim u y) u) ρ Sigma.snd {true} ≤ κ t wVC wME n

/-- **Perm P4**: shape-dependent offline extractability over `cpPermOracle S`. -/
@[expose]
def PermOfflineExtractable (rule : ShapedRule k Cm Plain Stmt Shape)
    (ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool)
    (dig : S → Digest)
    (ME : SharedMultiExtractor k Cm (ShapedDm F) (PermDatabase S))
    (code : TpDCode k (ShapedDm F) Z)
    (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (hk : 1 ≤ k) (t qs : ℕ) (wVC wME : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v}
      (EmulatedOracle.cohSpec (permExtIn S k Cm Z)) W A)
    (claim : ∀ u, W u → ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule) (ρ : SubState A),
    x.IsQueryBound (fun _ ↦ t) →
    (permWithExtract S ME code).totalMass .instruments x
        (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inl .forward) +
      (permWithExtract S ME code).totalMass .instruments x
        (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inl .inverse) ≤ wVC →
    (permWithExtract S ME code).totalMass .instruments x
      (ρ.matrix ⊗ₖ (cpPermOracle S).init.matrix) (.inr ()) ≤ wME →
    (permMixedExtractRuntime S ME code dig).evalDistMap .instruments
      (experiment x.liftOrdinary fun u y ↦
        permShapedOfflineChallenger F rule ivAccept code hk qs (claim u y) u) ρ Sigma.snd
      {true} ≤ κ t wVC wME qs

end PermP3P4

/-- **Perm P5**: online indistinguishability over `cpPermOracle S` with `.forward`, `.inverse`,
reads, extraction, and recording. -/
@[expose]
def PermOnlineIndistinguishable [∀ i, Fintype (Dm i)] [∀ i, DecidableEq (Dm i)]
    (dig : S → Digest) (κ : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ (Yr Cell : Type) [Fintype Yr] [DecidableEq Yr] [Fintype Cell] [DecidableEq Cell] (bot : Cell)
    (U : Matrix (Yr × Cell) (Yr × Cell) ℂ) (hU : U ∈ unitaryGroup (Yr × Cell) ℂ)
    (t : ℕ) (wVC wME wRec : ℝ≥0∞) {A : QReg} {W : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v} (permMixedRecSpec S k Cm Digest Z Yr) W A)
    (f : (Σ u, W u) → Bool) (ρ : SubState A),
    x.IsTotalQueryBound t →
    (permMixedRecordRuntime S ME code dig bot U hU).totalWeight .instruments
      (permRecordVCWeight S ME code bot U hU) x
      (ρ.matrix ⊗ₖ (permWithRecord S ME code bot U hU).init.matrix) ≤ wVC →
    (permMixedRecordRuntime S ME code dig bot U hU).totalWeight .instruments
      (permRecordIndexWeight S ME code bot U hU (.inl (.inr ()))) x
      (ρ.matrix ⊗ₖ (permWithRecord S ME code bot U hU).init.matrix) ≤ wME →
    (permMixedRecordRuntime S ME code dig bot U hU).totalWeight .instruments
      (permRecordIndexWeight S ME code bot U hU (.inr ())) x
      (ρ.matrix ⊗ₖ (permWithRecord S ME code bot U hU).init.matrix) ≤ wRec →
    (permMixedRecordRuntime S ME code dig bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) ≤
      (permMixedRecordMERuntime S ME code dig bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) + κ t wVC wME wRec ^ (2⁻¹ : ℝ) ∧
    (permMixedRecordMERuntime S ME code dig bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) ≤
      (permMixedRecordRuntime S ME code dig bot U hU).evalDistMap .instruments x ρ f
        {true} ^ (2⁻¹ : ℝ) + κ t wVC wME wRec ^ (2⁻¹ : ℝ)

/-- Shape-dependent two-sided QRPM multi-extractability directly over `cpPermOracle S` and `ME`,
bundling `Admissible` (`prefix_eq`) and P1–P5 without assuming `OraclesCommute`. -/
structure PermIsMultiExtractableWith {Shape Plain Stmt : Type}
    [Fintype Shape] [DecidableEq Shape] [Fintype Msg] [DecidableEq Msg]
    (F : ShapedVCFamily k S Digest Msg Cm Shape) (rule : ShapedRule k Cm Plain Stmt Shape)
    (ivAccept : ∀ (_hk : 1 ≤ k), ShapedOpeningClaim k Cm Msg Plain Stmt Shape F rule → Bool)
    (dig : S → Digest) (ME : SharedMultiExtractor k Cm (ShapedDm F) (PermDatabase S))
    (code : TpDCode k (ShapedDm F) Z) (κ : MEErrors) : Prop where
  /-- Admissibility without `eq_bot_of_not_injective`: prefix consistency for all tuples. -/
  admissible : ME.Admissible
  /-- P1: two-sided QRPM simulation with CM26 digest reads. -/
  sim : PermMixedSimulates.{v, w} S dig κ.sim
  /-- P2: commutation bound against `.forward`, `.inverse`, and CM26 digest reads. -/
  com : PermComBound.{v, w} S ME code dig κ.com
  /-- P3: shape-dependent multi-extraction correctness over `cpPermOracle S`. -/
  extract : PermExtractionCorrect.{v, w} S F dig ME code κ.extract
  /-- P4: shape-dependent offline extractability over `cpPermOracle S`. -/
  offline : PermOfflineExtractable.{v, w} S F rule ivAccept dig ME code κ.offline
  /-- P5: online indistinguishability over `cpPermOracle S`. -/
  online : PermOnlineIndistinguishable.{v, w} S ME code dig κ.online

end PermProperties

/-! ## Open target statement (Q1b): shape-dependent Merkle multi-extractability in QRPM -/

section TargetQ1b

/-- **Permuted-digest Merkle error bundle** parameterized by root count `kc` and universal
constants `c₁..c₄` and `cCap`, matching `leanvm-pq-soundness` §7.5(b) and `sharedMerkleErrors`
(`kc + 2` in `online` and `kc + 2 * t` in `com`). Use `kc + 1` when the statement-IV commitment
shares the same oracle and length class as the Merkle trees. -/
@[expose]
noncomputable def permMerkleErrors (NS Ncap Ndig kc dmax : ℕ)
    (c₁ c₂ c₃ c₄ cCap : ℝ) : MEErrors where
  sim := fun t ↦ min 1 (cm26SimError NS (2 * t) + ENNReal.ofReal cCap * (t ^ 3 : ℕ) / Ncap)
  com := fun t ↦ min 4 (ENNReal.ofReal c₄ * ((kc + 2 * t : ℕ) : ℝ≥0∞) / Ndig)
  extract := fun _ _ _ n ↦ min 1 (ENNReal.ofReal c₁ * (n * 2 ^ dmax : ℕ) / Ndig)
  offline := fun t wVC _ qs ↦
    min 1 (ENNReal.ofReal c₃ * min wVC t * (t ^ 2 : ℕ) / Ndig +
      ENNReal.ofReal c₂ * (qs * (dmax + 1) : ℕ) / Ndig)
  online := fun t wVC _ _ ↦
    min 1 (ENNReal.ofReal c₃ * (kc + 2 : ℝ≥0∞) * min wVC t * (t ^ 2 : ℕ) / Ndig)

/-- Lift a permutation `φ : Equiv.Perm S` and digest map `dig : S → Digest` into the hash
function `fun x ↦ dig (φ x)`. -/
@[expose]
def permHashFun {S Digest : Type} (dig : S → Digest) (φ : Equiv.Perm S) : S → Digest :=
  fun x ↦ dig (φ x)

open scoped Classical in
/-- **Target (Q1b, shape-dependent QRPM online multi-extraction directly over `cpPermOracle S` and
`permMerkleMultiExtract`)**:

For universal constants `c₁, c₂, c₃, c₄, cCap > 0`, for any finite group `S` with splitting
`split : S ≃ Rate × Cap`, regular digest projection `dig : S → Digest` (`|S| = Ndig * Ncap`),
shared-node unsalted Merkle encoding `enc`, and shape-dependent schedule `rule` (with at most `kc`
trees per tuple and depths bounded by `dmax`), `cpPermOracle S` and `permMerkleMultiExtract`
directly satisfy `PermIsMultiExtractableWith` with bounds `permMerkleErrors`. -/
theorem perm_merkle_multiExtractable_target :
    ∃ c₁ c₂ c₃ c₄ cCap : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < cCap ∧
      ∀ (S Rate Cap Digest LeafRole Msg Stmt Z : Type)
        [Fintype S] [DecidableEq S] [AddCommGroup S]
        [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
        [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
        [Fintype Digest] [LinearOrder Digest] [AddCommGroup Digest]
        [Fintype Msg] [LinearOrder Msg] [DecidableEq Msg]
        [DecidableEq Stmt]
        [Fintype Z] [DecidableEq Z] [AddGroup Z]
        {k plainLen kc dmax : ℕ}
        (_split : S ≃ Rate × Cap)
        (dig : S → Digest)
        (_hreg : ∀ d : Digest, (Finset.univ.filter fun s ↦ dig s = d).card =
          Fintype.card S / Fintype.card Digest)
        (enc : MerkleTreeHashing.QueryEncoding S LeafRole Unit Msg Digest)
        (role : Fin k → LeafRole)
        (rule : PermRoundShapeRule S Digest Msg Stmt k plainLen dmax)
        (ivValid : ∀ (_hk : 1 ≤ k) (_stmt? : Option Stmt) (_cm₀ : RoundCm Msg Digest plainLen)
          (σ₀ : RoundShape dmax), PartialVec (roundLenOf plainLen σ₀) Msg → Bool)
        (_hiv : PermRoundIVSound enc role dig rule ivValid)
        (_hkc : ∀ (stmt? : Option Stmt) (cm : Fin k → RoundCm Msg Digest plainLen),
          (Finset.univ.filter fun i : Fin k ↦
            (rule.toShapedRule.atFull stmt? cm i).1 = true).card ≤ kc)
        (code : TpDCode k (ShapedDm (roundShapedFamily (Y := Digest) (Msg := Msg) k plainLen dmax
          enc role)) Z),
        PermIsMultiExtractableWith.{v, w} S
          (roundShapedFamily (Y := Digest) (Msg := Msg) k plainLen dmax enc role)
          rule.toShapedRule
          (fun hk c ↦ ivValid hk c.stmt? (c.cm ⟨0, hk⟩)
            (rule.toShapedRule.atFull c.stmt? c.cm ⟨0, hk⟩) (c.ans ⟨0, hk⟩))
          dig (permMerkleMultiExtract enc role dig rule) code
          (permMerkleErrors (Fintype.card S) (Fintype.card Cap) (Fintype.card Digest) kc dmax
            c₁ c₂ c₃ c₄ cCap) := by
  sorry

end TargetQ1b

/-! ## Multi-block capacity-chained sponge absorption, extraction, and binding (Q1b) -/

section MultiBlockSponge

section SpongeDefs

variable {S Rate Cap Digest : Type}

/-- Single capacity-chained XOR sponge step along `split : S ≃ Rate × Cap` and permutation
transition `π : S → S`: XOR `b : Rate` into the current rate and apply `π`. -/
@[expose]
def spongeAbsorbStep (split : S ≃ Rate × Cap) [Add Rate] (π : S → S)
    (st : Rate × Cap) (b : Rate) : Rate × Cap :=
  split (π (split.symm (st.1 + b, st.2)))

/-- Multi-block capacity-chained sponge absorption of `blocks : List Rate` starting from `init`
over `split : S ≃ Rate × Cap`. Covers 512 B level-0 leaves (`4` calls at Keccak-256's 136 B rate),
256 B deeper leaves (`2` calls), and the statement-IV sponge (`~4.9e5` calls). -/
@[expose]
def spongeAbsorbBlocks (split : S ≃ Rate × Cap) [Add Rate] (π : S → S)
    (blocks : List Rate) (init : Rate × Cap) : Rate × Cap :=
  blocks.foldl (spongeAbsorbStep split π) init

@[simp]
theorem spongeAbsorbBlocks_nil (split : S ≃ Rate × Cap) [Add Rate] (π : S → S)
    (init : Rate × Cap) :
    spongeAbsorbBlocks split π [] init = init :=
  rfl

@[simp]
theorem spongeAbsorbBlocks_cons (split : S ≃ Rate × Cap) [Add Rate] (π : S → S)
    (b : Rate) (bs : List Rate) (init : Rate × Cap) :
    spongeAbsorbBlocks split π (b :: bs) init =
      spongeAbsorbBlocks split π bs (spongeAbsorbStep split π init b) :=
  rfl

theorem spongeAbsorbBlocks_append (split : S ≃ Rate × Cap) [Add Rate] (π : S → S)
    (bs₁ bs₂ : List Rate) (init : Rate × Cap) :
    spongeAbsorbBlocks split π (bs₁ ++ bs₂) init =
      spongeAbsorbBlocks split π bs₂ (spongeAbsorbBlocks split π bs₁ init) :=
  List.foldl_append

/-- Squeezed digest output `dig (split.symm (spongeAbsorbBlocks split π blocks init))`. -/
@[expose]
def spongeAbsorbDigest (split : S ≃ Rate × Cap) [Add Rate] (dig : S → Digest) (π : S → S)
    (blocks : List Rate) (init : Rate × Cap) : Digest :=
  dig (split.symm (spongeAbsorbBlocks split π blocks init))

/-- Record the sequence of intermediate `(input, output)` permutation states visited by
`blocks` inside a partial permutation database `D : PermDatabase S`, returning `none` if any link
is absent from `D`. -/
@[expose]
def spongeDatabaseStates (split : S ≃ Rate × Cap) [Add Rate] (D : PermDatabase S) :
    List Rate → Rate × Cap → Option (List (S × S))
  | [], _ => some []
  | b :: bs, st => do
    let x := split.symm (st.1 + b, st.2)
    let y ← D.apply x
    let rest ← spongeDatabaseStates split D bs (split y)
    pure ((x, y) :: rest)

theorem spongeDatabaseStates_ofPerm (split : S ≃ Rate × Cap) [Add Rate] (φ : Equiv.Perm S)
    (bs : List Rate) (init : Rate × Cap) :
    ∃ trace, spongeDatabaseStates split (PermDatabase.ofPerm φ) bs init = some trace ∧
      trace.length = bs.length := by
  induction bs generalizing init with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨trace, htrace, hlen⟩ := ih (spongeAbsorbStep split φ init b)
    refine ⟨(split.symm (init.1 + b, init.2), φ (split.symm (init.1 + b, init.2))) :: trace, ?_, ?_⟩
    · dsimp only [spongeDatabaseStates, PermDatabase.ofPerm_apply, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      change ((spongeDatabaseStates split (PermDatabase.ofPerm φ) bs
        (spongeAbsorbStep split φ init b)).bind fun rest ↦
          some ((split.symm (init.1 + b, init.2), φ (split.symm (init.1 + b, init.2))) :: rest)) =
        _
      rw [htrace]
      rfl
    · simp [hlen]

/-- Deterministically pick a matching state in `S` when one exists (`none` otherwise), without
requiring a linear order on `S` (matching `PermDatabase.invApply`). -/
@[expose]
noncomputable def spongePickPre (P : S → Prop) : Option S :=
  open Classical in
  if h : ∃ z : S, P z then some h.choose else none

/-- Backwards capacity-chained extraction helper from terminal permutation input `x : S`,
recovering `m + 1` rate blocks back to `init : Rate × Cap`. -/
@[expose]
noncomputable def spongeExtractAux [DecidableEq Cap] [Sub Rate]
    (split : S ≃ Rate × Cap) (D : PermDatabase S) (init : Rate × Cap) :
    ℕ → S → Option (List Rate)
  | 0, x =>
    if (split x).2 = init.2 then some [(split x).1 - init.1] else none
  | m + 1, x => do
    let xPrev ← spongePickPre fun z ↦ ∃ y, D.1 z = some y ∧ (split y).2 = (split x).2
    let yPrev ← D.1 xPrev
    let rest ← spongeExtractAux split D init m xPrev
    pure (rest ++ [(split x).1 - (split yPrev).1])

/-- Deterministic capacity-chained multi-block sponge extractor from `PermDatabase S`: given target
digest `rt : Digest`, expected block length `len`, and initial state `init`, recovers `len` absorbed
rate blocks back to `init` (`none` if `len = 0` or no consistent chain exists in `D`). -/
@[expose]
noncomputable def spongeExtractBlocks [DecidableEq Cap] [DecidableEq Digest] [Sub Rate]
    (split : S ≃ Rate × Cap) (dig : S → Digest) (D : PermDatabase S)
    (init : Rate × Cap) (len : ℕ) (rt : Digest) : Option (List Rate) :=
  match len with
  | 0 => none
  | m + 1 => do
    let xLast ← spongePickPre fun z ↦ ∃ y, D.1 z = some y ∧ dig y = rt
    spongeExtractAux split D init m xLast

theorem spongeExtractAux_length [DecidableEq Cap] [Sub Rate]
    (split : S ≃ Rate × Cap) (D : PermDatabase S) (init : Rate × Cap) :
    ∀ (m : ℕ) (x : S) {bs : List Rate},
      spongeExtractAux split D init m x = some bs → bs.length = m + 1 := by
  intro m
  induction m with
  | zero =>
    intro x bs h
    unfold spongeExtractAux at h
    split_ifs at h
    cases h
    rfl
  | succ m ih =>
    intro x bs h
    unfold spongeExtractAux at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨xPrev, _, yPrev, _, rest, hrest, rfl⟩
    simp [ih xPrev hrest]

/-- Any extracted block list has exact length `len`. -/
theorem spongeExtractBlocks_length [DecidableEq Cap] [DecidableEq Digest] [Sub Rate]
    (split : S ≃ Rate × Cap) (dig : S → Digest) (D : PermDatabase S) (init : Rate × Cap)
    {len : ℕ} {rt : Digest} {bs : List Rate}
    (h : spongeExtractBlocks split dig D init len rt = some bs) :
    bs.length = len := by
  cases len with
  | zero => simp [spongeExtractBlocks] at h
  | succ m =>
    unfold spongeExtractBlocks at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨xLast, _, hx⟩
    exact spongeExtractAux_length split D init m xLast hx

private theorem spongePickPre_spec {P : S → Prop} {z : S} (hz : spongePickPre P = some z) :
    P z := by
  classical
  unfold spongePickPre at hz
  split_ifs at hz with h
  cases hz
  exact h.choose_spec

theorem spongePickPre_eq_some_of_unique {P : S → Prop} {x₀ : S} (hx : P x₀)
    (hu : ∀ z, P z → z = x₀) : spongePickPre P = some x₀ := by
  classical
  unfold spongePickPre
  split_ifs with h
  · congr 1
    exact hu _ h.choose_spec
  · exact False.elim (h ⟨x₀, hx⟩)

private theorem spongeDatabaseStates_append [Add Rate] (split : S ≃ Rate × Cap)
    (D : PermDatabase S) (bs₁ bs₂ : List Rate) (init : Rate × Cap)
    (t₁ t₂ : List (S × S)) (h₁ : spongeDatabaseStates split D bs₁ init = some t₁)
    (h₂ : spongeDatabaseStates split D bs₂
      (match t₁.getLast? with | none => init | some p => split p.2) = some t₂) :
    spongeDatabaseStates split D (bs₁ ++ bs₂) init = some (t₁ ++ t₂) := by
  induction bs₁ generalizing init t₁ with
  | nil =>
    simp only [spongeDatabaseStates, Option.some.injEq] at h₁
    subst h₁
    simpa using h₂
  | cons b bs₁ ih =>
    unfold spongeDatabaseStates at h₁
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁
    rcases h₁ with ⟨y, hy, rest, hrest, rfl⟩
    have hlast : (match ((split.symm (init.1 + b, init.2), y) :: rest).getLast? with
        | none => init | some p => split p.2) =
        (match rest.getLast? with | none => split y | some p => split p.2) := by
      cases rest with
      | nil => rfl
      | cons hd tl => rfl
    rw [hlast] at h₂
    have hrec := ih (split y) rest hrest h₂
    simp only [List.cons_append, spongeDatabaseStates, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def]
    exact ⟨y, hy, rest ++ t₂, hrec, rfl⟩

private theorem spongeExtractAux_sound [DecidableEq Cap] [AddCommGroup Rate]
    (split : S ≃ Rate × Cap) (D : PermDatabase S) (init : Rate × Cap) :
    ∀ (m : ℕ) (x y : S) {bs : List Rate}, D.1 x = some y →
      spongeExtractAux split D init m x = some bs →
      ∃ trace, spongeDatabaseStates split D bs init = some trace ∧
        trace.getLast? = some (x, y) := by
  intro m
  induction m with
  | zero =>
    intro x y bs hxy h
    unfold spongeExtractAux at h
    split_ifs at h with hcap
    cases h
    have hinp : split.symm (init.1 + ((split x).1 - init.1), init.2) = x := by
      rw [add_sub_cancel, ← hcap, Prod.mk.eta, split.symm_apply_apply]
    refine ⟨[(x, y)], ?_, rfl⟩
    simp only [spongeDatabaseStates, PermDatabase.apply, hinp, hxy, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
  | succ m ih =>
    intro x y bs hxy h
    unfold spongeExtractAux at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨xPrev, hxPrev, yPrev, hyPrev, rest, hrest, rfl⟩
    have hP := spongePickPre_spec hxPrev
    rcases hP with ⟨y', hy', hcap'⟩
    have hyEq : yPrev = y' := Option.some.inj (hyPrev.symm.trans hy')
    subst hyEq
    obtain ⟨t₁, ht₁, hlast₁⟩ := ih xPrev yPrev hyPrev hrest
    have hmatch : (match t₁.getLast? with | none => init | some p => split p.2) = split yPrev := by
      rw [hlast₁]
    have hinp : split.symm ((split yPrev).1 + ((split x).1 - (split yPrev).1), (split yPrev).2) =
        x := by
      rw [add_sub_cancel, hcap', Prod.mk.eta, split.symm_apply_apply]
    have ht₂ : spongeDatabaseStates split D [(split x).1 - (split yPrev).1]
        (match t₁.getLast? with | none => init | some p => split p.2) = some [(x, y)] := by
      rw [hmatch]
      simp only [spongeDatabaseStates, PermDatabase.apply, hinp, hxy, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    refine ⟨t₁ ++ [(x, y)], spongeDatabaseStates_append split D rest _ init t₁ [(x, y)] ht₁ ht₂,
      ?_⟩
    simp

/-- Soundness of `spongeExtractBlocks`: every successfully extracted block list forms a valid
capacity-chained sequence of length `len` present in `D` whose final output hashes to `rt`. -/
theorem spongeDatabaseStates_of_spongeExtractBlocks [DecidableEq Cap] [DecidableEq Digest]
    [AddCommGroup Rate] (split : S ≃ Rate × Cap) (dig : S → Digest) (D : PermDatabase S)
    (init : Rate × Cap) {len : ℕ} {rt : Digest} {bs : List Rate}
    (h : spongeExtractBlocks split dig D init len rt = some bs) :
    1 ≤ len ∧ bs.length = len ∧
      ∃ trace yLast, spongeDatabaseStates split D bs init = some trace ∧
        (∃ xLast, trace.getLast? = some (xLast, yLast)) ∧ dig yLast = rt := by
  cases len with
  | zero => simp [spongeExtractBlocks] at h
  | succ m =>
    unfold spongeExtractBlocks at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨xLast, hxLast, haux⟩
    have hP := spongePickPre_spec hxLast
    rcases hP with ⟨yLast, hyLast, hdig⟩
    obtain ⟨trace, htrace, hlast⟩ := spongeExtractAux_sound split D init m xLast yLast hyLast haux
    exact ⟨Nat.succ_pos m, spongeExtractAux_length split D init m xLast haux,
      trace, yLast, htrace, ⟨xLast, hlast⟩, hdig⟩

end SpongeDefs

section SpongeTarget

/-- Bounded-length block list `(len, blocks)` of length `len.1 ≤ Lmax` in `Type` with automatic
`Fintype` and `DecidableEq`. -/
abbrev BoundedSpongeBlocks (Rate : Type) (Lmax : ℕ) : Type :=
  Σ len : Fin (Lmax + 1), Fin len.1 → Rate

/-- Query header `(init, len, rt)` for purified multi-block sponge extraction. -/
abbrev SpongeQuery (Rate Cap Digest : Type) (Lmax : ℕ) : Type :=
  (Rate × Cap) × Fin (Lmax + 1) × Digest

/-- Port registers for multi-block sponge extraction over `cpPermOracle S`: `.inl .forward` and
`.inl .inverse` on `S × S`, and `.inr ()` on `SpongeQuery Rate Cap Digest Lmax × Z`. -/
abbrev permSpongeIn (S Rate Cap Digest : Type) (Lmax : ℕ) (Z : Type)
    [Fintype S] [DecidableEq S] [Fintype Rate] [DecidableEq Rate]
    [Fintype Cap] [DecidableEq Cap] [Fintype Digest] [DecidableEq Digest]
    [Fintype Z] [DecidableEq Z] : PermutationPort ⊕ Unit → QReg :=
  Sum.elim (fun _ : PermutationPort ↦ QReg.of (S × S))
    fun _ ↦ QReg.of (SpongeQuery Rate Cap Digest Lmax × Z)

/-- Mixed coherent ordinary/sponge-extraction ports together with CM26 full-state reads on `S`.
-/
abbrev permMixedSpongeSpec (S Rate Cap Digest : Type) (Lmax : ℕ) (Z : Type)
    [Fintype S] [DecidableEq S] [Fintype Rate] [DecidableEq Rate]
    [Fintype Cap] [DecidableEq Cap] [Fintype Digest] [DecidableEq Digest]
    [Fintype Z] [DecidableEq Z] :=
  withReadSpec (EmulatedOracle.cohSpec (permSpongeIn S Rate Cap Digest Lmax Z)) S (Option S)

/-- Encode an extracted `List Rate` of length `≤ Lmax` into `Option (BoundedSpongeBlocks)`. -/
@[expose]
noncomputable def extractSpongeBounded {S Rate Cap Digest : Type}
    [DecidableEq Cap] [DecidableEq Digest] [Sub Rate]
    (split : S ≃ Rate × Cap) (dig : S → Digest) (Lmax : ℕ) (D : PermDatabase S)
    (q : SpongeQuery Rate Cap Digest Lmax) : Option (BoundedSpongeBlocks Rate Lmax) :=
  match spongeExtractBlocks split dig D q.1 q.2.1.1 q.2.2 with
  | none => none
  | some bs =>
    if h : bs.length ≤ Lmax then
      some ⟨⟨bs.length, Nat.lt_succ_of_le h⟩, fun i ↦ bs[i.1]⟩
    else none

/-- Purified permutation adding `encZ (extractSpongeBounded ...)` to `Z`. -/
@[expose]
noncomputable def spongeExtractPerm {S Rate Cap Digest Z : Type}
    [DecidableEq Cap] [DecidableEq Digest] [Sub Rate] [AddGroup Z]
    (split : S ≃ Rate × Cap) (dig : S → Digest) (Lmax : ℕ)
    (encZ : Option (BoundedSpongeBlocks Rate Lmax) → Z) :
    Equiv.Perm ((SpongeQuery Rate Cap Digest Lmax × Z) × PermDatabase S) where
  toFun a := ((a.1.1, a.1.2 + encZ (extractSpongeBounded split dig Lmax a.2 a.1.1)), a.2)
  invFun a := ((a.1.1, a.1.2 - encZ (extractSpongeBounded split dig Lmax a.2 a.1.1)), a.2)
  left_inv a := by simp
  right_inv a := by simp

/-- Extend `cpPermOracle S` with the purified multi-block sponge extractor port. -/
@[expose]
noncomputable def permWithSpongeExtract {S Rate Cap Digest Z : Type}
    [Fintype S] [DecidableEq S] [AddCommGroup S]
    [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
    [Fintype Cap] [DecidableEq Cap] [Fintype Digest] [DecidableEq Digest]
    [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (split : S ≃ Rate × Cap) (dig : S → Digest) (Lmax : ℕ)
    (encZ : Option (BoundedSpongeBlocks Rate Lmax) → Z) :
    EmulatedOracle (PermutationPort ⊕ Unit) (permSpongeIn S Rate Cap Digest Lmax Z) :=
  (cpPermOracle S).extend
    (fun _ ↦ basisMatrix (spongeExtractPerm split dig Lmax encZ))
    (fun _ ↦ basisMatrix_perm_mem_unitaryGroup _)

/-- Mixed runtime with `cpPermOracle S`, `spongeExtractPerm`, and CM26 full-state classical reads.
-/
@[expose, reducible]
noncomputable def permMixedSpongeRuntime {S Rate Cap Digest Z : Type}
    [Fintype S] [DecidableEq S] [AddCommGroup S]
    [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
    [Fintype Cap] [DecidableEq Cap] [Fintype Digest] [DecidableEq Digest]
    [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (split : S ≃ Rate × Cap) (dig : S → Digest) (Lmax : ℕ)
    (encZ : Option (BoundedSpongeBlocks Rate Lmax) → Z) :
    QuantumRuntime (permMixedSpongeSpec S Rate Cap Digest Lmax Z) :=
  (permWithSpongeExtract split dig Lmax encZ).coherent.toRuntime.extend (permFullReadStep S)

/-- Classical verifier check of a multi-block sponge input `blocks : List Rate` against a classical
oracle `S →ₒ S`, verifying `1 ≤ blocks.length` and `dig (finalState) = rt`. -/
@[expose]
def permRunSpongeCheck {S Rate Cap Digest : Type} [AddCommGroup Rate] [DecidableEq Digest]
    (split : S ≃ Rate × Cap) (dig : S → Digest) (init : Rate × Cap) (blocks : List Rate)
    (rt : Digest) : OracleComp (S →ₒ S) Bool := do
  if blocks.isEmpty then
    pure false
  else
    let finalSt ← blocks.foldlM (fun st b ↦ do
      let y ← (S →ₒ S).query (split.symm (st.1 + b, st.2))
      pure (split y)) init
    pure (decide (dig (split.symm finalSt) = rt))

/-- Read a full state `t : S` inside `permMixedSpongeSpec`. -/
@[expose]
noncomputable def permSpongeFullCheckedRead {S Rate Cap Digest Z : Type} {Lmax : ℕ}
    [Fintype S] [DecidableEq S] [Fintype Rate] [DecidableEq Rate]
    [Fintype Cap] [DecidableEq Cap] [Fintype Digest] [DecidableEq Digest]
    [Fintype Z] [DecidableEq Z] (B : QReg) (t : S) :
    QComp (permMixedSpongeSpec S Rate Cap Digest Lmax Z) B B (Option S) :=
  QuantumComp₂.bind (QComp.act (B := QReg.of (Unit × B))
    (SubInstrument.relabel (Equiv.uniqueProd B Unit).symm)) fun _ ↦
    QuantumComp₂.bind (QuantumComp₂.query (spec := permMixedSpongeSpec S Rate Cap Digest Lmax Z)
      (.inr t) B (Equiv.refl (Unit × B))) fun a ↦
      QuantumComp₂.bind (QComp.act (SubInstrument.relabel (Equiv.uniqueProd B Unit))) fun _ ↦
        QuantumComp₂.pure a

/-- Evaluate a classical multi-block sponge check against CM26 full-state reads inside
`permMixedSpongeSpec`. -/
@[expose]
noncomputable def permEvalSpongeCheck {S Rate Cap Digest Z : Type} {Lmax : ℕ}
    [Fintype S] [DecidableEq S] [AddCommGroup Rate]
    [Fintype Rate] [DecidableEq Rate] [Fintype Cap] [DecidableEq Cap]
    [Fintype Digest] [DecidableEq Digest] [Fintype Z] [DecidableEq Z]
    (split : S ≃ Rate × Cap) (dig : S → Digest) (B : QReg)
    (init : Rate × Cap) (blocks : List Rate) (rt : Digest) :
    QComp (permMixedSpongeSpec S Rate Cap Digest Lmax Z) B B Bool := do
  let res ← (simulateQ (⟨fun t ↦ OptionT.mk (permSpongeFullCheckedRead (Lmax := Lmax) B t)⟩ :
    QueryImpl (S →ₒ S) (OptionT (QComp (permMixedSpongeSpec S Rate Cap Digest Lmax Z) B B)))
    (permRunSpongeCheck split dig init blocks rt)).run
  pure (res.getD false)

/-- Coherent multi-block sponge extraction query on `|(init, len, rt), 0⟩`. -/
@[expose]
noncomputable def permSpongeExtractQuery {S Rate Cap Digest Z : Type}
    [Fintype S] [DecidableEq S] [Fintype Rate] [DecidableEq Rate]
    [Fintype Cap] [DecidableEq Cap] [Fintype Digest] [DecidableEq Digest]
    [Fintype Z] [DecidableEq Z] [AddGroup Z] (Lmax : ℕ)
    (encZ : Option (BoundedSpongeBlocks Rate Lmax) ↪ Z)
    (B : QReg) (q : SpongeQuery Rate Cap Digest Lmax) :
    QComp (EmulatedOracle.cohSpec (permSpongeIn S Rate Cap Digest Lmax Z)) B B
      (Option (Option (BoundedSpongeBlocks Rate Lmax))) :=
  open Classical in
  QComp.callBasis (spec := EmulatedOracle.cohSpec (permSpongeIn S Rate Cap Digest Lmax Z)) () B
    (⟨.inr (), (q, 0)⟩ : Σ i, permSpongeIn S Rate Cap Digest Lmax Z i)
    fun o _ ↦ match o with
      | ⟨.inl _, _⟩ => none
      | ⟨.inr _, m⟩ =>
        let z := (m : SpongeQuery Rate Cap Digest Lmax × Z).2
        if hz : ∃ v, encZ v = z then some (Classical.choose hz) else none

/-- Multi-block sponge error bound over `(NS, Ncap, Ndig, Lmax)` with `T = t + 2 * Lmax`:
`min 1 (c₁ * T ^ 2 / Ndig + c₂ * T ^ 3 / Ncap + cm26SimError NS (2 * T))`. -/
@[expose]
noncomputable def permSpongeError (NS Ncap Ndig Lmax : ℕ) (c₁ c₂ : ℝ) (t : ℕ) : ℝ≥0∞ :=
  let T := t + 2 * Lmax
  min 1 (ENNReal.ofReal c₁ * (T ^ 2 : ℕ) / Ndig +
    ENNReal.ofReal c₂ * (T ^ 3 : ℕ) / Ncap +
    cm26SimError NS (2 * T))

@[simp]
theorem permSpongeError_le_one (NS Ncap Ndig Lmax : ℕ) (c₁ c₂ : ℝ) (t : ℕ) :
    permSpongeError NS Ncap Ndig Lmax c₁ c₂ t ≤ 1 :=
  min_le_left _ _

open scoped Classical in
/-- **Target (Q1b, multi-block sponge binding & extraction in the QRPM)**:

There exist universal constants `c₁, c₂ > 0` such that for any finite group `S` with splitting
`split : S ≃ Rate × Cap` and regular digest map `dig : S → Digest`, and any block cap `Lmax ≥ 1`:

1. **QRPM collision / binding**: no `t`-query quantum adversary against `qrpmSpec S` outputs two
   distinct non-empty padded block lists `b₁ ≠ b₂` (`1 ≤ len₁, len₂ ≤ Lmax`) with matching
   `spongeAbsorbDigest split dig φ` except with probability `≤ permSpongeError`.
2. **CM26 multi-block extraction soundness**: against `permMixedSpongeRuntime` (using
   `cpPermOracle S`, `spongeExtractPerm`, and `permFullReadStep S`), for any `t`-query adversary
   outputting `(init, rt, blk)` with `1 ≤ blk.1.1 ≤ Lmax`, the probability that
   `permEvalSpongeCheck` passes against CM26 full reads (`= true`) while `permSpongeExtractQuery`
   fails to recover `some (some blk)` is at most `permSpongeError`.

Instantiates cleanly to Keccak-256 (`136`-byte rate): `len = 4` for 512 B level-0 leaves, `len = 2`
for 256 B deeper leaves, and `len ≈ 4.9e5` (`Lmax = 500000`) for the statement-IV sponge. -/
theorem perm_sponge_extract_binding_target :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (S Rate Cap Digest : Type)
        [Fintype S] [DecidableEq S] [AddCommGroup S]
        [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
        [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
        [Fintype Digest] [DecidableEq Digest]
        (Lmax : ℕ) (_hL : 1 ≤ Lmax)
        (split : S ≃ Rate × Cap) (dig : S → Digest)
        (_hreg : ∀ d : Digest, (Finset.univ.filter fun s ↦ dig s = d).card =
          Fintype.card S / Fintype.card Digest),
        (∀ (t : ℕ) {A : QReg} {W : QReg → Type w}
          (𝒜 : QuantumComp LocalSig.instruments.{v} (qrpmSpec S) W A)
          (out : (Σ u, W u) →
            (Rate × Cap) × BoundedSpongeBlocks Rate Lmax × BoundedSpongeBlocks Rate Lmax)
          (ρ : SubState A),
          𝒜.IsTotalQueryBound t →
          qrpmEvalDistMap .instruments 𝒜 ρ (fun φ p ↦
            let o := out p
            let b₁ := List.ofFn o.2.1.2
            let b₂ := List.ofFn o.2.2.2
            1 ≤ b₁.length ∧ 1 ≤ b₂.length ∧ b₁ ≠ b₂ ∧
              spongeAbsorbDigest split dig φ b₁ o.1 =
                spongeAbsorbDigest split dig φ b₂ o.1) {True} ≤
            permSpongeError (Fintype.card S) (Fintype.card Cap) (Fintype.card Digest) Lmax
              c₁ c₂ t) ∧
        (∀ (t : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] [AddGroup Z]
          (encZ : Option (BoundedSpongeBlocks Rate Lmax) ↪ Z)
          {A : QReg} {W : QReg → Type w}
          (𝒜 : QuantumComp LocalSig.instruments.{v}
            (EmulatedOracle.cohSpec (permSpongeIn S Rate Cap Digest Lmax Z)) W A)
          (out : (Σ u, W u) → (Rate × Cap) × Digest × BoundedSpongeBlocks Rate Lmax)
          (ρ : SubState A),
          𝒜.IsQueryBound (fun _ ↦ t) →
          (permMixedSpongeRuntime split dig Lmax encZ).evalDistMap .instruments
            (experiment 𝒜.liftOrdinary fun u y ↦
              let o := out ⟨u, y⟩
              if 1 ≤ o.2.2.1.1 then
                (permEvalSpongeCheck (Lmax := Lmax) (Z := Z) split dig u o.1
                  (List.ofFn o.2.2.2) o.2.1).bind fun ok ↦
                  QuantumComp₂.bind (QuantumComp.liftOrdinary
                    (permSpongeExtractQuery (S := S) (Cap := Cap) (Digest := Digest)
                      Lmax encZ u (o.1, o.2.2.1, o.2.1)))
                    fun ext? ↦
                      QuantumComp₂.pure (ok && decide (ext? ≠ some (some o.2.2)))
              else QuantumComp₂.pure false) ρ Sigma.snd {true} ≤
            permSpongeError (Fintype.card S) (Fintype.card Cap) (Fintype.card Digest) Lmax
              c₁ c₂ t) := by
  sorry

end SpongeTarget

end MultiBlockSponge

end PermMerkle
