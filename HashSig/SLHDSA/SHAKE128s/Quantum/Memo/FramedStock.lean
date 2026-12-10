/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ProjectedReference
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Calls
public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointPoint
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# The framed stock overlay

The stock game answers a direct query from the warm canonical cache and from one table of raw
answers, in which the `PRF_msg` slice of the secret key `key` and the public seed holds the
signing tape. Pure-mode signing reads that slice only at framed messages, whose leading byte is
zero (`head?_eq_of_frame_eq_some`), so only the framed part of the slice carries the tape that
signing uses:

* `framedKeyInput key seed input`: `input` is the `PRF_msg` input of `key` and `seed` at a message
  with leading byte zero;
* `framedPatch tape key seed base`: the raw table `base` with the tape written on the framed slice;
* `framedStockOverlay tape key setup`: the warm cache of `setup`, then the tape on the framed
  slice, as an overlay of the compressed oracle on direct addresses. Its classical reading over a
  base table is the full canonical table of the framed patch (`framedStockOverlay_getD`).

Off the framed joint points of a key other than the public seed, the framed stock overlay is the
open table `openTableBits` of the projected reference (`framedStockOverlay_eq_openTableBits`,
`framedStockOverlay_agree`): a warm cell that is not open is a hidden-value guess, and a framed
slice input lies outside the public-seed block and names `key` as its PRF seed.
-/

public section

open Quantum SLHDSA.SHAKE128s.ForsCoverage

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph RandomizerGate

/-! ## The framed slice -/

/-- `input` is the `PRF_msg` input of the key `key` and the seed `seed` at a message whose
leading byte is zero. -/
@[expose] def framedKeyInput (key seed : Digest) (input : Bytes) : Prop :=
  ∃ message, input = Hashing.randomizerInput key seed message ∧ message.head? = some 0

open Classical in
/-- The raw table `base` with the tape written on the framed slice of `key` and `seed`: a framed
slice input is answered by the tape at its message. -/
@[expose] noncomputable def framedPatch (tape : Bytes → HashOutput) (key seed : Digest)
    (base : Bytes → HashOutput) (input : Bytes) : HashOutput :=
  if framedKeyInput key seed input then tape (prfSuffix input) else base input

/-- The framed patch keeps the base table off the framed slice. -/
theorem framedPatch_of_not_framedKeyInput (tape : Bytes → HashOutput) (key seed : Digest)
    (base : Bytes → HashOutput) {input : Bytes} (h : ¬ framedKeyInput key seed input) :
    framedPatch tape key seed base input = base input := by
  classical
  rw [framedPatch, ite_eq_right h]

/-- The framed patch answers a framed slice input by the tape at its message. -/
theorem framedPatch_randomizerInput (tape : Bytes → HashOutput) (key seed : Digest)
    (base : Bytes → HashOutput) {message : Bytes} (h : message.head? = some 0) :
    framedPatch tape key seed base (Hashing.randomizerInput key seed message) = tape message := by
  classical
  rw [framedPatch, ite_eq_left ⟨message, rfl, h⟩, prfSuffix_randomizerInput]

/-- The framed patch agrees with the base table on every input that is not a `PRF_msg` input of
`key` and `seed`. -/
theorem framedPatch_of_not_randomizerInput (tape : Bytes → HashOutput) (key seed : Digest)
    (base : Bytes → HashOutput) {input : Bytes}
    (h : ¬ ∃ message, input = Hashing.randomizerInput key seed message) :
    framedPatch tape key seed base input = base input :=
  framedPatch_of_not_framedKeyInput tape key seed base fun ⟨message, hm, _⟩ => h ⟨message, hm⟩

/-! ## The overlay -/

variable (D : Finset Bytes) {X : Type} (address : X → D)

open Classical in
/-- **The framed stock overlay.** On direct addresses: the warm canonical cache of `setup`, then the
tape at framed `PRF_msg` inputs of `key` and the public seed, and no answer elsewhere, so that the
compressed oracle answers the rest. The history argument is unused: the overlay is the same at
every ledger. -/
@[expose] noncomputable def framedStockOverlay (tape : Bytes → HashOutput) (key : Digest)
    (setup : Setup) (_served : List HashOutput) : X → Option DigestBits := fun x =>
  match setup.warm (address x).1 with
  | some answer => some (bitsEquiv answer)
  | none =>
    if framedKeyInput key setup.publicSeed (address x).1 then
      some (bitsEquiv (tape (prfSuffix (address x).1)))
    else none

/-- **Classical reading of the framed stock overlay.** Over a base table `H`, the overlaid answer
is the full canonical table of the framed patch of the raw base table. -/
theorem framedStockOverlay_getD (tape : Bytes → HashOutput) (key : Digest) (setup : Setup)
    (served : List HashOutput) (H : D → DigestBits) (x : X) :
    bitsEquiv.symm ((framedStockOverlay D address tape key setup served x).getD (H (address x))) =
      full setup (framedPatch tape key setup.publicSeed (rawBase D H)) (address x).1 := by
  classical
  unfold framedStockOverlay full
  cases hw : setup.warm (address x).1 with
  | some answer => simp
  | none =>
    simp only [Option.getD_none]
    by_cases hf : framedKeyInput key setup.publicSeed (address x).1
    · simp [hf, framedPatch]
    · simp only [hf, ite_false, Option.getD_none]
      rw [framedPatch_of_not_framedKeyInput _ _ _ _ hf, rawBase_val]

/-- A `PRF_msg` input of a key other than the seed does not begin with the seed block. -/
private theorem not_seedPrefix_of_randomizerInput {seed key : Digest} (hne : key ≠ seed)
    (address : X → Bytes) {p : X} {message : Bytes}
    (h : address p = Hashing.randomizerInput key seed message) :
    ¬ seedPrefix seed address p := by
  unfold seedPrefix Hashing.randomizerInput at *
  rw [h, List.append_assoc, List.take_left' (length_bytesBE n key)]
  exact fun e => hne (bytesBE_injective n e)

/-- **Agreement off the framed joint points.** For a key other than the public seed, the framed
stock overlay is the open table `openTableBits` of the projected reference at every direct address
that is not a framed joint point. A warm cell outside the open cache would be a hidden-value guess, and a framed
slice input lies outside the public-seed block, is framed, and names `key`. -/
theorem framedStockOverlay_eq_openTableBits (tape : Bytes → HashOutput) (key : Digest)
    (setup : Setup) (hne : key ≠ setup.publicSeed) (served : List HashOutput) (x : X)
    (outside : ¬ framedJointPoint setup (fun x => (address x).1) key served x) :
    framedStockOverlay D address tape key setup served x =
      openTableBits D address setup served x := by
  classical
  unfold framedStockOverlay openTableBits
  cases hw : setup.warm (address x).1 with
  | some answer =>
    cases ho : openAt setup served (address x).1 with
    | some open' =>
      have := openAt_le_warm setup served _ _ ho
      rw [hw, Option.some.injEq] at this
      simp [this]
    | none =>
      exfalso
      apply outside
      left
      have hother : answer + 1 ≠ answer := fun h =>
        absurd (by simpa using h : (1 : HashOutput) = 0) (by decide)
      refine unopenedMatch_of_reference_ne_full setup served (fun _ => answer + 1) (address x).1 ?_
      rw [reference, full, ho, hw, Option.getD_none, Option.getD_some]
      exact hother
  | none =>
    have ho : openAt setup served (address x).1 = none := by
      cases ho : openAt setup served (address x).1 with
      | none => rfl
      | some open' => simp [openAt_le_warm setup served _ _ ho] at hw
    rw [ho, Option.map_none]
    simp only
    rw [ite_eq_right]
    rintro ⟨message, hm, hhead⟩
    apply outside
    right
    exact ⟨not_seedPrefix_of_randomizerInput hne (fun x => (address x).1) hm,
      (frameByte_randomizerInput (fun x => (address x).1) x key setup.publicSeed message hm).2
        hhead, by simp only [hm, prfGuess_randomizerInput]⟩

/-- **Agreement off the framed joint points**, at the public setups of the averaged joint charge
(`sum_projected_rankKrausWeight_average_le_messageCells`): for every key other than the seed, the
framed stock overlay is the open table `openTableBits` away from the framed joint points of that
key. -/
theorem framedStockOverlay_agree (tape : Bytes → HashOutput) (seed : Digest) (padding : Padding) :
    ∀ key c h x, key ≠ seed →
      ¬ framedJointPoint (⟨seed, seed, (c, padding)⟩ : Setup) (fun x => (address x).1) key h x →
        framedStockOverlay D address tape key ⟨seed, seed, (c, padding)⟩ h x =
          openTableBits D address ⟨seed, seed, (c, padding)⟩ h x :=
  fun key _ h x hne outside =>
    framedStockOverlay_eq_openTableBits D address tape key _ hne h x outside

end SLHDSA.SHAKE128s.CanonicalOverlay
