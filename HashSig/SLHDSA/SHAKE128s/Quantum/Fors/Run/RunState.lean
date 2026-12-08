/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.SigningPort
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Run.SigningPort
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.History

/-!
# Addresses and nonce history of the deferred FORS run

The occupancy mask counts every nonce of an unsigned signing frame. Installing
a nonce retires the whole family from that mask and removes only the signed
address from forgery eligibility.
-/

public section

open Quantum
namespace SLHDSA.SHAKE128s.CanonicalOverlay
open AdaptiveFors ForsCoverage

/-- Finite signing frames and their raw digest addresses in the compiled game. -/
structure SigningScope (D : Finset Bytes) (pk : PublicKey) (S : Finset Bytes) where
  /-- Frames reachable at a signing request. -/
  frames : Finset Bytes
  /-- Every such frame has a nonce cell on the tape. -/
  tape : frames ⊆ S
  /-- All nonce choices have their digest addresses in the raw domain. -/
  raw : ∀ f ∈ frames, ∀ r, Hashing.messageInput r pk f ∈ D

namespace SigningScope

variable {D : Finset Bytes} {pk : PublicKey} {S : Finset Bytes}

/-- A frame and nonce together identify a unique raw digest address. -/
def address (scope : SigningScope D pk S) : Digest × scope.frames ↪ D where
  toFun p := ⟨_, scope.raw p.2.val p.2.property p.1⟩
  inj' a b eq := by
    obtain ⟨nonce, _, frame⟩ := Hashing.messageInput_injective (congrArg Subtype.val eq)
    exact Prod.ext nonce (Subtype.ext frame)

/-- The address of a frame and nonce is its message-digest input. -/
theorem coe_address (scope : SigningScope D pk S) (p : Digest × scope.frames) :
    (scope.address p : Bytes) = Hashing.messageInput p.1 pk p.2.val := by
  rw [address]
  rfl

/-- A frame is signed once its cache entry is present. -/
noncomputable def signed (scope : SigningScope D pk S) (c : NonceCache) : Finset scope.frames :=
  Finset.univ.filter fun f => (c f.val).isSome

/-- The unsigned signing families, including every possible nonce in each family. -/
noncomputable def unsigned (scope : SigningScope D pk S) (c : NonceCache) : Finset D :=
  unsignedFrameCells scope.address (scope.signed c)

/-- The unsigned signing families are the unsigned cells of the signing history. -/
theorem unsigned_eq (scope : SigningScope D pk S) (c : NonceCache) :
    scope.unsigned c = unsignedFrameCells scope.address (scope.signed c) := by
  rw [unsigned]

/-- Every nonce of an unsigned frame belongs to the occupancy mask. -/
theorem signingFamily_mem_unsigned (scope : SigningScope D pk S) (c : NonceCache)
    (f : scope.frames) (fresh : c f.val = none) (r : Digest) :
    signingFamily pk f.val (scope.raw f.val f.property) r ∈ scope.unsigned c :=
  (mem_unsignedFrameCells_iff scope.address (scope.signed c) r f).mpr
    (by simp [signed, fresh])

/-- Installing a nonce retires the entire address family of that frame. -/
theorem unsigned_update (scope : SigningScope D pk S) (c : NonceCache)
    (f : scope.frames) (r : Digest) :
    scope.unsigned (Function.update c f.val (some r)) =
      scope.unsigned c \ Finset.univ.map (signingFamily pk f.val (scope.raw f.val f.property)) := by
  classical
  have signed_eq : scope.signed (Function.update c f.val (some r)) = insert f (scope.signed c) := by
    ext g
    by_cases h : g = f
    · subst g
      simp [signed]
    · simp [signed, h]
  unfold unsigned
  rw [signed_eq, unsignedFrameCells_insert]
  rfl

end SigningScope

/-- Raw addresses eligible for a forgery digest test. Only already used nonce/frame
pairs are excluded. -/
noncomputable def cacheEligible (D : Finset Bytes) (pk : PublicKey) (c : NonceCache) :
    Finset D := by
  classical
  exact Finset.univ.filter fun x =>
    ¬∃ f r, c f = some r ∧ x.val = Hashing.messageInput r pk f

/-- Eligibility excludes exactly the digest addresses in the nonce cache. -/
theorem mem_cacheEligible {D : Finset Bytes} {pk : PublicKey} {c : NonceCache} {x : D} :
    x ∈ cacheEligible D pk c ↔ ¬∃ f r, c f = some r ∧ x.val = Hashing.messageInput r pk f := by
  classical
  simp [cacheEligible]

/-- A new signature removes precisely its own raw digest address from eligibility. -/
theorem cacheEligible_update {D : Finset Bytes} (pk : PublicKey) (c : NonceCache)
    (f : Bytes) (r : Digest) (fresh : c f = none)
    (inside : Hashing.messageInput r pk f ∈ D) :
    cacheEligible D pk (Function.update c f (some r)) =
      (cacheEligible D pk c).erase ⟨_, inside⟩ := by
  classical
  ext x
  simp only [mem_cacheEligible, Finset.mem_erase]
  constructor
  · intro new
    refine ⟨fun eq => new ⟨f, r, Function.update_self .., congrArg Subtype.val eq⟩, ?_⟩
    rintro ⟨g, v, old, eq⟩
    have ne : g ≠ f := by
      rintro rfl
      simp [fresh] at old
    exact new ⟨g, v, (Function.update_of_ne ne _ _).trans old, eq⟩
  · rintro ⟨ne, old⟩ ⟨g, v, has, eq⟩
    by_cases same : g = f
    · subst g
      rw [Function.update_self, Option.some.injEq] at has
      exact ne (Subtype.ext (eq.trans (congrArg
        (fun nonce => Hashing.messageInput nonce pk f) has.symm)))
    · exact old ⟨g, v, (Function.update_of_ne same _ _).symm.trans has, eq⟩

/-- Update the nonce history exhibited by a signing reply. -/
noncomputable def cacheAfterReply {B : ℕ} (i : (referenceSpec (QuantumGame.Address B)).Port) :
    (referenceSpec (QuantumGame.Address B)).Result i → NonceCache → NonceCache :=
  match i with
  | .inl _ => fun _ c => c
  | .inr m => fun z c => match m.frame, z.1 with
    | some f, some (r, _) => Function.update c f (some r)
    | _, _ => c

/-- A live reply of the deferred compiler either has no signing digest or
carries the exact bytes associated with its frame's installed nonce. -/
def cacheReplyAllowed (setup : Setup) {B : ℕ}
    (i : (referenceSpec (QuantumGame.Address B)).Port) :
    (referenceSpec (QuantumGame.Address B)).Result i → NonceCache → Prop :=
  match i with
  | .inl _ => fun _ _ => True
  | .inr m => fun z c => match m.frame with
    | none => z = (none, none)
    | some f => ∃ r word, z = (some (r, word), assembleSignature setup (some (r, word))) ∧
      (c f = none ∨ c f = some r)

/-- A direct call leaves the nonce history unchanged. -/
@[simp] theorem cacheAfterReply_inl {B : ℕ} (u : Unit)
    (r : (referenceSpec (QuantumGame.Address B)).Result (.inl u)) (c : NonceCache) :
    cacheAfterReply (.inl u) r c = c := by
  rw [cacheAfterReply]

/-- Every reply of a direct call is admitted. -/
theorem cacheReplyAllowed_inl (setup : Setup) {B : ℕ} (u : Unit)
    (r : (referenceSpec (QuantumGame.Address B)).Result (.inl u)) (c : NonceCache) :
    cacheReplyAllowed setup (.inl u) r c := by
  rw [cacheReplyAllowed]
  trivial

/-- An actual nonce-compatible reply is admitted by the signing frame certificate. -/
theorem replyAllowed_of_cacheReplyAllowed {B : ℕ} (setup : Setup)
    (i : (referenceSpec (QuantumGame.Address B)).Port)
    (r : (referenceSpec (QuantumGame.Address B)).Result i) (c : NonceCache)
    (h : cacheReplyAllowed setup i r c) : replyAllowed i r := by
  cases i with
  | inl => trivial
  | inr message =>
    cases frame : message.frame with
    | none =>
      have hr : r = (none, none) := by simpa only [cacheReplyAllowed, frame] using h
      subst r
      exact ⟨none, rfl⟩
    | some f =>
      simp only [cacheReplyAllowed, frame] at h
      obtain ⟨nonce, word, rfl, _⟩ := h
      exact signingReply_allowed message setup nonce word

end SLHDSA.SHAKE128s.CanonicalOverlay
