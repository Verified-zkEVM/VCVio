/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ForsWire
public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.TargetSearch

/-!
# The public parallel program in the structural target experiment

The structural runtime internally returns a signing digest together with
the reply. Only the optional bytes select the public continuation.
-/

public section
open Quantum IPFunctor
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp
variable {B : ℕ} {A : QReg}
local notation "Addr" => QuantumGame.Address B
local notation "S" => Parallel.spec Addr

/-- The program in the structural experiment ignores the private signing component. -/
@[expose] noncomputable def structural (p : Program B A) :
    QuantumComp LocalSig.instruments.{0} S (fun _ => Game.Forgery) A :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := QuantumComp LocalSig.instruments.{0} S (fun _ => Game.Forgery))
    (fun _ y => QuantumComp.pure y)
    (fun _ cmd next => match cmd with
      | .prim o => primBind o.val fun z => next (.up z)
      | .query (.inl k) E e => queryBind (.inl k) E e fun z => next (.up z)
      | .query (.inr m) E e => queryBind (.inr m) E e fun z => next (.up z.2)) p

/-- Every pathwise port charge bound survives hiding the internal signing result. -/
theorem structural_bound (p : Program B A) {cost : ℕ ⊕ Message → ℕ} {q : ℕ}
    (cap : p.IsQueryChargeBound cost q) : (structural p).IsQueryChargeBound cost q := by
  induction p using QuantumComp.inductionOn generalizing q with
  | pure A y =>
    exact isQueryChargeBound_pure (s := S) (L := LocalSig.instruments.{0})
      (X := fun _ => Game.Forgery) (A := A) y cost q
  | primBind A o next ih =>
    rw [isQueryChargeBound_primBind_iff] at cap
    exact (isQueryChargeBound_primBind_iff o.val (fun z => structural (next z)) cost q).mpr
      (fun z => ih z (cap z))
  | queryBind A i E e next ih =>
    rw [isQueryChargeBound_queryBind_iff] at cap
    cases i with
    | inl k =>
      exact (isQueryChargeBound_queryBind_iff (s := S) (.inl k) E e
        (fun z => structural (next z)) cost q).mpr ⟨cap.1, fun z => ih z (cap.2 z)⟩
    | inr m =>
      exact (isQueryChargeBound_queryBind_iff (s := S) (.inr m) E e
        (fun z => structural (next z.2)) cost q).mpr ⟨cap.1, fun z => ih z.2 (cap.2 z.2)⟩

variable (p : PublicKey → Program B A) (initial : SubState A) (D : Finset Bytes)

/-- The separated structural target event under the independent memo draw. -/
@[expose] noncomputable def structuralMass : ℝ≥0∞ :=
  Parallel.targetMass .instruments (QuantumGame.Address.bytes (B := B))
    (fun pk => structural (p pk)) (initial.prod (SubState.basis ())) (fun z => z.2) D

/-- The same work and depth predicates bound structural search on the public program. -/
theorem structuralMass_le (domain : canonicalDomain ⊆ D) {d Q b : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q) (h : d * Q ≤ b ^ 2) :
    structuralMass p initial D ≤ ((63 : ℝ≥0∞) / 2 ^ 64 + 2 * b / 2 ^ 64) ^ (2 : ℕ) := by
  refine Parallel.targetMass_le_of_work_depth .instruments (QuantumGame.Address.bytes (B := B))
    (fun pk => structural (p pk)) (initial.prod (SubState.basis ())) (fun z => z.2) D domain ?_
    (fun pk => structural_bound _ (work pk)) h
  have eq : (fun i => (Parallel.direct Addr i).toNat) = rounds := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact fun pk => structural_bound _ (depth pk)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
