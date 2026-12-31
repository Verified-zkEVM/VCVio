/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import VCVio.CryptoFoundations.GroupModel.PairingExplained

/-! # Value-independent metadata for pairing explanations

Chronological coefficient tables can be maintained without access to real group elements.
Replacing all values by zero preserves receipts, table lengths, and outgoing coefficient lists.
The metadata update discards equality replies: a generic interpreter must obtain those replies
from its actual group oracle.
-/

public section

open OracleComp OracleSpec

namespace GroupModel.Pairing

open Interaction

variable {F T : Type} {G : Bool → Type}

/-- Replace source values by scalar zero, retaining every representation and receipt handle. -/
@[expose] def eraseSourceValues [Zero F] (st : GroupModel.Tracked F G) :
    GroupModel.Tracked F (fun _ : Bool => F) :=
  (st.1, mapTbl (fun _ x => (x.1, 0)) st.2)

/-- Replace all pairing values by zero while retaining the complete coefficient metadata. -/
@[expose] def eraseValues [Zero F] (st : Tracked F G T) :
    Tracked F (fun _ : Bool => F) F :=
  (eraseSourceValues st.1, st.2.map fun _ => 0)

private theorem lookup_erase [Zero F] [∀ b, Zero (G b)]
    (tbl : Tbl (fun b => Coeffs F × G b)) (b : Bool) (h : Handle) :
    lookup (mapTbl (fun _ x => (x.1, (0 : F))) tbl) b h =
      ((lookup tbl b h).1, 0) :=
  List.getD_map (tbl b) 0 (fun x => (x.1, (0 : F)))

private theorem eraseSourceValues_groupStep [CommSemiring F] [DecidableEq F]
    [∀ b, AddCommMonoid (G b)] [∀ b, Module F (G b)] [∀ b, DecidableEq (G b)]
    (q : GroupModel.Query F (discreteSig Bool)) (st : GroupModel.Tracked F G) :
    eraseSourceValues (st.1, (groupStep q st.2).2) =
      ((eraseSourceValues st).1, (groupStep q (eraseSourceValues st).2).2) := by
  cases q with
  | add | smul => simp [groupStep, eraseSourceValues, mapTbl_append, lookup_erase]
  | eq => rfl
  | lin o | bil o => exact o.elim

/-- Updating erased metadata agrees with erasing a real step's state.
Equality answers are deliberately absent from this identity. -/
theorem eraseValues_step [CommSemiring F] [DecidableEq F]
    [∀ b, AddCommMonoid (G b)] [∀ b, Module F (G b)] [∀ b, DecidableEq (G b)]
    [AddCommMonoid T] [Module F T] [DecidableEq T]
    (e : G false →ₗ[F] G true →ₗ[F] T)
    (q : GroupModel.Query F pairingSig) (st : Tracked F G T) :
    eraseValues (step e q st).2 =
      (step (0 : F →ₗ[F] F →ₗ[F] F) q (eraseValues st)).2 := by
  have source (q : GroupModel.Query F (discreteSig Bool)) :=
    congrArg (fun x => (x, st.2.map fun _ => (0 : F))) (eraseSourceValues_groupStep q st.1)
  match q with
  | .add .g₁ a b => exact source (.add false a b)
  | .add .g₂ a b => exact source (.add true a b)
  | .smul .g₁ c a => exact source (.smul false c a)
  | .smul .g₂ c a => exact source (.smul true c a)
  | .eq .g₁ .. | .eq .g₂ .. | .eq .gₜ .. => rfl
  | .add .gₜ .. | .smul .gₜ .. | .bil .. => simp [step, eraseValues]
  | .lin o _ => exact o.elim

private theorem eraseSourceValues_receiveAt [Zero F] [One F]
    (st : GroupModel.Tracked F G) (b : Bool) (xs : List (G b)) :
    eraseSourceValues (receiveAt b xs st) =
      receiveAt b (xs.map fun _ => (0 : F)) (eraseSourceValues st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    refine (ih _).trans (congrArg (receiveAt b _) ?_)
    simp only [eraseSourceValues, mapTbl_append, mapTbl, List.length_map]

/-- Installing source replies in erased metadata depends only on their lengths. -/
theorem eraseSourceValues_receive [Zero F] [One F]
    (st : GroupModel.Tracked F G) (xs : Groups G) :
    eraseSourceValues (receive st xs) =
      receive (eraseSourceValues st) (fun b => (xs b).map fun _ => (0 : F)) := by
  have h b := eraseSourceValues_receiveAt st b (xs b)
  exact Prod.ext (funext fun b => congrArg (·.1 b) (h b)) (funext fun b => congrArg (·.2 b) (h b))

/-- Erasing values preserves every coefficient of an outgoing source explanation. -/
theorem explain_eraseSourceValues_coefficients [Zero F] [∀ b, Zero (G b)]
    {Data : Type} (st : GroupModel.Tracked F G)
    (msg : Message Data (fun _ : Bool => Handle)) :
    (explain (eraseSourceValues st) msg).coefficients = (explain st msg).coefficients := by
  simp only [explain, eraseSourceValues, lookup_erase]

end GroupModel.Pairing
