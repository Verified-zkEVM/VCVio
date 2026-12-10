/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.DomainEmbedding
import VCVio.Quantum.Oracle.Compressed.Basic

/-!
# One coherent query to an overlaid additive oracle

On an address with a local answer, the base call translates an auxiliary response
in uniform superposition. On a missing address it translates the live response.
The address routing and auxiliary register are erased coherently after the call.
In any runtime the call factors into the isometric `overlayPreparation`, one base query
and `overlayDecoding`, with the oracle database untouched by the local operations.
-/

public section

open Matrix
open scoped Kronecker ComplexOrder

namespace Quantum.AdditiveOracle

variable {X Z Y : Type}

private def pack (address : X → Z) (over : X → Option Y) (p : (X × Y) × Y) :
    (Z × Y) × (X × Y) :=
  if (over p.1.1).isSome then ((address p.1.1, p.2), p.1)
  else ((address p.1.1, p.1.2), (p.1.1, p.2))

private theorem pack_injective (address : X → Z) (over : X → Option Y) :
    Function.Injective (pack address over) := by
  rintro ⟨⟨x, y⟩, u⟩ ⟨⟨z, w⟩, v⟩ h
  have hx : x = z := by
    have eq := congrArg (fun p : (Z × Y) × (X × Y) => p.2.1) h
    simpa [pack, apply_ite] using eq
  subst z
  cases ho : over x <;> simpa [pack, ho, and_comm] using h

private theorem pack_fst_fst (address : X → Z) (over : X → Option Y) (p : (X × Y) × Y) :
    (pack address over p).1.1 = address p.1.1 := by
  unfold pack
  split_ifs <;> rfl

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

private noncomputable def appendUniform : Matrix ((X × Y) × Y) (X × Y) ℂ :=
  of fun p a => if p.1 = a then cellAmp Y else 0

private theorem appendUniform_isometry :
    (appendUniform (X := X) (Y := Y))ᴴ * appendUniform (X := X) (Y := Y) = 1 := by
  ext a b
  classical
  have hcard : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [appendUniform, h, Matrix.one_apply, star_cellAmp,
      cellAmp_mul_self, hcard]
  · intro i _ hi
    simp [appendUniform, hi]
  · simp

variable [Fintype Z] [DecidableEq Z]

/-- The isometry that routes an overlaid input to the base query register. It appends a
uniform auxiliary response, then sends the base address of the input to the base query
register together with the auxiliary response on an overlaid address, or with the live
response on a missing one; the second register keeps the input with the other response. -/
noncomputable def overlayEncoding (address : X → Z) (over : X → Option Y) :
    Matrix ((Z × Y) × (X × Y)) (X × Y) ℂ :=
  basisMatrix (pack address over) * appendUniform

private theorem conjTranspose_overlayEncoding_mul_self (address : X → Z) (over : X → Option Y) :
    (overlayEncoding address over)ᴴ * overlayEncoding address over = 1 := by
  rw [overlayEncoding, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (basisMatrix _)ᴴ,
    conjTranspose_basisMatrix_mul_self (pack_injective address over), Matrix.one_mul,
    appendUniform_isometry]

private def routed (address : X → Z) (over : X → Option Y) (H : Z → Y) :
    ((X × Y) × Y) ≃ ((X × Y) × Y) where
  toFun
    | ((x, y), u) => if (over x).isSome then ((x, y), u + H (address x))
        else ((x, y + H (address x)), u)
  invFun
    | ((x, y), u) => if (over x).isSome then ((x, y), u - H (address x))
        else ((x, y - H (address x)), u)
  left_inv := by rintro ⟨⟨x, y⟩, u⟩; cases h : over x <;> simp [h]
  right_inv := by rintro ⟨⟨x, y⟩, u⟩; cases h : over x <;> simp [h]

private def missing (address : X → Z) (over : X → Option Y) (H : Z → Y) (x : X) : Y :=
  if (over x).isSome then 0 else H (address x)

private theorem raw_mul_encoding (address : X → Z) (over : X → Option Y) (H : Z → Y) :
    (oracleUnitary H ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * overlayEncoding address over =
      overlayEncoding address over * oracleUnitary (missing address over H) := by
  let e := routed address over H
  have exchange : (Prod.map (oracleEquiv H) id) ∘ (pack address over) = pack address over ∘ e := by
    funext ⟨⟨x, y⟩, u⟩
    cases h : over x <;> simp [pack, e, routed, h, oracleEquiv]
  have aux :
      basisMatrix e * appendUniform = appendUniform * oracleUnitary (missing address over H) := by
    ext ⟨⟨x, y⟩, u⟩ ⟨z, w⟩
    rw [basisMatrix_equiv_mul_apply, oracleUnitary, mul_basisMatrix_apply]
    by_cases hx : x = z
    · subst z
      cases h : over x <;>
        simp [e, routed, appendUniform, oracleEquiv, missing, h, sub_eq_iff_eq_add]
    · cases h : over x <;> simp [e, routed, appendUniform, oracleEquiv, missing, h, hx]
  rw [overlayEncoding, oracleUnitary, basisMatrix_kronecker_one, ← Matrix.mul_assoc,
    ← basisMatrix_comp, exchange, basisMatrix_comp, Matrix.mul_assoc, aux, Matrix.mul_assoc]

private def localOffset (over : X → Option Y) (x : X) := (over x).getD 0

/-- The isometry that prepares the base query of an overlaid call. It adds the local
answer of an overlaid input to its response and appends a uniform auxiliary response.
The base query register receives the base address of the input, with the live response
on a missing address and the auxiliary response on an overlaid one; the second register
keeps the input with the other response. -/
noncomputable def overlayPreparation (address : X → Z) (over : X → Option Y) :
    Matrix ((Z × Y) × (X × Y)) (X × Y) ℂ :=
  overlayEncoding address over * oracleUnitary (localOffset over)

/-- The overlay preparation is an isometry. -/
theorem conjTranspose_overlayPreparation_mul_self (address : X → Z) (over : X → Option Y) :
    (overlayPreparation address over)ᴴ * overlayPreparation address over = 1 := by
  rw [overlayPreparation, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (overlayEncoding _ _)ᴴ, conjTranspose_overlayEncoding_mul_self,
    Matrix.one_mul, conjTranspose_oracleUnitary_mul_self]

/-- Routing the base translation between preparation and decoding implements the
overlaid additive unitary, with the full auxiliary amplitude returned to its code space. -/
theorem conjTranspose_overlayEncoding_mul_oracleUnitary_kronecker_one_mul_overlayPreparation
    (address : X → Z) (over : X → Option Y) (H : Z → Y) :
    (overlayEncoding address over)ᴴ * ((oracleUnitary H ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) *
      overlayPreparation address over) =
      oracleUnitary (fun x => (over x).getD (H (address x))) := by
  have sum : missing address over H + localOffset over =
      fun x => (over x).getD (H (address x)) := by
    funext x
    cases h : over x <;> simp [missing, localOffset, h]
  rw [overlayPreparation, ← Matrix.mul_assoc (oracleUnitary H ⊗ₖ _), raw_mul_encoding,
    Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_overlayEncoding_mul_self, Matrix.one_mul,
    ← oracleUnitary_add, sum]

/-- The local decoding of an overlaid call: it returns the base response to the input
register and erases the routed address and the auxiliary register. -/
noncomputable def overlayDecoding (address : X → Z) (over : X → Option Y) :
    SubInstrument ((Z × Y) × (X × Y)) (X × Y) Unit :=
  SubInstrument.ofMap (MatrixMap.conj (overlayEncoding address over)ᴴ) (MatrixMap.isCP_conj _)
    (MatrixMap.isTNI_conj (Matrix.posSemidef_one_sub_conjTranspose_mul_self (by
      rw [conjTranspose_conjTranspose, conjTranspose_overlayEncoding_mul_self])))

/-- The overlay decoding conjugates by the adjoint of the overlay encoding. -/
theorem branch_overlayDecoding (address : X → Z) (over : X → Option Y) (u : Unit) :
    (overlayDecoding address over).branch u = MatrixMap.conj (overlayEncoding address over)ᴴ := by
  rw [overlayDecoding, SubInstrument.branch_ofMap]

/-- Implement an arbitrary partial local overlay with exactly one syntactic base
query. The address map may be noninjective, and the local operations depend only
on the address map and the overlay. -/
noncomputable def overlayCall (address : X → Z) (over : X → Option Y) :
    QComp (qromSpec Z Y) (QReg.of (X × Y)) (QReg.of (X × Y)) Unit :=
  (QComp.act (B := QReg.of ((Z × Y) × (X × Y)))
    (SubInstrument.ofIsometry (overlayPreparation address over)
      (conjTranspose_overlayPreparation_mul_self address over))).bind fun _ =>
    (QuantumComp₂.query (A := QReg.of ((Z × Y) × (X × Y))) () (QReg.of (X × Y))
      (Equiv.refl _)).bind fun _ => QComp.act (overlayDecoding address over)

omit [Fintype Z] in
/-- The overlay preparation sends each input row only to base-query rows at its base
address. -/
theorem overlayPreparation_apply_ne_zero (address : X → Z) (over : X → Option Y)
    {i : (Z × Y) × (X × Y)} {j : X × Y} (h : overlayPreparation address over i j ≠ 0) :
    i.1.1 = address j.1 := by
  rw [overlayPreparation, oracleUnitary, mul_basisMatrix_apply, overlayEncoding,
    Matrix.mul_apply] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [basisMatrix_apply, appendUniform, of_apply, ite_mul, one_mul, zero_mul] at hm
  split_ifs at hm with hi hk
  · rw [hi, pack_fst_fst, hk]
    rfl
  · exact absurd rfl hm
  · exact absurd rfl hm

/-- An overlay call runs the overlay preparation, its one base query, and the overlay
decoding. The frame preserves the oracle database during the local operations. -/
theorem run₂_overlayCall_eq (R : QuantumRuntime (qromSpec Z Y))
    (address : X → Z) (over : X → Option Y) :
    R.run₂ .instruments (overlayCall address over) =
      ((SubInstrument.ofIsometry (overlayPreparation address over)
        (conjTranspose_overlayPreparation_mul_self address over)).frame R.D).bind (fun _ =>
        (R.queryStep (A := QReg.of ((Z × Y) × (X × Y))) () (QReg.of (X × Y))
          (Equiv.refl _)).bind fun _ => (overlayDecoding address over).frame R.D) := by
  let pre := SubInstrument.ofIsometry (overlayPreparation address over)
    (conjTranspose_overlayPreparation_mul_self address over)
  let post := overlayDecoding address over
  unfold overlayCall
  rw [QuantumRuntime.run₂_act_bind]
  apply congrArg (fun k => (pre.frame R.D).bind k)
  funext r
  rw [QuantumRuntime.run₂_query_bind]
  apply congrArg (fun k => (R.queryStep (A := QReg.of ((Z × Y) × (X × Y))) ()
    (QReg.of (X × Y)) (Equiv.refl _)).bind k)
  funext u
  change R.run₂ .instruments (QComp.act (A := QReg.of ((Z × Y) × (X × Y)))
    (B := QReg.of (X × Y)) post) = post.frame R.D
  rw [QuantumRuntime.run₂_act, SubInstrument.bind_pure]

/-- An overlay call uses local operations before and after its one base query, namely
`overlayPreparation` as an isometry and `overlayDecoding` (`run₂_overlayCall_eq`).
The frame preserves the oracle database during these local operations. -/
theorem exists_run₂_overlayCall_eq (R : QuantumRuntime (qromSpec Z Y))
    (address : X → Z) (over : X → Option Y) :
    ∃ (pre : SubInstrument (X × Y) ((Z × Y) × (X × Y)) Unit)
      (post : SubInstrument ((Z × Y) × (X × Y)) (X × Y) Unit),
      R.run₂ .instruments (overlayCall address over) =
        (pre.frame R.D).bind (fun _ =>
          (R.queryStep (A := QReg.of ((Z × Y) × (X × Y))) () (QReg.of (X × Y))
            (Equiv.refl _)).bind fun _ => post.frame R.D) :=
  ⟨_, _, run₂_overlayCall_eq R address over⟩

/-- The compiled call has exactly the fixed-table instrument of the overlaid oracle.
Instrument equality preserves off-diagonal entries and permits arbitrary spectators. -/
theorem run₂_overlayCall (address : X → Z) (over : X → Option Y) (H : Z → Y) :
    (additiveOracleRuntime H).run₂ .instruments (overlayCall address over) =
      (oracleQuery (fun x => (over x).getD (H (address x)))).frame Unit := by
  let pre := SubInstrument.ofIsometry (overlayPreparation address over)
    (conjTranspose_overlayPreparation_mul_self address over)
  let raw := (SubInstrument.relabel (oracleEquiv H)).frame (X × Y)
  have gate : (pre.bind fun _ => raw.bind fun _ => overlayDecoding address over) =
      oracleQuery (fun x => (over x).getD (H (address x))) := by
    apply DSubInstrument.ext
    funext r
    simp only [pre, raw, SubInstrument.bind, DSubInstrument.branch_bind_unit,
      DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel,
      SubInstrument.branch_ofIsometry_apply, overlayDecoding, SubInstrument.branch_ofMap,
      branch_oracleQuery_apply, MatrixMap.amplify_conj, ← MatrixMap.conj_mul]
    exact congrArg MatrixMap.conj (by
      simpa only [Matrix.mul_assoc, oracleUnitary] using
        conjTranspose_overlayEncoding_mul_oracleUnitary_kronecker_one_mul_overlayPreparation
          address over H)
  have framed := congrArg (fun p : SubInstrument (X × Y) (X × Y) Unit => p.frame Unit) gate
  simp only [SubInstrument.frame_bind] at framed
  rw [overlayCall, QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_bind,
    run₂_query, QuantumRuntime.run₂_act, SubInstrument.bind_pure]
  exact framed

/-- Transport the overlay gate through basis changes at both ends. -/
theorem run₂_relabel_overlayCall {A C : QReg} (address : X → Z) (over : X → Option Y)
    (e : A ≃ X × Y) (f : X × Y ≃ C) (H : Z → Y) :
    (additiveOracleRuntime H).run₂ .instruments
      ((QComp.act (B := QReg.of (X × Y)) (SubInstrument.relabel e)).bind fun _ =>
        (overlayCall address over).bind fun _ => QComp.act (B := C) (SubInstrument.relabel f)) =
      (SubInstrument.relabel ((e.trans (oracleEquiv (fun x => (over x).getD (H (address x))))).trans
        f)).frame Unit := by
  rw [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_bind, run₂_overlayCall,
    QuantumRuntime.run₂_act, SubInstrument.bind_pure]
  let perm := oracleEquiv (fun x => (over x).getD (H (address x)))
  have eq : ((SubInstrument.relabel e).bind fun _ => (SubInstrument.relabel perm).bind
      fun _ => SubInstrument.relabel f) = SubInstrument.relabel ((e.trans perm).trans f) := by
    rw [SubInstrument.relabel_bind_relabel, SubInstrument.relabel_bind_relabel]
    rfl
  rw [oracleQuery_eq_relabel]
  have framed := congrArg (fun p : SubInstrument A C Unit => p.frame Unit) eq
  simp only [SubInstrument.frame_bind] at framed
  exact framed

/-- Each compiled direct call fits the one-query budget. -/
theorem isQueryBound_overlayCall (address : X → Z) (over : X → Option Y) :
    (overlayCall address over).IsQueryBound (fun _ => 1) := by
  rw [overlayCall, QComp.isQueryBound_act_bind_iff]
  intro _
  refine (QuantumComp₂.isQueryBound_bind (b₁ := fun _ => 1) (b₂ := 0) ?_
    (fun _ => QComp.isQueryBound_act _ _)).mono (add_zero _).le
  exact (QuantumComp₂.isQueryBound_query_iff ..).mpr Nat.one_pos

end Quantum.AdditiveOracle
