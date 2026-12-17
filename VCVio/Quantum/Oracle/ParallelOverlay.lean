/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.Quantum.Oracle.Overlay
public import VCVio.Quantum.Oracle.Parallel
import all VCVio.Quantum.Oracle.Overlay
import VCVio.Quantum.Oracle.Compressed.Basic

/-!
# Parallel routing of public answers

Route every lane through the serial overlay isometry. Group the live base ports
together so the oracle between preparation and decoding is one simultaneous query.
-/

public section

open Matrix
open scoped Kronecker ComplexOrder
namespace Quantum.AdditiveOracle.Parallel
noncomputable section

variable {A B C R S T : Type} {k : ℕ}

/-- Tensor copies of a rectangular operator in caller-specified layouts. -/
@[expose] def lift (e : R ≃ (Fin k → A)) (f : S ≃ (Fin k → B)) (M : Matrix A B ℂ) :
    Matrix R S ℂ := Matrix.of fun x y => ∏ i, M (e x i) (f y i)

private theorem adj (e : R ≃ (Fin k → A)) (f : S ≃ (Fin k → B)) (M : Matrix A B ℂ) :
    (lift e f M)ᴴ = lift f e Mᴴ := by
  ext
  simp [lift]

private theorem mul [Fintype B] [Fintype S] (e : R ≃ (Fin k → A))
    (f : S ≃ (Fin k → B)) (g : T ≃ (Fin k → C)) (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    lift e f M * lift f g N = lift e g (M * N) := by
  ext x y
  simp only [lift, Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Equiv.sum_comp f (fun p => ∏ i, M (e x i) (p i) * N (p i) (g y i))).trans
    (Fintype.prod_sum (fun i z => M (e x i) z * N z (g y i))).symm

private theorem iso [Fintype A] [Fintype R] [DecidableEq B] [DecidableEq S]
    (e : R ≃ (Fin k → A)) (f : S ≃ (Fin k → B)) (M : Matrix A B ℂ)
    (h : Mᴴ * M = 1) : (lift e f M)ᴴ * lift e f M = 1 := by
  rw [adj, mul, h]
  ext
  simp only [lift, of_apply, Matrix.one_apply, Fintype.prod_boole, ← funext_iff,
    f.injective.eq_iff]

/-- Group each query lane with its auxiliary lane. -/
@[expose] def zip (k : ℕ) (A B : Type) :
    ((Fin k → A) × (Fin k → B)) ≃ (Fin k → A × B) :=
  (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => A) (fun _ => B)).symm

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z]

omit [Fintype X] [Fintype Y] in
private theorem gate (H : X → Y) (k : ℕ) :
    lift (Equiv.refl _) (Equiv.refl _) (oracleUnitary H) = parallelOracleUnitary H k := by
  ext a b
  change (∏ i, if a i = oracleEquiv H (b i) then (1 : ℂ) else 0) =
    if a = parallelOracleEquiv H k b then 1 else 0
  simp only [Fintype.prod_boole, funext_iff, parallelOracleEquiv_apply]
  congr 1

omit [Fintype X] [Fintype Y] [Fintype Z] in
private theorem framed (H : Z → Y) (k : ℕ) :
    lift (zip k (Z × Y) (X × Y)) (zip k (Z × Y) (X × Y))
      (oracleUnitary H ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
    parallelOracleUnitary H k ⊗ₖ (1 : Matrix (Fin k → X × Y) (Fin k → X × Y) ℂ) := by
  rw [← gate]
  ext a b
  simp only [lift, of_apply, kroneckerMap_apply, Finset.prod_mul_distrib,
    Matrix.one_apply, Fintype.prod_boole, funext_iff]
  congr 1
  congr 1

variable (address : X → Z) (over : X → Option Y) (k : ℕ)

local notation "In" => (Fin k → X × Y)
local notation "Aux" => ((Fin k → Z × Y) × In)

/-- Route all live answers and uniform auxiliary registers into a single batch. -/
@[expose] def prepare : Matrix Aux In ℂ :=
  lift (zip k _ _) (Equiv.refl _) (overlayPreparation address over)

/-- The code space after the public offsets have been applied. -/
@[expose] def encode : Matrix Aux In ℂ :=
  lift (zip k _ _) (Equiv.refl _) (overlayEncoding address over)

theorem prepare_iso : (prepare address over k)ᴴ * prepare address over k = 1 :=
  iso _ _ _ (conjTranspose_overlayPreparation_mul_self address over)

theorem encode_iso : (encode address over k)ᴴ * encode address over k = 1 :=
  iso _ _ _ (conjTranspose_overlayEncoding_mul_self address over)

/-- Exact implementation for every fixed table, even with repeated addresses. -/
theorem decode_query_prepare (H : Z → Y) :
    (encode address over k)ᴴ * ((parallelOracleUnitary H k ⊗ₖ (1 : Matrix In In ℂ)) *
      prepare address over k) =
    parallelOracleUnitary (fun x => (over x).getD (H (address x))) k := by
  rw [encode, prepare, ← framed, adj, mul, mul,
    conjTranspose_overlayEncoding_mul_oracleUnitary_kronecker_one_mul_overlayPreparation, gate]

/-- Local preparation for the batched base port. -/
@[expose] def before : SubInstrument In Aux Unit :=
  SubInstrument.ofIsometry _ (prepare_iso address over k)

/-- Decode the output by projecting back onto the routing code. -/
@[expose] def afterQuery : SubInstrument Aux In Unit :=
  SubInstrument.ofMap (MatrixMap.conj (encode address over k)ᴴ) (MatrixMap.isCP_conj _)
    (MatrixMap.isTNI_conj (Matrix.posSemidef_one_sub_conjTranspose_mul_self (by
      rw [conjTranspose_conjTranspose, encode_iso])))

end
end Quantum.AdditiveOracle.Parallel
