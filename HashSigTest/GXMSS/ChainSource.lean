/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.Security.Interval.Reductions.ChainSource
public import HashSigTest.GXMSS.FilteredView
import all HashSig.GXMSS.Security.Interval.Reductions.ChainSource
import HashSig.GXMSS.Security.Interval.Reductions.SplicedView
import HashSig.GXMSS.Security.Interval.Reductions.FilteredView
import all HashSig.GXMSS.Security.Interval.Reductions.ChainPrograms
import HashSig.GXMSS.Security.Auxiliary.ChainSelection
import HashSigTest.GXMSS.SplicedView

/-!
# Joint start resampling and returned selected-mass controls

Refreshing a start changes one cell in a two-by-two table. The absorbing low-word signing
fixture returns false after its first retry. In the one-epoch source experiment, only the last
of three chain positions selects the forgery.
-/

public section
namespace GXMSS.ChainSourceProbe
open GXMSS.Reductions GXMSS.Interval.Reductions GXMSS.IntervalMerkle
open GXMSS.SplicedViewProbe GXMSS.FilteredViewProbe OracleComp OracleSpec

/-- Read the four cells in row order. -/
private def jointObservation (table : Fin 2 → Fin 2 → Bool) :
    ProbComp (Bool × Bool × Bool × Bool) :=
  pure (table 0 0, table 0 1, table 1 0, table 1 1)

/-- Coordinate refresh preserves the joint distribution of all four cells. -/
private theorem joint_resampling :
    𝒟[do
      let x ← ($ᵗ Bool : ProbComp Bool)
      let table ← GXMSS.sampleStarts Bool 1 2
      jointObservation (Function.update table 0 (Function.update (table 0) 1 x))] =
      𝒟[GXMSS.sampleStarts Bool 1 2 >>= jointObservation] := by
  exact sampleStarts_coordinate_resampling_bind (H := Bool) (h := 1) (v := 2)
    (0 : Fin 2) (1 : Fin 2) jointObservation

/-- Only the selected cell changes, including when its row and column neighbours differ. -/
private theorem joint_coordinates (table : Fin 2 → Fin 2 → Bool) (x : Bool) :
    jointObservation (Function.update table 0 (Function.update (table 0) 1 x)) =
      pure (table 0 0, x, table 1 0, table 1 1) := by
  simp [jointObservation, Function.update]

/-- The actual absorbing adaptive run returns a false observation after one retry draw. -/
theorem killed_returned_false (response : Bool) :
    (fun out => out.elim false (fun _ => true)) <$>
      filteredChainSpliceView hash lowEncoding 1 middle adversary () guess guess response
        starts fillers = (do
          let _ ← ($ᵗ Unit : ProbComp Unit)
          pure false) := by
  rw [killed_adaptive_program]
  simp [map_eq_bind_pure_comp]

/-- The constant false event has zero true mass in the actual killed returned view. -/
private theorem killed_true_mass (response : Bool) :
    𝒟[(fun out => out.elim false (fun _ => true)) <$>
      filteredChainSpliceView hash lowEncoding 1 middle adversary () guess guess response
        starts fillers] {true} = 0 := by
  rw [killed_returned_false]
  simp

open GXMSS.Interval.Reductions.Chain SyncSignatureAlg

private def unitHash : HashInstance Unit ((Fin 1 × Fin 1 × Fin 3) ⊕ (Fin 1 × Fin 1))
    Unit Unit 0 2 1 where
  thf := ⟨pure (), fun _ _ _ => ()⟩
  digestInput := Function.Embedding.refl _
  pairInput := ⟨fun _ => (), fun _ _ _ => Subsingleton.elim ..⟩
  vectorInput := ⟨fun _ => (), fun _ _ _ => Subsingleton.elim ..⟩
  chainTweak := ⟨Sum.inl, Sum.inl_injective⟩
  treeTweak := ⟨Sum.inr, Sum.inr_injective⟩
  chain_ne_tree := fun _ _ => Sum.inl_ne_inr

private def zeroWord : IncomparableEncoding Unit Unit Unit (Fin 1) 1 4 where
  code := {fun _ => 0}
  incomparable := by
    intro x hx y hy hne
    exact (hne (hx.trans hy.symm)).elim
  encode := fun _ _ _ _ => some (fun _ => 0)
  mem_code_of_encode_eq_some := by
    rintro _ _ _ _ _ ⟨⟩
    rfl

private def unusedForgery : UnforgeableAdversary unifSpec (GXMSS.PublicKey Unit Unit)
    (Fin 1) Unit (GXMSS.Signature Unit Unit 0 1) where
  forge _ := pure (0, (), ⟨(), fun _ => (), fun _ => ()⟩)

/-- The unused forgery selects position two, the predecessor of the chain endpoint. -/
private theorem unused_cut (j : Fin 3) (f : Fillers (Interval.full 0) Unit) :
    fixedSelectedSourceProgram unitHash zeroWord 1 (Interval.full 0) unusedForgery
      () (0, 0, j) f = (do
        let _ ← GXMSS.sampleStarts Unit 0 1
        pure (decide (j = 2))) := by
  unfold fixedSelectedSourceProgram
  apply bind_congr
  intro starts
  have hf : f = fun _ => () := Subsingleton.elim ..
  have hs : starts = fun _ _ => () := Subsingleton.elim ..
  subst f starts
  fin_cases j <;> rfl

/-- The public source experiment accepts exactly one of three equally likely positions. -/
private theorem unused_source_probability :
    Pr{let b ← (selectedSourceExperiment unitHash zeroWord 1 (Interval.full 0)
        (by decide) (by decide) unusedForgery)}[b = true] = (3 : ENNReal)⁻¹ := by
  have hguess (s : Fin 1 × Fin 1 × Fin 3) :
      activeGuess (w := 2) (v := 1) (Interval.full 0) s = (0, 0, s.2.2) := by
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Subsingleton.elim ..) rfl)
  calc
    _ = Pr{let s ← $ᵗ (Fin 1 × Fin 1 × Fin 3)}[s.2.2 = 2] := by
      simp only [selectedSourceExperiment, jointOuterDraw, bind_assoc, pure_bind,
        show unitHash.thf.seedGen = pure () from rfl, map_eq_bind_pure_comp, prEvent_def]
      apply congrArg (fun μ : MeasureTheory.Measure Prop => μ {True})
      apply evalDist_bind_congr_of_support
      intro s _
      change Fin 1 × Fin 1 × Fin 3 at s
      rw [hguess s]
      simp only [unused_cut s.2.2, bind_assoc, pure_bind, Function.comp_apply, decide_eq_true_eq,
        OracleComp.evalDist_bind_const]
    _ = _ := by
      rw [SampleableType.prEvent_uniformSample]
      have count : (Finset.univ.filter fun s : Fin 1 × Fin 1 × Fin 3 =>
          s.2.2 = 2).card = 1 := by decide
      rw [count]
      norm_num

end GXMSS.ChainSourceProbe
