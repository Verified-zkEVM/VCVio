/-
Copyright (c) 2026 VCVio Contributors, Shared Merkle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors, Shared Merkle contributors
-/

module

public import VCVio.Quantum.VC.Merkle.Shared.Simulation
public import VCVio.Quantum.VC.Merkle.Shared.Online
public import VCVio.Quantum.VC.Merkle.Shared.Offline

/-!
# Multi-extractability of shared Merkle commitments with a localized IV

The verifier and public shape rule are those of `SharedMultiExtractable`. The extraction
interface uses the localized decoder wherever the game offers extraction. The theorem combines
exact simulation, commutation, extraction correctness, offline security and online security
with the error functions in `sharedMerkleErrors`.
-/

public section

open Quantum OracleSpec MerkleTreeHashing Convexity
open scoped ENNReal

namespace SharedMerkle
open Localized
universe v w

/-- Shared Merkle multi-extractability with a localized IV decoder.

The verifier uses the supplied shape rule and validity predicate. The extractor applies
`localizeIV` to the decoder, keeping every preimage of each label reachable from the active
round-zero root. The bound counts that root within the same cap as all the other trees. -/
theorem shared_isMultiExtractableWith_localized
    {X Y LeafRole Msg Stmt Z : Type} {k plainLen kc dmax : ℕ}
    [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
    [Fintype Msg] [LinearOrder Msg] [DecidableEq Msg]
    [Fintype Z] [DecidableEq Z] [AddGroup Z]
    (enc : MerkleTreeHashing.QueryEncoding X LeafRole Unit Msg Y)
    (role : Fin k → LeafRole)
    (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
    (ivValid : ∀ (_hk : 1 ≤ k) (_stmt? : Option Stmt) (_cm₀ : RoundCm Msg Y plainLen)
      (σ₀ : RoundShape dmax), PartialVec (roundLenOf plainLen σ₀) Msg → Bool)
    (hiv : RoundIVSound enc role rule ivValid)
    (hkc : ∀ (stmt? : Option Stmt) (cm : Fin k → RoundCm Msg Y plainLen),
      (Finset.univ.filter fun i : Fin k ↦
        (rule.toShapedRule.atFull stmt? cm i).1 = true).card ≤ kc)
    (code : TpDCode k (ShapedDm (roundShapedFamily (Y := Y) (Msg := Msg) k plainLen dmax
      enc role)) Z) :
    ShapedIsMultiExtractableWith.{v, w}
      (roundShapedFamily (Y := Y) (Msg := Msg) k plainLen dmax enc role)
      rule.toShapedRule
      (fun hk c ↦ ivValid hk c.stmt? (c.cm ⟨0, hk⟩)
        (rule.toShapedRule.atFull c.stmt? c.cm ⟨0, hk⟩) (c.ans ⟨0, hk⟩))
      (sharedCompressedVCOracle X Y) (multiExtract enc role (localizeIV enc rule)) code
      (StdSimplex.barycenter : StdSimplex ℝ (X → Y))
      (fun H ↦ (sharedRomVCOracle X Y H).mixedRuntime)
      (sharedMerkleErrors (Fintype.card Y) kc dmax) := by
  rename_i dm fz dz az
  have he : dm = (inferInstance : LinearOrder Msg).toDecidableEq := Subsingleton.elim _ _
  subst dm
  obtain ⟨_, _, ha, hs, ho, hc⟩ :=
    simulation_and_commutation.{v, w} enc role rule ivValid hiv hkc code
  exact ⟨ha, hs, ho, hc, shaped_correct.{v, w} enc role (localizeIV enc rule) code kc,
    offline_correct.{v, w} enc role rule ivValid hiv code kc,
    online_correct.{v, w} enc role rule code hkc⟩

/-! ## Applying the guarantee to a supplied extractor -/

variable {X Y LeafRole Msg Stmt Z : Type} {k plainLen dmax kc : ℕ}
  [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Z] [DecidableEq Z] [AddGroup Z]
  (enc : QueryEncoding X LeafRole Unit Msg Y)
  (role : Fin k → LeafRole)
  (rule : RoundShapeRule k plainLen dmax X Y Msg Stmt)
  (ivValid : ∀ (_hk : 1 ≤ k) (_s : Option Stmt) (_cm : RoundCm Msg Y plainLen)
      (σ : RoundShape dmax), PartialVec (roundLenOf plainLen σ) Msg → Bool)
  (code : TpDCode k (ShapedDm (roundShapedFamily k plainLen dmax enc role)) Z)
omit [Fintype X] [DecidableEq X] [Fintype Y] [LinearOrder Y] [AddCommGroup Y]
  [Fintype Msg] [LinearOrder Msg] in
/-- The decoder may change metadata as long as no tuple position changes shape. -/
def LocalizationPreservesShapes :=
  ∀ (tic : SharedTpIC k (RoundCm Msg Y plainLen)) (D : Database X Y) (i : Fin tic.1.len),
    rule.toShapedRule.atTuple
      ((localizeIV enc rule).ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D) tic i =
    rule.toShapedRule.atTuple
      (rule.ivExtract (tic.2 ⟨0, tic.1.len_pos⟩) D) tic i

omit [Fintype X] in
/-- Equality of extractors is equivalent to agreement of all selected tuple shapes. -/
theorem multiExtract_localizeIV_eq_iff :
    multiExtract enc role (localizeIV enc rule) = multiExtract enc role rule ↔
      LocalizationPreservesShapes enc rule := by
  constructor
  · intro he tic D i
    exact congrArg (fun e : SharedMultiExtractor k (RoundCm Msg Y plainLen)
      (ShapedDm (roundShapedFamily k plainLen dmax enc role)) (Database X Y) =>
      (e.extract tic D i).1) he
  · intro h
    suffices hfun : (multiExtract enc role (localizeIV enc rule)).extract =
        (multiExtract enc role rule).extract from
      congrArg (fun f => (⟨f⟩ : SharedMultiExtractor k (RoundCm Msg Y plainLen)
        (ShapedDm (roundShapedFamily k plainLen dmax enc role)) (Database X Y))) hfun
    funext tic D i
    let j := Fin.castLE tic.1.len_le i
    let pack : RoundShape dmax → ShapedDm (roundShapedFamily k plainLen dmax enc role) j :=
      fun σ => ⟨σ, dataAt enc role j (tic.2 i) D σ⟩
    exact congrArg pack (h tic D i)

/-- If localization preserves each tuple shape on every table, the original extractor
itself satisfies the same bound. This condition concerns all databases accessed by the
game, including those outside the scope of `RoundIVSound`. -/
theorem shared_isMultiExtractableWith_of_preservesShapes
    (hiv : RoundIVSound enc role rule ivValid) (hkc : Cap rule kc)
    (h : LocalizationPreservesShapes enc rule) :
    ShapedIsMultiExtractableWith.{v, w} (roundShapedFamily k plainLen dmax enc role)
      rule.toShapedRule (ivCheck enc role rule ivValid)
      (sharedCompressedVCOracle X Y) (multiExtract enc role rule) code
      (StdSimplex.barycenter : StdSimplex ℝ (X → Y))
      (fun H => (sharedRomVCOracle X Y H).mixedRuntime)
      (sharedMerkleErrors (Fintype.card Y) kc dmax) := by
  have hc := shared_isMultiExtractableWith_localized.{v, w} enc role rule ivValid hiv hkc code
  rw [(multiExtract_localizeIV_eq_iff enc role rule).mpr h] at hc
  exact hc

end SharedMerkle
