/-
Copyright (c) 2026 Julian Sutherland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

module

public import VCVioFoxglove.OracleComp.ROMProb
public import Foxglove.Rules

/-! # Example: a random-oracle query under a frame and a conditioning

What the logic adds to an adaptive proof.  `WP_HASH_LAW` gives a whole program its law, and a
bound on that law is then a calculation on a `PMF` (`cm_multiExtractGame_law` in
`MultiExtractability.lean` is one).  The logic is for the facts such a calculation has to
carry by hand through every step: what is already known about earlier samples, and that a new
sample does not disturb it.

`wp_hash_query_frame_cond` is one step of such a proof.  Before a query the adversary holds an
earlier sample `Y` with law `μ`, and some unrelated assertion `P`.  After the query:

* `P` still holds: it is framed around the query (`WP_FRAME`);
* in every fibre `Y = v` of the earlier sample the answer and new cache have the law
  `hashQueryLaw c q`, the same in every fibre, so the answer is independent of `Y`.  The
  query is analysed inside the conditioning on `Y` (`C_UNIT_R`, `C_CONS`, `WP_FRAME`), and
  `C_WP_SWAP` moves the conditioning across the `wp`. -/

public section

namespace Foxglove

namespace Examples.FramedQuery

open Iris BI Interp OracleSpec OracleComp ProbSpace

variable {k : ℕ} {β : Type}

/-- A postcondition that keeps a fact about the fibre next to the law of the result cannot tell
almost-surely-equal results apart. -/
lemma aeProper_sep_hasDistribution {α : Type} (F : FProp) (ν : PMF α) :
    AEProper fun X : RV α ↦ iprop(F ∗ X ~ ν) :=
  (aeProper_def _).2 fun X X' ↦ by
    iintro ⟨Heq, HF, HX⟩
    isplitl [HF]
    · iexact HF
    · iapply ((aeProper_def _).1 (aeProper_hasDistribution ν) X X')
      isplitl [Heq]
      · iexact Heq
      · iexact HX

/-- **A query under a frame and a conditioning.**  A query to the random oracle preserves a
framed assertion `P`, and its answer has the law `hashQueryLaw c q` in every fibre of an
earlier sample `Y`. -/
theorem wp_hash_query_frame_cond (P : FProp) (Y : RV β) (μ : PMF β) (c : Cache k)
    (q : List Bool) :
    P ∗ Y ~ μ ⊢ wp (lowerState c (simulateQ (hashImpl k)
        ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))))
      ⦃X, P ∗ 𝒞⟨μ⟩ v; (⌈Y = v⌉ ∗ X ~ hashQueryLaw c q)⦄ := by
  have hcond : Y ~ μ ⊢ wp (lowerState c (simulateQ (hashImpl k)
        ((hashSpec k).query q : OracleComp (hashSpec k) (BitVec k))))
      ⦃X, 𝒞⟨μ⟩ v; (⌈Y = v⌉ ∗ X ~ hashQueryLaw c q)⦄ := by
    refine entails_trans (C_UNIT_R (E := Y) (μ := μ)).mp ?_
    refine entails_trans (C_CONS fun v ↦ ?_)
      (C_WP_SWAP (m := BernoulliM) fun v ↦ aeProper_sep_hasDistribution _ (hashQueryLaw c q))
    refine entails_trans ?_ (WP_FRAME (m := BernoulliM))
    iintro H
    isplitl [H]
    · iexact H
    · exact WP_HASH_QUERY c q
  exact entails_trans (sep_mono .rfl hcond) (WP_FRAME (m := BernoulliM))

end Examples.FramedQuery

end Foxglove
