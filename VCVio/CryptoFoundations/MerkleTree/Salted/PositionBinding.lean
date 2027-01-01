/-
Copyright (c) 2027 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module
public import VCVio.CryptoFoundations.MerkleTree.Salted.Defs
public import VCVio.CryptoFoundations.VectorCommitment.PositionBinding
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedBirthday
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer
import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# Position binding of the salted Merkle commitment

A position-binding adversary against `(SaltedMerkle.scheme enc d).toVectorCommitment` outputs a
root and two openings that conflict at some position, and wins when `Check` accepts both against
the lazily sampled random oracle (`VectorCommitment.positionBindingAdvantage`). If the adversary
makes at most `t` oracle queries, it wins with probability at most
`(t + 2 * (2 ^ d * (d + 1))).choose 2 / Nat.card Y`
(`SaltedMerkle.positionBindingAdvantage_le`). The budget `t` counts oracle queries only; coins are
free. No domain separation between leaf and node inputs is assumed: the encoding is only
injective on each kind of input.

The proof reads the event off the final cache of the random oracle. Both checks are rechecks of
their query logs, so when both accept, every entry of both logs is in the final cache
(`OracleSpec.QueryLog.agreesWith_snd_of_mem_support_run_simulateQ_withCaching_recheck`). At the
conflicting position both labelled paths are then cached under the same root, and a cache without
collisions holds at most one such path (`MerkleTreeHashing.eq_of_pathLog_mem`), so the two leaf
inputs and hence the two values agree (`SaltedMerkle.not_conflict_of_checkOn`). The event lies
inside a collision of the final cache. The experiment makes at most `t + 2 * (2 ^ d * (d + 1))`
oracle queries (`SaltedMerkle.isQueryBoundP_positionBindingExperiment`), so the birthday bound of
the lazily sampled random oracle (`OracleComp.prEvent_romImpl_collision_le_choose`) gives the
bound.

The bound charges every check query of both openings, `2 ^ d * (d + 1)` for each, not only the
`d + 1` queries of the conflicting position. It is a variant of the bound of Chiesa–Yogev,
Lemma 18.4.1, which is `t² / 2^(λ + 1)` for `t ≥ 2 (d + 1)²`, where `|Y| = 2^λ`; the text there
calls `(t + 2 (d + 1)).choose 2 / 2^λ` the straightforward bound.

At `Nat.card Y = 2 ^ 256`, `t = 2 ^ 64` and `d = 20` the bound is about `2 ^ (-129)`. It is at
least one, and so says nothing, once `(t + 2 * (2 ^ d * (d + 1))).choose 2 ≥ Nat.card Y`, for
example when `Y` has one element.

## Main results

* `SaltedMerkle.not_conflict_of_checkOn`: two openings that the table check accepts against one
  root on a cache without collisions do not conflict.
* `SaltedMerkle.isQueryBoundP_positionBindingExperiment`: the position-binding experiment makes
  at most `t + 2 * (2 ^ d * (d + 1))` oracle queries.
* `SaltedMerkle.positionBindingAdvantage_le`: the position-binding advantage is at most
  `(t + 2 * (2 ^ d * (d + 1))).choose 2 / Nat.card Y`.

## References

* [Chiesa–Yogev, *Building Cryptographic Proofs from Hash Functions*, Version 1.2,
  Lemma 18.4.1](https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L12981-L13005).
-/

public section

open OracleComp OracleSpec MerkleTreeHashing VectorCommitment
open scoped ENNReal

namespace SaltedMerkle

variable {X Y Salt Msg : Type} [DecidableEq X] [DecidableEq Y]
  (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)

/-- Two openings that the table check accepts against the same root, on a cache without
collisions, do not conflict: at a common position both labelled paths are cached under that root,
so they are the same path with the same leaf input, and the leaf encoding is injective. -/
theorem not_conflict_of_checkOn {d : ℕ} {C : (X →ₒ Y).QueryCache} (hC : ¬ CacheHasCollision C)
    {rt : Y} {a₁ a₂ : PartialVec (2 ^ d) Msg} {pf₁ pf₂ : Pf Y Salt d}
    (h₁ : checkOn enc d C rt a₁ pf₁ = true) (h₂ : checkOn enc d C rt a₂ pf₂ = true) :
    ¬ PartialVec.Conflict a₁ a₂ := by
  rintro ⟨i, x, y, hx, hy, hxy⟩
  obtain ⟨hpf₁, hmem₁⟩ := leafLog_sub_of_checkOn enc h₁
  obtain ⟨hpf₂, hmem₂⟩ := leafLog_sub_of_checkOn enc h₂
  obtain ⟨pp₁, hpp₁⟩ := Option.isSome_iff_exists.mp ((hpf₁ i).trans (by rw [hx]; rfl))
  obtain ⟨pp₂, hpp₂⟩ := Option.isSome_iff_exists.mp ((hpf₂ i).trans (by rw [hy]; rfl))
  have hp₁ := hmem₁ i x pp₁ hx hpp₁
  have hp₂ := hmem₂ i y pp₂ hy hpp₂
  have hD : ∀ ⦃x₀ x₁ : X⦄ ⦃y : Y⦄, C x₀ = some y → C x₁ = some y → x₀ = x₁ :=
    fun _ _ y h₀ h₁ ↦ cache_lookup_eq_of_noCollision hC h₀ ⟨y, h₁, HEq.rfl⟩
  obtain ⟨hleaf, -⟩ := eq_of_pathLog_mem (enc.node_injective ()) hD _
    (fun q hq ↦ hp₁ q (List.mem_rotate.mpr hq)) (fun q hq ↦ hp₂ q (List.mem_rotate.mpr hq))
  exact hxy (congrArg Prod.fst (enc.leaf_injective () hleaf))

variable [SampleableType Salt]

/-- `Check` of the salted Merkle commitment makes at most `2 ^ d * (d + 1)` oracle queries. -/
private theorem isQueryBoundP_check (d : ℕ) (rt : Y) (ans : PartialVec (2 ^ d) Msg)
    (pf : Pf Y Salt d) :
    IsQueryBoundP ((scheme enc d).toVectorCommitment.check rt ans pf) (· matches .inr _)
      (2 ^ d * (d + 1)) := by
  change IsQueryBoundP (liftComp ((pairs enc d rt ans pf).elim (pure false) QueryLog.recheck)
    (unifSpec + (X →ₒ Y))) _ _
  refine IsQueryBoundP.liftComp_subSpec (p := fun _ ↦ True) (fun _ ↦ iff_of_true trivial rfl) ?_
  cases hlog : pairs enc d rt ans pf with
  | none => exact isQueryBoundP_pure _ _ _
  | some log =>
    refine (QueryLog.isQueryBoundP_recheck log _).mono
      ((length_pairs_le enc rt ans pf log hlog).trans (Nat.mul_le_mul_right _ ?_))
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- The position-binding experiment of the salted Merkle commitment makes at most
`t + 2 * (2 ^ d * (d + 1))` oracle queries when the adversary makes at most `t`: each of the two
checks makes at most `2 ^ d * (d + 1)`. -/
theorem isQueryBoundP_positionBindingExperiment [DecidableEq Msg] (d : ℕ)
    {adversary : PositionBindingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)} {t : ℕ}
    (h : adversary.MakesAtMostQueries t) :
    IsQueryBoundP ((scheme enc d).toVectorCommitment.positionBindingExperiment adversary)
      (· matches .inr _) (t + 2 * (2 ^ d * (d + 1))) := by
  rw [positionBindingExperiment]
  refine isQueryBoundP_bind h fun out _ ↦ ?_
  obtain ⟨cm, ⟨a₁, pf₁⟩, a₂, pf₂⟩ := out
  dsimp only
  split_ifs
  · rw [two_mul]
    exact isQueryBoundP_bind (isQueryBoundP_check enc d _ _ _) fun _ _ ↦
      (isQueryBoundP_bind (isQueryBoundP_check enc d _ _ _) fun _ _ ↦
        isQueryBoundP_pure _ _ 0).mono (Nat.add_zero _).le
  · exact isQueryBoundP_pure _ _ _

variable [SampleableType Y]

/-- A `Check` run against the lazily sampled random oracle that accepts leaves a final cache on
which the table check accepts, and so does every larger cache. -/
private theorem checkOn_of_mem_support_run_check {d : ℕ} {rt : Y}
    {ans : PartialVec (2 ^ d) Msg} {pf : Pf Y Salt d} {c : (X →ₒ Y).QueryCache}
    {z : Bool × (X →ₒ Y).QueryCache}
    (hz : z ∈ support ((simulateQ (X →ₒ Y).romImpl
      ((scheme enc d).toVectorCommitment.check rt ans pf)).run c))
    (htrue : z.1 = true) {C : (X →ₒ Y).QueryCache} (hC : z.2 ≤ C) :
    checkOn enc d C rt ans pf = true := by
  change z ∈ support ((simulateQ (unifFwdImpl (X →ₒ Y) + (X →ₒ Y).randomOracle)
    (liftComp ((pairs enc d rt ans pf).elim (pure false) QueryLog.recheck)
      (unifSpec + (X →ₒ Y)))).run c) at hz
  rw [QueryImpl.simulateQ_add_liftComp_right] at hz
  cases hlog : pairs enc d rt ans pf with
  | none =>
    rw [hlog, Option.elim_none, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    simp [hz] at htrue
  | some log =>
    rw [hlog, Option.elim_some] at hz
    have hagree := QueryLog.agreesWith_snd_of_mem_support_run_simulateQ_withCaching_recheck
      uniformSampleImpl hz htrue
    rw [QueryLog.agreesWith_eq_true_iff] at hagree
    simp only [checkOn, hlog, Option.elim_some, QueryLog.agreesWith_eq_true_iff]
    exact fun p hp ↦ hC (hagree p hp)

/-- Every run of the position-binding experiment that the adversary wins ends with a cache that
has a collision. -/
private theorem cacheHasCollision_of_mem_support_run_positionBindingExperiment [DecidableEq Msg]
    {d : ℕ} {adversary : PositionBindingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)}
    {z : Bool × (X →ₒ Y).QueryCache}
    (hz : z ∈ support ((simulateQ (X →ₒ Y).romImpl
      ((scheme enc d).toVectorCommitment.positionBindingExperiment adversary)).run ∅))
    (htrue : z.1 = true) : CacheHasCollision z.2 := by
  by_contra hC
  rw [positionBindingExperiment, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨cm, ⟨a₁, pf₁⟩, a₂, pf₂⟩, c₀⟩, -, hz⟩ := hz
  dsimp only at hz
  split_ifs at hz with hconf
  · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨ok₁, c₁⟩, h₁, hz⟩ := hz
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨ok₂, c₂⟩, h₂, hz⟩ := hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨rfl, rfl⟩ : ok₁ = true ∧ ok₂ = true := by simpa using htrue
    have hle : c₁ ≤ c₂ :=
      le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl _ h₂
    exact not_conflict_of_checkOn enc hC (checkOn_of_mem_support_run_check enc h₁ rfl hle)
      (checkOn_of_mem_support_run_check enc h₂ rfl le_rfl) hconf
  · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    simp [hz] at htrue

/-- **Position binding of the salted Merkle commitment.** An adversary that makes at most `t`
oracle queries outputs a root and two conflicting openings that `Check` both accepts with
probability at most `(t + 2 * (2 ^ d * (d + 1))).choose 2 / Nat.card Y`. The budget `t` counts
the adversary's oracle queries, not its coins. The bound charges every check query of both
openings; it is a variant of Chiesa–Yogev, Lemma 18.4.1. It is at least one once
`(t + 2 * (2 ^ d * (d + 1))).choose 2 ≥ Nat.card Y`. -/
theorem positionBindingAdvantage_le [DecidableEq Msg] (d : ℕ)
    {adversary : PositionBindingAdversary X Y Msg Y (Pf Y Salt d) (2 ^ d)} {t : ℕ}
    (h : adversary.MakesAtMostQueries t) :
    (scheme enc d).toVectorCommitment.positionBindingAdvantage adversary ≤
      ((t + 2 * (2 ^ d * (d + 1))).choose 2 : ℝ≥0∞) / Nat.card Y := by
  rw [positionBindingAdvantage_def, ProbCompRuntime.rom_evalDist_singleton]
  refine (prEvent_mono_of_support _ (fun z ↦ z.1 = true) (fun z ↦ CacheHasCollision z.2)
    fun z hz htrue ↦
      cacheHasCollision_of_mem_support_run_positionBindingExperiment enc hz htrue).trans ?_
  have hbound := (isQueryBoundP_congr_pred (p' := fun q ↦ q.isRight = true)
    (fun q ↦ by cases q <;> simp)).1
    (isQueryBoundP_positionBindingExperiment enc d h)
  exact prEvent_romImpl_collision_le_choose (fun _ ↦ le_rfl) _ _ fun z hz ↦
    enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle hbound hz

end SaltedMerkle
