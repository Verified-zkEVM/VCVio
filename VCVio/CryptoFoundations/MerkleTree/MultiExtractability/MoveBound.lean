/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Moves
public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.StrongBound

/-!
# Strong extraction for randomized moves

All stages use one lazy random oracle. The charged prefix ends with opening production.
The invariant keeps each previously extracted tree stable at the current log and the
terminal reduction accounts separately for the verifier.
-/

public section

namespace MerkleTreeMultiExtractability.MoveAdversary

open OracleSpec OracleComp OracleComp.RandomizedPrefix

variable {Cfg D Address Y : Type} {config : Configuration Cfg Address}
  [DecidableEq D] [DecidableEq Address] [DecidableEq Y] [SampleableType Y]
  (A : MoveAdversary D Y config) (model : MerkleTreeExtractability.NodeQueryModel D Address Y)
  (N c V : ℕ)

private theorem stable_safe (s : ExtractorState Cfg D Address Y config)
    (hn : s.totalNodeBudget ≤ N) (hc : s.checkpoints.length ≤ c) :
    Safe (fun j cache log => Coherent j cache log ∧ s.StableAt model.view log)
      (fun j _ => j + sharedExtractedLabelCountBound N c j) := by
  apply safe_of_targets (fun log => s.StableAt model.view log) (s.liveTargetSet model.view)
  · exact fun log h e he => h.append_cached model.view e.1 e.2 he
  · exact fun log h t b hb => h.append_of_not_mem_liveTargetSet model.view t b hb
  · intro j cache log h _
    obtain ⟨keys, hsize, hmem⟩ := h.keys
    exact (s.liveTargetSet_card_le_sharedExtractedLabelCountBound_of_cover model.view log
      cache keys j hsize ⟨fun t b he => h.agrees ⟨t, b⟩ he, hmem⟩).trans
      (sharedExtractedLabelCountBound_mono_budget hn hc)

private theorem finish_bound (u : A.State) (s : ExtractorState Cfg D Address Y config)
    (m j : ℕ) (cache : Cache D Y)
    (h : Coherent j cache s.cumulativeLog) (hs : s.StableAt model.view s.cumulativeLog)
    (hq : IsQueryBoundP (A.account u s) (·.isRight) m)
    (ok : ∀ z ∈ support (A.account u s), Within N c V z) :
    Pr{let z ← run (A.finish model u s) cache}[
      Transcript.HasAnyCheckpointExtractionDisagreement model z] ≤
      (multiCheckpointErrorNumerator N c V m j : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  let : UniformAnswerMeasure (D →ₒ Y) := .ofFiniteNonempty _
  rw [account, isQueryBoundP_map_iff] at hq
  refine run_logged_le_of_deterministic (A.opening u s)
    (fun claims suffix => do
      let attempts ← verifyOpeningClaims model claims
      pure (⟨s, attempts, suffix⟩ : Transcript Cfg D Address Y config))
    (Transcript.HasAnyCheckpointExtractionDisagreement model) cache m hq ?_
  intro d hd hdout
  have bound (xs) (hx : xs ∈ support d) : Within N c V (s, xs) := by
    apply ok
    rw [account, support_map]
    exact ⟨xs, hdout xs hx, rfl⟩
  cases isEmpty_or_nonempty Cfg with
  | inl hempty =>
    rw [prEvent_eq_zero_of_forall_mem_support]
    · exact bot_le
    · rintro z _ (⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩) <;> exact isEmptyElim t
  | inr hcfg =>
    obtain ⟨xs, hx⟩ := support_nonempty d
    let det : Adversary Cfg D Address Y config :=
      ⟨⟨Unit, (), fun _ _ => pure (Classical.choice hcfg, Classical.choice inferInstance, ())⟩,
        fun _ _ => d⟩
    exact det.prEvent_terminalExecution_le model N c V m j () s cache s.cumulativeLog hd
      (fun _ _ ys hy => (bound ys hy).2.2) rfl h.noCollision h.keys h.agrees h.covered hs
      (bound xs hx).1 (bound xs hx).2.1

private theorem play_bound (n i : ℕ) (u : A.State) (s : ExtractorState Cfg D Address Y config)
    (m j : ℕ) (cache : Cache D Y)
    (h : Coherent j cache s.cumulativeLog) (hs : s.StableAt model.view s.cumulativeLog)
    (hq : IsQueryBoundP (A.play A.account n i u s) (·.isRight) m)
    (ok : ∀ z ∈ support (A.play A.account n i u s), Within N c V z) :
    Pr{let z ← run (A.play (A.finish model) n i u s) cache}[
      Transcript.HasAnyCheckpointExtractionDisagreement model z] ≤
      (multiCheckpointErrorNumerator N c V m j : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  induction n generalizing i u s m j cache with
  | zero => exact A.finish_bound model N c V u s m j cache h hs hq ok
  | succ n ih =>
    have : ∀ t, Nonempty ((Spec D Y).Range t) := by
      rintro (t | t)
      · exact ⟨(0 : Fin (t + 1))⟩
      · exact inferInstanceAs (Nonempty Y)
    obtain ⟨z, hz⟩ := support_nonempty (A.play A.account (n + 1) i u s)
    obtain ⟨_, hn, hc⟩ := A.play_account_mono (n + 1) i u s hz
    have safe := stable_safe model N c s (hn.trans (ok z hz).1) (hc.trans (ok z hz).2.1)
    let f := fun (out : Move Cfg Y A.State) (log : Log D Y) =>
      let next := s.freeze log out.roots
      if out.stop then A.finish model out.next next
      else A.play (A.finish model) n (i + 1) out.next next
    let g := fun (out : Move Cfg Y A.State) (log : Log D Y) =>
      let next := s.freeze log out.roots
      if out.stop then A.account out.next next else A.play A.account n (i + 1) out.next next
    let terminal := fun (_ : Move Cfg Y A.State) (r k : ℕ) (_ : Cache D Y) (_ : Log D Y) =>
      (multiCheckpointErrorNumerator N c V r k : ENNReal)
    refine (bounds_logged safe (Within N c V)
      (Transcript.HasAnyCheckpointExtractionDisagreement model)
      (A.move i u s) f g terminal ?_ m j cache s.cumulativeLog ⟨h, hs⟩ hq ok).trans ?_
    · rintro out r k table log ⟨hcoh, hstable⟩ hrest hok
      have hnext := hstable.freeze model.view out.roots
      dsimp only [g] at hrest hok
      dsimp only [f, terminal]
      split <;> rename_i hstop
      · rw [ite_eq_left hstop] at hrest hok
        exact A.finish_bound model N c V out.next (s.freeze log out.roots)
          r k table hcoh hnext hrest hok
      · rw [ite_eq_right hstop] at hrest hok
        exact ih (i + 1) out.next (s.freeze log out.roots) r k table hcoh hnext hrest hok
    · exact mul_le_mul' (cost_le _ (multiCheckpointErrorNumerator N c V)
        (fun r k _ => multiCheckpointErrorNumerator_hit_le N c V r k)
        (fun r k _ hr => multiCheckpointErrorNumerator_miss_le N c V r k hr)
        (A.move i u s) g terminal (fun _ _ _ _ _ => le_rfl) m j cache s.cumulativeLog hq) le_rfl

/-- All three disagreement events for randomized, adaptively stopped moves.
Private draws are free. Every adversarial hash call, including a hit, consumes budget. -/
theorem rom_bound (rounds q : ℕ) (h : A.Bounded rounds N c V q) :
    Pr{let z ← run (A.inner model rounds) ∅}[
      Transcript.HasAnyCheckpointExtractionDisagreement model z] ≤
      (multiCheckpointROMErrorNumerator N c V q : ENNReal) * (Nat.card Y : ENNReal)⁻¹ :=
  A.play_bound model N c V rounds 0 A.initial .empty q 0 ∅ coherent_empty
    (by simp [ExtractorState.StableAt]) h.1 h.2

/-- Closed form in the total node and checkpoint budgets, verifier overhead and
adversarial hash budget. -/
theorem rom_bound_closed (rounds q : ℕ) (h : A.Bounded rounds N c V q) :
    Pr{let z ← run (A.inner model rounds) ∅}[
      Transcript.HasAnyCheckpointExtractionDisagreement model z] ≤
      ((q.choose 2 + min N (2 * q + c) * (q + V) : ℕ) : ENNReal) * (Nat.card Y : ENNReal)⁻¹ := by
  rw [← multiCheckpointROMErrorNumerator_eq_choose_add_min_mul]
  exact A.rom_bound model N c V rounds q h

end MerkleTreeMultiExtractability.MoveAdversary
