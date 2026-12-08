/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.ArrivalBudget
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Replay.HiddenVerifier
public import VCVio.Quantum.Comp.HistoryRun
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.RankPrefix
import all HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Overlay

/-!
# Terminal verifier hits in the canonical reference

The terminal instrument retains the actual joint ledger, classical output and residual state.
The verifier can follow an adaptive path through the open table. Redrawing a cell still
unavailable at termination preserves that path and its terminal weight.

Without a verifier hit, every canonical input the verifier reads has available children
(`available_children_of_canonicalVerifierRead`).
-/

public section

open Quantum OracleSpec MeasureTheory
open scoped BigOperators ENNReal

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open SLHDSA.SHAKE128s.CanonicalGraph

/-- The verifier's unopened-match event at a fixed signing ledger is the same
under the full and reference graph overlays of the same base table. -/
theorem wire_verify_unopenedMatch_iff (setup : Setup) (served : List HashOutput)
    (base : Bytes → HashOutput) (request : Message) (wire : Bytes) :
    let fullCache : QueryCache HashSpec := QueryCache.ofFn fun input =>
      some (full setup base input)
    let openCache : QueryCache HashSpec := QueryCache.ofFn fun input =>
      some (reference setup served base input)
    let hit := fun input => HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
      (locateGuess setup.publicSeed input)
    (∃ input, (∃ entry ∈ HiddenVerifier.wireVerifyLog fullCache setup.pk request wire,
        entry.1 = .inr input) ∧ hit input) ↔
      ∃ input, (∃ entry ∈ HiddenVerifier.wireVerifyLog openCache setup.pk request wire,
        entry.1 = .inr input) ∧ hit input := by
  dsimp only
  refine HiddenVerifier.wire_verify_hit_iff _ _ _ _ _ _ ?_
  intro input h
  change full setup base input = reference setup served base input
  by_contra hne
  exact h (unopenedMatch_of_reference_ne_full setup served base input (Ne.symm hne))


variable {X : Type} [Fintype X] [DecidableEq X]
  (address : X → Bytes) (base : Bytes → HashOutput) (memo : Bytes → Digest)
  {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}

/-- Joint terminal instrument of the reference, including the signing ledger. -/
noncomputable def referenceTerminal (setup : Setup)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) :
    DSubInstrument (A × Unit) (List HashOutput × (Σ u, Z u)) (fun b => b.2.1 × Unit) :=
  QuantumComp.runWithHistory (QReg.of Unit) (fun _ _ h => h) (referenceLedger X)
    (fun o _ => (I o).frame Unit)
    (fun k E e h => (referenceRuntime address base memo setup h).queryStep k E e) x served

/-- At a fixed memo, changing the PRF seed leaves the entire reference terminal instrument
unchanged. The open table and the assembled signatures use the other setup coordinates. -/
theorem referenceTerminal_prf_irrel (prf prf' publicSeed : Digest) (table : Cells × Padding)
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) :
    referenceTerminal address base memo I ⟨prf, publicSeed, table⟩ x served =
      referenceTerminal address base memo I ⟨prf', publicSeed, table⟩ x served := by
  rfl

/-- Each still-unavailable coordinate can be redrawn without changing a terminal branch. -/
theorem referenceTerminal_branch_redraw (setup : Setup)
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (b : List HashOutput × (Σ u, Z u)) (i : Node) (v : Digest) (hi : ¬ available setup b.1 i) :
    (referenceTerminal address base memo I (redraw setup i v) (x (redraw setup i v).pk)
      served).branch b =
    (referenceTerminal address base memo I setup (x setup.pk) served).branch b := by
  rw [pk_redraw setup b.1 i v hi]
  unfold referenceTerminal
  refine QuantumComp.runWithHistory_branch_eq_of_hidden _ _ _ _ _ _ _
    (fun h => ¬ available setup h i) (fun _ _ _ h => h)
    (fun k r h hj ha => hj (referenceLedger_available X setup i k r h ha))
    (fun _ _ _ _ => rfl) ?_ _ _ _ hi
  intro B k E e r h hr
  apply LinearMap.ext
  intro M
  rw [QuantumRuntime.queryStep_branch_apply, QuantumRuntime.queryStep_branch_apply,
    DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply]
  rw [referenceRuntime_step_branch_redraw address base memo setup h i v k r hr]

private noncomputable def verifyLog (setup : Setup) (served : List HashOutput) (g : Game.Forgery) :=
  HiddenVerifier.wireVerifyLog (QueryCache.ofFn (fun inp =>
    some (reference setup served base inp))) setup.pk g.message g.signature

private noncomputable def entryGuess (seed : Digest)
    (entry : (i : (Game.World FIPS205.Answer).Domain) × (Game.World FIPS205.Answer).Range i) :
    Option (Node × Digest) :=
  match entry.1 with
  | .inl _ => none
  | .inr inp => locateGuess seed inp

/-- The one coordinate and value guessed by a verifier log position, if it is a located raw
query. Positions beyond the end of the log yield no guess. -/
noncomputable def verifierGuess (setup : Setup) (served : List HashOutput) (g : Game.Forgery)
    (j : ℕ) : Option (Node × Digest) :=
  (verifyLog base setup served g)[j]?.bind (entryGuess setup.publicSeed)

/-- Redrawing a coordinate still unavailable at the ledger leaves every verifier guess unchanged:
the verifier log reads only the public key and the reference table, which do not depend on that
coordinate. -/
theorem verifierGuess_redraw (setup : Setup) (served : List HashOutput)
    (g : Game.Forgery) (j : ℕ) (i : Node) (v : Digest) (hi : ¬ available setup served i) :
    verifierGuess base (redraw setup i v) served g j = verifierGuess base setup served g j := by
  have hr := reference_redraw setup served base i v hi
  have hp := pk_redraw setup served i v hi
  unfold verifierGuess verifyLog
  rw [hp, hr]
  rfl

/-- An actual full-table verifier hit at the final ledger occurs at one of the
bounded open-table log positions. -/
theorem full_hit_iff_verifierGuess (setup : Setup) (served : List HashOutput) (g : Game.Forgery) :
    let cache : QueryCache HashSpec := QueryCache.ofFn fun t => some (full setup base t)
    let hit := HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
    (∃ input, (∃ entry ∈ HiddenVerifier.wireVerifyLog cache setup.pk g.message g.signature,
        entry.1 = .inr input) ∧ hit (locateGuess setup.publicSeed input)) ↔
      ∃ j : Fin Bridge.verifierCap, hit (verifierGuess base setup served g j) := by
  dsimp only
  refine (wire_verify_unopenedMatch_iff setup served base g.message g.signature).trans ?_
  let log := verifyLog base setup served g
  have hlen : log.length ≤ Bridge.verifierCap := HiddenVerifier.wire_verify_log_length_le ..
  constructor
  · rintro ⟨inp, ⟨entry, he, hraw⟩, hhit⟩
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (show entry ∈ log from he)
    refine ⟨⟨j, hj.trans_le hlen⟩, ?_⟩
    change HiddenRelease.UnopenedMatch _ _ (log[j]?.bind _)
    rw [List.getElem?_eq_getElem hj, Option.bind_some, heq]
    simpa [entryGuess, hraw] using hhit
  · rintro ⟨j, hj⟩
    change HiddenRelease.UnopenedMatch _ _ (log[j.val]?.bind _) at hj
    cases he : log[j.val]? with
    | none => simp [he, HiddenRelease.UnopenedMatch] at hj
    | some entry =>
      rw [he, Option.bind_some] at hj
      cases hr : entry.1 with
      | inl n => simp [entryGuess, hr, HiddenRelease.UnopenedMatch] at hj
      | inr inp =>
        exact ⟨inp, ⟨entry, List.mem_of_getElem? he, hr⟩, by simpa [entryGuess, hr] using hj⟩

/-- A full-table verifier log contains a raw query matching an unopened cell. -/
def VerifierHit (setup : Setup) (served : List HashOutput) (g : Game.Forgery) : Prop :=
  let cache : QueryCache HashSpec := QueryCache.ofFn fun inp => some (full setup base inp)
  ∃ inp, (∃ entry ∈ HiddenVerifier.wireVerifyLog cache setup.pk g.message g.signature,
      entry.1 = .inr inp) ∧ HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
        (locateGuess setup.publicSeed inp)

/-- A verifier hit is an unopened match at one of the bounded verifier log positions. -/
theorem verifierHit_iff_verifierGuess (setup : Setup) (served : List HashOutput)
    (g : Game.Forgery) :
    VerifierHit base setup served g ↔ ∃ j : Fin Bridge.verifierCap,
      HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
        (verifierGuess base setup served g j) :=
  full_hit_iff_verifierGuess base setup served g

/-- At a terminal ledger without a verifier hit, the full and open overlays give
the same stock verifier decision on the same wire forgery. -/
theorem wire_verify_eq_of_not_verifierHit (setup : Setup) (served : List HashOutput)
    (g : Game.Forgery) (noHit : ¬ VerifierHit base setup served g) :
    HiddenVerifier.wireVerifyResult (QueryCache.ofFn fun inp => some (full setup base inp))
      setup.pk g.message g.signature =
    HiddenVerifier.wireVerifyResult
      (QueryCache.ofFn fun inp => some (reference setup served base inp))
      setup.pk g.message g.signature := by
  refine HiddenVerifier.wire_verify_eq_of_no_hit _ _ _ _ _
    (fun inp => HiddenRelease.UnopenedMatch (opened setup served) setup.table.1
      (locateGuess setup.publicSeed inp)) ?_ noHit
  intro inp h
  change full setup base inp = reference setup served base inp
  by_contra hne
  exact h (unopenedMatch_of_reference_ne_full setup served base inp (Ne.symm hne))

/-- Without a verifier hit, a canonical input the full-table verifier reads has only available
children: an unavailable child would make the read a correct guess of that hidden cell. -/
theorem available_children_of_canonicalVerifierRead (setup : Setup) (served : List HashOutput)
    (g : Game.Forgery) (parent : StructuralNode)
    (read : ∃ entry ∈ HiddenVerifier.wireVerifyLog
        (QueryCache.ofFn fun inp => some (full setup base inp)) setup.pk g.message g.signature,
      entry.1 = .inr (canonicalInput setup.publicSeed setup.table.1 parent))
    (safe : ¬ VerifierHit base setup served g) :
    ∀ child ∈ parent.children, available setup served child := by
  intro child member
  by_contra unavailable
  obtain ⟨node, hparent, hchild⟩ := CanonicalAvailability.exists_sensitiveNode_of_unavailable_child
    setup.table.1 served parent child member unavailable
  have locate : locateGuess setup.publicSeed (canonicalInput setup.publicSeed setup.table.1 parent)
      = some (child, setup.table.1 child) := by
    rw [← hparent, ← CanonicalAvailability.inputOf_eq_canonicalInput, locateGuess_inputOf, hchild]
  exact safe ⟨_, read, child, setup.table.1 child, locate,
    fun h => unavailable ((mem_opened _ _ _).mp h), rfl⟩

variable (x : PublicKey → QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
  (initial : SubState (A × Unit)) (forge : (Σ u, Z u) → Game.Forgery)

open Classical in
/-- Weight of full-table verifier hits on terminal outputs of the open reference run. -/
noncomputable def verifierHitMass (setup : Setup) : ℝ :=
  ∑' b : List HashOutput × (Σ u, Z u),
    if VerifierHit base setup b.1 (forge b.2) then
      ((referenceTerminal address base memo I setup (x setup.pk) served).post initial b
        ).matrix.trace.re else 0

/-- The wire forgery passes the given freshness test and the stock verifier at
the terminal signing ledger. -/
def wireAcceptanceEvent (setup : Setup) (fresh : (Σ u, Z u) → Prop)
    (table : List HashOutput → Bytes → HashOutput) :
    Set (List HashOutput × (Σ u, Z u)) :=
  {b | fresh b.2 ∧
    HiddenVerifier.wireVerifyResult (QueryCache.ofFn fun raw => some (table b.1 raw))
      setup.pk (forge b.2).message (forge b.2).signature = true}

/-- A terminal outcome is in the wire acceptance event when its leaf passes the freshness test
and the stock verifier accepts its forgery against the table at its ledger. -/
theorem mem_wireAcceptanceEvent_iff (setup : Setup) (fresh : (Σ u, Z u) → Prop)
    (table : List HashOutput → Bytes → HashOutput) (b : List HashOutput × (Σ u, Z u)) :
    b ∈ wireAcceptanceEvent forge setup fresh table ↔ fresh b.2 ∧
      HiddenVerifier.wireVerifyResult (QueryCache.ofFn fun raw => some (table b.1 raw))
        setup.pk (forge b.2).message (forge b.2).signature = true :=
  Iff.rfl

/-- The two stock verifier events coincide at every terminal outcome without an
unopened match. Both use the same output and freshness test. -/
theorem mem_fullAcceptanceEvent_iff_reference_of_not_verifierHit {Z : QReg → Type}
    (base : Bytes → HashOutput) (setup : Setup) (forge : (Σ u, Z u) → Game.Forgery)
    (fresh : (Σ u, Z u) → Prop) (b : List HashOutput × (Σ u, Z u))
    (noHit : ¬ VerifierHit base setup b.1 (forge b.2)) :
    b ∈ wireAcceptanceEvent forge setup fresh (fun _ => full setup base) ↔
      b ∈ wireAcceptanceEvent forge setup fresh (fun ledger => reference setup ledger base) := by
  simp only [wireAcceptanceEvent, Set.mem_ofPred_eq,
    wire_verify_eq_of_not_verifierHit base setup b.1 (forge b.2) noHit]

/-- The verifier hit weight sums nonnegative traces of terminal substates. -/
theorem verifierHitMass_nonneg (setup : Setup) :
    0 ≤ verifierHitMass address base memo I x served initial forge setup := by
  classical
  unfold verifierHitMass
  exact tsum_nonneg fun b => ite_nonneg
    ((referenceTerminal address base memo I setup (x setup.pk) served).post initial b
      ).posSemidef.trace_re_nonneg le_rfl

/-- On the same terminal reference run, either verifier's acceptance mass is bounded
by the other's acceptance mass restricted to outcomes without a full-verifier hit,
plus the full verifier's unopened-match weight. -/
theorem referenceTerminal_accept_le_add_verifierHitMass
    (setup : Setup) (fresh : (Σ u, Z u) → Prop) :
    letI : MeasurableSpace (List HashOutput × (Σ u, Z u)) := ⊤
    let outcome := (referenceTerminal address base memo I setup (x setup.pk) served
      ).outcomeMeasure initial
    let accepts := wireAcceptanceEvent forge setup fresh
    let fullMass := outcome (accepts (fun _ => full setup base))
    let openMass := outcome (accepts (fun ledger => reference setup ledger base))
    let hits := {b | VerifierHit base setup b.1 (forge b.2)}
    let hitMass := ENNReal.ofReal (verifierHitMass address base memo I x served initial forge setup)
    fullMass ≤ outcome (accepts (fun ledger => reference setup ledger base) ∩ hitsᶜ) + hitMass ∧
      openMass ≤ outcome (accepts (fun _ => full setup base) ∩ hitsᶜ) + hitMass := by
  classical
  dsimp only
  let : MeasurableSpace (List HashOutput × (Σ u, Z u)) := ⊤
  let run := referenceTerminal address base memo I setup (x setup.pk) served
  let hits := {b : List HashOutput × (Σ u, Z u) | VerifierHit base setup b.1 (forge b.2)}
  have hmass : run.outcomeMeasure initial hits =
      ENNReal.ofReal (verifierHitMass address base memo I x served initial forge setup) := by
    rw [DSubInstrument.outcomeMeasure_apply _ _ .of_discrete, verifierHitMass,
      ENNReal.ofReal_tsum_of_nonneg]
    · apply tsum_congr
      intro b
      by_cases hit : b ∈ hits <;> simp [Set.indicator, hits] at hit ⊢ <;> simp [hit, run]
    · intro b
      split_ifs
      · exact (run.post initial b).posSemidef.trace_re_nonneg
      · exact le_rfl
    · exact Summable.of_nonneg_of_le
        (fun b => ite_nonneg (run.post initial b).posSemidef.trace_re_nonneg le_rfl)
        (fun b => by
          split_ifs
          · exact le_rfl
          · exact (run.post initial b).posSemidef.trace_re_nonneg)
        (run.isCPTNIFamily.summable_trace_re_apply initial.posSemidef)
  have eventLe {s t : Set (List HashOutput × (Σ u, Z u))}
      (h : ∀ b, b ∉ hits → b ∈ s → b ∈ t) :
      run.outcomeMeasure initial s ≤ run.outcomeMeasure initial (t ∩ hitsᶜ) +
        ENNReal.ofReal (verifierHitMass address base memo I x served initial forge setup) := by
    have inclusion : s ⊆ (t ∩ hitsᶜ) ∪ hits := by
      intro b hb
      by_cases hit : b ∈ hits
      · exact Or.inr hit
      · exact Or.inl ⟨h b hit hb, hit⟩
    exact (measure_mono inclusion).trans (measure_union_le _ _ |>.trans_eq (by rw [hmass]))
  refine ⟨eventLe (fun b hb => ?_), eventLe (fun b hb => ?_)⟩
  · exact (mem_fullAcceptanceEvent_iff_reference_of_not_verifierHit base setup forge fresh
      b hb).mp
  · exact (mem_fullAcceptanceEvent_iff_reference_of_not_verifierHit base setup forge fresh
      b hb).mpr

/-- On the reference terminal instrument, replacing the open verifier by the full verifier
adds at most the weight of unopened matches. The same freshness test is used on both sides. -/
theorem referenceTerminal_fullAccept_le (setup : Setup) (fresh : (Σ u, Z u) → Prop) :
    letI : MeasurableSpace (List HashOutput × (Σ u, Z u)) := ⊤
    let outcome := (referenceTerminal address base memo I setup (x setup.pk) served
      ).outcomeMeasure initial
    let accepts := wireAcceptanceEvent forge setup fresh
    outcome (accepts (fun _ => full setup base)) ≤
      outcome (accepts (fun ledger => reference setup ledger base)) +
        ENNReal.ofReal (verifierHitMass address base memo I x served initial forge setup) := by
  dsimp only
  exact (referenceTerminal_accept_le_add_verifierHitMass address base memo I x served initial
    forge setup fresh).1.trans (add_le_add (measure_mono Set.inter_subset_left) le_rfl)

/-- The stock full-table verifier applied to the reference run's own output has terminal
unopened-match weight at most 3,929 times the inverse digest cardinality, scaled by the
input trace. The terminal forgery and signing ledger may depend on all earlier queries. -/
theorem expect_verifierHitMass_le (prf publicSeed : Digest) (padding : Padding) :
    (𝔼 s : Cells, verifierHitMass address base memo I x served initial forge
      ⟨prf, publicSeed, (s, padding)⟩) ≤ 3929 * (initial.matrix.trace.re / 2 ^ 128) := by
  classical
  let setup := fun s : Cells => (⟨prf, publicSeed, (s, padding)⟩ : Setup)
  let runAt := fun s => referenceTerminal address base memo I (setup s) (x (setup s).pk) served
  let w := fun s b => ((runAt s).post initial b).matrix.trace.re
  let hit := fun s (b : List HashOutput × (Σ u, Z u)) =>
    if VerifierHit base (setup s) b.1 (forge b.2) then w s b else 0
  have hn (s : Cells) (b) : 0 ≤ w s b := ((runAt s).post initial b).posSemidef.trace_re_nonneg
  have hdom (s : Cells) (b) : hit s b ≤ w s b := by
    dsimp only [hit]; split_ifs <;> first | exact le_rfl | exact hn _ _
  have hsum (s : Cells) : Summable (hit s) :=
    Summable.of_nonneg_of_le (fun b => ite_nonneg (hn s b) le_rfl) (hdom s)
      ((runAt s).isCPTNIFamily.summable_trace_re_apply initial.posSemidef)
  have hslot (b : List HashOutput × (Σ u, Z u)) (j : Fin Bridge.verifierCap) :
      (𝔼 s, if HiddenRelease.UnopenedMatch (opened (setup s) b.1) s
        (verifierGuess base (setup s) b.1 (forge b.2) j) then w s b else 0) ≤
          (𝔼 s, w s b) / Fintype.card Digest := by
    apply HiddenRelease.expect_unopenedClaim_le _ _ _ (fun s => hn s b)
    · intro s i v
      rw [show setup (Function.update s i v) = redraw (setup s) i v from
        (redraw_mk ..).symm]
      exact opened_redraw_self ..
    · intro s i v hi
      rw [show setup (Function.update s i v) = redraw (setup s) i v from
        (redraw_mk ..).symm]
      exact verifierGuess_redraw base (setup s) b.1 (forge b.2) j i v
        (fun ha => hi ((mem_opened ..).2 ha))
    · intro s i v hi
      simp only [w, runAt, DSubInstrument.matrix_post]
      rw [show setup (Function.update s i v) = redraw (setup s) i v from
        (redraw_mk ..).symm, referenceTerminal_branch_redraw address base memo I (setup s)
          x served b i v (fun ha => hi ((mem_opened ..).2 ha))]
  have hbranch (b : List HashOutput × (Σ u, Z u)) :
      (𝔼 s, hit s b) ≤ 3929 * ((𝔼 s, w s b) / 2 ^ 128) := by
    let term := fun s (j : Fin Bridge.verifierCap) =>
      if HiddenRelease.UnopenedMatch (opened (setup s) b.1) s
        (verifierGuess base (setup s) b.1 (forge b.2) j) then w s b else 0
    have hle (s : Cells) : hit s b ≤ ∑ j, term s j := by
      unfold hit
      split_ifs with h
      · obtain ⟨j, hj⟩ := (full_hit_iff_verifierGuess base (setup s) b.1 (forge b.2)).mp h
        change HiddenRelease.UnopenedMatch (opened (setup s) b.1) s
          (verifierGuess base (setup s) b.1 (forge b.2) j) at hj
        exact (show w s b = term s j by simp [term, hj]).le.trans
          (Finset.single_le_sum (f := term s) (fun _ _ => ite_nonneg (hn s b) le_rfl)
            (Finset.mem_univ j))
      · exact Finset.sum_nonneg fun _ _ => ite_nonneg (hn s b) le_rfl
    refine (Finset.expect_le_expect (fun s _ => hle s)).trans ?_
    rw [Finset.expect_sum_comm]
    have hc : Fintype.card Digest = 2 ^ 128 := Fintype.card_bitVec _
    simpa only [term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Bridge.verifierCap_eq, hc, Nat.cast_pow, Nat.cast_ofNat] using Finset.sum_le_sum
      (s := (Finset.univ : Finset (Fin Bridge.verifierCap))) (fun j _ => hslot b j)
  apply HiddenRelease.expect_tsum_le_of_finset hit hsum
  intro F
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun b _ => hbranch b)).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.expect_sum_comm]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.expect_le Finset.univ_nonempty (fun s _ => (runAt s).sum_trace_re_le F
      initial.posSemidef)) (by positivity)) (by positivity)

end SLHDSA.SHAKE128s.CanonicalOverlay
