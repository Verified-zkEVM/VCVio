/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import VCVio.Schemes.MaskedChainPuzzle
public import VCVio.Quantum.Oracle.MaskedChain.Preprocessing

/-!
# Quantum preprocessing in the idealized masked-chain puzzle

The actual three-phase puzzle experiment has the same endpoint law as the complete
preprocessing/online program against one uniformly sampled function. Honest generation samples
the hidden tuple between preprocessing and online execution. This exact bridge retains the
preprocessing state, public masks, endpoint and complete tuple, without an independence claim
between the retained advice and the sampled function.

The security theorem bounds preprocessing rounds and points, while retaining unrestricted
classical and quantum memory. Empty preprocessing calls are removed before counting rounds, so
the effective preprocessing round budget is `min rpre Qpre`. Auxiliary-input security with
unbounded preprocessing and bounded advice is a different model.

## Main statements

* `qromDelayAdvantage_eq_preprocessedRecoveryAdvantage`: exact agreement of the named puzzle's
  three-phase experiment with the preprocessed endpoint game.
* `qromDelaySecure_root`: `QROMDelaySecure` with bound
  `min 1 (rootPreprocessedRecoveryBound G q k (min rpre Qpre) Qpre)` for every adversary
  admitted by the phase budgets, including preprocessing states correlated with the sampled
  oracle.
-/

public section

open Quantum Quantum.MaskedChain MeasureTheory
open scoped ENNReal

namespace MaskedChainPuzzle

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- The named puzzle's complete quantum experiment agrees with the preprocessed endpoint game.
No bound is assumed on preprocessing, online queries or retained memory for this equality. -/
theorem qromDelayAdvantage_eq_preprocessedRecoveryAdvantage {q : ℕ}
    (adv : PreprocessingAdversary G q) :
    Quantum.TimeLockPuzzle.qromDelayAdvantage (scheme q) adv =
      preprocessedRecoveryAdvantage adv := by
  rw [Quantum.TimeLockPuzzle.qromDelayAdvantage,
    Quantum.TimeLockPuzzle.sampledDelayAdvantage_eq_sum,
    preprocessedRecoveryAdvantage_eq_sum]
  apply Finset.sum_congr rfl
  intro H _
  congr 1
  change Quantum.TimeLockPuzzle.delayAdvantage (parallelOracleRuntime H)
    (Quantum.TimeLockPuzzle.ofClassicalGenerator (gen q) (fun p ↦ (solve p).toQuantumBatch)) adv = _
  rw [Quantum.TimeLockPuzzle.delayAdvantage_ofClassicalGenerator, tsum_gen_mul]
  rfl

/-- The idealized puzzle is secure against every two-phase adversary within budget `b`, with
the root-accumulated bound. Empty preprocessing calls are omitted before charging rounds,
retained memory is unrestricted, and every failed branch keeps its missing probability mass.
The online clock may be any bound at most `q`; the error is stated with `q`, so a smaller
online round budget does not shrink it. -/
theorem qromDelaySecure_root {q : ℕ} (b : Quantum.TimeLockPuzzle.DelayBudget)
    (honline : b.onlineRounds ≤ q) :
    Quantum.TimeLockPuzzle.QROMDelaySecure (scheme (G := G) q) b
      (min 1 (rootPreprocessedRecoveryBound G q b.onlineWidth
        (min b.preprocessingRounds b.preprocessingPoints) b.preprocessingPoints)) := by
  intro adv hbound
  rw [qromDelayAdvantage_eq_preprocessedRecoveryAdvantage]
  apply preprocessedRecoveryAdvantage_le_root_min adv hbound.1 hbound.2.1
  intro M state puzzle
  have h := hbound.2.2 M state puzzle
  exact ⟨h.1.mono honline, h.2.2⟩

end MaskedChainPuzzle
