/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module

public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformHop
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Reductions
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.HashedIdentHandlers

/-!
# Coin step of the G2 identification

The random oracle `g` of `realRun` is replaced by an eager uniform table, drawn after the
challenge message. This is the coin step of the split of `hashedG2Trace_guess_le_realRun`: the
handler step is the identification of the G2 lazy handlers with `owTableRun`.
-/

public section

open OracleComp OracleSpec ENNReal
open KEMScheme PRFScheme

namespace FujisakiOkamoto.UTransformSecurity

variable {M PK SK R C KPRF K : Type}
  [DecidableEq M] [DecidableEq C] [SampleableType M] [SampleableType R] [SampleableType K]
  {pke : AsymmEncAlg.ExplicitCoins ProbComp M PK SK R C} {prf : PRFScheme KPRF C K}

/-- The coin step: `realRun` of `owPcaReduction` has the same guess probability as the eager
table game `owTableRun`, with the coin table `g` drawn after `msg`. -/
theorem realRun_guess_eq_owTableRun [Fintype M] (adv : IND_CCA_Adversary (uKEM pke prf)) :
    Pr{let ks ← pke.keygen; let msg ← $ᵗ M;
        let z ← TTransform.realRun pke (owPcaReduction (pke := pke) (prf := prf) adv) ks msg}[
      z = msg] =
    Pr{let ks ← pke.keygen; let msg ← $ᵗ M; let g ← $ᵗ (M → R);
        let z ← owTableRun (pke := pke) (prf := prf) adv g ks msg}[z = msg] := by
  let A := owPcaReduction (pke := pke) (prf := prf) adv
  let mx : ProbComp ((PK × SK) × M) := do
    let ks ← pke.keygen
    let msg ← $ᵗ M
    pure (ks, msg)
  have key := prEvent_bind_congr_of_forall mx
    (fun x => TTransform.realRun pke A x.1 x.2)
    (fun x => do
      let g ← $ᵗ (M → R)
      owTableRun adv g x.1 x.2)
    (fun x z => z = x.2) (fun x z => z = x.2)
    (fun x => by
      rw [TTransform.realRun, TTransform.prEvent_run'_romImpl_hash_bind_eq_table]
      have h (g : M → R) : simulateQ (TTransform.tableImpl g)
          (simulateQ (OW_PCVA_queryImpl
            (TTransform (m := OracleComp (TTransform.oracleSpec M R)) pke) x.1
              (pke.encrypt x.1.1 x.2 (g x.2))) (A x.1.1 (pke.encrypt x.1.1 x.2 (g x.2)))) =
          owTableRun adv g x.1 x.2 :=
        QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => rfl) _
      simp only [h, prEvent_norm])
  simpa [mx, bind_assoc] using key

end FujisakiOkamoto.UTransformSecurity
