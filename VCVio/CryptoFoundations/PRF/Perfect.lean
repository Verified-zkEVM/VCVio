/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.PRF
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.QueryTracking.RandomOracle.WiseIndependence
import VCVio.CryptoFoundations.PRF.DomainTransport
import VCVio.OracleComp.QueryTracking.RandomOracle.FiniteSupport
import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationBatch

/-!
# Perfect pseudorandom functions

A PRF has advantage `0` against every distinguisher that reads at most `q` distinct inputs exactly
when its keyed function is `q`-wise independent
(`PRFScheme.isWiseIndependent_iff_prfAdvantage_eq_zero`). The distinguisher is adaptive, draws
private coins and may repeat an input for free. The input type may be infinite, as for bit strings
of any length. Nothing is assumed about running time.

For a finite domain, `PRFScheme.prfAdvantage_eq_absDiff_logged` runs both experiments against a
table that is sampled first, and `PRFScheme.prfAdvantage_eq_zero_of_evalDistEq` covers every
distinguisher when the keyed function is a uniform function. The general statement follows because
a distinguisher reaches finitely many inputs.

Without exact independence, bounds on a fixed set of inputs do not carry over to adaptive
distinguishers: see the reference in `RandomOracle/Observation.lean`, and the numbers in
`VCVioTest/BoundedObservation.lean`.
-/

public section

open OracleComp OracleSpec

namespace PRFScheme

variable {K D R : Type}

/-- The advantage on a finite domain, with both experiments run by the same program against a table
sampled in advance: the keyed function in the real experiment, a uniform one in the ideal one. -/
theorem prfAdvantage_eq_absDiff_logged [DecidableEq D] [Finite D]
    [SampleableType R] [SampleableType (D → R)] (prf : PRFScheme K D R)
    (adversary : PRFAdversary D R) :
    prf.prfAdvantage adversary = ENNReal.absDiff
      (Pr{let z ← ((prf.eval <$> prf.keygen) >>= fun f =>
        fixedTableLoggedRun (R := fun _ => R) adversary f ∅)}[z.1.1 = true])
      (Pr{let z ← (($ᵗ (D → R) : ProbComp _) >>= fun f =>
        fixedTableLoggedRun (R := fun _ => R) adversary f ∅)}[z.1.1 = true]) := by
  have project (μ : ProbComp (D → R)) :
      Pr{let z ← (μ >>= fun f => fixedTableLoggedRun (R := fun _ => R) adversary f ∅)}[
        z.1.1 = true] =
      Pr{let b ← (μ >>= fun f => simulateQ
        (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable ∅ f))) adversary)}[b = true] := by
    simp only [← fst_fst_map_fixedTableLoggedRun, ← map_bind, prEvent_map]
  rw [prfAdvantage_eq_absDiff, project, project, bind_map_left]
  exact congrArg₂ ENNReal.absDiff rfl ((EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_romImpl_run'_eq_completeTable adversary ∅)).prEvent_eq _)

/-- On a finite domain, a PRF has advantage `0` against every distinguisher that reads at most `q`
distinct inputs exactly when its keyed function agrees with a uniform table on every restriction to
at most `q` inputs. -/
theorem agreeOnRestrictions_iff_prfAdvantage_eq_zero [DecidableEq D] [Finite D]
    [SampleableType R] [SampleableType (D → R)] (prf : PRFScheme K D R) (q : ℕ) :
    AgreeOnRestrictions (R := fun _ : D => R) q (prf.eval <$> prf.keygen) ($ᵗ (D → R)) ↔
      ∀ adversary : PRFAdversary D R, ReadsAtMost (R := fun _ : D => R) q adversary →
        prf.prfAdvantage adversary = 0 := by
  simp only [prfAdvantage_eq_absDiff_logged, ENNReal.absDiff_eq_zero]
  exact ⟨fun h p hp => (h.loggedRun hp).prEvent_eq _, agreeOnRestrictions_of_bool _ _⟩

/-- **Perfect security against `q` queries is `q`-wise independence.** A PRF on any domain has
advantage `0` against every distinguisher that reads at most `q` distinct inputs exactly when its
keyed function is `q`-wise independent. For a distinguisher with a bound on its number of queries,
use `ReadsAtMost.of_isQueryBoundP`. -/
theorem isWiseIndependent_iff_prfAdvantage_eq_zero [DecidableEq D] [SampleableType R]
    (prf : PRFScheme K D R) (q : ℕ) :
    IsWiseIndependent q (prf.eval <$> prf.keygen) ↔
      ∀ adversary : PRFAdversary D R, ReadsAtMost (R := fun _ : D => R) q adversary →
        prf.prfAdvantage adversary = 0 := by
  have := SampleableType.finite R
  -- On a finite set of inputs, this is the statement for a finite domain.
  have finite (S : Finset D) :
      IsWiseIndependent q ((· ∘ Subtype.val) <$> prf.eval <$> prf.keygen : ProbComp (S → R)) ↔
        ∀ p : PRFAdversary S R, ReadsAtMost (R := fun _ : S => R) q p →
          prf.prfAdvantage (simulateQ (DomainTransport.inputMap Subtype.val) p) = 0 := by
    have : Nonempty R := ⟨(support_nonempty ($ᵗ R)).some⟩
    let := Fintype.ofFinite (S → R)
    let := SampleableType.ofFintype (S → R)
    rw [← agreeOnRestrictions_uniformSample_iff, Functor.map_map]
    simp only [DomainTransport.advantage prf _ Subtype.val_injective]
    exact (DomainTransport.pullback prf (Subtype.val : S → D))
      |>.agreeOnRestrictions_iff_prfAdvantage_eq_zero q
  constructor
  · intro h p hp
    -- A program reaches finitely many inputs, so it factors through a finite set of them.
    have hS := allQueriesSatisfy_possibleRandomOracleKeys (R := fun _ : D => R) p
    obtain ⟨S, g, e⟩ : ∃ (S : Finset D) (g : D → S), simulateQ (DomainTransport.inputMap
        Subtype.val) (simulateQ (DomainTransport.inputMap g) p) = p := by
      obtain hD | ⟨⟨d₀⟩⟩ := isEmpty_or_nonempty D
      · exact ⟨∅, isEmptyElim, DomainTransport.inputMap_roundtrip _ _ p
          (hS.mono fun _ _ d => isEmptyElim d)⟩
      · refine ⟨insert d₀ (possibleRandomOracleKeys (R := fun _ : D => R) p), fun d =>
          if hd : d ∈ _ then ⟨d, hd⟩ else ⟨d₀, Finset.mem_insert_self ..⟩,
          DomainTransport.inputMap_roundtrip _ _ p (hS.mono ?_)⟩
        rintro _ hq d rfl
        simp [show d ∈ possibleRandomOracleKeys (R := fun _ : D => R) p from hq]
    rw [← e]
    exact (finite S).1 (h.comp Subtype.val_injective) _ (DomainTransport.readsAtMost_inputMap hp g)
  · intro h s hs y
    have := (finite s).2 (fun p hp => h _ (DomainTransport.readsAtMost_inputMap hp _))
      Finset.univ (by simpa) (y ·)
    simpa [prEvent_map] using this

/-- **A perfect PRF has advantage `0`.** If the function `prf.eval k` under a generated key `k` is
distributed as a uniform function on a finite domain, no distinguisher has an advantage. -/
theorem prfAdvantage_eq_zero_of_evalDistEq [DecidableEq D] [Finite D] [SampleableType R]
    [SampleableType (D → R)] (prf : PRFScheme K D R)
    (h : prf.eval <$> prf.keygen =ᵈ ($ᵗ (D → R) : ProbComp (D → R)))
    (adversary : PRFAdversary D R) : prf.prfAdvantage adversary = 0 := by
  let := Fintype.ofFinite D
  exact (prf.agreeOnRestrictions_iff_prfAdvantage_eq_zero (Fintype.card D)).1
    (.of_evalDistEq h) adversary fun _ _ _ => Finset.card_le_univ _

end PRFScheme
