/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.Constructions.FiniteLaw
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
public import VCVio.OracleComp.Coercions.SubSpec.Routing

/-!
# Exact private draws and cached answers

The client chooses a public request after a private draw and a hash reply. Only the two
public requests count. A separate cache test uses different laws for the two addresses.
-/

public section

open OracleComp OracleSpec

namespace VCVioTest.FiniteOracleLaws

/-- A typed request for a sample from an exact finite distribution. -/
abbrev draws := FinRatPMF.Raw.drawSpec

/-- Draws share the ambient interface with a Boolean hash oracle. -/
abbrev ambient := draws + (Bool →ₒ Bool)

/-- A signing request carries a Boolean message and returns a sequence number. -/
abbrev client := ambient + (Bool →ₒ ℕ)

/-- Count public hash and signing calls separately. -/
def charge : client.Domain → ℕ × ℕ
  | .inl (.inl _) => (0, 0)
  | .inl (.inr _) => (1, 0)
  | .inr _ => (0, 1)

example (p : OracleComp client Bool) (B : ℕ × ℕ) :
    p.reassocRight.IsChargeBound (fun t => charge ((Equiv.sumAssoc _ _ _).symm t)) B ↔
      p.IsChargeBound charge B := by
  rw [reassocRight_eq_mapLens, mapLens]
  rw [PFunctor.FreeM.isChargeBound_mapLens_iff _ (by
    rintro ((a | b) | c) <;> exact fun r => ⟨r, rfl⟩)]
  refine iff_of_eq (congrArg (fun c : client.Domain → ℕ × ℕ => p.IsChargeBound c B) ?_)
  funext t
  rcases t with (a | b) | c <;> rfl

/-- Two of the three equally weighted tickets coincide. The zero entry is absent. -/
def biased : FinRatPMF.Raw (Option Bool) :=
  ⟨#[(some false, 0), (some true, 1 / 3), (none, 1 / 3), (some true, 1 / 3)], by
    norm_num⟩

example : 𝒟[(FinRatPMF.Raw.drawImpl ⟨Option Bool, biased⟩ : ProbComp (Option Bool))] =
    biased.toMeasure :=
  biased.evalDist_sample

example : 𝒟[(pure none : FinRatPMF.Raw (Option Bool)).sample] = MeasureTheory.Measure.dirac none :=
  (FinRatPMF.Raw.evalDist_sample _).trans (FinRatPMF.Raw.toMeasure_pure _)

/-- One typed private draw, then a hash and an adaptive signing call. -/
def adaptive : OracleComp client ℕ := do
  let seed ← client.query (.inl (.inl ⟨Option Bool, biased⟩))
  let digest ← client.query (.inl (.inr (seed.getD false)))
  client.query (.inr digest)

example : adaptive.IsChargeBound charge (1, 1) := by
  exact ⟨by decide, fun _ => ⟨(by decide : (1, 0) ≤ (1, 1)), fun _ => ⟨le_rfl, fun _ => le_rfl⟩⟩⟩

/-- The biased key and the deterministic key can be queried in any order, including repeats. -/
def perKey (key : Bool) : ProbComp (Option Bool) :=
  if key then biased.sample else pure none

example (A : OracleComp (unifSpec + (Bool →ₒ Option Bool)) Bool)
    (cache : (Bool →ₒ Option Bool).QueryCache) :
    𝒟[(simulateQ (unifFwdImpl (Bool →ₒ Option Bool) +
      (⟨perKey⟩ : QueryImpl (Bool →ₒ Option Bool) ProbComp).withCaching) A).run' cache] =
      𝒟[FinEnum.mPi perKey >>= fun table =>
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (completeTable cache table))) A] :=
  evalDist_simulateQ_withCaching_run'_eq_mPi perKey A cache

end VCVioTest.FiniteOracleLaws
