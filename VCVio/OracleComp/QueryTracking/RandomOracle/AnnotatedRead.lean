/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedPotential
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Guesses recorded before the first read of a lazy random oracle

A program reads a lazy random oracle `ofFn R` through *annotated* queries `⟨d, Y⟩`
(`OracleComp.AnnotatedRead.annSpec R`). Each read of `d` carries a finite set
`Y : Finset (R d)` of guesses at the answer. The annotation does not change the answer.
`OracleComp.AnnotatedRead.forget` replaces each annotated query `⟨d, Y⟩` by the plain query `d`,
and the lazy oracle caches by `d` alone, so two reads of the same `d` with different annotations
return the same answer.

`OracleComp.AnnotatedRead.annImpl R other side` runs such a program: queries to the other oracles
`other` go to `side`, which does not touch the cache, and the annotated reads go to the lazy
oracle. Beside the cache, the state keeps a flag and a payment. A read is *cold* when the cache
has no entry for `d`. A cold read sets the flag if its answer lies in `Y` and pays `|Y| / |R d|`.
Reads of cached entries leave both unchanged.

## Main definitions

* `OracleComp.AnnotatedRead.annSpec R`: annotated reads of `ofFn R`.
* `OracleComp.AnnotatedRead.forget R other`: drop the annotations.
* `OracleComp.AnnotatedRead.lazyImpl R other side`: `side` beside the lazy random oracle of
  `ofFn R`. With `side := QueryImpl.ofLift unifSpec ProbComp` it is `(ofFn R).romImpl`
  (`OracleComp.AnnotatedRead.lazyImpl_ofLift_unifSpec`).
* `OracleComp.AnnotatedRead.charge R other`: the update of the flag and the payment.
* `OracleComp.AnnotatedRead.annImpl R other side`: `lazyImpl R other side` run on the forgotten
  queries, extended by `charge R other`.

## Main statements

* `OracleComp.AnnotatedRead.prEvent_flag_le_expected_paid`: from any cache, with the flag clear
  and nothing paid, the flag is set at the end of the run with probability at most the expected
  final payment.
* `OracleComp.AnnotatedRead.prEvent_flag_le_of_paid_le`: if no run pays more than `B`, that
  probability is at most `B`.
* `OracleComp.AnnotatedRead.annImpl_inl_run`, `OracleComp.AnnotatedRead.annImpl_inr_run_of_cold`,
  `OracleComp.AnnotatedRead.annImpl_inr_run_of_warm`: one step of `annImpl R other side`, for a
  query to `other`, a cold read and a warm read.
* `OracleComp.AnnotatedRead.mem_support_annImpl_inr_run`: the possible outcomes of a read.
* `OracleComp.AnnotatedRead.map_run_simulateQ_annImpl`: discarding the flag and the payment gives
  the run of `lazyImpl R other side` on the program with its annotations dropped.
-/

public section

open OracleSpec OracleComp
open scoped ENNReal

namespace OracleComp.AnnotatedRead

variable {D τ α : Type} (R : D → Type) (other : OracleSpec τ)

/-- Annotated reads of `ofFn R`: a query `⟨d, Y⟩` reads `d` and carries a finite set `Y` of
guesses at the answer, which has type `R d`. -/
abbrev annSpec : OracleSpec ((d : D) × Finset (R d)) := fun x => R x.1

/-- Drop the annotations: forward each query to `other` unchanged and answer each annotated read
`⟨d, Y⟩` with the plain read `d` of `ofFn R`. -/
@[expose, simps] def forget : QueryImpl (other + annSpec R) (OracleComp (other + ofFn R)) where
  toFun
    | .inl t => liftM ((other + ofFn R).query (.inl t))
    | .inr x => liftM ((other + ofFn R).query (.inr x.1))

/-- The handler `side` for `other`, which leaves the cache alone, beside the lazy random oracle of
`ofFn R`. -/
@[expose] noncomputable def lazyImpl [DecidableEq D] [∀ d, SampleableType (R d)]
    (side : QueryImpl other ProbComp) :
    QueryImpl (other + ofFn R) (StateT (ofFn R).QueryCache ProbComp) :=
  side.liftTarget (StateT (ofFn R).QueryCache ProbComp) + (ofFn R).randomOracle

/-- With uniform sampling as the other oracle, `lazyImpl` is the random oracle model handler. -/
theorem lazyImpl_ofLift_unifSpec [DecidableEq D] [∀ d, SampleableType (R d)] :
    lazyImpl R unifSpec (QueryImpl.ofLift unifSpec ProbComp) = (ofFn R).romImpl :=
  rfl

/-- The update of the flag and the payment after one step from the cache `cache`. A cold read
`⟨d, Y⟩`, one with `cache d = none`, sets the flag if its answer `u` lies in `Y` and pays
`|Y| / |R d|`. Every other step leaves both unchanged. -/
@[expose] noncomputable def charge [∀ d, DecidableEq (R d)] :
    (t : (other + annSpec R).Domain) → (ofFn R).QueryCache → (other + annSpec R).Range t →
      (ofFn R).QueryCache → Bool × ℝ≥0∞ → Bool × ℝ≥0∞
  | .inl _, _, _, _, q => q
  | .inr x, cache, u, _, q =>
    if (cache x.1).isNone then
      (q.1 || decide ((u : R x.1) ∈ x.2), q.2 + (x.2.card : ℝ≥0∞) / Nat.card (R x.1))
    else q

/-- Run annotated reads against the lazy random oracle of `ofFn R`, keyed by `d` alone, and keep
the flag and the payment of `charge` beside the cache. -/
@[expose] noncomputable def annImpl [DecidableEq D] [∀ d, SampleableType (R d)]
    [∀ d, DecidableEq (R d)] (side : QueryImpl other ProbComp) :
    QueryImpl (other + annSpec R) (StateT ((ofFn R).QueryCache × Bool × ℝ≥0∞) ProbComp) :=
  (lazyImpl R other side ∘ₛ forget R other).extendState (charge R other)

variable {R other} [∀ d, DecidableEq (R d)]

/-- The payment never decreases. -/
theorem le_charge_snd (t : (other + annSpec R).Domain) (cache : (ofFn R).QueryCache)
    (u : (other + annSpec R).Range t) (cache' : (ofFn R).QueryCache) (q : Bool × ℝ≥0∞) :
    q.2 ≤ (charge R other t cache u cache' q).2 := by
  rcases t with t | x
  · exact le_rfl
  · simp only [charge]
    split_ifs
    · exact le_self_add
    · exact le_rfl

variable [DecidableEq D] [∀ d, SampleableType (R d)]

/-- A query to the other oracles is answered by `side` and changes neither the cache, nor the
flag, nor the payment. -/
theorem annImpl_inl_run (side : QueryImpl other ProbComp) (t : τ) (cache : (ofFn R).QueryCache)
    (q : Bool × ℝ≥0∞) :
    (annImpl R other side (.inl t)).run (cache, q) = (fun u => (u, cache, q)) <$> side t := by
  simp [annImpl, lazyImpl, forget, charge]

/-- A cold read `⟨d, Y⟩` samples a fresh answer `u`, caches it at `d`, sets the flag if `u ∈ Y`
and pays `|Y| / |R d|`. -/
theorem annImpl_inr_run_of_cold (side : QueryImpl other ProbComp) (x : (d : D) × Finset (R d))
    {cache : (ofFn R).QueryCache} (cold : cache x.1 = none) (q : Bool × ℝ≥0∞) :
    (annImpl R other side (.inr x)).run (cache, q) =
      (fun u : R x.1 => (u, cache.cacheQuery x.1 u,
        (q.1 || decide (u ∈ x.2), q.2 + (x.2.card : ℝ≥0∞) / Nat.card (R x.1)))) <$>
        ($ᵗ R x.1) := by
  simp [annImpl, lazyImpl, forget, charge, cold]

/-- A warm read `⟨d, Y⟩` returns the cached answer and changes neither the cache, nor the flag,
nor the payment. -/
theorem annImpl_inr_run_of_warm (side : QueryImpl other ProbComp) (x : (d : D) × Finset (R d))
    {cache : (ofFn R).QueryCache} {v : R x.1} (warm : cache x.1 = some v) (q : Bool × ℝ≥0∞) :
    (annImpl R other side (.inr x)).run (cache, q) = pure (v, cache, q) := by
  simp [annImpl, lazyImpl, forget, charge, warm]

/-- The outcomes of a read `⟨d, Y⟩`. Either the read is warm, and it returns the cached answer and
leaves the state unchanged. Or it is cold, and it caches its answer at `d`, sets the flag if the
answer lies in `Y` and pays `|Y| / |R d|`. -/
theorem mem_support_annImpl_inr_run (side : QueryImpl other ProbComp)
    (x : (d : D) × Finset (R d)) {s : (ofFn R).QueryCache × Bool × ℝ≥0∞}
    {z : R x.1 × (ofFn R).QueryCache × Bool × ℝ≥0∞}
    (hz : z ∈ support ((annImpl R other side (.inr x)).run s)) :
    (s.1 x.1 = some z.1 ∧ z.2 = s) ∨
      (s.1 x.1 = none ∧ z.2 = (s.1.cacheQuery x.1 z.1, s.2.1 || decide (z.1 ∈ x.2),
        s.2.2 + (x.2.card : ℝ≥0∞) / Nat.card (R x.1))) := by
  obtain ⟨cache, q⟩ := s
  rcases h : cache x.1 with _ | v
  · rw [annImpl_inr_run_of_cold side x h, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact .inr ⟨rfl, rfl⟩
  · rw [annImpl_inr_run_of_warm side x h, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact .inl ⟨rfl, rfl⟩

/-- Discarding the flag and the payment from a run of `annImpl R other side` gives the run of
`lazyImpl R other side` on the program with its annotations dropped. -/
theorem map_run_simulateQ_annImpl (side : QueryImpl other ProbComp)
    (oa : OracleComp (other + annSpec R) α) (cache : (ofFn R).QueryCache) (q : Bool × ℝ≥0∞) :
    Prod.map id Prod.fst <$> (simulateQ (annImpl R other side) oa).run (cache, q) =
      (simulateQ (lazyImpl R other side) (simulateQ (forget R other) oa)).run cache := by
  rw [annImpl, extendState_run_proj_eq, QueryImpl.simulateQ_compose]

/-- **Guesses before the first read.** Run `oa` with `annImpl R other side` from any cache, with the
flag clear and nothing paid. The probability that the flag is set at the end is at most the expected
final payment: the expected sum of `|Y| / |R d|` over the cold reads `⟨d, Y⟩`. -/
theorem prEvent_flag_le_expected_paid (side : QueryImpl other ProbComp)
    (oa : OracleComp (other + annSpec R) α) (cache : (ofFn R).QueryCache) :
    let run := (simulateQ (annImpl R other side) oa).run (cache, false, 0)
    Pr{let z ← run}[z.2.2.1 = true] ≤ ∑' z, Pr{let u ← run}[u = z] * z.2.2.2 := by
  classical
  intro run
  have after (t : (other + annSpec R).Domain) (s : (ofFn R).QueryCache × Bool × ℝ≥0∞) (z)
      (hz : z ∈ support ((annImpl R other side t).run s)) :
      z.2.2 = charge R other t s.1 z.1 z.2.1 s.2 :=
    ((QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz).2
  apply prEvent_le_expected_of_credit run (fun z => z.2.2.1 = true) (fun z => z.2.2.2)
  refine le_trans (by simp) (expected_credit_of_increments (annImpl R other side)
    (fun s => s.2.1 = true) (fun s => s.2.2) (fun t s z hz => ?_) (fun t s clean => ?_) oa
    (cache, false, 0))
  · rw [after t s z hz]
    exact le_charge_snd t s.1 z.1 z.2.1 s.2
  have idle (h : ∀ z ∈ support ((annImpl R other side t).run s), z.2.2 = s.2) : ∃ w,
      Pr{let z ← (annImpl R other side t).run s}[z.2.2.1 = true] ≤ w ∧
        ∀ z ∈ support ((annImpl R other side t).run s), w + s.2.2 ≤ z.2.2.2 :=
    ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by rw [h z hz]; exact clean).le,
      fun z hz => by rw [h z hz, zero_add]⟩
  rcases t with t | x
  · exact idle fun z hz => after _ s z hz
  by_cases cold : (s.1 x.1).isNone
  swap
  · exact idle fun z hz => by rw [after _ s z hz, charge, ite_eq_right cold]
  refine ⟨(x.2.card : ℝ≥0∞) / Nat.card (R x.1), ?_, fun z hz => ?_⟩
  · obtain ⟨cache, flag, paid⟩ := s
    obtain rfl : flag = false := Bool.eq_false_iff.mpr clean
    rw [annImpl_inr_run_of_cold side x (Option.isNone_iff_eq_none.mp cold)]
    let : Fintype (R x.1) := Fintype.ofFinite (R x.1)
    simp [prEvent_norm, Nat.card_eq_fintype_card]
  · rw [after _ s z hz, charge, ite_eq_left cold, add_comm]

/-- **Guesses before the first read, with a bounded payment.** Run `oa` with `annImpl R other side`
from any cache, with the flag clear and nothing paid. If no possible run pays more than `B`, the
flag is set at the end with probability at most `B`. -/
theorem prEvent_flag_le_of_paid_le (side : QueryImpl other ProbComp)
    (oa : OracleComp (other + annSpec R) α) (cache : (ofFn R).QueryCache) {B : ℝ≥0∞}
    (paid : ∀ z ∈ support ((simulateQ (annImpl R other side) oa).run (cache, false, 0)),
      z.2.2.2 ≤ B) :
    Pr{let z ← (simulateQ (annImpl R other side) oa).run (cache, false, 0)}[z.2.2.1 = true] ≤
      B := by
  rw [← tsum_prEvent_mul_of_const_on_support
    ((simulateQ (annImpl R other side) oa).run (cache, false, 0))
    (f := fun _ => B) fun _ _ => rfl]
  refine (prEvent_flag_le_expected_paid side oa cache).trans (tsum_le_tsum fun z => ?_)
  by_cases hz : z ∈ support ((simulateQ (annImpl R other side) oa).run (cache, false, 0))
  · exact mul_le_mul_of_nonneg_left (paid z hz) zero_le
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

end OracleComp.AnnotatedRead
