/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan
import VCVio.EvalDist.Monad.Branch

/-!
# A first-accepted scan with key-dependent answers

`OracleComp.AcceptedScan.scanKeys` queries a list of keys of an arbitrary oracle specification in
order and stops at the first answer that passes a per-key test. The answer type `spec.Range t`
may depend on the key `t`, and so may the test.

Under the lazy random oracle, a scan over distinct keys that are all missing from the initial
cache finds no accepted answer with probability equal to the product, over the keys, of the
probability that a uniform answer at that key fails the test
(`OracleComp.AcceptedScan.prEvent_scanKeys_eq_none`). The cache may hold any other keys.

The constant-answer scan `OracleComp.AcceptedScan.scanWithAnswer` is the special case with one
accepted set for every key, after its positions are replaced by their encoded keys
(`OracleComp.AcceptedScan.map_scanWithAnswer_eq_scanKeys`).
-/

public section

open OracleComp OracleSpec
open scoped ENNReal

namespace OracleComp.AcceptedScan

section scanKeys

variable {ι : Type} {spec : OracleSpec ι}

/-- Query the keys in order and return the first key whose answer passes `ok`, together with
that answer. Return `none` when no answer passes. -/
@[expose] def scanKeys (ok : ∀ t, spec.Range t → Bool) :
    List ι → OracleComp spec (Option ((t : ι) × spec.Range t))
  | [] => pure none
  | t :: ts => do
    let u ← liftM (spec.query t)
    if ok t u then pure (some ⟨t, u⟩) else scanKeys ok ts

/-- An empty list of keys returns no accepted answer. -/
@[simp] theorem scanKeys_nil (ok : ∀ t, spec.Range t → Bool) :
    scanKeys ok [] = pure none := rfl

/-- A nonempty scan queries its first key and stops if that answer passes the test. -/
theorem scanKeys_cons (ok : ∀ t, spec.Range t → Bool) (t : ι) (ts : List ι) :
    scanKeys ok (t :: ts) = (do
      let u ← liftM (spec.query t)
      if ok t u then pure (some ⟨t, u⟩) else scanKeys ok ts) := rfl

variable [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]

/-- At a key missing from the cache, the lazy random oracle draws a uniform answer `u` and caches
it. The scan then stops if `u` passes the test and otherwise continues from the updated cache. -/
theorem run_scanKeys_cons_of_eq_none (ok : ∀ t, spec.Range t → Bool) (t : ι) (ts : List ι)
    (cache : spec.QueryCache) (fresh : cache t = none) :
    (simulateQ spec.randomOracle (scanKeys ok (t :: ts))).run cache =
      ($ᵗ spec.Range t) >>= fun u =>
        (simulateQ spec.randomOracle
          (if ok t u then pure (some ⟨t, u⟩) else scanKeys ok ts)).run
            (cache.cacheQuery t u) := by
  simp [scanKeys, fresh]

/-- Over distinct keys that are all missing from the initial cache, the lazy random oracle scan
finds no accepted answer with probability equal to the product, over the keys, of the
probability that a uniform answer at that key fails the test. The cache may hold other keys. -/
theorem prEvent_scanKeys_eq_none (ok : ∀ t, spec.Range t → Bool) (keys : List ι)
    (distinct : keys.Nodup) (cache : spec.QueryCache) (fresh : ∀ t ∈ keys, cache t = none) :
    Pr{let z ← (simulateQ spec.randomOracle (scanKeys ok keys)).run cache}[z.1 = none] =
      (keys.map fun t => Pr{let u ← $ᵗ spec.Range t}[ok t u = false]).prod := by
  induction keys generalizing cache with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨notMem, distinct⟩ := List.nodup_cons.mp distinct
    have rest : ∀ s ∈ ts, cache s = none := fun s hs => fresh s (List.mem_cons_of_mem _ hs)
    have next (u : spec.Range t) : ∀ s ∈ ts, (cache.cacheQuery t u) s = none :=
      fun s hs => (QueryCache.cacheQuery_of_ne _ _ (ne_of_mem_of_not_mem hs notMem)).trans
        (rest s hs)
    rw [run_scanKeys_cons_of_eq_none ok t ts cache (fresh t List.mem_cons_self), List.map_cons,
      List.prod_cons, ← ih distinct cache rest]
    refine prEvent_bind_eq_mul_of_ite _ _ (fun u => ok t u = false) _ _ _ fun u => ?_
    cases hu : ok t u
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [ih distinct _ (next u), ih distinct cache rest]
    · simp

end scanKeys

section constant

variable {A X Y : Type} [DecidableEq Y]

/-- The constant-answer scan is the key-dependent scan over the encoded positions with the same
accepted set at every key, once its result records the encoded key in place of the position. -/
theorem map_scanWithAnswer_eq_scanKeys (accepted : Finset Y) (encode : X → A) (xs : List X) :
    Option.map (fun r : X × Y => (⟨encode r.1, r.2⟩ : (a : A) × (A →ₒ Y).Range a)) <$>
        scanWithAnswer accepted encode xs =
      scanKeys (spec := A →ₒ Y) (fun _ y => decide (y ∈ accepted)) (xs.map encode) := by
  induction xs with
  | nil => simp [scanWithAnswer]
  | cons x xs ih =>
    simp only [scanWithAnswer, List.map_cons, scanKeys_cons, map_bind, decide_eq_true_eq]
    refine bind_congr fun y => ?_
    by_cases hy : y ∈ accepted <;> simp [hy, ih]

variable [DecidableEq A] [SampleableType Y]

/-- When the encoded positions are distinct and all missing from the initial cache, the
constant-answer scan rejects every position with probability the rejection probability of one
uniform answer raised to the number of positions. -/
theorem prEvent_scan_eq_none (accepted : Finset Y) (encode : X → A) (xs : List X)
    (distinct : (xs.map encode).Nodup) (cache : QueryCache (A →ₒ Y))
    (fresh : ∀ x ∈ xs, cache (encode x) = none) :
    Pr{let z ← (simulateQ randomOracle (scan accepted encode xs)).run cache}[z.1 = none] =
      Pr{let y ← $ᵗ Y}[y ∉ accepted] ^ xs.length := by
  have h := prEvent_scanKeys_eq_none (spec := A →ₒ Y) (fun _ y => decide (y ∈ accepted))
    (xs.map encode) distinct cache (by simpa using fresh)
  have rate :
      (fun a : A => Pr{let u ← $ᵗ (A →ₒ Y).Range a}[decide (u ∈ accepted) = false]) =
        fun _ => Pr{let y ← $ᵗ Y}[y ∉ accepted] := by
    funext a
    simp
  rw [← map_scanWithAnswer_eq_scanKeys, rate, List.map_const', List.prod_replicate,
    List.length_map] at h
  simp only [scan, simulateQ_map, StateT.run_map, prEvent_norm] at h ⊢
  simpa only [Option.map_eq_none_iff] using h

end constant

end OracleComp.AcceptedScan
