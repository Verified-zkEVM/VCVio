/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler

public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import PolyFunFrontier.Realizability.Adequacy.OracleCodec
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# The cached word oracle has the law of the lazy random oracle

VCVio runs a random-oracle program `oa : OracleComp (unifSpec + (X →ₒ Y)) α` with `romImpl`,
which answers a fresh query with a uniform `Y` and caches it in a `QueryCache`.
`ProbCompRuntime.rom` observes that run from the empty cache. cslib-frontier runs a word program
against `cachedSamplerOracle valid sampleReply`, which answers a fresh valid request word with a
draw from `sampleReply` and caches it in a list of word entries.

Here the typed program is lowered to a word program: `probOracleLens` relabels VCVio's interface
as cslib-frontier's `probOracle`, and `Lens.ofCodec c cap dec` sends each query `x` as the request
word of `c` and reads `dec x` of the first `cap x` bits of the reply. `runState_mapLens_ofCodec`
identifies the lowered run against any stateful word oracle with a VCVio simulation by
`wordOracleImpl`. `decodeCache` reads a word cache as the typed cache it represents.

Two assumptions are needed: every request word is valid, and `dec x` of a reply drawn from
`sampleReply` is uniform on `Y`. Under them, `evalDistEq_runState_cachedSamplerOracle` gives the
lowered run against the cached sampler the law of `romImpl`, output and decoded cache together,
and `rom_evalDist_eq_runState_cachedSamplerOracle` states the output law against
`ProbCompRuntime.rom`.
-/

public section

open Cslib.Probability PFunctor OracleComp OracleSpec

namespace VCVioFrontier

variable {X Y : Type}

/-- VCVio's random-oracle interface `unifSpec + (X →ₒ Y)` relabelled as cslib-frontier's
interface of draws and typed calls `probOracle`: every position and every reply is kept. -/
@[expose] def probOracleLens (X Y : Type) :
    Lens (unifSpec + (X →ₒ Y)).toPFunctor (PFunctor.probOracle fun _ : X => Y) :=
  id ⇆ fun
    | .inl _ => id
    | .inr _ => id

variable (c : Cslib.OracleCodec Unit X fun _ => Y) (cap : X → ℕ) (dec : X → List Bool → Y)

/-- The typed cache that a cache of word entries represents: the answer at `x` is the reply stored
under the request word of `x`, read as `Lens.ofCodec c cap dec` reads a reply. -/
@[expose] def decodeCache (cache : List (List Bool × List Bool)) : (X →ₒ Y).QueryCache :=
  QueryCache.ofFn fun x => (cache.lookup (c.encodeQuery x).2).map fun w => dec x (w.take (cap x))

/-- The handler that a program lowered along the codec lens meets at the stateful word oracle `O`:
a draw goes to the uniform sampler, and a call at `x` sends the request of `x` to `O` and reads the
reply as `Lens.ofCodec c cap dec` does. -/
@[expose] def wordOracleImpl {σ : Type}
    (O : Unit × List Bool → StateT σ _root_.ProbComp (List Bool)) :
    QueryImpl (unifSpec + (X →ₒ Y)) (StateT σ _root_.ProbComp) where
  toFun
    | .inl n => StateT.lift (Cslib.ProbComp.unifFin n)
    | .inr x => (fun w => dec x (w.take (cap x))) <$> O (c.encodeQuery x)

/-- Lowering a random-oracle program along `probOracleLens` and the codec lens and running it
against the stateful word oracle `O` is its simulation by `wordOracleImpl c cap dec O`. -/
theorem runState_mapLens_ofCodec {σ : Type}
    (O : Unit × List Bool → StateT σ _root_.ProbComp (List Bool)) {α : Type}
    (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    Cslib.ProbOracleComp.runState
        ((oa.mapLens (probOracleLens X Y)).mapLens (Lens.ofCodec c cap dec) :
          FunctionOracleComp Unit α) O =
      simulateQ (wordOracleImpl c cap dec O) oa := by
  unfold Cslib.ProbOracleComp.runState Cslib.OracleComp.interpret
  rw [FreeM.liftM_mapLens, FreeM.liftM_mapLens]
  unfold simulateQ
  congr 1
  funext t
  rcases t with n | x <;> exact id_map _

/-- The empty word cache represents the empty typed cache. -/
@[simp] theorem decodeCache_nil : decodeCache c cap dec [] = ∅ :=
  QueryCache.ext fun _ => rfl

private theorem encodeQuery_snd_injective : Function.Injective fun x => (c.encodeQuery x).2 :=
  fun _ _ h => c.encodeQuery_injective (Prod.ext rfl h)

/-- Storing a reply under the request word of `x` caches its decoding at `x`. -/
theorem decodeCache_cons [DecidableEq X] (cache : List (List Bool × List Bool)) (x : X)
    (w : List Bool) :
    decodeCache c cap dec (((c.encodeQuery x).2, w) :: cache) =
      (decodeCache c cap dec cache).cacheQuery x (dec x (w.take (cap x))) := by
  refine QueryCache.ext fun x' => ?_
  by_cases h : x' = x
  · subst h
    simp [decodeCache, List.lookup_cons]
  · have hne : ((c.encodeQuery x').2 == (c.encodeQuery x).2) = false :=
      beq_eq_false_iff_ne.mpr fun hw => h (encodeQuery_snd_injective c hw)
    simp [decodeCache, List.lookup_cons, hne, h]

private theorem run_cachedSamplerOracle_of_valid {valid : List Bool → Bool}
    (sampleReply : _root_.ProbComp (List Bool)) {w : List Bool} (hw : valid w = true)
    (cache : List (List Bool × List Bool)) :
    (cachedSamplerOracle valid sampleReply w).run cache =
      Cslib.memoize (fun _ => sampleReply) w cache := by
  change (if valid w then _ else _) = _
  exact ite_eq_left hw

variable [DecidableEq X] [SampleableType Y]

private theorem evalDistEq_step (valid : List Bool → Bool)
    (hvalid : ∀ x, valid (c.encodeQuery x).2 = true) (sampleReply : _root_.ProbComp (List Bool))
    (hsample : ∀ x, (fun w => dec x (w.take (cap x))) <$> sampleReply =ᵈ ($ᵗ Y : ProbComp Y))
    (t : (unifSpec + (X →ₒ Y)).Domain) (cache : List (List Bool × List Bool)) :
    Prod.map id (decodeCache c cap dec) <$>
        ((wordOracleImpl c cap dec fun req => cachedSamplerOracle valid sampleReply req.2) t).run
          cache =ᵈ
      ((X →ₒ Y).romImpl t).run (decodeCache c cap dec cache) := by
  rcases t with n | x
  · rw [roSim.run_apply_inl]
    change Prod.map id (decodeCache c cap dec) <$>
      (StateT.lift (Cslib.ProbComp.unifFin n)).run cache =ᵈ _
    simp only [StateT.run_lift, map_bind, map_pure, Prod.map_apply, id_eq]
    rw [← bind_pure_comp]
    exact EvalDistEq.rfl
  · rw [OracleSpec.romImpl_apply_inr, randomOracle.run_eq]
    change Prod.map id (decodeCache c cap dec) <$>
      (((fun w => dec x (w.take (cap x))) <$>
        cachedSamplerOracle valid sampleReply (c.encodeQuery x).2 :
          StateT (List (List Bool × List Bool)) _root_.ProbComp Y).run cache) =ᵈ _
    rw [StateT.run_map]
    have hcache : decodeCache c cap dec cache x =
        (cache.lookup (c.encodeQuery x).2).map fun w => dec x (w.take (cap x)) := rfl
    rw [run_cachedSamplerOracle_of_valid sampleReply (hvalid x), hcache]
    cases h : cache.lookup (c.encodeQuery x).2 with
    | none =>
      rw [Cslib.memoize_of_none _ _ _ h]
      have hlhs : (Prod.map id (decodeCache c cap dec) <$>
          (fun p => (dec x (p.1.take (cap x)), p.2)) <$> do
            let value ← sampleReply
            pure (value, ((c.encodeQuery x).2, value) :: cache)) =
          (fun y => (y, (decodeCache c cap dec cache).cacheQuery x y)) <$>
            ((fun w => dec x (w.take (cap x))) <$> sampleReply) := by
        simp only [Prod.map_apply, id_eq, decodeCache_cons, Functor.map_map, bind_pure_comp]
      rw [hlhs, Option.map_none, bind_pure_comp]
      exact (hsample x).map _
    | some w =>
      rw [Cslib.memoize_of_some _ _ _ _ h]
      simp only [map_pure, Prod.map_apply, id_eq, Option.map_some]
      exact EvalDistEq.rfl

/-- **Joint law.** Lower a random-oracle program along `probOracleLens` and the codec lens, and run
it against `cachedSamplerOracle valid sampleReply` from the empty word cache. Its output paired
with the decoded cache has the law of the lazy random oracle run from the empty typed cache,
provided every request word is valid and the decoded reply sampler is uniform on `Y`. -/
theorem evalDistEq_runState_cachedSamplerOracle (valid : List Bool → Bool)
    (hvalid : ∀ x, valid (c.encodeQuery x).2 = true) (sampleReply : _root_.ProbComp (List Bool))
    (hsample : ∀ x, (fun w => dec x (w.take (cap x))) <$> sampleReply =ᵈ ($ᵗ Y : ProbComp Y))
    {α : Type} (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    Prod.map id (decodeCache c cap dec) <$>
        ((Cslib.ProbOracleComp.runState
          ((oa.mapLens (probOracleLens X Y)).mapLens (Lens.ofCodec c cap dec) :
            FunctionOracleComp Unit α)
          (fun req => cachedSamplerOracle valid sampleReply req.2) :
            StateT (List (List Bool × List Bool)) _root_.ProbComp α).run []) =ᵈ
      (simulateQ (X →ₒ Y).romImpl oa).run ∅ := by
  rw [runState_mapLens_ofCodec, ← decodeCache_nil c cap dec]
  exact evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ _
    (evalDistEq_step c cap dec valid hvalid sampleReply hsample) oa []

/-- **Output law.** The random-oracle runtime `ProbCompRuntime.rom` started from the empty cache
gives a random-oracle program the output law of the program lowered along `probOracleLens` and
the codec lens and run against `cachedSamplerOracle valid sampleReply` from the empty word cache,
provided every request word is valid and the decoded reply sampler is uniform on `Y`. -/
theorem rom_evalDist_eq_runState_cachedSamplerOracle (valid : List Bool → Bool)
    (hvalid : ∀ x, valid (c.encodeQuery x).2 = true) (sampleReply : _root_.ProbComp (List Bool))
    (hsample : ∀ x, (fun w => dec x (w.take (cap x))) <$> sampleReply =ᵈ ($ᵗ Y : ProbComp Y))
    {α : Type} [MeasurableSpace α] (oa : OracleComp (unifSpec + (X →ₒ Y)) α) :
    (ProbCompRuntime.rom (X →ₒ Y)).evalDist oa =
      𝒟[(Prod.fst <$>
        (Cslib.ProbOracleComp.runState
          ((oa.mapLens (probOracleLens X Y)).mapLens (Lens.ofCodec c cap dec) :
            FunctionOracleComp Unit α)
          (fun req => cachedSamplerOracle valid sampleReply req.2) :
            StateT (List (List Bool × List Bool)) _root_.ProbComp α).run [] :
          _root_.ProbComp α)] := by
  rw [ProbCompRuntime.rom_evalDist]
  refine EvalDistEq.evalDist_eq ?_
  have h := (evalDistEq_runState_cachedSamplerOracle c cap dec valid hvalid sampleReply hsample
    oa).map Prod.fst
  rw [Functor.map_map] at h
  exact h.symm

end VCVioFrontier
