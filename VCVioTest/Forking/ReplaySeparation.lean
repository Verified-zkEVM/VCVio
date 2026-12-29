/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.CryptoFoundations.ReplayFork.Logged
public import VCVio.CryptoFoundations.SeededFork
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Same transcript, different replay success

Two private bits straddle one public challenge. Swapping them preserves the one-run
law for every stateless interpretation and the fixed-tape success probability,
yet it can change fresh replay success.
-/

public section

noncomputable section

open OracleSpec OracleComp MeasureTheory
open scoped ENNReal NNRat

namespace ReplaySeparation

abbrev S := Bool →ₒ Bool
abbrev Out := Bool × Bool
abbrev Rule := Bool → Bool → Bool → Bool

/-- Every rule makes the same requests in the same order. The public record
is the sole challenge reply and the selection bit. Both private bits are hidden. -/
def game (r : Rule) : OracleComp S Out := do
  let u ← S.query false
  let y ← S.query true
  let v ← S.query false
  pure (y, r u y v)

/-- There is a single possible target, at zero-based occurrence zero. -/
def select (o : Out) : Option (Fin 1) := if o.2 then some 0 else none

def fork (r : Rule) := contextFork (game r) (fun _ => 0) true select

def early : Rule := fun u _ _ => u
def late : Rule := fun _ _ v => v
def matchEarly : Rule := fun u y _ => u == y
def matchLate : Rule := fun _ y v => v == y

/-- Keep the entire one-run semantics as a function of both stateless answer
laws. The two private draws use the same law independently. -/
noncomputable def shallow (r : Rule) (A : AnswerMeasure S) : Measure Out :=
  letI := A
  𝒟[game r]

def swap (r : Rule) : Rule := fun u y v => r v y u

/-- Exchangeability is true for every choice of stateless answer laws, not
only for the uniform instance. The middle request stays in the middle. -/
theorem shallow_swap (r : Rule) : shallow r = shallow (swap r) := by
  funext A
  let _ := A
  let p : OracleComp S Bool := liftM (S.query false)
  let q : OracleComp S Bool := liftM (S.query true)
  let k := fun u y v => (pure (y, r u y v) : OracleComp S Out)
  change 𝒟[p >>= fun u => q >>= fun y => p >>= fun v => k u y v] =
    𝒟[p >>= fun v => q >>= fun y => p >>= fun u => k u y v]
  calc
    _ = 𝒟[q >>= fun y => p >>= fun u => p >>= fun v => k u y v] :=
      evalDist_bind_bind_swap p q (fun u y => p >>= fun v => k u y v)
    _ = 𝒟[q >>= fun y => p >>= fun v => p >>= fun u => k u y v] :=
      evalDist_bind_congr_of_support q _ _ fun y _ =>
        evalDist_bind_bind_swap p p (fun u v => k u y v)
    _ = _ := evalDist_bind_bind_swap q p (fun y v => p >>= fun u => k u y v)

/-- Both request tags are fair. Tag false is private and true is the public challenge. -/
private noncomputable def fair : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private theorem fair_prob : IsProbabilityMeasure fair := by
  constructor
  suffices (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 from by simpa [fair] using this
  rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by finiteness)]

@[reducible, local instance] noncomputable def fairAnswers : AnswerMeasure S :=
  @PFunctor.AnswerMeasure.mk S.toPFunctor (fun _ => ⊤)
    (fun _ => fair) (fun _ => fair_prob)

/-- A rational reading of these fair queries. -/
def average : S.toPFunctor.OpSpec ℚ≥0 :=
  fun _ k => 1 / 2 * k false + 1 / 2 * k true

def mass {α : Type} (p : OracleComp S α) (win : α → Bool) : ℚ≥0 :=
  PFunctor.FreeM.wpFold average p fun x => if win x then 1 else 0

/-- Fold fusion certifies the rational evaluation against the library event law. -/
theorem exact_mass {α : Type} (p : OracleComp S α) (win : α → Bool) :
    Pr{let x ← p}[win x] = (mass p win : ℝ≥0∞) := by
  let Φ := @PFunctor.OpSpec.lintegral S.toPFunctor (fun _ => ⊤)
    OracleSpec.AnswerMeasure.toMeasure
  have h : ∀ a k, (↑(average a k) : ℝ≥0∞) = Φ a fun b => ↑(k b) := by
    intro a k
    change (↑(1 / 2 * k false + 1 / 2 * k true : ℚ≥0) : ℝ≥0∞) =
      ∫⁻ (x : Bool), (↑(k x) : ℝ≥0∞) ∂fair
    rw [← ENNReal.coe_nnratCast]
    norm_num [fair, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    simp only [ENNReal.coe_nnratCast]
  rw [prEvent_eq_wpFold_lintegral, mass,
    PFunctor.FreeM.wpFold_fusion (fun q : ℚ≥0 => (q : ℝ≥0∞)) (Ψ := Φ) h]
  congr 1
  funext x
  cases hx : win x <;> simp [← ENNReal.coe_nnratCast]

def singleton (o : Out) (x : Out) := decide (x = o)

theorem public_masses (o : Out) :
    mass (game matchEarly) (singleton o) = 1 / 4 ∧
    mass (game late) (singleton o) = 1 / 4 ∧
    mass (game early) (singleton o) = 1 / 4 ∧
    mass (game matchLate) (singleton o) = 1 / 4 := by
  rcases o with ⟨a, b⟩
  cases a <;> cases b <;> decide +kernel

theorem public_cell (r : Rule) (o : Out) :
    𝒟[game r] {o} = (mass (game r) (singleton o) : ℝ≥0∞) := by
  rw [← exact_mass, ← prEvent_eq_evalDist_singleton]
  simp [singleton]

theorem same_public_law :
    𝒟[game matchEarly] = 𝒟[game late] ∧ 𝒟[game late] = 𝒟[game early] ∧
    𝒟[game late] = 𝒟[game matchLate] := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Measure.ext_of_singleton <;> intro o <;>
    rw [public_cell, public_cell] <;> obtain ⟨a, b, c, d⟩ := public_masses o
  · rw [a, b]
  · rw [b, c]
  · rw [b, d]

theorem reachable (r : Rule) :
    PathCfReachable (game r) (fun _ => 0) true select := by
  intro path s _
  change Fin 1 at s
  have h : s = 0 := Subsingleton.elim _ _
  subst s
  rfl

theorem same_budget (r : Rule) :
    IsTotalQueryBound (game r) 3 ∧ IsQueryBoundP (game r) (· = true) 1 ∧
    IsQueryBoundP (game r) (· = false) 2 := by
  simp [game, isTotalQueryBound_query_bind_iff, isQueryBoundP_query_bind_iff]

def success (r : Rule) := mass (fork r) Option.isSome
def collision (r : Rule) := mass
  (contextForkViewCollision (game r) (fun _ => 0) true select 0) Option.isSome
def both (r : Rule) := mass (contextForkPair (game r) (fun _ => 0) true select 0)
  (fun z => decide (z = some (some 0, some 0)))

theorem profiles :
    (both matchEarly, collision matchEarly, success matchEarly) = (1 / 4, 1 / 4, 0) ∧
    (both late, collision late, success late) = (1 / 4, 1 / 8, 1 / 8) ∧
    (both early, collision early, success early) = (1 / 2, 1 / 4, 1 / 4) ∧
    (both matchLate, collision matchLate, success matchLate) = (1 / 4, 1 / 8, 1 / 8) := by
  decide +kernel

theorem fork_law :
    Pr{let x ← fork matchEarly}[x.isSome] = 0 ∧
    Pr{let x ← fork late}[x.isSome] = 1 / 8 ∧
    Pr{let x ← fork early}[x.isSome] = 1 / 4 := by
  simp only [exact_mass, ← show ∀ r, success r = mass (fork r) Option.isSome from fun _ => rfl]
  have a : success matchEarly = 0 := congrArg (fun z => z.2.2) profiles.1
  have b : success late = 1 / 8 := congrArg (fun z => z.2.2) profiles.2.1
  have c : success early = 1 / 4 := congrArg (fun z => z.2.2) profiles.2.2.1
  rw [a, b, c]
  norm_num [← ENNReal.coe_nnratCast]

/-- The shared-prefix fold distinguishes the two placements of the private bit. -/
theorem prefix_values :
    replayValue (game early) true 0 (fun o => if select o = some 0 then 1 else 0) = 1 / 4 ∧
    replayValue (game late) true 0 (fun o => if select o = some 0 then 1 else 0) = 1 / 8 := by
  have h (r : Rule) : Pr{let x ← fork r}[x.isSome] =
      replayValue (game r) true 0 (fun o => if select o = some 0 then 1 else 0) := by
    rw [fork, contextFork_fold]
    exact Fin.sum_univ_one (fun i => replayValue (game r) true i
      (fun o => if select o = some i then 1 else 0))
  exact ⟨(h early).symm.trans fork_law.2.2, (h late).symm.trans fork_law.2.1⟩

theorem no_public_predictor :
    ¬ ∃ f : Measure Out → ℝ≥0∞, ∀ r : Rule,
      f 𝒟[game r] = Pr{let x ← fork r}[x.isSome] := by
  rintro ⟨f, h⟩
  have heq := congrArg f same_public_law.1
  rw [h, h, fork_law.1, fork_law.2.1] at heq
  norm_num at heq
  exact (ENNReal.inv_ne_zero.mpr (by finiteness)) heq.symm

/-- Even querying the one-run interpretation at all stateless answer laws
cannot recover fair fresh-replay success on this fixed schedule. -/
theorem no_shallow_predictor :
    ¬ ∃ f : (AnswerMeasure S → Measure Out) → ℝ≥0∞, ∀ r : Rule,
      f (shallow r) = Pr{let x ← fork r}[x.isSome] := by
  rintro ⟨f, h⟩
  have e : shallow early = shallow late := shallow_swap early
  have eq := congrArg f e
  rw [h, h, fork_law.2.2, fork_law.2.1] at eq
  norm_num at eq

/-- Explicitly sample the entire two-bit private tape, the first challenge and its
replacement. The deterministic replay core receives both private bits in the seed. -/
def fixed (r : Rule) : OracleComp S (Option (Out × Out)) := do
  let u ← S.query false
  let y ← S.query true
  let v ← S.query false
  let z ← S.query true
  let seed : QuerySeed S := fun t => if t then [y] else [u, v]
  seededForkWithSeedValue (game r) (fun _ => 0) true select seed z

def seeded (r : Rule) := mass (fixed r) Option.isSome

theorem frozen_comparison :
    (success matchLate, seeded matchLate) = (1 / 8, 0) ∧
    (success late, seeded late) = (1 / 8, 1 / 4) ∧
    (success early, seeded early) = (1 / 4, 1 / 4) ∧
    (success matchEarly, seeded matchEarly) = (0, 0) := by
  decide +kernel

theorem reversal :
    Pr{let x ← fixed matchLate}[x.isSome] < Pr{let x ← fork matchLate}[x.isSome] ∧
    Pr{let x ← fork late}[x.isSome] < Pr{let x ← fixed late}[x.isSome] := by
  have eqs : success matchLate = 1 / 8 ∧ seeded matchLate = 0 ∧
      success late = 1 / 8 ∧ seeded late = 1 / 4 := by
    exact ⟨congrArg Prod.fst frozen_comparison.1, congrArg Prod.snd frozen_comparison.1,
      congrArg Prod.fst frozen_comparison.2.1, congrArg Prod.snd frozen_comparison.2.1⟩
  obtain ⟨a, b, c, d⟩ := eqs
  simp only [exact_mass, ← show ∀ r, success r = mass (fork r) Option.isSome from fun _ => rfl,
    ← show ∀ r, seeded r = mass (fixed r) Option.isSome from fun _ => rfl, a, b, c, d]
  norm_num [← ENNReal.coe_nnratCast]

/-- Average over an independent fair bit. -/
def avg (f : Bool → ℚ≥0) : ℚ≥0 := (f false + f true) / 2

def score (r : Rule) (u y v : Bool) : ℚ≥0 := if r u y v then 1 else 0

/-- For every rule on this schedule, redraw averages separately over the two
suffixes. Fixed-tape replay averages their product on the same suffix. -/
def factorization (r : Rule) : Prop :=
  success r = (avg fun u =>
    (avg fun v => score r u false v) * (avg fun v => score r u true v)) / 2 ∧
  seeded r = (avg fun u => avg fun v =>
    score r u false v * score r u true v) / 2

def table (a b c d e f g h : Bool) : Rule :=
  fun u y v =>
    if u then (if y then (if v then h else g) else (if v then f else e))
    else (if y then (if v then d else c) else (if v then b else a))

private theorem tabulated : ∀ a b c d e f g h : Bool, factorization (table a b c d e f g h) := by
  unfold factorization
  decide +kernel

theorem factorization_all (r : Rule) : factorization r := by
  have h : table (r false false false) (r false false true) (r false true false)
      (r false true true) (r true false false) (r true false true) (r true true false)
      (r true true true) = r := by
    funext u y v
    cases u <;> cases y <;> cases v <;> rfl
  rw [← h]
  apply tabulated

/-- Swapping the private coordinates preserves fixed-tape success as well. -/
theorem seeded_swap (r : Rule) : seeded r = seeded (swap r) := by
  rw [(factorization_all r).2, (factorization_all (swap r)).2]
  simp only [avg, score, swap, add_div]
  ac_rfl

/-- Adding the fixed-tape success number to the whole one-run interpretation
still does not suffice for the fresh experiment. -/
theorem no_joint_predictor :
    ¬ ∃ f : (AnswerMeasure S → Measure Out) → ℚ≥0 → ℝ≥0∞, ∀ r : Rule,
      f (shallow r) (seeded r) = Pr{let x ← fork r}[x.isSome] := by
  rintro ⟨f, h⟩
  have e : shallow early = shallow late := shallow_swap early
  have s : seeded early = seeded late := seeded_swap early
  have eq := h early
  rw [e, s, h, fork_law.2.2, fork_law.2.1] at eq
  norm_num at eq

end ReplaySeparation

end
