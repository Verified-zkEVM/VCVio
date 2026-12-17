/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.ProgramKeys
import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Tables.Signer
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
import VCVio.OracleComp.SimSemantics.StateT.Basic
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Parallel strong forgery with FIPS key generation

The program receives the public key after FIPS key generation. The same
uniform table answers the coherent batches and the FIPS wire algorithms.
Restricting it to the selected program's domain preserves the winning mass.
-/

public section
open Quantum Matrix IPFunctor OracleComp OracleSpec
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open QuantumComp QuantumRuntime ForsCoverage RandomizerGate

local notation "Keys" => SecretKeyCore FIPS205.core × PublicKeyCore FIPS205.core
local notation "extend" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)
variable {B : ℕ} {A : QReg}

open Classical in
/-- Strong acceptance mass for fixed keys and a byte oracle. Every request and its
optional response enter the freshness log. A stopped instrument contributes zero. -/
@[expose] noncomputable def wireRun (keys : Keys) (H : Bytes → HashOutput) (p : Program B A) :
    Game.SigningLog → Matrix (A × Unit) (A × Unit) ℂ → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor operations (ports B))
    (D := fun U => Game.SigningLog → Matrix (U × Unit) (U × Unit) ℂ → ℝ≥0∞)
    (fun _ y log ρ =>
      expectMass (simulateQ (wireReads H) (FIPS205.scheme.verify keys.2 y.message y.signature))
        fun ok => if Game.Fresh log y ∧ ok = true then ENNReal.ofReal ρ.trace.re else 0)
    (fun _ cmd next => match cmd with
      | .prim o => fun log ρ =>
          let op := (LocalSig.Interp.instruments o.val).frame Unit
          ∑' z, next (.up z) log (op.branch z ρ)
      | .query (.inl k) E e => fun log ρ =>
          let input := ((SubInstrument.relabel e).frame Unit).branch () ρ
          let op := ((parallelOracleQuery (fun x : QuantumGame.Address B =>
            bitsEquiv (H x.bytes)) k).frame E).frame Unit
          next (.up ()) log (op.branch () input)
      | .query (.inr m) _ e => fun log ρ =>
          expectMass (simulateQ (wireReads H) (FIPS205.scheme.sign keys.1 m)) fun reply =>
            next (.up reply) (log ++ [⟨m, reply⟩])
              (((SubInstrument.relabel e).frame Unit).branch () ρ)) p

private theorem mass_pure {α : Type} (x : α) (f : α → ℝ≥0∞) :
    expectMass (pure x) f = f x := by
  rw [expectMass_def, tsum_prEvent_pure_mul]

/-- On a canonical table the FIPS signer returns the assembled bytes and the
FIPS verifier gives the canonical decision on every branch of the program. -/
theorem wireRun_full (setup : Setup) (base : Bytes → HashOutput) (p : Program B A)
    (log : Game.SigningLog) (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    wireRun (canonicalKeys setup) (full setup base) p log ρ = stockRun setup base p log ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing log with
  | pure A y =>
    change expectMass (simulateQ (wireReads (full setup base))
      (FIPS205.scheme.verify (Bridge.pkMap setup.pk) y.message y.signature)) _ = _
    rw [wireVerify_fixed, mass_pure]
    rfl
  | primBind A o next ih =>
    let op := (LocalSig.Interp.instruments o.val).frame Unit
    exact tsum_congr fun z => ih z log (op.branch z ρ)
  | queryBind A i E e next ih =>
    let input := ((SubInstrument.relabel e).frame Unit).branch () ρ
    cases i with
    | inl k => exact ih () log ((stockGate setup base B k E).branch () input)
    | inr m =>
      have eq : simulateQ (wireReads (full setup base))
          (FIPS205.scheme.sign (Bridge.skMap setup.sk) m) =
          pure (stockReply setup base m).2 :=
        wireSign_full_eq_assemble setup base (stockMemo setup base) m (fun _ => rfl)
      change expectMass (simulateQ (wireReads (full setup base))
        (FIPS205.scheme.sign (Bridge.skMap setup.sk) m)) _ = _
      rw [eq, mass_pure]
      exact ih _ _ input

private theorem observe_phase {α : Type} (oa : OracleComp (Game.World FIPS205.Answer) α)
    (H : Bytes → HashOutput) {f g : α → ℝ≥0∞}
    (agree : ∀ x ∈ support oa, f x = g x) :
    expectMass (simulateQ (wireReads H) oa) f = expectMass (simulateQ (wireReads H) oa) g := by
  unfold expectMass
  apply tsum_congr
  intro x
  by_cases hx : x ∈ support (simulateQ (wireReads H) oa)
  · rw [agree x (support_simulateQ_subset _ _ hx)]
  · rw [prEvent_eq_zero_of_not_mem_support _ hx, zero_mul, zero_mul]

private theorem same_phase {α : Type} (oa : OracleComp (Game.World FIPS205.Answer) α)
    (next : α → Finset Bytes) (H K : Bytes → HashOutput)
    (agree : ∀ x ∈ QuantumGame.phaseKeys oa next, H x = K x) :
    simulateQ (wireReads H) oa = simulateQ (wireReads K) oa := by
  apply (QuantumGame.phaseKeys_allQueriesSatisfy oa next).simulateQ_eq_of_query_eq
  rintro (n | x) hx
  · rfl
  · change (pure (Bridge.answerEquiv (H x)) : ProbComp _) = pure (Bridge.answerEquiv (K x))
    rw [agree x hx]

/-- Two fixed tables give the same mass if they agree on the direct address
window and on the FIPS queries reachable under the given keys. -/
theorem wireRun_congr (keys : Keys) (p : Program B A) (H K : Bytes → HashOutput)
    (direct : ∀ x : QuantumGame.Address B, H x.bytes = K x.bytes)
    (agree : ∀ x ∈ wireInputs keys p, H x = K x)
    (log : Game.SigningLog) (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    wireRun keys H p log ρ = wireRun keys K p log ρ := by
  classical
  induction p using QuantumComp.inductionOn generalizing log with
  | pure A y =>
    have eq := same_phase (FIPS205.scheme.verify keys.2 y.message y.signature)
      (fun _ => ∅) H K agree
    change expectMass (simulateQ (wireReads H) _) _ = _
    rw [eq]
    rfl
  | primBind A o next ih =>
    let : Finite (operations.Outcome o) := o.property
    let := Fintype.ofFinite (operations.Outcome o)
    let op := (LocalSig.Interp.instruments o.val).frame Unit
    refine tsum_congr fun z => ih z ?_ log (op.branch z ρ)
    intro x hx
    exact agree x (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hx⟩)
  | queryBind A i E e next ih =>
    let input := ((SubInstrument.relabel e).frame Unit).branch () ρ
    cases i with
    | inl k =>
      let gate := fun L : Bytes → HashOutput =>
        ((parallelOracleQuery (fun x : QuantumGame.Address B =>
          bitsEquiv (L x.bytes)) k).frame E).frame Unit
      have eq : gate H = gate K := by simp only [gate, direct]
      change wireRun keys H (next ()) log ((gate H).branch () input) = _
      rw [eq]
      exact ih () agree log _
    | inr m =>
      let phase := FIPS205.scheme.sign keys.1 m
      let more := fun z => wireInputs keys (next z)
      have eq := same_phase phase more H K agree
      change expectMass (simulateQ (wireReads H) phase) _ = _
      rw [eq]
      refine observe_phase phase K (f := fun r =>
        wireRun keys H (next r) (log ++ [⟨m, r⟩]) input) (g := fun r =>
        wireRun keys K (next r) (log ++ [⟨m, r⟩]) input) ?_
      intro r hr
      exact ih r (fun x hx => agree x
        (QuantumGame.subset_phaseKeys_of_mem_support phase more hr hx)) _ _

variable (p : PublicKey → Program B A) (initial : SubState A)

/-- Strong forgery on a uniform table fixed before FIPS key generation.
Every coherent lane, signing request and verification reads this same table. -/
@[expose] noncomputable def publicForgery (T : Finset Bytes) : ℝ≥0∞ :=
  expectMass ($ᵗ (T → HashOutput)) fun raw =>
    expectMass (simulateQ (wireReads (extend T raw)) FIPS205.scheme.keygen) fun keys =>
      wireRun keys (extend T raw) (p (publicDigests keys.2)) []
        (initial.prod (SubState.basis ())).matrix

/-- Any finite table covering the program domains gives the canonical forgery
mass. The equality includes rejected signatures and needs no resource bounds. -/
theorem publicForgery_eq_canonical (T : Finset Bytes) (fits : ∀ k, domain k (p k) ⊆ T) :
    publicForgery p initial T = canonicalForgery p initial := by
  rw [canonicalForgery_eq_single_draw]
  let select := fun k => domain k (p k)
  let obs := fun (keys : Keys) (H : Bytes → HashOutput) =>
    wireRun keys H (p (publicDigests keys.2)) [] (initial.prod (SubState.basis ())).matrix
  refine Eq.trans ?_ ((keygen_selected_mass T select fits
    (fun k => canonical_subset_domain k (p k)) obs).trans ?_)
  · apply congrArg (expectMass _)
    funext raw
    refine observe_phase FIPS205.scheme.keygen (extend T raw) ?_
    intro keys hk
    let pk := publicDigests keys.2
    have eq (x : Bytes) (hx : x ∈ select pk) :
        extend T raw x = selectedTable T select fits raw pk x := by
      simp [selectedTable, OracleComp.extendTable, hx, fits pk hx]
    refine wireRun_congr keys (p pk) _ _ (fun x => eq _ (inside pk (p pk) x)) ?_ _ _
    intro x hx
    have mem := QuantumGame.subset_phaseKeys_of_mem_support FIPS205.scheme.keygen
      (fun k => wireInputs k (p pk)) hk hx
    exact eq x (subset_closeRandomizerDomain _ (Finset.mem_union_left _
      (Finset.mem_union_right _ mem)))
  · apply congrArg (expectMass _)
    funext z
    apply congrArg (expectMass _)
    funext raw
    simp only [obs, canonicalKeys, publicDigests_pkMap]
    exact wireRun_full _ _ _ _ _

/-- The parallel FIPS experiment pays the two depth comparisons once. The projected
verifier term still includes structural and hidden hits without fresh FORS coverage. -/
theorem publicForgery_le
    {d Q s : ℕ}
    (depth : ∀ pk, (p pk).IsQueryChargeBound rounds d)
    (work : ∀ pk, (p pk).IsQueryChargeBound points Q)
    (sign : ∀ pk, (p pk).IsQueryChargeBound requests s)
    (cap : s ≤ 2 ^ 64) {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1)
    (m : ℕ) (hm : m + d ≤ 5183219916972321704) :
    publicForgery p initial (closeRandomizerDomain (jointDomain p)) ≤
      (((2 ^ 128 : ℝ≥0∞)⁻¹ * ((s + 1 : ℕ) + 1 : ℝ≥0∞) +
        ((adaptivePrice κ m d Q + meanGraph p initial .projected uncoveredTest) ^ (2⁻¹ : ℝ) +
          graphCharge d Q ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) +
        ((2 ^ 128 : ℝ≥0∞)⁻¹ * (d * (4 * Q))) ^ (2⁻¹ : ℝ)) ^ 2 + 1 / 2 ^ 165 := by
  rw [publicForgery_eq_canonical p initial _ (domain_subset_joint p)]
  exact canonicalForgery_le p initial depth work sign cap hκ m hm

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
