/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling
public import VCVio.OracleComp.ProbComp.Basic

/-!
# Coupling up to a bad event: a forced coin against a coin log

Two handlers of `coinSpec` with different state types. `forceAt k` counts the queries and answers
query number `k`, counting from zero, with `true`, raising a flag; it answers every other query
with a fair coin. `logCoins` answers every query with a fair coin and appends it to a log. The
count equals the length of the log, and the answers agree, until the flag is raised. The coupling
rule up to the bad event bounds the events of every computation, and the program of `k + 1`
queries raises the flag with probability one.
-/

public section

open OracleSpec OracleComp OracleComp.ProgramLogic.Relational

namespace VCVioTest.ProgramLogic.UntilBadCoupling

/-- Answers query number `k` with `true` and raises the flag; answers every other query with a fair
coin. The state is the number of queries so far and the flag. -/
@[expose] def forceAt (k : ℕ) : QueryImpl coinSpec (StateT (ℕ × Bool) ProbComp) where
  toFun _ := StateT.mk fun s =>
    if s.1 = k then pure (true, (s.1 + 1, true))
    else do
      let b ← $ᵗ Bool
      pure (b, (s.1 + 1, s.2))

/-- Answers every query with a fair coin and appends it to the log. -/
@[expose] def logCoins : QueryImpl coinSpec (StateT (List Bool) ProbComp) where
  toFun _ := StateT.mk fun log => do
    let b ← $ᵗ Bool
    pure (b, log ++ [b])

/-- `n` coin queries. -/
@[expose] def coins : ℕ → OracleComp coinSpec Unit
  | 0 => pure ()
  | n + 1 => do
    let _ ← (liftM (coinSpec.query ()) : OracleComp coinSpec Bool)
    coins n

/-- One step of `forceAt k` increments the count, raises the flag at count `k`, and keeps it
otherwise. -/
theorem mem_support_forceAt_run (k : ℕ) (t : coinSpec.Domain) (c : ℕ) (f : Bool)
    {z : Bool × (ℕ × Bool)} (hz : z ∈ support ((forceAt k t).run (c, f))) :
    z.2.1 = c + 1 ∧ (c = k → z.2.2 = true) ∧ (c ≠ k → z.2.2 = f) := by
  by_cases hk : c = k <;> simp [forceAt, hk] at hz ⊢ <;> aesop

/-- The per-query coupling: the same coin on both sides until query number `k`. -/
theorem relTriple_forceAt_logCoins (k : ℕ) (t : coinSpec.Domain) (s₁ : ℕ × Bool)
    (s₂ : List Bool) (hR : s₁.1 = s₂.length) (hb : ¬s₁.2 = true) :
    RelTriple ((forceAt k t).run s₁) ((logCoins t).run s₂)
      (fun p₁ p₂ => p₁.2.2 = true ∨ (p₁.1 = p₂.1 ∧ p₁.2.1 = p₂.2.length)) := by
  obtain ⟨n, f⟩ := s₁
  by_cases hk : n = k
  · refine relTriple_post_mono (relTriple_prod (P := fun p => p.2.2 = true) (Q := fun _ => True)
      (fun z hz => (mem_support_forceAt_run k t n f hz).2.1 hk) fun _ _ => trivial) ?_
    exact fun _ _ h => Or.inl h.1
  · have h₁ : (forceAt k t).run (n, f) = ($ᵗ Bool >>= fun b => pure (b, (n + 1, f))) := by
      simp [forceAt, hk]
    rw [h₁]
    refine relTriple_bind (relTriple_refl _) fun a b hab => ?_
    obtain rfl : a = b := hab
    refine relTriple_pure_pure (Or.inr ⟨rfl, ?_⟩)
    change n + 1 = (s₂ ++ [a]).length
    rw [List.length_append, List.length_singleton]
    exact congrArg (· + 1) hR

/-- `forceAt k` keeps the flag raised. -/
theorem forceAt_mono (k : ℕ) (t : coinSpec.Domain) (s : ℕ × Bool) (hs : s.2 = true) :
    ∀ z ∈ support ((forceAt k t).run s), z.2.2 = true := by
  intro z hz
  obtain ⟨n, f⟩ := s
  obtain ⟨-, h₁, h₂⟩ := mem_support_forceAt_run k t n f hz
  by_cases hk : n = k
  · exact h₁ hk
  · exact (h₂ hk).trans hs

/-- The coupling of the two runs of any computation. -/
example (k : ℕ) {α : Type} (oa : OracleComp coinSpec α) :
    RelTriple ((simulateQ (forceAt k) oa).run (0, false)) ((simulateQ logCoins oa).run [])
      (fun p₁ p₂ => p₁.2.2 = true ∨ (p₁.1 = p₂.1 ∧ p₁.2.1 = p₂.2.length)) :=
  relTriple_simulateQ_run_until_bad (forceAt k) logCoins (fun s log => s.1 = log.length)
    (fun s => s.2 = true) oa (relTriple_forceAt_logCoins k) (forceAt_mono k) (0, false) []
    (Or.inr rfl)

/-- Both event bounds for any computation and any event of its output. -/
example (k : ℕ) {α : Type} (oa : OracleComp coinSpec α) (E : α → Prop) :
    Pr{let z ← (simulateQ (forceAt k) oa).run (0, false)}[E z.1] ≤
        Pr{let z ← (simulateQ logCoins oa).run []}[E z.1] +
          Pr{let z ← (simulateQ (forceAt k) oa).run (0, false)}[z.2.2 = true] ∧
      Pr{let z ← (simulateQ logCoins oa).run []}[E z.1] ≤
        Pr{let z ← (simulateQ (forceAt k) oa).run (0, false)}[E z.1] +
          Pr{let z ← (simulateQ (forceAt k) oa).run (0, false)}[z.2.2 = true] :=
  ⟨prEvent_simulateQ_run_le_add_prEvent_bad (forceAt k) logCoins (fun s log => s.1 = log.length)
      (fun s => s.2 = true) oa (relTriple_forceAt_logCoins k) (forceAt_mono k) (0, false) []
      (Or.inr rfl) E,
    prEvent_simulateQ_run_right_le_add_prEvent_bad (forceAt k) logCoins
      (fun s log => s.1 = log.length) (fun s => s.2 = true) oa (relTriple_forceAt_logCoins k)
      (forceAt_mono k) (0, false) [] (Or.inr rfl) E⟩

/-- The total variation bound for any computation with real outputs. -/
example (k : ℕ) (oa : OracleComp coinSpec ℝ) :
    measureETVDist ((simulateQ (forceAt k) oa).run' (0, false))
        ((simulateQ logCoins oa).run' []) ≤
      Pr{let z ← (simulateQ (forceAt k) oa).run (0, false)}[z.2.2 = true] :=
  measureETVDist_simulateQ_run'_le_prEvent_bad_of_relTriple (forceAt k) logCoins
    (fun s log => s.1 = log.length) (fun s => s.2 = true) oa (relTriple_forceAt_logCoins k)
    (forceAt_mono k) (0, false) [] (Or.inr rfl)

/-- From count `c` and flag `f`, the run of `coins n` ends with the flag raised if the flag is
already raised or query number `k` is among the `n` queries. -/
theorem flag_of_mem_support_coins (k : ℕ) :
    ∀ (n c : ℕ) (f : Bool), (c ≤ k ∧ k < c + n) ∨ f = true →
      ∀ z ∈ support ((simulateQ (forceAt k) (coins n)).run (c, f)), z.2.2 = true
  | 0, c, f, h, z, hz => by
    simp only [coins, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    rcases h with ⟨h₁, h₂⟩ | h
    · omega
    · exact h
  | n + 1, c, f, h, z, hz => by
    simp only [coins, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨⟨b, c', f'⟩, hus, hz⟩ := hz
    obtain ⟨hc, h₁, h₂⟩ := mem_support_forceAt_run k () c f hus
    simp only at hc h₁ h₂
    subst hc
    refine flag_of_mem_support_coins k n (c + 1) f' ?_ z hz
    by_cases hk : c = k
    · exact Or.inr (h₁ hk)
    · rw [h₂ hk]
      rcases h with ⟨hck, hkc⟩ | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr h

/-- The program of `k + 1` queries raises the flag of `forceAt k` with probability one, so the bad
term of the bounds above is one for it. -/
theorem prEvent_flag_coins (k : ℕ) :
    Pr{let z ← (simulateQ (forceAt k) (coins (k + 1))).run (0, false)}[z.2.2 = true] = 1 :=
  prEvent_eq_one_of_forall_mem_support _ _
    (flag_of_mem_support_coins k (k + 1) 0 false (Or.inl ⟨Nat.zero_le k, by omega⟩))

end VCVioTest.ProgramLogic.UntilBadCoupling
