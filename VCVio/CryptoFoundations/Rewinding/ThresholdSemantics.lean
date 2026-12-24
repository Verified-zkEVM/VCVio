/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.Rewinding.Threshold

/-!
# Interpretation of recursive threshold extraction

Threshold collection commutes with monad morphisms. Interpreting an acceptance oracle therefore
preserves the recursive structure, and discarding its counter gives the ordinary Boolean-table
interpretation.
-/

public section

open OracleComp OracleSpec

namespace Rewinding

/-- Collecting successful children commutes with monad morphisms. -/
theorem map_collectChildren {m n : Type → Type} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (φ : m →ᵐ n) {C W : Type}
    (sample : (j : ℕ) → m (Fin (j + 1))) (child : C → m (Option W)) (N : ℕ) :
    ∀ (r : ℕ) (pool : List C), pool.length = N →
      φ (collectChildren sample child r pool) =
        collectChildren (fun j => φ (sample j)) (fun c => φ (child c)) r pool := by
  intro r pool hp
  simpa using collectChildren_hom_map (fun {α} (x : m α) => φ x)
    (fun a => by simp only [MonadHom.toFun_pure'])
    (fun x f => by simp only [MonadHom.toFun_bind']) id sample child N r pool hp

/-- A complete threshold attempt commutes with monad morphisms. -/
theorem map_thresholdChildren {m n : Type → Type} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (φ : m →ᵐ n) {C W : Type}
    (sample : (j : ℕ) → m (Fin (j + 1))) (child : C → m (Option W))
    (k : ℕ) (pool : List C) :
    φ (thresholdChildren sample child k pool) =
      thresholdChildren (fun j => φ (sample j)) (fun c => φ (child c)) k pool := by
  rcases k with _ | r
  · simp [thresholdChildren]
  rcases pool with _ | ⟨c, cs⟩
  · simp [thresholdChildren]
  simp only [thresholdChildren, φ.mmap_bind]
  refine bind_congr fun i => bind_congr fun w => ?_
  cases w with
  | none => exact φ.mmap_pure _
  | some w => simp only [φ.mmap_bind, φ.mmap_pure, map_collectChildren φ sample child _ _ _ rfl]

/-- Forgetting the counter leaves precisely the direct interpretation of the Boolean oracle. -/
theorem counted_fst {Q α β : Type} (f : Q → α)
    (alg : OracleComp (unifSpec + rerunSpec Q α) β) (count : ℕ) :
    Prod.fst <$> (simulateQ (coins (S := ℕ) + counted f) alg).run count =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp +
        (⟨fun q => pure (f q)⟩ : QueryImpl (rerunSpec Q α) ProbComp)) alg := by
  induction alg using OracleComp.inductionOn generalizing count with
  | pure a => simp
  | query_bind q next ih =>
    rcases q with q | q
    · simp only [coins, QueryImpl.ofLift_eq_id'] at ih ⊢
      simp [ih]
    · simpa [counted_apply] using ih _ _

/-- Recursive tree finding commutes with interpretation of its sampling and acceptance effects.
-/
theorem map_thresholdProgram {m n : Type → Type} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (φ : m →ᵐ n)
    (sample : (j : ℕ) → m (Fin (j + 1))) (μ : ℕ) (C : Fin μ → Type)
    (k : Fin μ → ℕ) (pools : (i : Fin μ) → List (C i))
    (accept : ((i : Fin μ) → C i) → m Bool) :
    φ (thresholdProgram sample μ C k pools accept) =
      thresholdProgram (fun j => φ (sample j)) μ C k pools (fun q => φ (accept q)) := by
  induction μ with
  | zero => simp [thresholdProgram]
  | succ μ ih =>
    rw [thresholdProgram, thresholdProgram, φ.mmap_bind, map_thresholdChildren]
    simp only [φ.mmap_bind, φ.mmap_pure, ih]

/-- Interpreting the acceptance oracle gives the recursive Boolean-table program. -/
theorem simulateQ_thresholdFinderWithPools {m : Type → Type} [Monad m] [LawfulMonad m]
    (μ : ℕ) (C : Fin μ → Type) (k : Fin μ → ℕ) (pools : (i : Fin μ) → List (C i))
    (impl : QueryImpl (unifSpec + accSpec C) m) :
    simulateQ impl (thresholdFinderWithPools μ C k pools) =
      thresholdProgram (fun j => impl (.inl j)) μ C k pools (fun q => impl (.inr q)) := by
  have hleft (j : ℕ) : simulateQ impl
      (liftM (unifSpec.query j) : OracleComp (unifSpec + accSpec C) _) = impl (.inl j) := by
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query, simulateQ_spec_query]
  have hright (q : (i : Fin μ) → C i) : simulateQ impl
      (liftM ((accSpec C).query q) : OracleComp (unifSpec + accSpec C) _) = impl (.inr q) := by
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query, simulateQ_spec_query]
  simpa only [thresholdFinderWithPools, simulateQ'_apply, hleft, hright] using
    map_thresholdProgram (simulateQ' impl)
      (fun j => (liftM (unifSpec.query j) : OracleComp (unifSpec + accSpec C) _)) μ C k pools
      (fun q => (liftM ((accSpec C).query q) : OracleComp (unifSpec + accSpec C) _))

end Rewinding
