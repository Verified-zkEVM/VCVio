/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.CommitmentScheme
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
# Pedersen Commitment Scheme

This file defines the Pedersen commitment scheme and proves:
1. **Correctness**: honestly generated commitments verify.
2. **Perfect hiding**: the commitment distribution is independent of the message
   (via a bijection argument, same pattern as one-time pad).
3. **Computational binding**: a successful double-opener yields a DLog solver.

## Mathematical Setup

Uses the same additive `Module F G` notation as `DiffieHellman.lean`:
- `F` is the scalar field (exponents), `G` is the group
- `g : G` is a fixed generator with `Function.Bijective (· • g : F → G)`
- Public parameter: `h = x • g` for secret random `x : F`
- Commitment to message `m : F`: sample `d ← $ᵗ F`, output `(d • g + m • h, d)`
- Verification: check `c = d • g + m • h`
-/

@[expose] public section

open OracleComp OracleSpec ENNReal DiffieHellman CommitmentScheme

variable {F : Type} [Field F] {G : Type} [AddCommGroup G] [Module F G]

/-! ## Definition -/

/-- The Pedersen commitment scheme over a cyclic group with generator `g`.

| Component | Definition |
|-----------|-----------|
| Setup | Sample `x ← $ᵗ F`, return `h = x • g` |
| Commit(h, m) | Sample `d ← $ᵗ F`, return `(d • g + m • h, d)` |
| Verify(h, m, c, d) | Check `d • g + m • h = c` |
-/
def pedersenCommit [SampleableType F] [DecidableEq G] (g : G) : CommitmentScheme G F G F where
  setup := do let x ← $ᵗ F; return (x • g)
  commit pp m := do
    let d ← $ᵗ F
    return (d • g + m • pp, d)
  verify pp m c d := decide (d • g + m • pp = c)

namespace pedersenCommit

variable {F : Type} [Field F] {G : Type} [AddCommGroup G] [Module F G]
variable {g : G}

/-! ## Correctness -/

theorem correct [SampleableType F] [DecidableEq G] :
    (pedersenCommit (F := F) g).PerfectlyCorrect := by
  intro pp _ m cd h
  simp only [pedersenCommit, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at h
  obtain ⟨d, _, rfl⟩ := h
  simp [pedersenCommit]

/-! ## Perfect hiding -/

private lemma commit_fst_bijective (hg : Function.Bijective (· • g : F → G))
    (pp : G) (m : F) : Function.Bijective (fun d : F => d • g + m • pp) :=
  (Equiv.addRight (m • pp)).bijective.comp hg

/-- Rewrite the commitment distribution as a mapped uniform sample. -/
private lemma commit_fst_eq_map [SampleableType F] [DecidableEq G] (pp : G) (m : F) :
    Prod.fst <$> (pedersenCommit (F := F) g).commit pp m =
    (fun d : F => d • g + m • pp) <$> ($ᵗ F) := by
  simp [pedersenCommit]

/-- The Pedersen commitment scheme is perfectly hiding: the commitment distribution
is independent of the committed message.

The proof uses the same bijection-coupling idea as the one-time pad: composing
the generator bijection `d ↦ d • g` with translation `· + c` gives a bijection
`F → G`, so the pushforward of uniform on `F` is uniform on `G` regardless of `c`. -/
theorem perfectlyHiding [SampleableType F] [SampleableType G] [DecidableEq G]
    [Finite F] (hg : Function.Bijective (· • g : F → G)) :
    (pedersenCommit (F := F) g).PerfectlyHiding := by
  let : MeasurableSpace F := ⊤
  let : MeasurableSpace G := ⊤
  have : Finite G := Finite.of_surjective _ hg.2
  have huniform (m : F) (pp : G) :
      𝒟[(fun d : F => d • g + m • pp) <$> ($ᵗ F)] = 𝒟[$ᵗ G] := by
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_pure] using
      evalDist_bind_bijective_uniform_cross ($ᵗ F) ($ᵗ G)
        SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
        _ (commit_fst_bijective hg pp m) pure
  intro pp _hpp m₁ m₂
  rw [commit_fst_eq_map, commit_fst_eq_map, huniform, huniform]

/-! ## Computational binding reduces to DLog -/

/-- Given a binding adversary for Pedersen, construct a DLog adversary.
If the binder produces two valid openings `(m₁, d₁)` and `(m₂, d₂)` to the same
commitment `c` with `m₁ ≠ m₂`, extract the discrete log as `(d₁ - d₂) / (m₂ - m₁)`. -/
def dlogReduction [DecidableEq F] [DecidableEq G]
    (binder : BindingAdversary G F G F) : DLogAdversary F G :=
  fun gen h => do
    let (c, m₁, d₁, m₂, d₂) ← binder h
    return if decide (m₁ ≠ m₂ ∧ d₁ • gen + m₁ • h = c ∧ d₂ • gen + m₂ • h = c) then
      (d₁ - d₂) / (m₂ - m₁)
    else 0

private lemma extractedLog_eq_dlog (hg : Function.Bijective (· • g : F → G))
    {x m₁ d₁ m₂ d₂ : F} {c : G}
    (hm : m₁ ≠ m₂)
    (h₁ : d₁ • g + m₁ • (x • g) = c)
    (h₂ : d₂ • g + m₂ • (x • g) = c) :
    (d₁ - d₂) / (m₂ - m₁) = x := by
  have hcoeff : d₁ + m₁ * x = d₂ + m₂ * x :=
    hg.1 (by simpa only [add_smul, mul_smul] using h₁.trans h₂.symm)
  rw [div_eq_iff (sub_ne_zero.mpr hm.symm)]
  linear_combination hcoeff

/-- Computational binding: a successful Pedersen binding adversary yields a
successful DLog solver. Specifically, `Pr[binding wins] ≤ Pr[DLog wins]`. -/
theorem binding_le_dlog [DecidableEq F] [SampleableType F] [DecidableEq G]
    (hg : Function.Bijective (· • g : F → G))
    (binder : BindingAdversary G F G F) :
    𝒟[(pedersenCommit g).bindingExperiment binder] {true} ≤
    𝒟[dlogExperiment g (dlogReduction binder)] {true} := by
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  simp only [CommitmentScheme.bindingExperiment, pedersenCommit, dlogExperiment, dlogReduction,
    prEvent_norm]
  refine prEvent_bind_mono_of_support _ _ _ fun x _ => prEvent_mono _ _ _ ?_
  rintro ⟨c, m₁, d₁, m₂, d₂⟩ hwin
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hwin ⊢
  rw [ite_eq_left hwin, extractedLog_eq_dlog hg hwin.1 hwin.2.1 hwin.2.2]

end pedersenCommit
