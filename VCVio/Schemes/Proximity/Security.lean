/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kobi Gurkan, Quang Dao
-/

module
public import VCVio.Schemes.Proximity.BadReduction
public import VCVio.Schemes.Proximity.Budget

/-! # Algebraic security of proximity signatures

A fresh verifying forgery is either a fresh affine collision, or lets the good reduction extract
the discrete logarithm from a nonzero verification gap, or lets the bad reduction extract it from a
zero gap except when a masked slope collides, which costs one field-sized term. In the paper's
many-slot game the forged slot was signed at most once, which rules out the affine collision; in
the plain game its probability is added to the bound. Finite covers appear only in the proof;
slots and the named reductions remain lazy.
-/

public section

open OracleComp OracleSpec GroupModel.Interaction GroupModel.LinearFunctional

namespace Proximity.AGM

private def view {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (ρ : Index Slot dimension → F) (κ : F) : ProbComp (Trace F Slot G₁ G₂ dimension) :=
  weightedFixedRun (fun i => ρ i • g₁)
    (fun m => Weighted.value ρ (terms m) • (κ • g₁)) (A.rawMain (κ • g₂))

end Proximity.AGM

namespace Proximity

/-- The joint scalar-table execution: the secret key, a uniform table on the cover, and the
adversary's run against the tables. -/
private noncomputable def tableRun {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [SampleableType F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (S : Finset (Index Slot dimension)) :
    ProbComp (F × (S → F) × AGM.Trace F Slot G₁ G₂ dimension) := do
  let κ ← ($ᵗ F : ProbComp F)
  let ρ ← $ᵗ (S → F)
  let z ← weightedFixedRun (fun i => extendTable S 0 ρ i • g₁)
    (fun m => Weighted.value (extendTable S 0 ρ) (terms m) • (κ • g₁)) (A.rawMain (κ • g₂))
  return (κ, ρ, z)

/-- In the joint scalar-table execution, fresh verifying forgeries outside the affine-collision
event are bounded by the two named (1,1)-DLog reductions and one field-sized term. -/
private theorem prEvent_fresh_verify_le {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [Fintype F] [SampleableType F] [DecidableEq F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (he : e g₁ g₂ ≠ 0) (S : Finset (Index Slot dimension))
    (hS : ∀ κ : F, WeightedInterfaceCovered S terms (fun out => out.value.data)
      (A.rawMain (κ • g₂))) :
    Pr{let κ ← ($ᵗ F : ProbComp F); let ρ ← $ᵗ (S → F)
       let z ← weightedFixedRun (fun i => extendTable S 0 ρ i • g₁)
         (fun m => Weighted.value (extendTable S 0 ρ) (terms m) • (κ • g₁))
         (A.rawMain (κ • g₂))}[
      z.1.value.data ∉ weightedSignedMessages z.2 ∧
      e (AGM.forgery z.1).2 g₂ =
        e (Weighted.value (extendTable S 0 ρ) (terms z.1.value.data) • g₁) (κ • g₂) ∧
      ¬ AGM.FreshAffineCollision z.1 z.2] ≤
      Pr{let b ← DLog11.experiment g₁ g₂ (goodReduction A)}[b = true] +
      Pr{let b ← DLog11.experiment g₁ g₂ (badReduction A)}[b = true] +
      1 / Fintype.card F := by
  classical
  let table := fun ρ : S → F => extendTable S 0 ρ
  let pub := fun ρ : S → F => do
    let κ ← ($ᵗ F : ProbComp F)
    let z ← AGM.view A (table ρ) κ
    return (κ, z)
  let game := do
    let ρ ← ($ᵗ (S → F) : ProbComp _)
    let z ← pub ρ
    return (ρ, z)
  let win := fun z : (S → F) × F × AGM.Trace F Slot G₁ G₂ dimension =>
    z.2.2.1.value.data ∉ weightedSignedMessages z.2.2.2 ∧
      e (AGM.forgery z.2.2.1).2 g₂ =
        e (Weighted.value (table z.1) (terms z.2.2.1.value.data) • g₁) (z.2.1 • g₂) ∧
      ¬ AGM.FreshAffineCollision z.2.2.1 z.2.2.2
  let good := fun z : (S → F) × F × AGM.Trace F Slot G₁ G₂ dimension =>
    (AGM.goodRepresentation (table z.1) z.2.2.1 z.2.2.2).const /
      (Weighted.value (table z.1) (terms z.2.2.1.value.data) -
        (AGM.goodRepresentation (table z.1) z.2.2.1 z.2.2.2).lin) = z.2.1
  let valid := fun z : F × AGM.Trace F Slot G₁ G₂ dimension =>
    z.2.1.value.data ∉ weightedSignedMessages z.2.2 ∧ ¬ AGM.FreshAffineCollision z.2.1 z.2.2
  let bad := fun z : (S → F) × F × AGM.Trace F Slot G₁ G₂ dimension =>
    valid z.2 ∧ ∑ i, AGM.gap S z.2.2 i * z.1 i = 0
  have horder : (do
      let κ ← ($ᵗ F : ProbComp F); let ρ ← $ᵗ (S → F)
      let z ← AGM.view A (table ρ) κ
      return (ρ, κ, z)) =ᵈ game := by
    simpa only [game, pub, bind_assoc, pure_bind] using
      OracleComp.EvalDistEq.bind_bind_swap ($ᵗ F) ($ᵗ (S → F))
        (fun κ ρ => do let z ← AGM.view A (table ρ) κ; return (ρ, κ, z))
  have hgood : Pr{let b ← DLog11.experiment g₁ g₂ (goodReduction A)}[b = true] =
      Pr{let z ← game}[good z] := by
    rw [← horder.prEvent_eq good]
    simp only [DLog11.experiment_eq, prEvent_norm, decide_eq_true_eq]
    let : MeasurableSpace F := ⊤
    rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
    apply MeasureTheory.lintegral_congr
    intro κ
    simpa only [good, prEvent_norm, AGM.goodRepresentation, AGM.view, table] using
      (AGM.goodReduction_table A κ S (hS κ)).prEvent_eq (· = κ)
  have hsplit : Pr{let z ← game}[win z] ≤
      Pr{let z ← game}[good z] + Pr{let z ← game}[bad z] := by
    apply (prEvent_mono_of_support game win (fun z => good z ∨ bad z) ?_).trans
      (prEvent_or_le game good bad)
    intro z hz hw
    obtain ⟨ρ, _, v, hv, rfl⟩ := by
      simpa only [game, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff] using hz
    obtain ⟨κ, _, t, ht, rfl⟩ := by
      simpa only [pub, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff] using hv
    by_cases hg : (AGM.goodRepresentation (table ρ) t.1 t.2).lin =
        Weighted.value (table ρ) (terms t.1.value.data)
    · apply Or.inr
      refine ⟨⟨hw.1, hw.2.2⟩, ?_⟩
      rw [← AGM.gap_eq S ρ t]
      exact sub_eq_zero.mpr hg.symm
    · exact Or.inl (AGM.goodRepresentation_extract A κ (table ρ) t ht he hw.2.1 hg)
  obtain ⟨z₀, hz₀⟩ := support_nonempty (AGM.view A (table (fun _ => 0)) (0 : F))
  have hm₀ := (weightedFixedRun_mem_cover S terms (fun out => out.value.data)
    _ _ _ (hS 0) z₀ hz₀).1
  have hi₀ : (none, z₀.1.value.data.2) ∈ S :=
    hm₀ ((none, z₀.1.value.data.2), 1) (by simp [terms])
  let j := fun z : F × AGM.Trace F Slot G₁ G₂ dimension =>
    if h : ∃ i : S, AGM.gap S z.2 i ≠ 0 then h.choose else ⟨(none, z₀.1.value.data.2), hi₀⟩
  have hL : ∀ ρ z, z ∈ support (pub ρ) → valid z → AGM.gap S z.2 (j z) ≠ 0 := by
    intro ρ z hz hv
    obtain ⟨κ, _, t, ht, rfl⟩ := by
      simpa only [pub, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff] using hz
    have hc := weightedFixedRun_mem_cover S terms (fun out => out.value.data)
      _ _ _ (hS κ) t ht
    have hn := AGM.gap_ne_zero_of_not_freshAffineCollision S t hc.1 hc.2
      (fun h => hv.2 ⟨hv.1, h⟩)
    simpa only [j, dite_eq_left hn] using hn.choose_spec
  have hb := prEvent_zero_gap_le_uniform_affine_extract_add pub
    (fun z => AGM.gap S z.2) (fun _ => 0) valid j hL
  have hbad : Pr{let b ← DLog11.experiment g₁ g₂ (badReduction A)}[b = true] =
      Pr{let α ← ($ᵗ F : ProbComp F)
         let a ← $ᵗ (S → F); let b ← $ᵗ (S → F)
         let z ← pub (fun i => a i * α + b i)}[
        (0 - ∑ i, AGM.gap S z.2 i * b i) / (∑ i, AGM.gap S z.2 i * a i) = α] := by
    simp only [DLog11.experiment_eq, prEvent_norm, decide_eq_true_eq]
    let : MeasurableSpace F := ⊤
    rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
    apply MeasureTheory.lintegral_congr
    intro α
    rw [(AGM.badReduction_table A α S hS).prEvent_eq (· = α)]
    have hswap := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ F)
      (do let a ← ($ᵗ (S → F) : ProbComp _); let b ← $ᵗ (S → F); return (a, b))
      (fun κ ab => do
        let z ← AGM.view A (table (fun i => ab.1 i * α + ab.2 i)) κ
        return (0 - ∑ i, AGM.gap S z i * ab.2 i) / (∑ i, AGM.gap S z i * ab.1 i))
    simpa only [pub, AGM.view, table, prEvent_norm] using hswap.prEvent_eq (· = α)
  have hb' : Pr{let z ← game}[bad z] ≤
      Pr{let b ← DLog11.experiment g₁ g₂ (badReduction A)}[b = true] +
        1 / Fintype.card F := by
    rw [hbad]
    simpa only [game, bad, prEvent_norm] using hb
  calc _ = Pr{let z ← game}[win z] := by
        simpa only [prEvent_norm, win, AGM.view, table] using horder.prEvent_eq win
    _ ≤ _ := by
        rw [hgood]
        exact hsplit.trans (by simpa only [add_assoc] using add_le_add (le_refl _) hb')

/-- Proximity signatures in the many-slot game of Angeris and Gurkan, where the forged slot may
have been signed at most once: every algebraic adversary's advantage is at most the successes of
the two named (1,1)-DLog reductions plus one over the field size, when scalar multiplication by
`g₁` is surjective and the pairing of the generators is nonzero. Other slots may be signed any
number of times. -/
theorem unforgeableAdvantage_le_of_algebraic {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [Fintype F] [SampleableType F] [DecidableEq F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (hg₁ : Function.Surjective (· • g₁ : F → G₁)) (he : e g₁ g₂ ≠ 0) :
    Proximity.unforgeableAdvantage (ProbCompRuntime.rom (Index Slot dimension →ₒ G₁))
      A.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment g₁ g₂ (goodReduction A)}[b = true] +
      Pr{let b ← DLog11.experiment g₁ g₂ (badReduction A)}[b = true] +
      1 / Fintype.card F := by
  have hbij : Function.Bijective (· • g₁ : F → G₁) :=
    ⟨smul_left_injective F fun h0 => he (by simp [h0]), hg₁⟩
  obtain ⟨S, hS⟩ := AGM.exists_base_cover A
  rw [AGM.unforgeableAdvantage_eq_table A hbij S hS]
  have h := prEvent_mono_of_support (tableRun A S)
    (fun w => w.2.2.1.value.data ∉ weightedSignedMessages w.2.2.2 ∧
      admissible w.2.2.1.value.data (weightedSignedMessages w.2.2.2) ∧
      e (AGM.forgery w.2.2.1).2 g₂ =
        e (Weighted.value (extendTable S 0 w.2.1) (terms w.2.2.1.value.data) • g₁) (w.1 • g₂))
    (fun w => w.2.2.1.value.data ∉ weightedSignedMessages w.2.2.2 ∧
      e (AGM.forgery w.2.2.1).2 g₂ =
        e (Weighted.value (extendTable S 0 w.2.1) (terms w.2.2.1.value.data) • g₁) (w.1 • g₂) ∧
      ¬ AGM.FreshAffineCollision w.2.2.1 w.2.2.2)
    (fun w _ h => ⟨h.1, h.2.2, AGM.not_freshAffineCollision_of_admissible w.2.2.1 w.2.2.2 h.2.1⟩)
  simp only [tableRun, prEvent_norm] at h
  exact h.trans (prEvent_fresh_verify_le A he S hS)

/-- The plain EUF-CMA game, where a slot may be signed many times: the bound adds the probability
of a fresh affine collision, a forgery that is the represented affine combination of signed
messages on its slot. An adversary can make that term one, for instance with two signatures on
one slot. -/
theorem signatureAlg_unforgeableAdvantage_le_add_affineCollision
    {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [Fintype F] [SampleableType F] [DecidableEq F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (hg₁ : Function.Surjective (· • g₁ : F → G₁)) (he : e g₁ g₂ ≠ 0) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (Index Slot dimension →ₒ G₁))
      A.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment g₁ g₂ (goodReduction A)}[b = true] +
      Pr{let b ← DLog11.experiment g₁ g₂ (badReduction A)}[b = true] +
      1 / Fintype.card F + Pr{let b ← affineCollisionExperiment A}[b = true] := by
  have hbij : Function.Bijective (· • g₁ : F → G₁) :=
    ⟨smul_left_injective F fun h0 => he (by simp [h0]), hg₁⟩
  classical
  obtain ⟨S, hS⟩ := AGM.exists_base_cover A
  rw [AGM.signatureAlg_unforgeableAdvantage_eq_table A hbij S hS, affineCollisionExperiment,
    AGM.eventExperiment_eq_table _ A hbij S hS]
  have h₁ := prEvent_mono_of_support (tableRun A S)
    (fun w => w.2.2.1.value.data ∉ weightedSignedMessages w.2.2.2 ∧
      e (AGM.forgery w.2.2.1).2 g₂ =
        e (Weighted.value (extendTable S 0 w.2.1) (terms w.2.2.1.value.data) • g₁) (w.1 • g₂))
    (fun w => (w.2.2.1.value.data ∉ weightedSignedMessages w.2.2.2 ∧
      e (AGM.forgery w.2.2.1).2 g₂ =
        e (Weighted.value (extendTable S 0 w.2.1) (terms w.2.2.1.value.data) • g₁) (w.1 • g₂) ∧
      ¬ AGM.FreshAffineCollision w.2.2.1 w.2.2.2) ∨ AGM.FreshAffineCollision w.2.2.1 w.2.2.2)
    (fun w _ h => by
      by_cases hc : AGM.FreshAffineCollision w.2.2.1 w.2.2.2
      · exact Or.inr hc
      · exact Or.inl ⟨h.1, h.2, hc⟩)
  have h₂ := prEvent_or_le (tableRun A S)
    (fun w => w.2.2.1.value.data ∉ weightedSignedMessages w.2.2.2 ∧
      e (AGM.forgery w.2.2.1).2 g₂ =
        e (Weighted.value (extendTable S 0 w.2.1) (terms w.2.2.1.value.data) • g₁) (w.1 • g₂) ∧
      ¬ AGM.FreshAffineCollision w.2.2.1 w.2.2.2)
    (fun w => AGM.FreshAffineCollision w.2.2.1 w.2.2.2)
  simp only [tableRun, prEvent_norm] at h₁ h₂
  exact h₁.trans (h₂.trans (add_le_add (prEvent_fresh_verify_le A he S hS) le_rfl))

/-- The same bound with the collision term restricted to runs within explicit hash and signing
budgets; under `A.QueryBound qh qs` the restriction does not change the term
(`affineCollisionProbability_eq`). -/
theorem signatureAlg_unforgeableAdvantage_le_add_affineCollision_of_queryBound
    {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [Fintype F] [SampleableType F] [DecidableEq F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂) (qh qs : ℕ)
    (hqueries : A.QueryBound qh qs)
    (hg₁ : Function.Surjective (· • g₁ : F → G₁)) (he : e g₁ g₂ ≠ 0) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (Index Slot dimension →ₒ G₁))
      A.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment g₁ g₂ (goodReduction A)}[b = true] +
      Pr{let b ← DLog11.experiment g₁ g₂ (badReduction A)}[b = true] +
      1 / Fintype.card F + affineCollisionProbability A qh qs := by
  rw [affineCollisionProbability_eq A qh qs hqueries
    ⟨smul_left_injective F fun h0 => he (by simp [h0]), hg₁⟩]
  exact signatureAlg_unforgeableAdvantage_le_add_affineCollision A hg₁ he

/-- The source's form: the plain EUF-CMA bound with the probability of a fresh collision of
vectors, which contains the affine collision. -/
theorem signatureAlg_unforgeableAdvantage_le_add_freshCollision
    {F Slot G₁ G₂ Gₜ : Type} {dimension : ℕ}
    [Field F] [Fintype F] [SampleableType F] [DecidableEq F] [DecidableEq Slot]
    [AddCommGroup G₁] [Module F G₁] [SampleableType G₁]
    [AddCommGroup G₂] [Module F G₂] [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}
    (A : AlgebraicAdversary F Slot G₁ G₂ dimension e g₁ g₂)
    (hg₁ : Function.Surjective (· • g₁ : F → G₁)) (he : e g₁ g₂ ≠ 0) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom (Index Slot dimension →ₒ G₁))
      A.toUnforgeableAdversary ≤
      Pr{let b ← DLog11.experiment g₁ g₂ (goodReduction A)}[b = true] +
      Pr{let b ← DLog11.experiment g₁ g₂ (badReduction A)}[b = true] +
      1 / Fintype.card F + Pr{let b ← freshCollisionExperiment A}[b = true] := by
  refine (signatureAlg_unforgeableAdvantage_le_add_affineCollision A hg₁ he).trans
    (add_le_add le_rfl ?_)
  have hbij : Function.Bijective (· • g₁ : F → G₁) :=
    ⟨smul_left_injective F fun h0 => he (by simp [h0]), hg₁⟩
  obtain ⟨S, hS⟩ := AGM.exists_base_cover A
  rw [affineCollisionExperiment, freshCollisionExperiment,
    AGM.eventExperiment_eq_table _ A hbij S hS, AGM.eventExperiment_eq_table _ A hbij S hS]
  have h := prEvent_mono_of_support (tableRun A S)
    (fun w => AGM.FreshAffineCollision w.2.2.1 w.2.2.2)
    (fun w => AGM.FreshCollision w.2.2.1 w.2.2.2)
    (fun _ _ h => AGM.FreshAffineCollision.freshCollision h)
  simp only [tableRun, prEvent_norm] at h
  exact h

end Proximity
