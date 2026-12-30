/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.GenericUber
public import VCVio.CryptoFoundations.GroupModel.DecisionalPairing
import Mathlib.Data.List.GetD

/-! # Generic decisional uber bounds

At Type 3, adjoining a target outside the initial accessible span forces that entry's coefficient
to vanish in every relation, so any two such targets give the same relation kernel. A fresh
polynomial variable supplies the random challenge. T7 then bounds distinguishing advantage by the
two sorted collision sums.
-/

public section

open OracleComp OracleSpec MeasureTheory MvPolynomial
open scoped ENNReal

namespace GroupModel

variable {F ι : Type}

private theorem evRepr_append_singleton [Field F] (Q : List (MvPolynomial ι F))
    (f : MvPolynomial ι F) (r : Coeffs F) :
    evRepr (Q ++ [f]) r = evRepr Q r + r Q.length • f := by
  rw [evRepr_apply, evRepr_apply, List.length_append, List.length_singleton,
    Finset.sum_range_succ]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hi)]
  · simp

private theorem evReprT_append_singleton [Field F] (P R Q : List (MvPolynomial ι F))
    (f : MvPolynomial ι F) (r : CoeffsT F) :
    evReprT (LinearMap.mul F _) P R (Q ++ [f]) r =
      evReprT (LinearMap.mul F _) P R Q r + r.1 Q.length • f := by
  simp only [evReprT_apply, evRepr_append_singleton]
  ac_rfl

private theorem evReprT_mem [Field F] (P R Q : List (MvPolynomial ι F)) (r : CoeffsT F) :
    evReprT (LinearMap.mul F _) P R Q r ∈ accessibleSpan pairingSig (uberTable P R Q) .gₜ := by
  let V := accessibleSpan pairingSig (uberTable P R Q)
  have hl := lookup_mem_submodule (V := V) fun s _ hp => mem_accessibleSpan _ _ s hp
  rw [evReprT_apply, evRepr_apply]
  exact (V .gₜ).add_mem ((V .gₜ).sum_mem fun i _ => (V .gₜ).smul_mem _ (hl .gₜ i))
    ((V .gₜ).sum_mem fun i _ => (V .gₜ).sum_mem fun j _ => (V .gₜ).smul_mem _
      ((accessibleSpan_spanClosed pairingSig _).2 () _ _ (hl .g₁ i) (hl .g₂ j)))

private theorem add_smul_eq_zero_iff [Field F] (V : Submodule F (MvPolynomial ι F))
    {p f : MvPolynomial ι F} (hp : p ∈ V) (hf : f ∉ V) (c : F) :
    p + c • f = 0 ↔ p = 0 ∧ c = 0 := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hc : c = 0 := by
    by_contra hc
    exact hf ((V.smul_mem_iff hc).mp (eq_neg_of_add_eq_zero_right h ▸ V.neg_mem hp))
  exact ⟨by simpa [hc] using h, hc⟩

/-- Appending either of two targets outside the initial accessible span gives the same
Type 3 relation kernel, without independence assumptions on the original lists. -/
theorem uberTables_sameKernel_of_not_mem [Field F] (P R Q : List (MvPolynomial ι F))
    (f g : MvPolynomial ι F)
    (hf : f ∉ accessibleSpan pairingSig (uberTable P R Q) .gₜ)
    (hg : g ∉ accessibleSpan pairingSig (uberTable P R Q) .gₜ) :
    SameKernel.pairing (uberTable P R (Q ++ [f])) (uberTable P R (Q ++ [g])) := by
  refine ⟨fun s => by cases s <;> simp [uberTable], ?_⟩
  intro s r
  cases s with
  | g₁ | g₂ => rfl
  | gₜ =>
    change CoeffsT F at r
    change evReprT _ P R (Q ++ [f]) r = 0 ↔ evReprT _ P R (Q ++ [g]) r = 0
    rw [evReprT_append_singleton, evReprT_append_singleton,
      add_smul_eq_zero_iff _ (evReprT_mem P R Q r) hf,
      add_smul_eq_zero_iff _ (evReprT_mem P R Q r) hg]

private theorem map_mem_accessibleSpan [CommSemiring F] {κ : Type}
    (φ : MvPolynomial ι F →ₐ[F] MvPolynomial κ F)
    (tbl : Tbl (fun _ : PSort => MvPolynomial ι F)) (s : PSort)
    {p : MvPolynomial ι F} (hp : p ∈ accessibleSpan pairingSig tbl s) :
    φ p ∈ accessibleSpan pairingSig (mapTbl (fun _ => φ) tbl) s := by
  let V := accessibleSpan pairingSig (mapTbl (fun _ => φ) tbl)
  refine accessibleSpan_le pairingSig tbl (fun s => (V s).comap φ.toLinearMap)
    ⟨fun o => o.elim, fun o p q hp hq => ?_⟩
    (fun t q hq => mem_accessibleSpan _ _ t (List.mem_map_of_mem hq)) s hp
  change φ (p * q) ∈ V .gₜ
  rw [map_mul]
  exact (accessibleSpan_spanClosed pairingSig _).2 () _ _ hp hq

private noncomputable def specialize [CommSemiring F] (c : MvPolynomial ι F) :
    MvPolynomial (Option ι) F →ₐ[F] MvPolynomial ι F := aeval (fun z => Option.elim z c X)

private theorem specialize_rename [CommSemiring F] (c p : MvPolynomial ι F) :
    specialize c (rename some p) = p := by
  simp [specialize, aeval_def, eval₂_rename, Function.comp_def]

/-- Renaming the original variables preserves target non-membership in the Type 3 span. -/
theorem rename_not_mem_accessibleSpan [Field F] (P R Q : List (MvPolynomial ι F))
    (f : MvPolynomial ι F) (hf : f ∉ accessibleSpan pairingSig (uberTable P R Q) .gₜ) :
    rename some f ∉ accessibleSpan pairingSig
      (uberTable (P.map (rename some)) (R.map (rename some)) (Q.map (rename some))) .gₜ := by
  intro h
  have hm := map_mem_accessibleSpan (specialize (0 : MvPolynomial ι F)) _ .gₜ h
  have ht : mapTbl (fun _ => specialize (0 : MvPolynomial ι F))
      (uberTable (P.map (rename some)) (R.map (rename some)) (Q.map (rename some))) =
      uberTable P R Q := by
    funext s
    cases s <;> simp [mapTbl, uberTable, List.map_map, specialize_rename, Function.comp_def]
  rw [ht, specialize_rename] at hm
  exact hf hm

/-- The fresh variable is outside the Type 3 target accessible span generated by the old
variables. -/
theorem fresh_not_mem_accessibleSpan [Field F] (P R Q : List (MvPolynomial ι F)) :
    X none ∉ accessibleSpan pairingSig
      (uberTable (P.map (rename some)) (R.map (rename some)) (Q.map (rename some))) .gₜ := by
  let V := (AlgHom.equalizer (specialize (0 : MvPolynomial ι F))
    (specialize (1 : MvPolynomial ι F))).toSubmodule
  have hV : pairingSig.SpanClosed (fun _ => V) :=
    ⟨fun o => o.elim, fun _ _ _ hp hq => mul_mem (S := Subalgebra F _) hp hq⟩
  have ht : ∀ s p, p ∈ uberTable (P.map (rename some)) (R.map (rename some))
      (Q.map (rename some)) s → p ∈ V := by
    intro s p hp
    cases s <;> obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp <;>
      simp [V, specialize_rename]
  intro h
  have hh := accessibleSpan_le _ _ (fun _ => V) hV ht .gₜ h
  simp [V, specialize] at hh

/-- Real and fresh-variable uber challenge tables have equal relation kernels whenever
the target lies outside the accessible span of the original Type 3 tables. -/
theorem uberTables_sameKernel [Field F] (P R Q : List (MvPolynomial ι F))
    (f : MvPolynomial ι F) (hf : f ∉ accessibleSpan pairingSig (uberTable P R Q) .gₜ) :
    SameKernel.pairing
      (uberTable (P.map (rename some)) (R.map (rename some))
        (Q.map (rename some) ++ [rename some f]))
      (uberTable (P.map (rename some)) (R.map (rename some))
        (Q.map (rename some) ++ [X none])) :=
  uberTables_sameKernel_of_not_mem _ _ _ _ _
    (rename_not_mem_accessibleSpan P R Q f hf) (fresh_not_mem_accessibleSpan P R Q)

private theorem uberTable_degreeLE_rename_append [Field F]
    (P R Q : List (MvPolynomial ι F)) {D : PSort → ℕ}
    (hd : DegreeLE D (uberTable P R Q)) (t : MvPolynomial (Option ι) F)
    (ht : t.totalDegree ≤ D .gₜ) :
    DegreeLE D (uberTable (P.map (rename some)) (R.map (rename some))
      (Q.map (rename some) ++ [t])) := by
  have h s : ∀ q ∈ uberTable P R Q s, (rename some q).totalDegree ≤ D s :=
    fun q hq => (totalDegree_rename_le _ _).trans (hd s q hq)
  rintro (_ | _ | _)
  · exact List.forall_mem_map.mpr (h .g₁)
  · exact List.forall_mem_map.mpr (h .g₂)
  · exact List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr (h .gₜ), by simpa using ht⟩

end GroupModel

namespace Uber

open GroupModel

variable {F G₁ G₂ Gₜ : Type}

private theorem uniform_option [SampleableType F] {v : ℕ} :
    (do let x ← $ᵗ (Fin v → F); let y ← $ᵗ F
        pure (fun z => Option.elim z y x)) =ᵈ ($ᵗ (Option (Fin v) → F) : ProbComp _) := by
  refine SampleableType.evalDistEq_uniformSample_pair_of_bijective ⟨fun a b h => ?_, fun z => ?_⟩
  · exact Prod.ext (funext fun i => congrFun h (some i)) (congrFun h none)
  · exact ⟨(fun i => z (some i), z none), by funext i; cases i <;> rfl⟩

private theorem runGen_uber_challenge [Field F] [DecidableEq F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq Gₜ]
    {v : ℕ} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (he : e g₁ g₂ ≠ 0)
    (P R Q : List (MvPolynomial (Fin v) F)) (t : MvPolynomial (Option (Fin v)) F)
    (A : OracleComp (genSpec F pairingSig) Bool) (x : Option (Fin v) → F) :
    DecisionalAdversary.ofGeneric e A
      (P.map (fun p => MvPolynomial.eval (x ∘ some) p • g₁))
      (R.map (fun p => MvPolynomial.eval (x ∘ some) p • g₂))
      (Q.map (fun p => MvPolynomial.eval (x ∘ some) p • e g₁ g₂))
      (MvPolynomial.eval x t • e g₁ g₂) =
    Prod.fst <$> runGen (symbolic F pairingSig (Option (Fin v)))
      (fun _ p => MvPolynomial.eval x p) A
      (uberTable (P.map (rename some)) (R.map (rename some))
        (Q.map (rename some) ++ [t])) := by
  have h {G : Type} [AddCommGroup G] [Module F G] (g : G) (L : List (MvPolynomial (Fin v) F)) :
      (L.map (rename some)).map (fun p => MvPolynomial.eval x p • g) =
        L.map (fun p => MvPolynomial.eval (x ∘ some) p • g) := by
    simp [eval_rename]
  have ht : mapTbl (fun s => (evalHom.pairing e g₁ g₂ x).toFun s)
      (uberTable (P.map (rename some)) (R.map (rename some))
        (Q.map (rename some) ++ [t])) =
      (fun | .g₁ => P.map (fun p => MvPolynomial.eval (x ∘ some) p • g₁)
           | .g₂ => R.map (fun p => MvPolynomial.eval (x ∘ some) p • g₂)
           | .gₜ => Q.map (fun p => MvPolynomial.eval (x ∘ some) p • e g₁ g₂) ++
               [MvPolynomial.eval x t • e g₁ g₂]) := by
    rw [mapTbl_uberTable_evalHom]
    funext s
    cases s with
    | g₁ => exact h g₁ P
    | g₂ => exact h g₂ R
    | gₜ => exact List.map_append.trans (congrArg (· ++ _) (h (G := Gₜ) _ Q))
  unfold DecisionalAdversary.ofGeneric
  erw [← ht]
  rw [runGen_pairing_mapTbl_evalHom e g₁ g₂ he]
  simp only [Functor.map_map, Prod.map, id_eq]

private theorem real_experiment_evalDistEq [Field F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq Gₜ]
    {v : ℕ} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (he : e g₁ g₂ ≠ 0)
    (P R Q : List (MvPolynomial (Fin v) F)) (f : MvPolynomial (Fin v) F)
    (A : OracleComp (genSpec F pairingSig) Bool) :
    realExperiment e g₁ g₂ P R Q f (DecisionalAdversary.ofGeneric e A) =ᵈ
      (do let x ← $ᵗ (Option (Fin v) → F)
          Prod.fst <$> runGen (symbolic F pairingSig (Option (Fin v)))
            (fun _ p => MvPolynomial.eval x p) A
            (uberTable (P.map (rename some)) (R.map (rename some))
              (Q.map (rename some) ++ [rename some f]))) := by
  simp only [← runGen_uber_challenge e g₁ g₂ he, eval_rename]
  refine .trans (EvalDistEq.bind_right _ fun x =>
    (OracleComp.EvalDistEq.bind_const ($ᵗ F) _).symm) ?_
  simpa only [bind_assoc, pure_bind, Function.comp_def, Option.elim_some] using
    (uniform_option (F := F) (v := v)).bind_left fun x => DecisionalAdversary.ofGeneric e A
      (P.map (fun p => MvPolynomial.eval (x ∘ some) p • g₁))
      (R.map (fun p => MvPolynomial.eval (x ∘ some) p • g₂))
      (Q.map (fun p => MvPolynomial.eval (x ∘ some) p • e g₁ g₂))
      (MvPolynomial.eval (x ∘ some) f • e g₁ g₂)

private theorem random_experiment_evalDistEq [Field F] [DecidableEq F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq Gₜ]
    {v : ℕ} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (he : e g₁ g₂ ≠ 0)
    (P R Q : List (MvPolynomial (Fin v) F)) (A : OracleComp (genSpec F pairingSig) Bool) :
    randomExperiment e g₁ g₂ P R Q (DecisionalAdversary.ofGeneric e A) =ᵈ
      (do let x ← $ᵗ (Option (Fin v) → F)
          Prod.fst <$> runGen (symbolic F pairingSig (Option (Fin v)))
            (fun _ p => MvPolynomial.eval x p) A
            (uberTable (P.map (rename some)) (R.map (rename some))
              (Q.map (rename some) ++ [X none]))) := by
  simpa only [randomExperiment, bind_assoc, pure_bind, Function.comp_def, Option.elim_some,
    Option.elim_none, ← runGen_uber_challenge e g₁ g₂ he, eval_X] using
    (uniform_option (F := F) (v := v)).bind_left fun x => DecisionalAdversary.ofGeneric e A
      (P.map (fun p => MvPolynomial.eval (x ∘ some) p • g₁))
      (R.map (fun p => MvPolynomial.eval (x ∘ some) p • g₂))
      (Q.map (fun p => MvPolynomial.eval (x ∘ some) p • e g₁ g₂)) (x none • e g₁ g₂)

/-- Generic decisional uber at Type 3, for a target outside the accessible span of the supplied
lists, generators whose pairing is nonzero, and free equality queries: the advantage is at most
the two sorted collision sums. The real profile bounds the target polynomial, and the random
profile bounds a fresh variable. Neither profile requires independence among the supplied lists. -/
theorem advantage_ofGeneric_le [Field F] [Fintype F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq Gₜ]
    {v : ℕ} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (he : e g₁ g₂ ≠ 0)
    (P R Q : List (MvPolynomial (Fin v) F)) (f : MvPolynomial (Fin v) F)
    (hf : f ∉ accessibleSpan pairingSig (uberTable P R Q) .gₜ)
    {D₀ D₁ n : PSort → ℕ} (hD₀ : pairingSig.DegreeClosed D₀)
    (hD₁ : pairingSig.DegreeClosed D₁)
    (hd₀ : DegreeLE D₀ (uberTable P R Q)) (hd₁ : DegreeLE D₁ (uberTable P R Q))
    (hdeg : f.totalDegree ≤ D₀ .gₜ) (hone : 1 ≤ D₁ .gₜ)
    (A : OracleComp (genSpec F pairingSig) Bool)
    (hn : ∀ s, IsQueryBoundP A (appendsTo s) (n s)) :
    advantage e g₁ g₂ P R Q f (DecisionalAdversary.ofGeneric e A) ≤
      ((((P.length + n .g₁ + 1).choose 2 * (D₀ .g₁ + D₁ .g₁) +
        (R.length + n .g₂ + 1).choose 2 * (D₀ .g₂ + D₁ .g₂) +
        (Q.length + n .gₜ + 2).choose 2 * (D₀ .gₜ + D₁ .gₜ) : ℕ) : ℝ≥0∞) /
          Fintype.card F) := by
  classical
  let : MeasurableSpace ((Option (Fin v) → F) × Bool) := ⊤
  have hb := measureETVDist_runGen_pairing_sameKernel_uniform_le hD₀ hD₁ A hn _ _
    (uberTable_degreeLE_rename_append P R Q hd₀ _ ((totalDegree_rename_le _ _).trans hdeg))
    (uberTable_degreeLE_rename_append P R Q hd₁ _ (by simpa using hone))
    (uberTables_sameKernel P R Q f hf)
  have hm := (measureETVDist_map_le _ _ Prod.snd Measurable.of_discrete).trans hb
  simp only [map_bind, bind_pure_comp, Functor.map_map] at hm
  rw [advantage, (real_experiment_evalDistEq e g₁ g₂ he P R Q f A).evalDist_eq,
    (random_experiment_evalDistEq e g₁ g₂ he P R Q A).evalDist_eq]
  refine ((measure_absDiff_apply_le_measureETVDist _ _
    (MeasurableSet.singleton true)).trans hm).trans_eq ?_
  rw [show (Finset.univ : Finset PSort) = {.g₁, .g₂, .gₜ} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [uberTable, List.length_map, List.length_append, List.length_singleton]
  rw [show Q.length + 1 + n .gₜ + 1 = Q.length + n .gₜ + 2 by omega]
  push_cast [div_eq_mul_inv]
  ring

/-- A total group-operation budget supplies each per-sort budget in `advantage_ofGeneric_le`,
under the same conditions on the target and the pairing. -/
theorem advantage_ofGeneric_le_of_total [Field F] [Fintype F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq G₁] [DecidableEq G₂] [DecidableEq Gₜ]
    {v : ℕ} (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (he : e g₁ g₂ ≠ 0)
    (P R Q : List (MvPolynomial (Fin v) F)) (f : MvPolynomial (Fin v) F)
    (hf : f ∉ accessibleSpan pairingSig (uberTable P R Q) .gₜ)
    {D₀ D₁ : PSort → ℕ} (hD₀ : pairingSig.DegreeClosed D₀) (hD₁ : pairingSig.DegreeClosed D₁)
    (hd₀ : DegreeLE D₀ (uberTable P R Q)) (hd₁ : DegreeLE D₁ (uberTable P R Q))
    (hdeg : f.totalDegree ≤ D₀ .gₜ) (hone : 1 ≤ D₁ .gₜ)
    (A : OracleComp (genSpec F pairingSig) Bool) (q : ℕ)
    (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    advantage e g₁ g₂ P R Q f (DecisionalAdversary.ofGeneric e A) ≤
      ((((P.length + q + 1).choose 2 * (D₀ .g₁ + D₁ .g₁) +
        (R.length + q + 1).choose 2 * (D₀ .g₂ + D₁ .g₂) +
        (Q.length + q + 2).choose 2 * (D₀ .gₜ + D₁ .gₜ) : ℕ) : ℝ≥0∞) /
          Fintype.card F) :=
  advantage_ofGeneric_le e g₁ g₂ he P R Q f hf hD₀ hD₁ hd₀ hd₁ hdeg hone A
    (n := fun _ => q) (fun s => hq.appendsTo s)

end Uber
