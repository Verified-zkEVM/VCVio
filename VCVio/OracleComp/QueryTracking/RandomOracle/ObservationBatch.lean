/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.ObservationBind

/-!
# Bounded adaptive programs characterize agreement on small restrictions

The program `readRestriction s` asks for every key in `s` and returns the restriction of the table
to `s`. It reads `s.card` distinct keys, so adaptive programs with a budget of `q` distinct keys
test every restriction of size `q`. Agreement on these restrictions is therefore equivalent to equal
joint laws for all such programs (`agreeOnRestrictions_iff_loggedRun`), and equal acceptance
probabilities for the Boolean ones are already enough (`agreeOnRestrictions_of_bool`).
-/

public section

open OracleSpec

namespace OracleComp

variable {D : Type} {R : D → Type} [DecidableEq D]

/-- Ask for the keys of a list in order, and return the answers as a function on its members. -/
@[expose] def readList : (l : List D) → OracleComp (unifSpec + ofFn R) ((i : D) → i ∈ l → R i)
  | [] => pure nofun
  | i :: l => liftM ((unifSpec + ofFn R).query (.inr i)) >>= fun y =>
      (fun f j hj => if h : j = i then h ▸ y else f j ((List.mem_cons.1 hj).resolve_left h)) <$>
        readList l

/-- Against the table `g`, `readList l` returns the entries of `g` on `l` and logs each request. -/
theorem fst_map_fixedTableLoggedRun_readList (l : List D) (g : ∀ d, R d) :
    Prod.fst <$> fixedTableLoggedRun (readList l) g ∅ =
      pure (fun i _ => g i, l.map fun i => ⟨i, g i⟩) := by
  rw [fst_map_fixedTableLoggedRun, completeTable_empty]
  induction l with
  | nil =>
    have h : (nofun : (i : D) → i ∈ [] → R i) = fun i _ => g i := by
      funext i hi
      cases hi
    simp [readList, ← h]
  | cons i l ih =>
    rw [readList, simulateQ_bind, WriterT.run_bind', simulateQ_spec_query]
    have h : (fun j _ => if h : j = i then h ▸ g i else g j : (j : D) → j ∈ i :: l → R j) =
        fun j _ => g j := by
      funext j _
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    simp only [simulateQ_map, WriterT.run_map', ih]
    simp [QueryImpl.passthrough_add, ← h]
    rfl

/-- Ask for every key in `s`, and return the restriction of the table to `s`. -/
@[expose] noncomputable def readRestriction (s : Finset D) :
    OracleComp (unifSpec + ofFn R) ((i : s) → R i) :=
  (fun f i => f i.val (Finset.mem_toList.2 i.property)) <$> readList s.toList

/-- `readRestriction s` reads at most `s.card` distinct keys. -/
theorem readsAtMost_readRestriction (s : Finset D) :
    ReadsAtMost s.card (readRestriction (R := R) s) := by
  refine ReadsAtMost.map (readsAtMost_iff_log.2 fun g z hz => ?_) _
  have h := fst_map_fixedTableLoggedRun_readList s.toList g
  rw [fst_map_fixedTableLoggedRun, completeTable_empty] at h
  rw [h, mem_support_pure_iff] at hz
  simp [hz, freshKeysOfLog, Function.comp_def]

/-- `readRestriction s` returns the restriction of the table to `s`. -/
theorem fst_fst_map_fixedTableLoggedRun_readRestriction (s : Finset D) (g : ∀ d, R d) :
    (fun z => z.1.1) <$> fixedTableLoggedRun (readRestriction s) g ∅ = pure (s.restrict g) := by
  have h := congrArg (fun m : ProbComp _ =>
    (fun z i => z.1 i.val (Finset.mem_toList.2 i.property) : _ → (i : s) → R i) <$> m)
    (fst_map_fixedTableLoggedRun_readList s.toList g)
  simp only [Functor.map_map, map_pure] at h
  rw [readRestriction, fixedTableLoggedRun_map, Functor.map_map]
  exact h

/-- If every Boolean program that reads at most `q` distinct keys accepts with the same probability
under both tables, then the tables agree on restrictions of size `q`. -/
theorem agreeOnRestrictions_of_bool {q : ℕ} (μ ν : ProbComp ((d : D) → R d))
    (h : ∀ p : OracleComp (unifSpec + ofFn R) Bool, ReadsAtMost q p →
      Pr{let z ← (μ >>= fun f => fixedTableLoggedRun p f ∅)}[z.1.1 = true] =
        Pr{let z ← (ν >>= fun f => fixedTableLoggedRun p f ∅)}[z.1.1 = true]) :
    AgreeOnRestrictions q μ ν := by
  classical
  refine fun s hs => evalDistEq_of_forall_prEvent_eq_output fun x => ?_
  have test (ρ : ProbComp ((d : D) → R d)) :
      Pr{let z ← (ρ >>= fun f =>
        fixedTableLoggedRun ((decide <| · = x) <$> readRestriction s) f ∅)}[z.1.1 = true] =
      Pr{let y ← (s.restrict <$> ρ)}[y = x] := by
    have he : s.restrict <$> ρ = (fun z => z.1.1) <$>
        (ρ >>= fun f => fixedTableLoggedRun (readRestriction s) f ∅) := by
      simp only [map_bind, fst_fst_map_fixedTableLoggedRun_readRestriction, bind_pure_comp]
    simp only [he, fixedTableLoggedRun_map, ← map_bind, prEvent_map, decide_eq_true_eq]
  rw [← test, ← test]
  exact h _ (((readsAtMost_readRestriction s).mono hs).map _)

/-- Two tables agree on restrictions of size `q` exactly when every adaptive program that reads at
most `q` distinct keys has the same joint law of output, ordered log and final cache under both. -/
theorem agreeOnRestrictions_iff_loggedRun {q : ℕ} (μ ν : ProbComp ((d : D) → R d)) :
    AgreeOnRestrictions q μ ν ↔
      ∀ {α : Type} (p : OracleComp (unifSpec + ofFn R) α), ReadsAtMost q p →
        (μ >>= fun f => fixedTableLoggedRun p f ∅) =ᵈ
          (ν >>= fun f => fixedTableLoggedRun p f ∅) :=
  ⟨fun h _ _ hp => h.loggedRun hp, fun h =>
    agreeOnRestrictions_of_bool _ _ fun p hp => (h p hp).prEvent_eq fun z => z.1.1 = true⟩

end OracleComp
