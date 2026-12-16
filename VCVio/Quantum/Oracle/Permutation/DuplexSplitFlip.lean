/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Permutation.DuplexSplitDatabase

/-!
# Lemma D, Claim 3: the prefix-level step and the flip statement

Add one entry `x ↦ u` to a database `D` of the duplex over one random function (§7.8 of Aria
Naraghi's *Post-quantum soundness of leanVM*, `https://github.com/aryaethn/leanvm-pq-soundness`).
This module proves which prefixes become valid, and assembles the flip statement that the
counting lemmas of `DuplexSplitDatabase.lean` feed.

* `Quantum.DuplexGrindingProtocol.Pfx.cases_update`: a `D[x ↦ u]`-valid prefix with a recorded
  ending input is already `D`-valid with a recorded end, or it passes through `x` and the orbit of
  `cap u` meets a recorded input's capacity (`mem_prior_imp_badOutputs`), or it ends at `x` and is
  `D`-valid.
* `Quantum.DuplexGrindingProtocol.EscapeAt`: the escape predicate of §7.8 (the prefix ends at a
  group's start block, the context is doomed, the start's output passes grinding and the squeeze
  vector `chainVec` escapes). `escapeAt_coherent`: it is coherent in the database.
* `Quantum.DuplexGrindingProtocol.flip_imp`, `flip_imp_escapeAt`: if `D` is not tangled and has no
  escaping prefix, but `D[x ↦ u]` has one of the two, then `cap u` is cyclic within `L` steps, or
  `u` is in `badOutputs … (newTargets …)`, or `Esc` holds for the unique `D`-valid prefix ending
  at `x`.
* `Quantum.DuplexGrindingProtocol.replayRoundsAux_succ_eq_chainVec`: the bridge to the replay.
  Group `j`'s challenge is `extractChallenge j (chainVec split f u (chainLen j))` with
  `u = f (grpStartInput …)`, and its grinding check is `grindOk j _ (split u)`.
  `escapeAt_iff_replay` states `EscapeAt` in terms of the replay, and `escapeAt_iff_mem_escapeSet`
  says that it is membership of `chainVec` in `escapeSet`, the event that `IsRBREscapeBounded`
  bounds.

## References

* Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8.
-/

public section

open scoped ENNReal

namespace Quantum

namespace DuplexGrindingProtocol

variable {S Rate Cap Stmt : Type} {k absorbMax : ℕ}
  [Fintype S] [DecidableEq S] [AddCommGroup S]
  [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
  {P : DuplexGrindingProtocol S Rate Cap Stmt k absorbMax}

/-! ## Claim 3: the prefix-level step

Add one entry `x ↦ u` to a database `D`. A `D[x ↦ u]`-valid prefix whose ending input is recorded
and that is not an (old) `D`-valid prefix either passes through `x` and then reaches a recorded
input (so the orbit of `cap u` meets a link target), or it ends at `x` and is `D`-valid. -/

section Flip

variable {f : S → S} {D : S → Option S}

theorem databaseLE_update {x : S} (hx : x ∉ P.dom D) (hxnz : (P.split x).1 ≠ 0) (u : S) :
    DatabaseLE D (Function.update D x (some u)) := by
  intro x' y h
  by_cases hxx : x' = x
  · subst hxx
    exact absurd (P.mem_dom.mpr ⟨hxnz, y, h⟩) hx
  · rwa [Function.update_of_ne hxx]

theorem good_of_good_update {x : S} (hxnz : (P.split x).1 ≠ 0) (u : S) {y : S} (hy : y ≠ x)
    (h : Pfx.Good (P := P) (Function.update D x (some u)) y) : Pfx.Good (P := P) D y := by
  rcases h with h | h
  · exact Or.inl h
  · rcases (P.mem_dom_update hxnz u).mp h with h | h
    · exact absurd h hy
    · exact Or.inr h

/-- A `D[x ↦ u]`-valid prefix that is not `D`-valid passes through `x` before its end. -/
theorem Pfx.mem_prior_of_not_valid {x : S} (hx : x ∉ P.dom D) (hxnz : (P.split x).1 ≠ 0) (u : S)
    {p : P.Pfx} (hv : p.Valid f (Function.update D x (some u))) (hnv : ¬ p.Valid f D) :
    x ∈ p.priorInputs (P.readOut f (Function.update D x (some u))) := by
  by_contra hxp
  exact hnv (Pfx.valid_of_good (P.databaseLE_update hx hxnz u) hv fun y hy ↦
    good_of_good_update hxnz u (fun hyx ↦ hxp (hyx ▸ hy)) (hv.good_prior y hy)).1

/-- **Claim 3, prefix level, passing through `x`.** If a `D[x ↦ u]`-valid prefix with a recorded
ending input passes through `x` before its end, then the orbit of `cap u` meets a link target
within `L` steps: the next nonzero-rate call after `x` has its capacity `F^a (cap u)`, `a ≤ L`, and
is recorded (it is the end of the prefix, or a call that validity requires to be recorded). -/
theorem mem_prior_imp_badOutputs {L : ℕ} (hL : ∀ i : Fin k, P.chainLen i - 1 + absorbMax ≤ L)
    {x : S} (hxnz : (P.split x).1 ≠ 0) (u : S) :
    ∀ (a b : ℕ) (p : P.Pfx), p.stage = a → p.len = b →
      p.Valid f (Function.update D x (some u)) →
      p.endInput (P.readOut f (Function.update D x (some u))) ∈
        P.dom (Function.update D x (some u)) →
      x ∈ p.priorInputs (P.readOut f (Function.update D x (some u))) →
      u ∈ badOutputs P.split f L (P.linkTargets D x) := by
  set D' := Function.update D x (some u) with hD'
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro p hpa hpb hv hend hxp
  have key : ∀ p' : P.Pfx, (p'.stage < p.stage ∨ (p'.stage = p.stage ∧ p'.len < p.len)) →
      p'.Valid f D' → p'.endInput (P.readOut f D') ∈ P.dom D' →
      x ∈ p'.priorInputs (P.readOut f D') → u ∈ badOutputs P.split f L (P.linkTargets D x) := by
    intro p' hlt hvp' hdp' hxp'
    rcases hlt with hlt | ⟨hs, hl⟩
    · exact iha p'.stage (hpa ▸ hlt) p'.len p' rfl rfl hvp' hdp' hxp'
    · exact ihb p'.len (hpb ▸ hl) p' (hs.trans hpa) rfl hvp' hdp' hxp'
  cases p with
  | seed s => simp [Pfx.priorInputs] at hxp
  | grp s mv j evs =>
    obtain ⟨p', a', hpr⟩ := P.exists_predRel (P.readOut f D') (s := s) (mv := mv) hv.1
    obtain ⟨hvp', hdp', hcap, ha'⟩ := hpr.facts hL hv
    obtain ⟨Z, hZ, hprior⟩ := hpr.priorInputs_eq
    rw [hprior] at hxp
    simp only [List.mem_append, List.mem_cons] at hxp
    rcases hxp with hxp | hxp | hxp
    · exact key p' hpr.lt hvp' hdp' hxp
    · rw [← hxp, hD', P.outCap_update_self] at hcap
      refine (mem_badOutputs _ _ _ _ _).mpr ⟨a', ha', ?_⟩
      rw [← hcap]
      refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
      rw [Finset.mem_insert]
      rcases (P.mem_dom_update hxnz u).mp hend with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact absurd (hZ x hxp) (by simpa [zeroRate] using hxnz)

/-- **Claim 3, prefix level.** Let `D'` be `D` with the entry `x ↦ u` added, where `x` is a new
input of nonzero rate. A `D'`-valid prefix `p` whose ending input is recorded in `D'` satisfies one
of the following:
* it was already counted for `D`: it is `D`-valid, with the same ending input, and that input is
  recorded in `D` (so `p` is an escaping candidate of `D` already);
* **(a)** `x` is one of the calls before its end, and the orbit of `cap u` meets, within `L` steps,
  the capacity of a recorded input (`u ∈ badOutputs … (linkTargets D x)`): the new entry is
  linked to a recorded one;
* **(b)** `x` is its ending input, and `p`, whose part before `x` is all of its calls before the
  end, is `D`-valid (`D`-validity does not look at the end).

A `D'`-valid prefix that is not `D`-valid falls under (a) (`Pfx.mem_prior_of_not_valid`). -/
theorem Pfx.cases_update {L : ℕ} (hL : ∀ i : Fin k, P.chainLen i - 1 + absorbMax ≤ L) {x : S}
    (hx : x ∉ P.dom D) (hxnz : (P.split x).1 ≠ 0) (u : S) {p : P.Pfx}
    (hv : p.Valid f (Function.update D x (some u)))
    (hend : p.endInput (P.readOut f (Function.update D x (some u))) ∈
      P.dom (Function.update D x (some u))) :
    (p.Valid f D ∧ p.endInput (P.readOut f D) =
        p.endInput (P.readOut f (Function.update D x (some u))) ∧
      p.endInput (P.readOut f (Function.update D x (some u))) ∈ P.dom D) ∨
    (x ∈ p.priorInputs (P.readOut f (Function.update D x (some u))) ∧
      u ∈ badOutputs P.split f L (P.linkTargets D x)) ∨
    (p.Valid f D ∧ p.endInput (P.readOut f D) = x) := by
  by_cases hxp : x ∈ p.priorInputs (P.readOut f (Function.update D x (some u)))
  · exact Or.inr (Or.inl ⟨hxp,
      P.mem_prior_imp_badOutputs hL hxnz u _ _ p rfl rfl hv hend hxp⟩)
  · obtain ⟨hvD, hendD⟩ := Pfx.valid_of_good (P.databaseLE_update hx hxnz u) hv fun y hy ↦
      good_of_good_update hxnz u (fun hyx ↦ hxp (hyx ▸ hy)) (hv.good_prior y hy)
    rcases (P.mem_dom_update hxnz u).mp hend with h | h
    · exact Or.inr (Or.inr ⟨hvD, hendD.trans h⟩)
    · exact Or.inl ⟨hvD, hendD, h⟩

/-! ### The escape predicate of §7.8, and the flip statement -/

/-- **The prefix ends at a group's start block.** Along the reading `π`, the blocks of the prefix
are all the blocks of its group, so its ending input is the input of the group's first squeeze
link, `grpStartInput` (`endInput_eq_grpStartInput`). -/
@[expose]
def Pfx.IsGroupStart (π : S → S) : P.Pfx → Prop
  | Pfx.seed _ => False
  | Pfx.grp s mv j evs => evsBlocks evs = P.grpBlocks π s mv j

theorem Pfx.endInput_eq_grpStartInput {π : S → S} {s : Stmt}
    {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} {j : Fin k} {evs : List (ℕ × Rate)}
    (h : (Pfx.grp s mv j evs : P.Pfx).IsGroupStart π) :
    (Pfx.grp s mv j evs : P.Pfx).endInput π = P.grpStartInput π s mv j := by
  rw [endInput_grp]
  have h' : evsBlocks evs = P.grpBlocks π s mv j := h
  rw [h']
  rfl

/-- **Escape at a group start** (the predicate `Esc` of §7.8). `EscapeAt f D p u` says that the
prefix `p` ends at a group's start block (`IsGroupStart`), that the group's context, replayed along
`D` and `f`, is doomed, and that if the start's output is `u`, then the group's first output
`split u` passes the grinding check and the challenge extracted from the squeeze vector
`chainVec split f u (chainLen j)` (Lemma A) leaves the doomed set. The set of such `u` is the
set `B` of §7.8, whose density under a random `h` is `β_h(B)`. -/
@[expose]
def EscapeAt (f : S → S) (D : S → Option S) : P.Pfx → S → Prop
  | Pfx.seed _, _ => False
  | Pfx.grp s mv j evs, u =>
    evsBlocks evs = P.grpBlocks (P.readOut f D) s mv j ∧
    P.doomed j.castSucc (P.replayRoundsAux (P.readOut f D) s mv j.val j.isLt.le).1 ∧
    P.grindOk j (mv j).2 (P.split u) = true ∧
    ¬ P.doomed j.succ (P.extend j (P.replayRoundsAux (P.readOut f D) s mv j.val j.isLt.le).1
      (mv j).1 (P.extractChallenge j (chainVec P.split f u (P.chainLen j))))

theorem EscapeAt.isGroupStart {f : S → S} {D : S → Option S} {p : P.Pfx} {u : S}
    (h : P.EscapeAt f D p u) : p.IsGroupStart (P.readOut f D) := by
  cases p with
  | seed s => exact h.elim
  | grp s mv j evs => exact h.1

/-- `EscapeAt` is coherent: a valid prefix reads the replay of `D` identically in every
extension of `D`. -/
theorem escapeAt_coherent (f : S → S) : P.EscCoherent f (fun D ↦ P.EscapeAt f D) := by
  intro D D' hD p hp u
  cases p with
  | seed s => exact Iff.rfl
  | grp s mv j evs =>
    obtain ⟨hrep, hbl, -⟩ := Pfx.congr_reading (P := P) (π := P.readOut f D)
      (π' := P.readOut f D') (Pfx.Good (P := P) D) (fun x hx ↦ P.readOut_eq_of_good f hD hx)
      (fun x hx ↦ Or.inl hx) s mv j evs hp.good_prior
    simp only [EscapeAt, hrep, hbl]

/-- **The flip statement** (Lemma D, Claim 3). Assume `(shape)`, the bound on `L`, and that `D` is
not tangled and has no escaping prefix (`D ∉ P⁽¹⁾`), and let `x ∉ dom D` have nonzero rate. If
adding `x ↦ u` puts the database into `P⁽¹⁾`, then one of the following holds:
* the orbit of `cap u` repeats within `L` steps (`CapCyclic`);
* `u ∈ badOutputs … (newTargets …)`: the orbit of `cap u` meets a tangle or link target;
* `Esc` holds for the `D`-valid prefix that ends at `x`, which is unique up to `Eqv`
  (`Pfx.eqv_of_endInput_eq`; this needs `¬ Tangled D`, `(shape)`). -/
theorem flip_imp {L : ℕ} {seedCaps : Finset Cap}
    (hL : ∀ i : Fin k, P.chainLen i - 1 + absorbMax ≤ L) (hshape : P.GroupShapeDetermined)
    (hseed : ∀ s, (P.seedBlock s).2 ∈ seedCaps)
    {Esc : (S → Option S) → P.Pfx → S → Prop} (hcoh : P.EscCoherent f Esc)
    (hnt : ¬ P.Tangled f D L) (hne : ¬ P.HasEscapingPrefix f D Esc)
    {x : S} (hx : x ∉ P.dom D) (hxnz : (P.split x).1 ≠ 0) (u : S)
    (h : P.Tangled f (Function.update D x (some u)) L ∨
      P.HasEscapingPrefix f (Function.update D x (some u)) Esc) :
    P.CapCyclic f L (P.split u).2 ∨
      u ∈ badOutputs P.split f L (P.newTargets f D x L seedCaps) ∨
      ∃ p : P.Pfx, p.Valid f D ∧ p.endInput (P.readOut f D) = x ∧ Esc D p u ∧
        ∀ q : P.Pfx, q.Valid f D → q.endInput (P.readOut f D) = x → q.Eqv p := by
  have hLE := P.databaseLE_update hx hxnz u
  rcases h with ht | ⟨p, hv, hend, hesc⟩
  · rcases P.tangled_update_imp hseed hnt hx hxnz u ht with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (badOutputs_mono _ _ _ Finset.subset_union_left h))
  · rcases Pfx.cases_update hL hx hxnz u hv hend with ⟨hvD, hendeq, hdomD⟩ | ⟨-, hbad⟩ |
        ⟨hvD, hxe⟩
    · exfalso
      refine hne ⟨p, hvD, by rw [hendeq]; exact hdomD, ?_⟩
      obtain ⟨-, y, hy⟩ := P.mem_dom.mp hdomD
      have hne' : p.endInput (P.readOut f (Function.update D x (some u))) ≠ x :=
        fun h ↦ hx (h ▸ hdomD)
      rw [hendeq]
      rw [Function.update_of_ne hne', hy] at hesc
      simpa [hy] using (hcoh D _ hLE p hvD _).mpr (by simpa [hendeq] using hesc)
    · exact Or.inr (Or.inl (badOutputs_mono _ _ _ Finset.subset_union_right hbad))
    · refine Or.inr (Or.inr ⟨p, hvD, hxe, ?_, fun q hq hqx ↦ ?_⟩)
      · have hend' := (Pfx.valid_mono hLE hvD).2
        rw [hend', hxe, Function.update_self] at hesc
        exact (hcoh D _ hLE p hvD u).mpr hesc
      · exact Pfx.eqv_of_endInput_eq hL hshape hnt hq hvD (hqx.trans hxe.symm)

/-- **The flip statement with the escape of §7.8**: `Esc` is `EscapeAt`, so the third case says
that the unique `D`-valid prefix ending at `x` is a group start whose context is doomed and whose
output `u` passes grinding and escapes. -/
theorem flip_imp_escapeAt {L : ℕ} {seedCaps : Finset Cap}
    (hL : ∀ i : Fin k, P.chainLen i - 1 + absorbMax ≤ L) (hshape : P.GroupShapeDetermined)
    (hseed : ∀ s, (P.seedBlock s).2 ∈ seedCaps)
    (hnt : ¬ P.Tangled f D L) (hne : ¬ P.HasEscapingPrefix f D fun D ↦ P.EscapeAt f D)
    {x : S} (hx : x ∉ P.dom D) (hxnz : (P.split x).1 ≠ 0) (u : S)
    (h : P.Tangled f (Function.update D x (some u)) L ∨
      P.HasEscapingPrefix f (Function.update D x (some u)) fun D ↦ P.EscapeAt f D) :
    P.CapCyclic f L (P.split u).2 ∨
      u ∈ badOutputs P.split f L (P.newTargets f D x L seedCaps) ∨
      ∃ p : P.Pfx, p.Valid f D ∧ p.endInput (P.readOut f D) = x ∧ P.EscapeAt f D p u ∧
        ∀ q : P.Pfx, q.Valid f D → q.endInput (P.readOut f D) = x → q.Eqv p :=
  P.flip_imp hL hshape hseed (P.escapeAt_coherent f) hnt hne hx hxnz u h

end Flip

/-! ### The bridge to the replay: `EscapeAt` is the event `IsRBREscapeBounded` bounds -/

section Bridge

theorem stepOfYs_ofFn (i : Fin k) (ctx : P.Context i.castSucc) (mn : P.Msg i × P.Nonce i)
    (v : Fin (P.chainLen i) → Rate × Cap) :
    P.stepOfYs i ctx mn (List.ofFn v) List.length_ofFn =
      (P.extend i ctx mn.1 (P.extractChallenge i v), (v ⟨P.chainLen i - 1, by
        have := P.chainLen_pos i; omega⟩).2, v ⟨0, P.chainLen_pos i⟩) := by
  simp [stepOfYs, List.getElem_ofFn]

/-- The input of group `i`'s first squeeze link in `groupStepFn`, written as `grpStartInput`. -/
theorem groupStepFn_eq_chainVec {π f : S → S} (hπ : ∀ x ∈ zeroRate P.split, π x = f x)
    (i : Fin k) (ctx : P.Context i.castSucc) (cap : Cap) (mn : P.Msg i × P.Nonce i) :
    let x₀ := P.split.symm ((P.absorbGroup i ctx mn.1 mn.2).2,
      duplexAbsorbBlocks P.split π (P.absorbGroup i ctx mn.1 mn.2).1 cap)
    (P.groupStepFn π i ctx cap mn).1 =
        P.extend i ctx mn.1 (P.extractChallenge i (chainVec P.split f (π x₀) (P.chainLen i))) ∧
      (P.groupStepFn π i ctx cap mn).2.2 = P.split (π x₀) := by
  intro x₀
  have h : P.groupStepFn π i ctx cap mn =
      P.stepOfYs i ctx mn (List.ofFn (chainVec P.split f (π x₀) (P.chainLen i)))
        List.length_ofFn :=
    P.stepOfYs_congr i ctx mn _ _ (duplexChain_eq_chainVec P.split hπ (P.chainLen_pos i) x₀)
  rw [h, stepOfYs_ofFn]
  refine ⟨rfl, ?_⟩
  simp [chainVec]

/-- **The bridge lemma.** Let `π` agree with `f` on zero-rate inputs, and let `u = π x`, where `x`
is the start input of group `j` (`grpStartInput`). In the replay of `(stmt, moves)` along `π`, the
context after group `j` extends the context before it by the challenge
`extractChallenge j (chainVec split f u (chainLen j))` (Lemma A), and the grinding conjunct added
by group `j` is `grindOk j (moves j).2 (split u)`. -/
theorem replayRoundsAux_succ_eq_chainVec {π f : S → S} (hπ : ∀ x ∈ zeroRate P.split, π x = f x)
    (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) (j : ℕ) (hj : j + 1 ≤ k) :
    let i : Fin k := ⟨j, hj⟩
    let u := π (P.grpStartInput π stmt moves i)
    (P.replayRoundsAux π stmt moves (j + 1) hj).1 =
        P.extend i (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).1 (moves i).1
          (P.extractChallenge i (chainVec P.split f u (P.chainLen i))) ∧
      (P.replayRoundsAux π stmt moves (j + 1) hj).2.2 =
        ((P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).2.2 &&
          P.grindOk i (moves i).2 (P.split u)) := by
  intro i u
  have hx : P.split.symm ((P.absorbGroup i (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).1
        (moves i).1 (moves i).2).2,
      duplexAbsorbBlocks P.split π (P.absorbGroup i
        (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).1 (moves i).1 (moves i).2).1
        (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).2.1) =
      P.grpStartInput π stmt moves i := by
    simp [grpStartInput, grpBlocks, grpCap, i]
  obtain ⟨h1, h2⟩ := P.groupStepFn_eq_chainVec hπ i
    (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).1
    (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).2.1 (moves i)
  simp only [hx] at h1 h2
  rw [replayRoundsAux_succ]
  exact ⟨h1, by rw [h2]⟩

open Classical in
/-- The escape set of one round: the squeeze vectors `ys` that pass the grinding check on `ys 0`
and leave the doomed set. `IsRBREscapeBounded ε*` says that, from a doomed `ctx`, this set has
density at most `ε*` among all vectors. -/
@[expose]
noncomputable def escapeSet (i : Fin k) (ctx : P.Context i.castSucc) (m : P.Msg i)
    (n : P.Nonce i) : Finset (Fin (P.chainLen i) → Rate × Cap) :=
  Finset.univ.filter fun ys : Fin (P.chainLen i) → Rate × Cap ↦
    P.grindOk i n (ys ⟨0, P.chainLen_pos i⟩) = true ∧
      ¬ P.doomed i.succ (P.extend i ctx m (P.extractChallenge i ys))

theorem mem_escapeSet {i : Fin k} {ctx : P.Context i.castSucc} {m : P.Msg i} {n : P.Nonce i}
    {ys : Fin (P.chainLen i) → Rate × Cap} :
    ys ∈ P.escapeSet i ctx m n ↔
      P.grindOk i n (ys ⟨0, P.chainLen_pos i⟩) = true ∧
        ¬ P.doomed i.succ (P.extend i ctx m (P.extractChallenge i ys)) := by
  simp [escapeSet]

/-- `IsRBREscapeBounded` is a density bound on `escapeSet`. -/
theorem IsRBREscapeBounded.density_escapeSet {ε : ℝ≥0∞} (h : P.IsRBREscapeBounded ε) (i : Fin k)
    {ctx : P.Context i.castSucc} (hd : P.doomed i.castSucc ctx) (m : P.Msg i) (n : P.Nonce i) :
    ((P.escapeSet i ctx m n).card : ℝ≥0∞) /
      Fintype.card (Fin (P.chainLen i) → Rate × Cap) ≤ ε :=
  h i ctx hd m n

/-- **`EscapeAt` is the event `IsRBREscapeBounded` bounds.** For a prefix at group `j`, the escape
of `u` says that the prefix ends at the group's start block, that the context before the group is
doomed, and that the squeeze vector `ys = chainVec split f u (chainLen j)` lies in the escape set
of that context: `ys 0 = split u` passes grinding and the challenge extracted from `ys` leaves
the doomed set. -/
theorem escapeAt_iff_mem_escapeSet {f : S → S} {D : S → Option S} {s : Stmt}
    {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} {j : Fin k} {evs : List (ℕ × Rate)} {u : S} :
    P.EscapeAt f D (Pfx.grp s mv j evs) u ↔
      evsBlocks evs = P.grpBlocks (P.readOut f D) s mv j ∧
      P.doomed j.castSucc (P.replayRoundsAux (P.readOut f D) s mv j.val j.isLt.le).1 ∧
      chainVec P.split f u (P.chainLen j) ∈
        P.escapeSet j (P.replayRoundsAux (P.readOut f D) s mv j.val j.isLt.le).1
          (mv j).1 (mv j).2 := by
  rw [mem_escapeSet, chainVec_zero _ _ _ (P.chainLen_pos j)]
  simp only [EscapeAt]

/-- **The bridge to the replay.** For a prefix that ends at group `j`'s start block, along the
reading of `D`, with `u` the reading of the group's start input, `EscapeAt` is the statement about
the replay of the claim: the context before group `j` is doomed, group `j`'s grinding check
`grindOk j (moves j).2 (split u)` passes, and the context after group `j` is not doomed. The
context after group `j` is built from `chainVec split f u (chainLen j)`
(`replayRoundsAux_succ_eq_chainVec`). -/
theorem escapeAt_iff_replay {f : S → S} {D : S → Option S} {s : Stmt}
    {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} {j : Fin k} {evs : List (ℕ × Rate)}
    (hgs : (Pfx.grp s mv j evs : P.Pfx).IsGroupStart (P.readOut f D)) :
    P.EscapeAt f D (Pfx.grp s mv j evs)
        (P.readOut f D (P.grpStartInput (P.readOut f D) s mv j)) ↔
      P.doomed j.castSucc (P.replayRoundsAux (P.readOut f D) s mv j.val j.isLt.le).1 ∧
      P.grindOk j (mv j).2 (P.split (P.readOut f D (P.grpStartInput (P.readOut f D) s mv j))) =
        true ∧
      ¬ P.doomed j.succ (P.replayRoundsAux (P.readOut f D) s mv (j.val + 1) j.isLt).1 := by
  have hπ : ∀ x ∈ zeroRate P.split, P.readOut f D x = f x := fun x hx ↦ P.readOut_zeroRate f D hx
  have h := (P.replayRoundsAux_succ_eq_chainVec hπ s mv j.val j.isLt).1
  have hgs' : evsBlocks evs = P.grpBlocks (P.readOut f D) s mv j := hgs
  simp only [EscapeAt, hgs', true_and]
  rw [h]

end Bridge

end DuplexGrindingProtocol

end Quantum
