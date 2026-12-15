/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Permutation.DuplexSplit

/-!
# Lemma D: the database partition of a duplex over one random function

Prefixes of the duplex replay, tangled databases and Claims 1 to 3 of §7.8 (Lemma D) of Aria
Naraghi's *Post-quantum soundness of leanVM* (`https://github.com/aryaethn/leanvm-pq-soundness`,
draft v0.10), for the `DuplexGrindingProtocol` of `DuplexStateRestoration.lean`. The zero-rate half
of `f` is held fixed and a database `D : S → Option S` records the nonzero-rate half.

* `Quantum.DuplexGrindingProtocol.Pfx`: a prefix of the replay of a claim, ending at one
  nonzero-rate call (the seed, or a block of group `j` preceded by a prefix of the group's blocks).
* `Quantum.DuplexGrindingProtocol.Pfx.Valid`: a **D-valid prefix**; every nonzero-rate call before
  its end is recorded in `D`.
* `Quantum.DuplexGrindingProtocol.Tangled`: **T1, T2, T3** of §7.8.
* **Claim 1**: `Tangled.mono`, `Pfx.valid_mono`, `HasEscapingPrefix.mono`,
  `tangled_or_escaping_mono`.
* **Claim 2**: `Pfx.eqv_of_endInput_eq`: if `D` is not tangled, two `D`-valid prefixes with the same
  ending input are equal. It needs `GroupShapeDetermined`: without it the claim as stated in
  §7.8 is false (the last block of a group can also be read as an extra block of a longer group).
* **Claim 3 (counting)**: `card_badOutputs_newTargets_le` and `tangled_update_imp`. The prefix-level
  step and the flip statement are in `DuplexSplitFlip.lean`.
* `Pfx.congr_reading`, `Pfx.valid_of_good`: a valid prefix reads the database only at its prior
  inputs, so it stays valid when `D` shrinks to a database that still records them.
* `PredRel.priorInputs_eq`: the calls before the end of a prefix are those of its predecessor, its
  end, and zero-rate calls.

## References

* Aria Naraghi, *Post-quantum soundness of leanVM*, draft v0.10, §7.8.
* Chiesa, Di, Hu, and Zheng, ePrint 2025/2166, §6 and Corollary 5.8.
-/

public section

namespace Quantum

/-! ## Databases and the replay of a prefix -/

/-- `D'` extends `D`: every recorded entry of `D` is recorded, with the same value, in `D'`. -/
@[expose]
def DatabaseLE {S : Type} (D D' : S → Option S) : Prop :=
  ∀ x y, D x = some y → D' x = some y

theorem DatabaseLE.refl {S : Type} (D : S → Option S) : DatabaseLE D D :=
  fun _ _ h ↦ h

theorem DatabaseLE.trans {S : Type} {D D' D'' : S → Option S} (h : DatabaseLE D D')
    (h' : DatabaseLE D' D'') : DatabaseLE D D'' :=
  fun x y hx ↦ h' x y (h x y hx)

/-- A group's events: `z` zero-rate blocks, then a nonzero-rate block `r`. The block list of the
events is `evsBlocks`. -/
@[expose]
def evsBlocks {Rate : Type} [Zero Rate] (evs : List (ℕ × Rate)) : List Rate :=
  evs.flatMap fun e ↦ List.replicate e.1 0 ++ [e.2]

section Events

variable {Rate : Type} [Zero Rate]

@[simp]
theorem evsBlocks_nil : evsBlocks ([] : List (ℕ × Rate)) = [] :=
  rfl

theorem evsBlocks_concat (evs : List (ℕ × Rate)) (e : ℕ × Rate) :
    evsBlocks (evs ++ [e]) = evsBlocks evs ++ List.replicate e.1 0 ++ [e.2] := by
  simp [evsBlocks, List.flatMap_append]

theorem evsBlocks_append (evs evs' : List (ℕ × Rate)) :
    evsBlocks (evs ++ evs') = evsBlocks evs ++ evsBlocks evs' := by
  simp [evsBlocks, List.flatMap_append]

theorem evsBlocks_concat_dropLast (evs : List (ℕ × Rate)) (z : ℕ) (r : Rate) :
    (evsBlocks (evs ++ [(z, r)])).dropLast = evsBlocks evs ++ List.replicate z 0 := by
  rw [evsBlocks_concat]
  simp

theorem evsBlocks_concat_getLastD (evs : List (ℕ × Rate)) (z : ℕ) (r : Rate) :
    (evsBlocks (evs ++ [(z, r)])).getLastD 0 = r := by
  rw [evsBlocks_concat]
  simp

theorem length_evsBlocks_concat (evs : List (ℕ × Rate)) (z : ℕ) (r : Rate) :
    z + 1 ≤ (evsBlocks (evs ++ [(z, r)])).length := by
  rw [evsBlocks_concat]
  simp

/-- Split a block list into events: each nonzero block with the zero blocks before it, starting
with `z` pending zero blocks. Trailing zero blocks are dropped. -/
@[expose]
def toEvents [DecidableEq Rate] : ℕ → List Rate → List (ℕ × Rate)
  | _, [] => []
  | z, r :: rs => if r = 0 then toEvents (z + 1) rs else (z, r) :: toEvents 0 rs

theorem evsBlocks_toEvents [DecidableEq Rate] (bl : List Rate) (r : Rate) (hr : r ≠ 0) (z : ℕ) :
    evsBlocks (toEvents z (bl ++ [r])) = List.replicate z 0 ++ bl ++ [r] := by
  induction bl generalizing z with
  | nil => simp [toEvents, hr, evsBlocks]
  | cons a as ih =>
    by_cases ha : a = 0
    · simp only [List.cons_append, toEvents, ha, ite_true, ih]
      subst ha
      rw [List.replicate_succ']
      simp
    · simp only [List.cons_append, toEvents, ha, ite_false]
      have := ih 0
      simp only [evsBlocks, List.flatMap_cons] at this ⊢
      rw [this]
      simp

theorem toEvents_nonzero [DecidableEq Rate] (bl : List Rate) (z : ℕ) :
    ∀ e ∈ toEvents z bl, e.2 ≠ 0 := by
  induction bl generalizing z with
  | nil => simp [toEvents]
  | cons a as ih =>
    intro e he
    by_cases ha : a = 0
    · simp only [toEvents, ha, ite_true] at he
      exact ih _ e he
    · simp only [toEvents, ha, ite_false, List.mem_cons] at he
      rcases he with rfl | he
      · exact ha
      · exact ih _ e he

theorem toEvents_ne_nil [DecidableEq Rate] (bl : List Rate) (r : Rate) (hr : r ≠ 0) (z : ℕ) :
    toEvents z (bl ++ [r]) ≠ [] := by
  intro h
  have := evsBlocks_toEvents bl r hr z
  rw [h] at this
  simp at this

end Events

namespace DuplexGrindingProtocol

variable {S Rate Cap Stmt : Type} {k absorbMax : ℕ}
  [Fintype S] [DecidableEq S] [AddCommGroup S]
  [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
  (P : DuplexGrindingProtocol S Rate Cap Stmt k absorbMax)

/-- The recorded nonzero-rate inputs of a database. A database never answers a zero-rate input:
those are `f`. -/
@[expose]
def dom (D : S → Option S) : Finset S :=
  Finset.univ.filter fun x ↦ (P.split x).1 ≠ 0 ∧ (D x).isSome = true

theorem mem_dom {D : S → Option S} {x : S} :
    x ∈ P.dom D ↔ (P.split x).1 ≠ 0 ∧ ∃ y, D x = some y := by
  simp [dom, Option.isSome_iff_exists]

/-- The capacity of the recorded output `D x`. -/
@[expose]
def outCap (D : S → Option S) (x : S) : Cap :=
  (P.split ((D x).getD x)).2

/-- The reading of a database `D` over a fixed function `f`: `f` on zero-rate inputs, `D` on the
others. Entries a prefix reads are recorded, and an unrecorded input reads as itself (this value is
never used by a valid prefix). -/
@[expose]
def readOut (f : S → S) (D : S → Option S) (x : S) : S :=
  if (P.split x).1 = 0 then f x else (D x).getD x

theorem readOut_zeroRate (f : S → S) (D : S → Option S) {x : S} (hx : x ∈ zeroRate P.split) :
    P.readOut f D x = f x := by
  simp [readOut, show (P.split x).1 = 0 from hx]

theorem readOut_of_mem_dom (f : S → S) {D : S → Option S} {x : S} (hx : x ∈ P.dom D) :
    P.readOut f D x = (D x).getD x := by
  simp [readOut, (P.mem_dom.mp hx).1]

theorem readOut_eq_of_good (f : S → S) {D D' : S → Option S} (hD : DatabaseLE D D') {x : S}
    (hx : x ∈ zeroRate P.split ∨ x ∈ P.dom D) : P.readOut f D x = P.readOut f D' x := by
  rcases hx with hx | hx
  · rw [P.readOut_zeroRate f D hx, P.readOut_zeroRate f D' hx]
  · obtain ⟨hnz, y, hy⟩ := P.mem_dom.mp hx
    rw [P.readOut_of_mem_dom f hx, P.readOut_of_mem_dom f (D := D') (x := x)
      (P.mem_dom.mpr ⟨hnz, y, hD x y hy⟩)]
    simp [hy, hD x y hy]

theorem capMap_readOut (f : S → S) (D : S → Option S) :
    capMap P.split (P.readOut f D) = capMap P.split f :=
  capMap_congr P.split fun _ hx ↦ P.readOut_zeroRate f D hx

/-- The blocks of group `i` in the replay of `(stmt, moves)` along `π`: the extra blocks, then the
start block. -/
@[expose]
def grpBlocks (π : S → S) (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) (i : Fin k) :
    List Rate :=
  let ctx : P.Context i.castSucc := (P.replayRoundsAux π stmt moves i.val i.isLt.le).1
  (P.absorbGroup i ctx (moves i).1 (moves i).2).1 ++
    [(P.absorbGroup i ctx (moves i).1 (moves i).2).2]

/-- The capacity at which group `i` starts absorbing in the replay of `(stmt, moves)` along `π`. -/
@[expose]
def grpCap (π : S → S) (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) (i : Fin k) :
    Cap :=
  (P.replayRoundsAux π stmt moves i.val i.isLt.le).2.1

/-- The inputs of the absorbing calls of group `i`: the extra blocks, then the start block. The
squeeze links after the start are zero-rate. -/
@[expose]
def grpInputs (π : S → S) (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) (i : Fin k) :
    List S :=
  absorbInputs P.split π (P.grpBlocks π stmt moves i) (P.grpCap π stmt moves i)

/-- The absorbing calls of the first `n` groups. -/
@[expose]
def groupsInputs (π : S → S) (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) :
    ℕ → List S
  | 0 => []
  | n + 1 =>
    groupsInputs π stmt moves n ++
      (if h : n < k then P.grpInputs π stmt moves ⟨n, h⟩ else [])

/-! ## The replay step -/

/-- The part of the replay step of group `i` that reads the chain outputs `ys`: the next context,
the capacity after the chain, and the first output (the grinding block). -/
@[expose]
def stepOfYs (i : Fin k) (ctx : P.Context i.castSucc) (mn : P.Msg i × P.Nonce i)
    (ys : List (Rate × Cap)) (hlen : ys.length = P.chainLen i) :
    P.Context i.succ × Cap × (Rate × Cap) :=
  have hpos : 0 < ys.length := by rw [hlen]; exact P.chainLen_pos i
  (P.extend i ctx mn.1 (P.extractChallenge i fun idx ↦ ys[idx.1]'(by rw [hlen]; exact idx.isLt)),
    (ys[ys.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2, ys[0]'hpos)

theorem stepOfYs_congr (i : Fin k) (ctx : P.Context i.castSucc) (mn : P.Msg i × P.Nonce i)
    {ys ys' : List (Rate × Cap)} (hlen : ys.length = P.chainLen i)
    (hlen' : ys'.length = P.chainLen i) (h : ys = ys') :
    P.stepOfYs i ctx mn ys hlen = P.stepOfYs i ctx mn ys' hlen' := by
  subst h
  rfl

/-- The replay step of group `i` from context `ctx` at capacity `cap` under the move `mn`:
the next context, the capacity after the chain, and the first output of the chain. -/
@[expose]
def groupStepFn (π : S → S) (i : Fin k) (ctx : P.Context i.castSucc) (cap : Cap)
    (mn : P.Msg i × P.Nonce i) : P.Context i.succ × Cap × (Rate × Cap) :=
  P.stepOfYs i ctx mn
    (duplexChain P.split π (P.chainLen i)
      (P.split.symm ((P.absorbGroup i ctx mn.1 mn.2).2,
        duplexAbsorbBlocks P.split π (P.absorbGroup i ctx mn.1 mn.2).1 cap)))
    (duplexChain_length _ _ _ _)

/-- The replay of the first `j + 1` groups, in terms of the replay of the first `j` groups. -/
theorem replayRoundsAux_succ (π : S → S) (stmt : Stmt)
    (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) (j : ℕ) (hj : j + 1 ≤ k) :
    P.replayRoundsAux π stmt moves (j + 1) hj =
      ((P.groupStepFn π ⟨j, hj⟩ (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).1
          (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).2.1 (moves ⟨j, hj⟩)).1,
        (P.groupStepFn π ⟨j, hj⟩ (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).1
          (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).2.1 (moves ⟨j, hj⟩)).2.1,
        (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).2.2 &&
          P.grindOk ⟨j, hj⟩ (moves ⟨j, hj⟩).2
            (P.groupStepFn π ⟨j, hj⟩ (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).1
              (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).2.1 (moves ⟨j, hj⟩)).2.2) :=
  rfl

theorem replayRoundsAux_zero (π : S → S) (stmt : Stmt)
    (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) (hj : 0 ≤ k) :
    P.replayRoundsAux π stmt moves 0 hj =
      (P.initialContext stmt, (P.split (π (P.split.symm (P.seedBlock stmt)))).2, true) :=
  rfl

/-- The inputs of a duplex chain are its first input and zero-rate inputs. -/
theorem mem_duplexChainInputs {π : S → S} {m : ℕ} {x y : S}
    (h : y ∈ duplexChainInputs P.split π m x) : y = x ∨ y ∈ zeroRate P.split := by
  cases m with
  | zero => simp [duplexChainInputs] at h
  | succ m =>
    rw [duplexChainInputs, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (duplexChainInputs_tail_zeroRate P.split π (m + 1) x y
        (by simpa [duplexChainInputs] using h))

/-- The step of a group depends on `π` only through its absorbing calls (and zero-rate calls). -/
theorem groupStepFn_congr {π π' : S → S} (Q : S → Prop) (hag : ∀ x, Q x → π x = π' x)
    (hzero : ∀ x ∈ zeroRate P.split, Q x) (i : Fin k) (ctx : P.Context i.castSucc) (cap : Cap)
    (mn : P.Msg i × P.Nonce i)
    (hin : ∀ x ∈ absorbInputs P.split π ((P.absorbGroup i ctx mn.1 mn.2).1 ++
      [(P.absorbGroup i ctx mn.1 mn.2).2]) cap, Q x) :
    P.groupStepFn π i ctx cap mn = P.groupStepFn π' i ctx cap mn := by
  have hext : ∀ x ∈ absorbInputs P.split π (P.absorbGroup i ctx mn.1 mn.2).1 cap, π x = π' x :=
    fun x hx ↦ hag x (hin x (by
      rw [absorbInputs_concat]; exact List.mem_append_left _ hx))
  have hAbs := duplexAbsorbBlocks_congr P.split (P.absorbGroup i ctx mn.1 mn.2).1 cap hext
  have hx0 : P.split.symm ((P.absorbGroup i ctx mn.1 mn.2).2,
      duplexAbsorbBlocks P.split π (P.absorbGroup i ctx mn.1 mn.2).1 cap) ∈
      absorbInputs P.split π ((P.absorbGroup i ctx mn.1 mn.2).1 ++
        [(P.absorbGroup i ctx mn.1 mn.2).2]) cap := by
    rw [absorbInputs_concat]; simp
  have hchain : duplexChain P.split π (P.chainLen i)
      (P.split.symm ((P.absorbGroup i ctx mn.1 mn.2).2,
        duplexAbsorbBlocks P.split π (P.absorbGroup i ctx mn.1 mn.2).1 cap)) =
      duplexChain P.split π' (P.chainLen i)
      (P.split.symm ((P.absorbGroup i ctx mn.1 mn.2).2,
        duplexAbsorbBlocks P.split π (P.absorbGroup i ctx mn.1 mn.2).1 cap)) := by
    refine duplexChain_congr P.split _ _ fun y hy ↦ ?_
    rcases P.mem_duplexChainInputs hy with rfl | hy
    · exact hag _ (hin _ hx0)
    · exact hag _ (hzero _ hy)
  unfold groupStepFn
  refine P.stepOfYs_congr i ctx mn _ _ ?_
  rw [hAbs] at hchain ⊢
  exact hchain

/-- **Replay congruence.** If `π` and `π'` agree on `Q`, which contains the zero-rate inputs, the
seed input and every absorbing call of the first `j` groups, the two replays agree. -/
theorem replayRoundsAux_congr {π π' : S → S} (Q : S → Prop) (hag : ∀ x, Q x → π x = π' x)
    (hzero : ∀ x ∈ zeroRate P.split, Q x) (stmt : Stmt)
    (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) (hseed : Q (P.split.symm (P.seedBlock stmt))) :
    ∀ (j : ℕ) (hj : j ≤ k), (∀ x ∈ P.groupsInputs π stmt moves j, Q x) →
      P.replayRoundsAux π stmt moves j hj = P.replayRoundsAux π' stmt moves j hj ∧
        P.groupsInputs π stmt moves j = P.groupsInputs π' stmt moves j := by
  intro j
  induction j with
  | zero =>
    intro hj _
    exact ⟨by rw [replayRoundsAux_zero, replayRoundsAux_zero, hag _ hseed], rfl⟩
  | succ j ih =>
    intro hj hg
    have hgj : ∀ x ∈ P.groupsInputs π stmt moves j, Q x := fun x hx ↦
      hg x (by simp [groupsInputs, hx])
    obtain ⟨hrep, hgi⟩ := ih (Nat.le_of_lt hj) hgj
    have hjk : j < k := hj
    have hin : ∀ x ∈ P.grpInputs π stmt moves ⟨j, hj⟩, Q x := fun x hx ↦
      hg x (by simp [groupsInputs, hjk, hx])
    have hstep := P.groupStepFn_congr Q hag hzero ⟨j, hj⟩
      (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).1
      (P.replayRoundsAux π stmt moves j (Nat.le_of_lt hj)).2.1 (moves ⟨j, hj⟩) hin
    have hblocks : P.grpBlocks π stmt moves ⟨j, hj⟩ = P.grpBlocks π' stmt moves ⟨j, hj⟩ := by
      simp only [grpBlocks]; rw [hrep]
    have hcap : P.grpCap π stmt moves ⟨j, hj⟩ = P.grpCap π' stmt moves ⟨j, hj⟩ := by
      simp only [grpCap]; rw [hrep]
    refine ⟨?_, ?_⟩
    · rw [replayRoundsAux_succ, replayRoundsAux_succ, hstep, hrep]
    · have hin' : P.grpInputs π stmt moves ⟨j, hj⟩ = P.grpInputs π' stmt moves ⟨j, hj⟩ := by
        unfold grpInputs
        rw [hblocks, hcap]
        exact absorbInputs_congr P.split _ _ fun x hx ↦ hag x (hin x (by
          simpa [grpInputs, hblocks, hcap] using hx))
      simp only [groupsInputs, hjk, dite_true, ← hgi, hin']

/-- The replay of the first `j` groups reads the moves of the groups `< j` only. -/
theorem replayRoundsAux_congr_moves (π : S → S) (stmt : Stmt)
    {moves moves' : ∀ i : Fin k, P.Msg i × P.Nonce i} :
    ∀ (j : ℕ) (hj : j ≤ k), (∀ i : Fin k, i.val < j → moves i = moves' i) →
      P.replayRoundsAux π stmt moves j hj = P.replayRoundsAux π stmt moves' j hj ∧
        P.groupsInputs π stmt moves j = P.groupsInputs π stmt moves' j := by
  intro j
  induction j with
  | zero => intro hj _; exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro hj hm
    have hjk : j < k := hj
    obtain ⟨hrep, hgi⟩ := ih (Nat.le_of_lt hj) fun i hi ↦ hm i (by omega)
    have hmj : moves ⟨j, hj⟩ = moves' ⟨j, hj⟩ := hm ⟨j, hj⟩ (by simp)
    have hblocks : P.grpBlocks π stmt moves ⟨j, hj⟩ = P.grpBlocks π stmt moves' ⟨j, hj⟩ := by
      simp only [grpBlocks]; rw [hrep, hmj]
    have hcap : P.grpCap π stmt moves ⟨j, hj⟩ = P.grpCap π stmt moves' ⟨j, hj⟩ := by
      simp only [grpCap]; rw [hrep]
    refine ⟨?_, ?_⟩
    · rw [replayRoundsAux_succ, replayRoundsAux_succ, hrep, hmj]
    · have hin : P.grpInputs π stmt moves ⟨j, hj⟩ = P.grpInputs π stmt moves' ⟨j, hj⟩ := by
        unfold grpInputs; rw [hblocks, hcap]
      simp only [groupsInputs, hjk, dite_true, ← hgi, hin]

/-- The input of group `i`'s first squeeze link: its start block absorbed at the capacity left by
its extra blocks. -/
@[expose]
def grpStartInput (π : S → S) (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (i : Fin k) : S :=
  P.split.symm ((P.grpBlocks π stmt moves i).getLastD 0,
    duplexAbsorbBlocks P.split π (P.grpBlocks π stmt moves i).dropLast (P.grpCap π stmt moves i))

theorem grpCap_zero (π : S → S) (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (h : 0 < k) :
    P.grpCap π stmt moves ⟨0, h⟩ = (P.split (π (P.split.symm (P.seedBlock stmt)))).2 :=
  rfl

/-- The capacity at which group `j + 1` starts: the capacity after group `j`'s chain, which is
`F^{m-1}` of the capacity of the output at the start input of group `j` (Lemma A). -/
theorem grpCap_succ (π : S → S) (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (j : ℕ) (hj : j + 1 < k) :
    P.grpCap π stmt moves ⟨j + 1, hj⟩ =
      (capMap P.split π)^[P.chainLen ⟨j, by omega⟩ - 1]
        (P.split (π (P.grpStartInput π stmt moves ⟨j, by omega⟩))).2 := by
  have hjk : j < k := by omega
  have h := capacity_duplexChain_getElem P.split π (P.chainLen_pos ⟨j, hjk⟩)
    (P.split.symm ((P.absorbGroup ⟨j, hjk⟩
        (P.replayRoundsAux π stmt moves j hjk.le).1 (moves ⟨j, hjk⟩).1
        (moves ⟨j, hjk⟩).2).2,
      duplexAbsorbBlocks P.split π (P.absorbGroup ⟨j, hjk⟩
        (P.replayRoundsAux π stmt moves j hjk.le).1 (moves ⟨j, hjk⟩).1
        (moves ⟨j, hjk⟩).2).1 (P.replayRoundsAux π stmt moves j hjk.le).2.1))
    (by
      have := P.chainLen_pos ⟨j, hjk⟩
      simp only [duplexChain_length]
      omega)
  unfold grpCap
  rw [replayRoundsAux_succ]
  simp only [groupStepFn, stepOfYs]
  rw [h]
  simp [grpStartInput, grpBlocks, grpCap]

/-! ## D-valid prefixes -/

/-- A prefix of the replay of a claim, as in §7.8: it ends at one nonzero-rate call.
* `seed stmt` ends at the seed call;
* `grp stmt moves j evs` has the statement, the moves of the groups `< j`, and a prefix of group
  `j`'s blocks, given as events `(z, r)` (`z` zero-rate blocks, then a nonzero block `r`). It ends
  at the call that absorbs the last block. The move of group `j` itself is read only through the
  prefix, and the moves of later groups not at all. -/
inductive Pfx : Type
  | seed (stmt : Stmt) : Pfx
  | grp (stmt : Stmt) (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) (j : Fin k)
      (evs : List (ℕ × Rate)) : Pfx

namespace Pfx

variable {P}

/-- The statement of a prefix. -/
@[expose]
def stmt : P.Pfx → Stmt
  | seed s => s
  | grp s _ _ _ => s

/-- `p` and `q` are the same prefix: the same statement, and for groups the same index, the same
moves for the earlier groups and the same blocks of the current group. -/
@[expose]
def Eqv : P.Pfx → P.Pfx → Prop
  | seed s, seed s' => s = s'
  | grp s mv j evs, grp s' mv' j' evs' =>
    s = s' ∧ j = j' ∧ (∀ i : Fin k, i < j → mv i = mv' i) ∧ evs = evs'
  | _, _ => False

/-- The input of the call at which the prefix ends, read along `π`. -/
@[expose]
def endInput (π : S → S) : P.Pfx → S
  | seed s => P.split.symm (P.seedBlock s)
  | grp s mv j evs =>
    P.split.symm ((evsBlocks evs).getLastD 0,
      duplexAbsorbBlocks P.split π (evsBlocks evs).dropLast (P.grpCap π s mv j))

/-- The inputs of the calls before the end of the prefix (the zero-rate squeeze links of earlier
groups are omitted: they are zero-rate anyway). -/
@[expose]
def priorInputs (π : S → S) : P.Pfx → List S
  | seed _ => []
  | grp s mv j evs =>
    P.split.symm (P.seedBlock s) :: (P.groupsInputs π s mv j.val ++
      absorbInputs P.split π (evsBlocks evs).dropLast (P.grpCap π s mv j))

/-- `x` is a zero-rate input or a recorded input of `D`: the reading of `D` and the reading of any
extension of `D` agree on `x`. -/
@[expose]
def Good (D : S → Option S) (x : S) : Prop :=
  x ∈ zeroRate P.split ∨ x ∈ P.dom D

/-- **A D-valid prefix** (draft §7.8, Lemma D): its blocks are a prefix of the blocks of the group
that the replay along `readOut f D` reaches, every event has a nonzero block, and every nonzero-rate
call before the end is recorded in `D`. -/
@[expose]
def Valid (f : S → S) (D : S → Option S) : P.Pfx → Prop
  | seed _ => True
  | grp s mv j evs =>
    evs ≠ [] ∧ (∀ e ∈ evs, e.2 ≠ 0) ∧ evsBlocks evs <+: P.grpBlocks (P.readOut f D) s mv j ∧
      ∀ x ∈ priorInputs (P.readOut f D) (grp s mv j evs), Good (P := P) D x

/-- The stage of a prefix: `0` for the seed, `j + 1` inside group `j`. -/
@[expose]
def stage : P.Pfx → ℕ
  | seed _ => 0
  | grp _ _ j _ => j.val + 1

/-- The number of events of the current group in a prefix. -/
@[expose]
def len : P.Pfx → ℕ
  | seed _ => 0
  | grp _ _ _ evs => evs.length

end Pfx

/-! ## Tangled databases -/

/-- The seed capacities: the capacity of the seed block of some statement. -/
@[expose]
def IsSeedCap (c : Cap) : Prop :=
  ∃ s : Stmt, (P.seedBlock s).2 = c

/-- **Tangled** (draft §7.8, Lemma D), with `F = capMap f` and the depth `L`:
* **T1** the `F`-orbit of some output capacity `cap (D x)` repeats within `L` steps;
* **T2** `F^a (cap (D x₁)) = F^b (cap (D x₂))` for some `x₁ ≠ x₂` recorded and `a, b ≤ L`;
* **T3** `F^a (cap (D x₁))` is a seed capacity for some recorded `x₁` and `a ≤ L`. -/
@[expose]
def Tangled (f : S → S) (D : S → Option S) (L : ℕ) : Prop :=
  (∃ x ∈ P.dom D, ∃ a b : ℕ, a < b ∧ b ≤ L ∧
      (capMap P.split f)^[a] (P.outCap D x) = (capMap P.split f)^[b] (P.outCap D x)) ∨
  (∃ x₁ ∈ P.dom D, ∃ x₂ ∈ P.dom D, x₁ ≠ x₂ ∧ ∃ a ≤ L, ∃ b ≤ L,
      (capMap P.split f)^[a] (P.outCap D x₁) = (capMap P.split f)^[b] (P.outCap D x₂)) ∨
  (∃ x₁ ∈ P.dom D, ∃ a ≤ L, P.IsSeedCap ((capMap P.split f)^[a] (P.outCap D x₁)))

/-- **Group shape is determined by the index and the context.** The number of extra absorb blocks
of group `i` depends only on `i` and the context `ctx`, not on the prover's message and nonce.
This is the hypothesis `(shape)` of §7.8; leanVM satisfies it because every tree shape is fixed by
data absorbed before it.

Without it Lemma D, Claim 2 (`Pfx.eqv_of_endInput_eq`) is false, because a permutation call can be
read in two ways. Take `chainLen i = 1` for all groups and no zero blocks. Let `p` be a prefix of
group `j` whose extra blocks end with a block `b`, followed by the next extra block `r` of the same
group. Let `q` be a prefix in which `b` is the start block of a group (a one-link group), followed
by the first block `r` of the next group. After the call at `b`, both `p` and `q` absorb `r` into
the capacity of the output at `b`, so they end at the same input `(r, cap (D b))`, with the same
predecessor, the same gap of zero-rate calls and no tangle. They are different prefixes, with
different group indices and contexts. In leanVM these two readings are the same permutation call
(`absorb` of a further scalar, or `sample` with the scalars waiting), told apart only by the
statement's shape.

With the hypothesis, two prefixes with equal earlier parts have the same number of blocks, which is
`false_of_eqv_fullEvs`. -/
@[expose]
def GroupShapeDetermined : Prop :=
  ∀ (i : Fin k) (ctx : P.Context i.castSucc) (m m' : P.Msg i) (n n' : P.Nonce i),
    (P.absorbGroup i ctx m n).1.length = (P.absorbGroup i ctx m' n').1.length

theorem Pfx.Eqv.symm {p q : P.Pfx} (h : p.Eqv q) : q.Eqv p := by
  cases p <;> cases q <;> simp only [Pfx.Eqv] at h ⊢
  · exact h.symm
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1.symm, h2.symm, fun i hi ↦ (h3 i (h2 ▸ hi)).symm, h4.symm⟩

/-! ## The predecessor of a valid prefix -/

variable {P}

section Pred

variable {f : S → S} {D : S → Option S}

theorem endInput_grp (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i) (j : Fin k)
    (evs : List (ℕ × Rate)) :
    (Pfx.grp s mv j evs : P.Pfx).endInput π =
      P.split.symm ((evsBlocks evs).getLastD 0,
        duplexAbsorbBlocks P.split π (evsBlocks evs).dropLast (P.grpCap π s mv j)) :=
  rfl

theorem priorInputs_grp (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (j : Fin k) (evs : List (ℕ × Rate)) :
    (Pfx.grp s mv j evs : P.Pfx).priorInputs π =
      P.split.symm (P.seedBlock s) :: (P.groupsInputs π s mv j.val ++
        absorbInputs P.split π (evsBlocks evs).dropLast (P.grpCap π s mv j)) :=
  rfl

theorem rate_endInput_grp (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (j : Fin k) (evs : List (ℕ × Rate)) :
    (P.split ((Pfx.grp s mv j evs : P.Pfx).endInput π)).1 = (evsBlocks evs).getLastD 0 := by
  simp [endInput_grp]

theorem cap_endInput_grp (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (j : Fin k) (evs : List (ℕ × Rate)) :
    (P.split ((Pfx.grp s mv j evs : P.Pfx).endInput π)).2 =
      duplexAbsorbBlocks P.split π (evsBlocks evs).dropLast (P.grpCap π s mv j) := by
  simp [endInput_grp]

theorem mem_dom_of_good {x : S} (hg : Pfx.Good (P := P) D x) (hnz : (P.split x).1 ≠ 0) :
    x ∈ P.dom D := by
  rcases hg with hg | hg
  · exact absurd hg hnz
  · exact hg

theorem split_readOut_eq_outCap {x : S} (hx : x ∈ P.dom D) :
    (P.split (P.readOut f D x)).2 = P.outCap D x := by
  rw [P.readOut_of_mem_dom f hx]
  rfl

/-- The group blocks, as events, ending at the start block. -/
@[expose]
def fullEvs (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i) (i : Fin k) :
    List (ℕ × Rate) :=
  toEvents 0 (P.grpBlocks π s mv i)

theorem grpBlocks_eq_concat (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (i : Fin k) :
    ∃ (ex : List Rate) (st : Rate), st ≠ 0 ∧ P.grpBlocks π s mv i = ex ++ [st] :=
  ⟨_, _, by
    simpa using P.startRate_ne_zero i
      (P.replayRoundsAux π s mv i.val i.isLt.le).1 (mv i).1 (mv i).2, rfl⟩

theorem evsBlocks_fullEvs (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (i : Fin k) : evsBlocks (P.fullEvs π s mv i) = P.grpBlocks π s mv i := by
  obtain ⟨ex, st, hst, h⟩ := P.grpBlocks_eq_concat π s mv i
  unfold fullEvs
  rw [h, evsBlocks_toEvents ex st hst]
  simp

theorem fullEvs_nonzero (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (i : Fin k) : ∀ e ∈ P.fullEvs π s mv i, e.2 ≠ 0 :=
  toEvents_nonzero _ _

theorem fullEvs_ne_nil (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (i : Fin k) : P.fullEvs π s mv i ≠ [] := by
  obtain ⟨ex, st, hst, h⟩ := P.grpBlocks_eq_concat π s mv i
  unfold fullEvs
  rw [h]
  exact toEvents_ne_nil ex st hst 0

theorem endInput_fullEvs (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (i : Fin k) :
    (Pfx.grp s mv i (P.fullEvs π s mv i) : P.Pfx).endInput π = P.grpStartInput π s mv i := by
  rw [endInput_grp, evsBlocks_fullEvs]
  rfl

/-- **Predecessor, same group.** -/
theorem valid_pred_sameGroup {s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} {j : Fin k}
    {evs' : List (ℕ × Rate)} {z : ℕ} {r : Rate} (hne : evs' ≠ [])
    (hv : (Pfx.grp s mv j (evs' ++ [(z, r)]) : P.Pfx).Valid f D) :
    (Pfx.grp s mv j evs' : P.Pfx).Valid f D ∧
      (Pfx.grp s mv j evs' : P.Pfx).endInput (P.readOut f D) ∈ P.dom D ∧
      (P.split ((Pfx.grp s mv j (evs' ++ [(z, r)]) : P.Pfx).endInput (P.readOut f D))).2 =
        (capMap P.split f)^[z]
          (P.outCap D ((Pfx.grp s mv j evs' : P.Pfx).endInput (P.readOut f D))) := by
  set π := P.readOut f D with hπ
  obtain ⟨_, hnz, hpre, hgood⟩ := hv
  obtain ⟨evs'', ⟨z', r'⟩, rfl⟩ : ∃ evs'' e, evs' = evs'' ++ [e] :=
    ⟨evs'.dropLast, evs'.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hr' : r' ≠ 0 := hnz (z', r') (by simp)
  have hB : evsBlocks (evs'' ++ [(z', r')]) = (evsBlocks evs'' ++ List.replicate z' 0) ++ [r'] := by
    rw [evsBlocks_concat]
  set B'' := evsBlocks evs'' ++ List.replicate z' 0 with hB''
  have hx' : (Pfx.grp s mv j (evs'' ++ [(z', r')]) : P.Pfx).endInput π =
      P.split.symm (r', duplexAbsorbBlocks P.split π B'' (P.grpCap π s mv j)) := by
    rw [endInput_grp, evsBlocks_concat_dropLast, evsBlocks_concat_getLastD]
  have hprior : (Pfx.grp s mv j (evs'' ++ [(z', r')] ++ [(z, r)]) : P.Pfx).priorInputs π =
      P.split.symm (P.seedBlock s) :: (P.groupsInputs π s mv j.val ++
        (absorbInputs P.split π B'' (P.grpCap π s mv j) ++
          P.split.symm (r', duplexAbsorbBlocks P.split π B'' (P.grpCap π s mv j)) ::
            absorbInputs P.split π (List.replicate z 0)
              (duplexAbsorbBlocks P.split π (B'' ++ [r']) (P.grpCap π s mv j)))) := by
    rw [priorInputs_grp, evsBlocks_concat_dropLast, hB, absorbInputs_append, absorbInputs_concat]
    simp
  have hprior' : (Pfx.grp s mv j (evs'' ++ [(z', r')]) : P.Pfx).priorInputs π =
      P.split.symm (P.seedBlock s) :: (P.groupsInputs π s mv j.val ++
        absorbInputs P.split π B'' (P.grpCap π s mv j)) := by
    rw [priorInputs_grp, evsBlocks_concat_dropLast]
  have hmem : ∀ x ∈ (Pfx.grp s mv j (evs'' ++ [(z', r')]) : P.Pfx).priorInputs π,
      x ∈ (Pfx.grp s mv j (evs'' ++ [(z', r')] ++ [(z, r)]) : P.Pfx).priorInputs π := by
    intro x hx
    rw [hprior'] at hx
    rw [hprior]
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    tauto
  have hxmem : P.split.symm (r', duplexAbsorbBlocks P.split π B'' (P.grpCap π s mv j)) ∈
      (Pfx.grp s mv j (evs'' ++ [(z', r')] ++ [(z, r)]) : P.Pfx).priorInputs π := by
    rw [hprior]; simp
  have hdom : (Pfx.grp s mv j (evs'' ++ [(z', r')]) : P.Pfx).endInput π ∈ P.dom D := by
    rw [hx']
    exact mem_dom_of_good (hgood _ hxmem) (by simpa using hr')
  refine ⟨⟨by simp, fun e he ↦ hnz e (by simp at he ⊢; tauto), ?_, fun x hx ↦ hgood x (hmem x hx)⟩,
    hdom, ?_⟩
  · refine List.IsPrefix.trans ?_ hpre
    rw [evsBlocks_concat (evs'' ++ [(z', r')])]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · rw [cap_endInput_grp, evsBlocks_concat_dropLast, duplexAbsorbBlocks_append,
      duplexAbsorbBlocks_replicate_zero P.split (f := f) (fun x hx ↦ P.readOut_zeroRate f D hx),
      hB, duplexAbsorbBlocks_concat, ← split_readOut_eq_outCap hdom, hx']

theorem length_grpBlocks_le (π : S → S) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (i : Fin k) : (P.grpBlocks π s mv i).length ≤ absorbMax + 1 := by
  obtain ⟨ex, st, _, h⟩ := P.grpBlocks_eq_concat π s mv i
  have := P.absorbGroup_length_le i (P.replayRoundsAux π s mv i.val i.isLt.le).1 (mv i).1 (mv i).2
  simp only [grpBlocks] at h ⊢
  simpa using this

/-- A valid prefix's last event has at most `absorbMax` zero blocks. -/
theorem zeros_le_absorbMax {s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} {j : Fin k}
    {evs' : List (ℕ × Rate)} {z : ℕ} {r : Rate}
    (hv : (Pfx.grp s mv j (evs' ++ [(z, r)]) : P.Pfx).Valid f D) : z ≤ absorbMax := by
  obtain ⟨_, _, hpre, _⟩ := hv
  have h1 := hpre.length_le
  have h2 := length_evsBlocks_concat evs' z r
  have h3 := P.length_grpBlocks_le (P.readOut f D) s mv j
  omega

/-- **Predecessor, previous group.** The first event of group `j + 1` follows the start of group
`j`: the capacity is `F^{(m_j - 1) + z}` of the capacity of the output at that start (Lemma A). -/
theorem valid_pred_prevGroup {s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} {j : ℕ}
    (hj : j + 1 < k) {z : ℕ} {r : Rate}
    (hv : (Pfx.grp s mv ⟨j + 1, hj⟩ [(z, r)] : P.Pfx).Valid f D) :
    (Pfx.grp s mv ⟨j, by omega⟩
        (P.fullEvs (P.readOut f D) s mv ⟨j, by omega⟩) : P.Pfx).Valid f D ∧
      (Pfx.grp s mv ⟨j, by omega⟩
        (P.fullEvs (P.readOut f D) s mv ⟨j, by omega⟩) : P.Pfx).endInput (P.readOut f D) ∈
          P.dom D ∧
      (P.split ((Pfx.grp s mv ⟨j + 1, hj⟩ [(z, r)] : P.Pfx).endInput (P.readOut f D))).2 =
        (capMap P.split f)^[z + (P.chainLen ⟨j, by omega⟩ - 1)]
          (P.outCap D ((Pfx.grp s mv ⟨j, by omega⟩
            (P.fullEvs (P.readOut f D) s mv ⟨j, by omega⟩) : P.Pfx).endInput (P.readOut f D))) := by
  set π := P.readOut f D with hπ
  have hjk : j < k := by omega
  obtain ⟨_, hnz, hpre, hgood⟩ := hv
  obtain ⟨ex, st, hst, hbl⟩ := P.grpBlocks_eq_concat π s mv ⟨j, hjk⟩
  have hx0 : P.grpStartInput π s mv ⟨j, hjk⟩ =
      P.split.symm (st, duplexAbsorbBlocks P.split π ex (P.grpCap π s mv ⟨j, hjk⟩)) := by
    simp [grpStartInput, hbl]
  have hprior : (Pfx.grp s mv ⟨j + 1, hj⟩ [(z, r)] : P.Pfx).priorInputs π =
      P.split.symm (P.seedBlock s) :: (P.groupsInputs π s mv j ++
        (absorbInputs P.split π ex (P.grpCap π s mv ⟨j, hjk⟩) ++
          P.split.symm (st, duplexAbsorbBlocks P.split π ex (P.grpCap π s mv ⟨j, hjk⟩)) ::
            absorbInputs P.split π (List.replicate z 0) (P.grpCap π s mv ⟨j + 1, hj⟩))) := by
    have h0 := evsBlocks_concat_dropLast ([] : List (ℕ × Rate)) z r
    simp only [List.nil_append, evsBlocks_nil] at h0
    rw [priorInputs_grp, h0]
    simp [groupsInputs, hjk, grpInputs, hbl, absorbInputs_concat]
  have hprior' : (Pfx.grp s mv ⟨j, hjk⟩ (P.fullEvs π s mv ⟨j, hjk⟩) : P.Pfx).priorInputs π =
      P.split.symm (P.seedBlock s) :: (P.groupsInputs π s mv j ++
        absorbInputs P.split π ex (P.grpCap π s mv ⟨j, hjk⟩)) := by
    rw [priorInputs_grp, evsBlocks_fullEvs, hbl]
    simp
  have hmem : ∀ x ∈ (Pfx.grp s mv ⟨j, hjk⟩ (P.fullEvs π s mv ⟨j, hjk⟩) : P.Pfx).priorInputs π,
      x ∈ (Pfx.grp s mv ⟨j + 1, hj⟩ [(z, r)] : P.Pfx).priorInputs π := by
    intro x hx
    rw [hprior'] at hx
    rw [hprior]
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    tauto
  have hxmem : P.grpStartInput π s mv ⟨j, hjk⟩ ∈
      (Pfx.grp s mv ⟨j + 1, hj⟩ [(z, r)] : P.Pfx).priorInputs π := by
    rw [hprior, hx0]; simp
  have hdom : (Pfx.grp s mv ⟨j, hjk⟩ (P.fullEvs π s mv ⟨j, hjk⟩) : P.Pfx).endInput π ∈
      P.dom D := by
    rw [endInput_fullEvs]
    refine mem_dom_of_good (hgood _ hxmem) ?_
    rw [hx0]; simpa using hst
  refine ⟨⟨P.fullEvs_ne_nil π s mv _, P.fullEvs_nonzero π s mv _, ?_,
    fun x hx ↦ hgood x (hmem x hx)⟩, hdom, ?_⟩
  · rw [evsBlocks_fullEvs]
  · have h0 := evsBlocks_concat_dropLast ([] : List (ℕ × Rate)) z r
    simp only [List.nil_append, evsBlocks_nil] at h0
    rw [cap_endInput_grp, h0,
      duplexAbsorbBlocks_replicate_zero P.split (f := f) (fun x hx ↦ P.readOut_zeroRate f D hx),
      grpCap_succ, P.capMap_readOut f D]
    rw [endInput_fullEvs] at hdom ⊢
    rw [split_readOut_eq_outCap hdom, ← Function.iterate_add_apply]

/-- **Predecessor, the seed.** The first event of group `0` follows the seed call. -/
theorem valid_pred_seed {s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} (h0 : 0 < k)
    {z : ℕ} {r : Rate} (hv : (Pfx.grp s mv ⟨0, h0⟩ [(z, r)] : P.Pfx).Valid f D) :
    P.split.symm (P.seedBlock s) ∈ P.dom D ∧
      (P.split ((Pfx.grp s mv ⟨0, h0⟩ [(z, r)] : P.Pfx).endInput (P.readOut f D))).2 =
        (capMap P.split f)^[z] (P.outCap D (P.split.symm (P.seedBlock s))) := by
  obtain ⟨_, hnz, hpre, hgood⟩ := hv
  have hdom : P.split.symm (P.seedBlock s) ∈ P.dom D :=
    mem_dom_of_good (hgood _ (by rw [priorInputs_grp]; simp)) (P.seedInput_rate_ne_zero s)
  refine ⟨hdom, ?_⟩
  have h0' := evsBlocks_concat_dropLast ([] : List (ℕ × Rate)) z r
  simp only [List.nil_append, evsBlocks_nil] at h0'
  rw [cap_endInput_grp, h0',
    duplexAbsorbBlocks_replicate_zero P.split (f := f) (fun x hx ↦ P.readOut_zeroRate f D hx),
    grpCap_zero, split_readOut_eq_outCap hdom]

end Pred

section Claim2

variable {f : S → S} {D : S → Option S}

theorem length_grpBlocks_congr (hshape : P.GroupShapeDetermined) (π : S → S) (s : Stmt)
    {mv mv' : ∀ i : Fin k, P.Msg i × P.Nonce i} (i : Fin k)
    (hmv : ∀ i' : Fin k, i' < i → mv i' = mv' i') :
    (P.grpBlocks π s mv i).length = (P.grpBlocks π s mv' i).length := by
  have hrep := (P.replayRoundsAux_congr_moves π s i.val i.isLt.le
    fun i' hi' ↦ hmv i' hi').1
  simp only [grpBlocks, List.length_append, List.length_singleton]
  rw [hrep]
  have := hshape i (P.replayRoundsAux π s mv' i.val i.isLt.le).1 (mv i).1 (mv' i).1 (mv i).2
    (mv' i).2
  rw [this]

/-- Two group indices with the same earlier moves and the same block list have the same move. -/
theorem moves_eq_of_grpBlocks_eq (π : S → S) (s : Stmt)
    {mv mv' : ∀ i : Fin k, P.Msg i × P.Nonce i} (i : Fin k)
    (hmv : ∀ i' : Fin k, i' < i → mv i' = mv' i')
    (h : P.grpBlocks π s mv i = P.grpBlocks π s mv' i) : mv i = mv' i := by
  have hrep := (P.replayRoundsAux_congr_moves π s i.val i.isLt.le
    fun i' hi' ↦ hmv i' hi').1
  simp only [grpBlocks] at h
  rw [hrep] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  have h3 : P.absorbGroup i (P.replayRoundsAux π s mv' i.val i.isLt.le).1 (mv i).1 (mv i).2 =
      P.absorbGroup i (P.replayRoundsAux π s mv' i.val i.isLt.le).1 (mv' i).1 (mv' i).2 :=
    Prod.ext h1 (by simpa using h2)
  have := P.absorbGroup_injective i (P.replayRoundsAux π s mv' i.val i.isLt.le).1
    (a₁ := ((mv i).1, (mv i).2)) (a₂ := ((mv' i).1, (mv' i).2)) h3
  simpa using this

/-- The predecessor relation of Lemma D, Claim 2: `p'` is the previous nonzero-rate call of `p`,
and `a` zero-rate calls lie between them. -/
inductive PredRel (π : S → S) : P.Pfx → P.Pfx → ℕ → Prop
  | same {s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} {j : Fin k}
      {evs' : List (ℕ × Rate)} {z : ℕ} {r : Rate} {a : ℕ} (hne : evs' ≠ []) (ha : a = z) :
      PredRel π (Pfx.grp s mv j (evs' ++ [(z, r)])) (Pfx.grp s mv j evs') a
  | prev {s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} {j : ℕ} (hj : j + 1 < k) {z : ℕ}
      {r : Rate} {a : ℕ} (ha : a = z + (P.chainLen ⟨j, by omega⟩ - 1)) :
      PredRel π (Pfx.grp s mv ⟨j + 1, hj⟩ [(z, r)])
        (Pfx.grp s mv ⟨j, by omega⟩ (P.fullEvs π s mv ⟨j, by omega⟩)) a
  | seed {s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i} (h0 : 0 < k) {z : ℕ} {r : Rate}
      {a : ℕ} (ha : a = z) :
      PredRel π (Pfx.grp s mv ⟨0, h0⟩ [(z, r)]) (Pfx.seed s) a

theorem exists_predRel (π : S → S) {s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i}
    {j : Fin k} {evs : List (ℕ × Rate)} (hne : evs ≠ []) :
    ∃ p' a, P.PredRel π (Pfx.grp s mv j evs) p' a := by
  obtain ⟨evs', ⟨z, r⟩, rfl⟩ : ∃ evs' e, evs = evs' ++ [e] :=
    ⟨evs.dropLast, evs.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  by_cases h' : evs' = []
  · subst h'
    obtain ⟨jv, hjv⟩ := j
    cases jv with
    | zero => exact ⟨_, _, PredRel.seed hjv rfl⟩
    | succ jv => exact ⟨_, _, PredRel.prev hjv rfl⟩
  · exact ⟨_, _, PredRel.same h' rfl⟩

theorem PredRel.lt {π : S → S} {p p' : P.Pfx} {a : ℕ} (h : P.PredRel π p p' a) :
    p'.stage < p.stage ∨ (p'.stage = p.stage ∧ p'.len < p.len) := by
  cases h with
  | same hne ha => right; simp [Pfx.stage, Pfx.len]
  | prev hj ha => left; simp [Pfx.stage]
  | seed h0 ha => left; simp [Pfx.stage]

/-- The facts a valid prefix gets from its predecessor. -/
theorem PredRel.facts {L : ℕ} (hL : ∀ i : Fin k, P.chainLen i - 1 + absorbMax ≤ L) {p p' : P.Pfx}
    {a : ℕ} (h : P.PredRel (P.readOut f D) p p' a) (hv : p.Valid f D) :
    p'.Valid f D ∧ p'.endInput (P.readOut f D) ∈ P.dom D ∧
      (P.split (p.endInput (P.readOut f D))).2 =
        (capMap P.split f)^[a] (P.outCap D (p'.endInput (P.readOut f D))) ∧ a ≤ L := by
  cases h with
  | same hne ha =>
    obtain ⟨h1, h2, h3⟩ := valid_pred_sameGroup hne hv
    have hz := zeros_le_absorbMax hv
    have hLj := hL ‹Fin k›
    subst ha
    exact ⟨h1, h2, h3, by omega⟩
  | @prev s mv j hj z r a ha =>
    obtain ⟨h1, h2, h3⟩ := valid_pred_prevGroup hj hv
    have hz := zeros_le_absorbMax (evs' := []) (by simpa using hv)
    have hLj := hL ⟨j, by omega⟩
    subst ha
    exact ⟨h1, h2, by simpa [add_comm] using h3, by omega⟩
  | seed h0 ha =>
    obtain ⟨h1, h2⟩ := valid_pred_seed h0 hv
    have hz := zeros_le_absorbMax (evs' := []) (by simpa using hv)
    have hLj := hL ⟨0, h0⟩
    subst ha
    exact ⟨trivial, h1, h2, by omega⟩

/-- **Structure of a predecessor.** The calls before the end of `p` are the calls before the end of
its predecessor `p'`, then the end of `p'`, then zero-rate calls (zero blocks). In particular a
nonzero-rate call before the end of `p` is a call before the end of `p'`, or the end of `p'`. -/
theorem PredRel.priorInputs_eq {π : S → S} {p p' : P.Pfx} {a : ℕ} (h : P.PredRel π p p' a) :
    ∃ Z : List S, (∀ y ∈ Z, y ∈ zeroRate P.split) ∧
      p.priorInputs π = p'.priorInputs π ++ p'.endInput π :: Z := by
  cases h with
  | @same s mv j evs' z r a hne ha =>
    obtain ⟨evs'', ⟨z', r'⟩, rfl⟩ : ∃ evs'' e, evs' = evs'' ++ [e] :=
      ⟨evs'.dropLast, evs'.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    set B'' := evsBlocks evs'' ++ List.replicate z' 0 with hB''
    have hB : evsBlocks (evs'' ++ [(z', r')]) = B'' ++ [r'] := by
      rw [evsBlocks_concat]
    refine ⟨absorbInputs P.split π (List.replicate z 0)
      (duplexAbsorbBlocks P.split π (B'' ++ [r']) (P.grpCap π s mv j)),
      absorbInputs_replicate_zero P.split π z _, ?_⟩
    have hx' : (Pfx.grp s mv j (evs'' ++ [(z', r')]) : P.Pfx).endInput π =
        P.split.symm (r', duplexAbsorbBlocks P.split π B'' (P.grpCap π s mv j)) := by
      rw [endInput_grp, evsBlocks_concat_dropLast, evsBlocks_concat_getLastD]
    rw [priorInputs_grp, priorInputs_grp, hx', evsBlocks_concat_dropLast,
      evsBlocks_concat_dropLast, evsBlocks_concat, hB'', ← hB'']
    rw [show evsBlocks evs'' ++ List.replicate z' 0 ++ [r'] ++ List.replicate z 0 =
        (B'' ++ [r']) ++ List.replicate z 0 by simp [hB''], absorbInputs_append,
      absorbInputs_concat]
    simp
  | @prev s mv j hj z r a ha =>
    have hjk : j < k := by omega
    obtain ⟨ex, st, hst, hbl⟩ := P.grpBlocks_eq_concat π s mv ⟨j, hjk⟩
    refine ⟨absorbInputs P.split π (List.replicate z 0) (P.grpCap π s mv ⟨j + 1, hj⟩),
      absorbInputs_replicate_zero P.split π z _, ?_⟩
    have h0 := evsBlocks_concat_dropLast ([] : List (ℕ × Rate)) z r
    simp only [List.nil_append, evsBlocks_nil] at h0
    rw [priorInputs_grp, h0, priorInputs_grp, evsBlocks_fullEvs, hbl, endInput_fullEvs]
    simp [groupsInputs, hjk, grpInputs, hbl, absorbInputs_concat, grpStartInput]
  | @seed s mv h0 z r a ha =>
    refine ⟨absorbInputs P.split π (List.replicate z 0) (P.grpCap π s mv ⟨0, h0⟩),
      absorbInputs_replicate_zero P.split π z _, ?_⟩
    have h0' := evsBlocks_concat_dropLast ([] : List (ℕ × Rate)) z r
    simp only [List.nil_append, evsBlocks_nil] at h0'
    rw [priorInputs_grp, h0']
    simp [groupsInputs, Pfx.priorInputs, Pfx.endInput]

/-- A longer group index cannot extend a prefix that already uses a whole group: the group's block
count is fixed by its index and context. -/
theorem false_of_eqv_fullEvs (hshape : P.GroupShapeDetermined) {s s₂ : Stmt}
    {mv mv₂ : ∀ i : Fin k, P.Msg i × P.Nonce i} {j j₂ : Fin k} {evs' : List (ℕ × Rate)} {z : ℕ}
    {r : Rate} (hv : (Pfx.grp s mv j (evs' ++ [(z, r)]) : P.Pfx).Valid f D)
    (heqv : (Pfx.grp s mv j evs' : P.Pfx).Eqv
      (Pfx.grp s₂ mv₂ j₂ (P.fullEvs (P.readOut f D) s₂ mv₂ j₂))) : False := by
  obtain ⟨hs, hj, hmv, hevs⟩ := heqv
  subst hs
  subst hj
  obtain ⟨-, -, hpre, -⟩ := hv
  have h1 := hpre.length_le
  have h2 : (evsBlocks evs').length + 1 ≤ (evsBlocks (evs' ++ [(z, r)])).length := by
    rw [evsBlocks_concat]; simp
  have h3 : evsBlocks evs' = P.grpBlocks (P.readOut f D) s mv₂ j := by
    rw [hevs, evsBlocks_fullEvs]
  have h5 : (evsBlocks evs').length = (P.grpBlocks (P.readOut f D) s mv₂ j).length := by
    rw [h3]
  have h4 := P.length_grpBlocks_congr hshape (P.readOut f D) s j hmv
  omega

/-- **Rebuilding a prefix from its predecessor.** If the predecessors of `p` and `q` are the same
prefix, the gaps agree and `p` and `q` end at the same input, then `p` and `q` are the same
prefix. This is where `absorbGroup_injective` and the shape condition are used. -/
theorem eqv_of_predRel (hshape : P.GroupShapeDetermined) {p q p' q' : P.Pfx} {a : ℕ}
    (hp : P.PredRel (P.readOut f D) p p' a) (hq : P.PredRel (P.readOut f D) q q' a)
    (hvp : p.Valid f D) (hvq : q.Valid f D) (hpq : p'.Eqv q')
    (hend : p.endInput (P.readOut f D) = q.endInput (P.readOut f D)) : p.Eqv q := by
  have hrate : ∀ {s s₂ : Stmt} {mv mv₂ : ∀ i : Fin k, P.Msg i × P.Nonce i} {j j₂ : Fin k}
      {evs evs₂ : List (ℕ × Rate)} {r r₂ : Rate}, (evsBlocks evs).getLastD 0 = r →
      (evsBlocks evs₂).getLastD 0 = r₂ →
      (Pfx.grp s mv j evs : P.Pfx).endInput (P.readOut f D) =
        (Pfx.grp s₂ mv₂ j₂ evs₂ : P.Pfx).endInput (P.readOut f D) → r = r₂ := by
    intro s s₂ mv mv₂ j j₂ evs evs₂ r r₂ h1 h2 h
    have h' := congrArg (fun x ↦ (P.split x).1) h
    simp only [rate_endInput_grp] at h'
    rw [← h1, ← h2]; exact h'
  cases hp with
  | @same s mv j evs' z r a hne ha =>
    cases hq with
    | @same s₂ mv₂ j₂ evs₂ z₂ r₂ a₂ hne₂ ha₂ =>
      obtain ⟨hs, hj, hmv, hevs⟩ := hpq
      subst hs; subst hj; subst hevs
      have hr := hrate (evsBlocks_concat_getLastD _ _ _) (evsBlocks_concat_getLastD _ _ _) hend
      subst hr
      have hzz : z = z₂ := by omega
      subst hzz
      exact ⟨rfl, rfl, hmv, rfl⟩
    | prev hj₂ ha₂ => exact (false_of_eqv_fullEvs hshape hvp hpq).elim
    | seed h0 ha₂ => exact False.elim hpq
  | @prev s mv j hj z r a ha =>
    cases hq with
    | same hne₂ ha₂ => exact (false_of_eqv_fullEvs hshape hvq hpq.symm).elim
    | @prev s₂ mv₂ j₂ hj₂ z₂ r₂ a₂ ha₂ =>
      obtain ⟨hs, hjj, hmv, hevs⟩ := hpq
      have hj2 : j = j₂ := Fin.mk.inj_iff.mp hjj
      subst hs; subst hj2
      have hr := hrate (evsBlocks_concat_getLastD ([] : List (ℕ × Rate)) _ _)
        (evsBlocks_concat_getLastD ([] : List (ℕ × Rate)) _ _) hend
      subst hr
      have hzz : z = z₂ := by omega
      subst hzz
      have hjk : j < k := by omega
      have hbl : P.grpBlocks (P.readOut f D) s mv ⟨j, hjk⟩ =
          P.grpBlocks (P.readOut f D) s mv₂ ⟨j, hjk⟩ := by
        rw [← evsBlocks_fullEvs, hevs, evsBlocks_fullEvs]
      have hm := P.moves_eq_of_grpBlocks_eq (P.readOut f D) s ⟨j, hjk⟩ hmv hbl
      refine ⟨rfl, rfl, fun i hi ↦ ?_, rfl⟩
      by_cases hij : i.val < j
      · exact hmv i hij
      · have h1 : i.val < j + 1 := hi
        have h2 : i = ⟨j, hjk⟩ := Fin.ext (show i.val = j by omega)
        rw [h2]
        exact hm
    | seed h0 ha₂ => exact False.elim hpq
  | @seed s mv h0 z r a ha =>
    cases hq with
    | same hne₂ ha₂ => exact False.elim hpq
    | prev hj₂ ha₂ => exact False.elim hpq
    | @seed s₂ mv₂ h0₂ z₂ r₂ a₂ ha₂ =>
      have hs : s = s₂ := hpq
      subst hs
      have hr := hrate (evsBlocks_concat_getLastD ([] : List (ℕ × Rate)) _ _)
        (evsBlocks_concat_getLastD ([] : List (ℕ × Rate)) _ _) hend
      subst hr
      have hzz : z = z₂ := by omega
      subst hzz
      exact ⟨rfl, rfl, fun i hi ↦ absurd (show i.val < 0 from hi) (Nat.not_lt_zero _), rfl⟩

/-- A prefix that ends at the seed call and a group prefix that ends at the same input tangle `D`
(T3): the seed's capacity would be reached from a recorded output. -/
theorem false_of_seed_endInput {L : ℕ} (hL : ∀ i : Fin k, P.chainLen i - 1 + absorbMax ≤ L)
    (hnt : ¬ P.Tangled f D L) {s' s : Stmt} {mv : ∀ i : Fin k, P.Msg i × P.Nonce i}
    {j : Fin k} {evs : List (ℕ × Rate)} (hv : (Pfx.grp s mv j evs : P.Pfx).Valid f D)
    (h : (Pfx.seed s' : P.Pfx).endInput (P.readOut f D) =
      (Pfx.grp s mv j evs : P.Pfx).endInput (P.readOut f D)) : False := by
  have hne : evs ≠ [] := hv.1
  obtain ⟨p', a, hpr⟩ := P.exists_predRel (P.readOut f D) (s := s) (mv := mv) hne
  obtain ⟨-, hdom, hcap, ha⟩ := hpr.facts hL hv
  have hseedcap : (P.split ((Pfx.seed s' : P.Pfx).endInput (P.readOut f D))).2 =
      (P.seedBlock s').2 := by
    simp [Pfx.endInput]
  rw [h] at hseedcap
  rw [hcap] at hseedcap
  exact hnt (Or.inr (Or.inr ⟨_, hdom, a, ha, s', hseedcap.symm⟩))

/-- **Claim 2** (draft §7.8, Lemma D, with the extra hypothesis `GroupShapeDetermined`). If `D` is
not tangled, two `D`-valid prefixes that end at the same input are the same prefix. -/
theorem eqv_aux {L : ℕ} (hL : ∀ i : Fin k, P.chainLen i - 1 + absorbMax ≤ L)
    (hshape : P.GroupShapeDetermined) (hnt : ¬ P.Tangled f D L) :
    ∀ (a b : ℕ) (p q : P.Pfx), p.stage = a → p.len = b → p.Valid f D → q.Valid f D →
      p.endInput (P.readOut f D) = q.endInput (P.readOut f D) → p.Eqv q := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro p q hpa hpb hvp hvq hend
  have key : ∀ p' q' : P.Pfx, (p'.stage < p.stage ∨ (p'.stage = p.stage ∧ p'.len < p.len)) →
      p'.Valid f D → q'.Valid f D →
      p'.endInput (P.readOut f D) = q'.endInput (P.readOut f D) → p'.Eqv q' := by
    intro p' q' hlt hvp' hvq' he
    rcases hlt with hlt | ⟨hs, hl⟩
    · exact iha p'.stage (hpa ▸ hlt) p'.len p' q' rfl rfl hvp' hvq' he
    · exact ihb p'.len (hpb ▸ hl) p' q' (hs.trans hpa) rfl hvp' hvq' he
  cases p with
  | seed s =>
    cases q with
    | seed s' =>
      have h1 : P.seedBlock s = P.seedBlock s' := by
        have := congrArg P.split hend
        simpa [Pfx.endInput] using this
      exact P.seedBlock_injective h1
    | grp s' mv' j' evs' => exact (false_of_seed_endInput hL hnt hvq hend).elim
  | grp s mv j evs =>
    have hne : evs ≠ [] := hvp.1
    cases q with
    | seed s' => exact (false_of_seed_endInput hL hnt hvp hend.symm).elim
    | grp s' mv' j' evs' =>
      have hne' : evs' ≠ [] := hvq.1
      obtain ⟨p', a, hpr⟩ := P.exists_predRel (P.readOut f D) (s := s) (mv := mv) hne
      obtain ⟨q', b, hqr⟩ := P.exists_predRel (P.readOut f D) (s := s') (mv := mv') hne'
      obtain ⟨hvp', hdp, hcp, hap⟩ := hpr.facts hL hvp
      obtain ⟨hvq', hdq, hcq, hbq⟩ := hqr.facts hL hvq
      have hcapeq : (P.split (Pfx.endInput (P.readOut f D) (Pfx.grp s mv j evs))).2 =
          (P.split (Pfx.endInput (P.readOut f D) (Pfx.grp s' mv' j' evs'))).2 := by
        rw [hend]
      rw [hcp, hcq] at hcapeq
      by_cases hx : p'.endInput (P.readOut f D) = q'.endInput (P.readOut f D)
      · have hpq' := key p' q' hpr.lt hvp' hvq' hx
        by_cases hab : a = b
        · subst hab
          exact P.eqv_of_predRel hshape hpr hqr hvp hvq hpq' hend
        · exfalso
          apply hnt
          rw [← hx] at hcapeq
          rcases lt_or_gt_of_ne hab with hlt | hlt
          · exact Or.inl ⟨_, hdp, a, b, hlt, hbq, hcapeq⟩
          · exact Or.inl ⟨_, hdp, b, a, hlt, hap, hcapeq.symm⟩
      · exact (hnt (Or.inr (Or.inl ⟨_, hdp, _, hdq, hx, a, hap, b, hbq, hcapeq⟩))).elim

theorem Pfx.eqv_of_endInput_eq {L : ℕ} (hL : ∀ i : Fin k, P.chainLen i - 1 + absorbMax ≤ L)
    (hshape : P.GroupShapeDetermined) (hnt : ¬ P.Tangled f D L) {p q : P.Pfx}
    (hp : p.Valid f D) (hq : q.Valid f D)
    (h : p.endInput (P.readOut f D) = q.endInput (P.readOut f D)) : p.Eqv q :=
  P.eqv_aux hL hshape hnt _ _ p q rfl rfl hp hq h

theorem mem_dom_mono {D D' : S → Option S} (hD : DatabaseLE D D') {x : S} (hx : x ∈ P.dom D) :
    x ∈ P.dom D' := by
  obtain ⟨hnz, y, hy⟩ := P.mem_dom.mp hx
  exact P.mem_dom.mpr ⟨hnz, y, hD x y hy⟩

theorem outCap_mono {D D' : S → Option S} (hD : DatabaseLE D D') {x : S} (hx : x ∈ P.dom D) :
    P.outCap D' x = P.outCap D x := by
  obtain ⟨-, y, hy⟩ := P.mem_dom.mp hx
  simp [outCap, hy, hD x y hy]

/-- **Claim 1 (tangles).** Adding entries never removes a tangle. -/
theorem Tangled.mono {D D' : S → Option S} (hD : DatabaseLE D D') {L : ℕ}
    (h : P.Tangled f D L) : P.Tangled f D' L := by
  rcases h with ⟨x, hx, a, b, hab, hb, h⟩ | ⟨x₁, h₁, x₂, h₂, hne, a, ha, b, hb, h⟩ |
    ⟨x, hx, a, ha, h⟩
  · exact Or.inl ⟨x, P.mem_dom_mono hD hx, a, b, hab, hb, by
      rwa [P.outCap_mono hD hx]⟩
  · exact Or.inr (Or.inl ⟨x₁, P.mem_dom_mono hD h₁, x₂, P.mem_dom_mono hD h₂, hne, a, ha, b, hb, by
      rwa [P.outCap_mono hD h₁, P.outCap_mono hD h₂]⟩)
  · exact Or.inr (Or.inr ⟨x, P.mem_dom_mono hD hx, a, ha, by rwa [P.outCap_mono hD hx]⟩)

/-- **Reading congruence.** A prefix reads the function `π` only at its prior inputs. If `π` and
`π'` agree on a set `Q` that contains the zero-rate inputs and all prior inputs of the prefix, then
the replays, the blocks and capacity of the current group, the prior inputs and the ending input
agree. -/
theorem Pfx.congr_reading {π π' : S → S} (Q : S → Prop) (hag : ∀ x, Q x → π x = π' x)
    (hzero : ∀ x ∈ zeroRate P.split, Q x) (s : Stmt) (mv : ∀ i : Fin k, P.Msg i × P.Nonce i)
    (j : Fin k) (evs : List (ℕ × Rate))
    (hQ : ∀ x ∈ (Pfx.grp s mv j evs : P.Pfx).priorInputs π, Q x) :
    P.replayRoundsAux π' s mv j.val j.isLt.le = P.replayRoundsAux π s mv j.val j.isLt.le ∧
      P.grpBlocks π' s mv j = P.grpBlocks π s mv j ∧
      P.grpCap π' s mv j = P.grpCap π s mv j ∧
      (Pfx.grp s mv j evs : P.Pfx).priorInputs π' = (Pfx.grp s mv j evs : P.Pfx).priorInputs π ∧
      (Pfx.grp s mv j evs : P.Pfx).endInput π' = (Pfx.grp s mv j evs : P.Pfx).endInput π := by
  have hseed : Q (P.split.symm (P.seedBlock s)) := hQ _ (by rw [priorInputs_grp]; simp)
  have hg : ∀ x ∈ P.groupsInputs π s mv j.val, Q x :=
    fun x hx ↦ hQ x (by rw [priorInputs_grp]; simp [hx])
  obtain ⟨hrep, hgi⟩ := P.replayRoundsAux_congr Q hag hzero s mv hseed j.val j.isLt.le hg
  have hbl : P.grpBlocks π' s mv j = P.grpBlocks π s mv j := by
    simp only [grpBlocks]; rw [← hrep]
  have hcap : P.grpCap π' s mv j = P.grpCap π s mv j := by
    simp only [grpCap]; rw [← hrep]
  have hin : ∀ x ∈ absorbInputs P.split π (evsBlocks evs).dropLast (P.grpCap π s mv j),
      π x = π' x := fun x hx ↦ hag x (hQ x (by rw [priorInputs_grp]; simp [hx]))
  have hAbs := duplexAbsorbBlocks_congr P.split (evsBlocks evs).dropLast (P.grpCap π s mv j) hin
  have hAin := absorbInputs_congr P.split (evsBlocks evs).dropLast (P.grpCap π s mv j) hin
  refine ⟨hrep.symm, hbl, hcap, ?_, ?_⟩
  · rw [priorInputs_grp, priorInputs_grp, ← hgi, hcap, ← hAin]
  · rw [endInput_grp, endInput_grp, hcap, ← hAbs]

/-- **Claim 1 (valid prefixes).** A `D`-valid prefix is `D'`-valid for every extension `D'` of `D`,
and ends at the same input. -/
theorem Pfx.valid_mono {D D' : S → Option S} (hD : DatabaseLE D D') {p : P.Pfx}
    (hp : p.Valid f D) :
    p.Valid f D' ∧ p.endInput (P.readOut f D') = p.endInput (P.readOut f D) := by
  cases p with
  | seed s => exact ⟨trivial, rfl⟩
  | grp s mv j evs =>
    obtain ⟨hne, hnz, hpre, hgood⟩ := hp
    obtain ⟨-, hbl, -, hprior, hend⟩ := Pfx.congr_reading (P := P) (π := P.readOut f D)
      (π' := P.readOut f D') (Pfx.Good (P := P) D) (fun x hx ↦ P.readOut_eq_of_good f hD hx)
      (fun x hx ↦ Or.inl hx) s mv j evs hgood
    refine ⟨⟨hne, hnz, ?_, ?_⟩, hend⟩
    · rw [hbl]; exact hpre
    · intro x hx
      rw [hprior] at hx
      rcases hgood x hx with h | h
      · exact Or.inl h
      · exact Or.inr (P.mem_dom_mono hD h)

/-- A valid prefix reads only good inputs before its end. -/
theorem Pfx.Valid.good_prior {D : S → Option S} {p : P.Pfx} (hp : p.Valid f D) :
    ∀ y ∈ p.priorInputs (P.readOut f D), Pfx.Good (P := P) D y := by
  cases p with
  | seed s => simp [Pfx.priorInputs]
  | grp s mv j evs => exact hp.2.2.2

/-- **Reverse of Claim 1.** If a `D'`-valid prefix reads only inputs that are good for the smaller
database `D` before its end, it is `D`-valid, and ends at the same input. -/
theorem Pfx.valid_of_good {D D' : S → Option S} (hD : DatabaseLE D D') {p : P.Pfx}
    (hp : p.Valid f D') (hg : ∀ y ∈ p.priorInputs (P.readOut f D'), Pfx.Good (P := P) D y) :
    p.Valid f D ∧ p.endInput (P.readOut f D) = p.endInput (P.readOut f D') := by
  cases p with
  | seed s => exact ⟨trivial, rfl⟩
  | grp s mv j evs =>
    obtain ⟨hne, hnz, hpre, -⟩ := hp
    obtain ⟨-, hbl, -, hprior, hend⟩ := Pfx.congr_reading (P := P) (π := P.readOut f D')
      (π' := P.readOut f D) (Pfx.Good (P := P) D)
      (fun x hx ↦ (P.readOut_eq_of_good f hD hx).symm) (fun x hx ↦ Or.inl hx) s mv j evs hg
    refine ⟨⟨hne, hnz, ?_, ?_⟩, hend⟩
    · rw [hbl]; exact hpre
    · intro x hx
      rw [hprior] at hx
      exact hg x hx

/-- A family of escape predicates `Esc D p u` ("the prefix `p`, ending at an input recorded as `u`
in `D`, escapes") is **coherent** if it does not change when `D` grows and `p` stays valid. In
§7.8 the escape of a prefix at a group start depends on `D` only through the replay of its prior
inputs, which a valid prefix reads identically in every extension (see `EscapeAt`). -/
@[expose]
def EscCoherent (f : S → S) (Esc : (S → Option S) → P.Pfx → S → Prop) : Prop :=
  ∀ D D' : S → Option S, DatabaseLE D D' → ∀ p : P.Pfx, p.Valid f D → ∀ u, Esc D p u ↔ Esc D' p u

/-- A `D`-valid prefix that ends at a recorded input, whose recorded output satisfies `Esc D`: the
"escaping prefix" of Lemma D, with the escape predicate left abstract (`EscapeAt` is the one of
§7.8: the end is the start block of a doomed context and the group's output vector is bad). -/
@[expose]
def HasEscapingPrefix (f : S → S) (D : S → Option S) (Esc : (S → Option S) → P.Pfx → S → Prop) :
    Prop :=
  ∃ p : P.Pfx, p.Valid f D ∧ p.endInput (P.readOut f D) ∈ P.dom D ∧
    Esc D p ((D (p.endInput (P.readOut f D))).getD (p.endInput (P.readOut f D)))

/-- **Claim 1 (escaping prefixes).** Adding entries never removes an escaping prefix. -/
theorem HasEscapingPrefix.mono {D D' : S → Option S} (hD : DatabaseLE D D')
    {Esc : (S → Option S) → P.Pfx → S → Prop} (hcoh : P.EscCoherent f Esc)
    (h : P.HasEscapingPrefix f D Esc) : P.HasEscapingPrefix f D' Esc := by
  obtain ⟨p, hp, hdom, hesc⟩ := h
  obtain ⟨hp', hend⟩ := Pfx.valid_mono hD hp
  refine ⟨p, hp', by rw [hend]; exact P.mem_dom_mono hD hdom, ?_⟩
  rw [hend]
  obtain ⟨-, y, hy⟩ := P.mem_dom.mp hdom
  simp only [hy, hD _ y hy, Option.getD_some] at hesc ⊢
  exact (hcoh D D' hD p hp _).mp hesc

/-- **Claim 1.** The event "`D` is tangled, or has an escaping prefix" is increasing in `D`: this is
`P⁽¹⁾` of §7.8. -/
theorem tangled_or_escaping_mono {D D' : S → Option S} (hD : DatabaseLE D D') {L : ℕ}
    {Esc : (S → Option S) → P.Pfx → S → Prop} (hcoh : P.EscCoherent f Esc)
    (h : P.Tangled f D L ∨ P.HasEscapingPrefix f D Esc) :
    P.Tangled f D' L ∨ P.HasEscapingPrefix f D' Esc :=
  h.imp (Tangled.mono hD) (HasEscapingPrefix.mono hD hcoh)

end Claim2

/-! ## Claim 3: the outputs that create a tangle or a link -/

section Claim3

variable {f : S → S} {D : S → Option S}

/-- The `F`-orbit of `c` repeats within `L` steps (the cycle event of T1). -/
@[expose]
def CapCyclic (f : S → S) (L : ℕ) (c : Cap) : Prop :=
  ∃ a b : ℕ, a < b ∧ b ≤ L ∧ (capMap P.split f)^[a] c = (capMap P.split f)^[b] c

/-- The capacities that a new output's orbit must avoid to create no tangle (T2, T3): the
`F^b (cap (D x'))` for `x'` recorded and `b ≤ L`, and the seed capacities. -/
@[expose]
def tangleTargets (f : S → S) (D : S → Option S) (L : ℕ) (seedCaps : Finset Cap) : Finset Cap :=
  ((P.dom D ×ˢ Finset.range (L + 1)).image
      fun xb ↦ (capMap P.split f)^[xb.2] (P.outCap D xb.1)) ∪ seedCaps

/-- The input capacities of the recorded entries and of the new input `x`: a new output whose
orbit meets one of them within `L` steps *links* to a recorded entry. -/
@[expose]
def linkTargets (D : S → Option S) (x : S) : Finset Cap :=
  (insert x (P.dom D)).image fun x' ↦ (P.split x').2

theorem card_tangleTargets_le (f : S → S) (D : S → Option S) (L : ℕ) (seedCaps : Finset Cap) :
    (P.tangleTargets f D L seedCaps).card ≤ (P.dom D).card * (L + 1) + seedCaps.card := by
  unfold tangleTargets
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine Finset.card_image_le.trans ?_
  simp

theorem card_linkTargets_le (D : S → Option S) (x : S) :
    (P.linkTargets D x).card ≤ (P.dom D).card + 1 := by
  unfold linkTargets
  exact Finset.card_image_le.trans (Finset.card_insert_le _ _)

/-- All the capacities that matter for a new input `x`. -/
@[expose]
def newTargets (f : S → S) (D : S → Option S) (x : S) (L : ℕ) (seedCaps : Finset Cap) :
    Finset Cap :=
  P.tangleTargets f D L seedCaps ∪ P.linkTargets D x

theorem card_newTargets_le (f : S → S) (D : S → Option S) (x : S) (L : ℕ)
    (seedCaps : Finset Cap) :
    (P.newTargets f D x L seedCaps).card ≤ (P.dom D).card * (L + 2) + seedCaps.card + 1 := by
  unfold newTargets
  have h1 := P.card_tangleTargets_le f D L seedCaps
  have h2 := P.card_linkTargets_le D x
  have h3 := Finset.card_union_le (P.tangleTargets f D L seedCaps) (P.linkTargets D x)
  have h4 : (P.dom D).card * (L + 1) + (P.dom D).card = (P.dom D).card * (L + 2) := by ring
  omega

/-- **Lemma D, Claim 3 (counting part).** Let every depth-`L` in-tree of `capMap split f` have at
most `M` elements. At a new input `x`, the outputs `u` whose orbit meets, within `L` steps, a
capacity that creates a tangle (T2, T3) or a link number at most
`(|D| (L + 2) + s₀ + 1) M |Rate|`. -/
theorem card_badOutputs_newTargets_le (f : S → S) (D : S → Option S) (x : S) (L M : ℕ)
    (seedCaps : Finset Cap) (hM : ∀ c, (inTree P.split f L c).card ≤ M) :
    (badOutputs P.split f L (P.newTargets f D x L seedCaps)).card ≤
      ((P.dom D).card * (L + 2) + seedCaps.card + 1) * M * Fintype.card Rate :=
  (card_badOutputs_le P.split f L _ M hM).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (P.card_newTargets_le f D x L seedCaps)))

theorem mem_dom_update {x : S} (hx : (P.split x).1 ≠ 0) (u : S) {y : S} :
    y ∈ P.dom (Function.update D x (some u)) ↔ y = x ∨ y ∈ P.dom D := by
  rw [P.mem_dom, P.mem_dom]
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [hy]

theorem outCap_update_self (x u : S) :
    P.outCap (Function.update D x (some u)) x = (P.split u).2 := by
  simp [outCap]

theorem outCap_update_ne {x y : S} (hy : y ≠ x) (u : S) :
    P.outCap (Function.update D x (some u)) y = P.outCap D y := by
  simp [outCap, Function.update_of_ne hy]

/-- **Lemma D, Claim 3 (tangles).** If `D` is not tangled and adding `x ↦ u` tangles it, then the
orbit of `cap u` repeats within `L` steps (T1), or meets within `L` steps a capacity of
`tangleTargets` (T2, T3). -/
theorem tangled_update_imp {L : ℕ} {seedCaps : Finset Cap}
    (hseed : ∀ s, (P.seedBlock s).2 ∈ seedCaps) (hnt : ¬ P.Tangled f D L) {x : S}
    (hx : x ∉ P.dom D) (hxnz : (P.split x).1 ≠ 0) (u : S)
    (h : P.Tangled f (Function.update D x (some u)) L) :
    P.CapCyclic f L (P.split u).2 ∨
      u ∈ badOutputs P.split f L (P.tangleTargets f D L seedCaps) := by
  have hne : ∀ {y}, y ∈ P.dom D → y ≠ x := fun hy hyx ↦ hx (hyx ▸ hy)
  have hmem : ∀ (b : ℕ) (y : S), y ∈ P.dom D → b ≤ L →
      (capMap P.split f)^[b] (P.outCap D y) ∈ P.tangleTargets f D L seedCaps := by
    intro b y hy hb
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(y, b), ?_, rfl⟩)
    simp [hy, Nat.lt_succ_of_le hb]
  rcases h with ⟨y, hy, a, b, hab, hb, he⟩ | ⟨y₁, h₁, y₂, h₂, hne', a, ha, b, hb, he⟩ |
    ⟨y, hy, a, ha, hs⟩
  · rcases (P.mem_dom_update hxnz u).mp hy with rfl | hy
    · rw [P.outCap_update_self] at he
      exact Or.inl ⟨a, b, hab, hb, he⟩
    · rw [P.outCap_update_ne (hne hy)] at he
      exact (hnt (Or.inl ⟨y, hy, a, b, hab, hb, he⟩)).elim
  · rcases (P.mem_dom_update hxnz u).mp h₁ with rfl | k₁ <;>
      rcases (P.mem_dom_update hxnz u).mp h₂ with rfl | k₂
    · exact (hne' rfl).elim
    · rw [P.outCap_update_self, P.outCap_update_ne (hne k₂)] at he
      exact Or.inr ((mem_badOutputs _ _ _ _ _).mpr ⟨a, ha, he ▸ hmem b _ k₂ hb⟩)
    · rw [P.outCap_update_self, P.outCap_update_ne (hne k₁)] at he
      exact Or.inr ((mem_badOutputs _ _ _ _ _).mpr ⟨b, hb, he ▸ hmem a _ k₁ ha⟩)
    · rw [P.outCap_update_ne (hne k₁), P.outCap_update_ne (hne k₂)] at he
      exact (hnt (Or.inr (Or.inl ⟨y₁, k₁, y₂, k₂, hne', a, ha, b, hb, he⟩))).elim
  · rcases (P.mem_dom_update hxnz u).mp hy with rfl | hy
    · rw [P.outCap_update_self] at hs
      obtain ⟨s, hs⟩ := hs
      exact Or.inr ((mem_badOutputs _ _ _ _ _).mpr
        ⟨a, ha, Finset.mem_union_right _ (hs ▸ hseed s)⟩)
    · rw [P.outCap_update_ne (hne hy)] at hs
      exact (hnt (Or.inr (Or.inr ⟨y, hy, a, ha, hs⟩))).elim

end Claim3

end DuplexGrindingProtocol

end Quantum
