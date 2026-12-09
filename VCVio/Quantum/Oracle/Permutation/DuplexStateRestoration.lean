/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import VCVio.Quantum.Oracle.Classical
public import VCVio.Quantum.Oracle.Permutation.Compressed
public import VCVio.Quantum.Oracle.Permutation.Model

/-!
# Chained duplex-sponge squeeze queries and state restoration in the QRPM (Q2)

This module formalizes the overwrite-mode duplex-sponge squeeze chain and quantum
state-restoration experiment over a two-sided permutation oracle `qrpmSpec (Rate × Cap)`,
capturing open lemma Q2 of Aria Naraghi's post-quantum soundness analysis for leanVM
(`https://ethresear.ch/t/26382`, §§6 & 8;
`https://github.com/aryaethn/leanvm-pq-soundness`, §§7.3–7.6):

* `Quantum.duplexChain`: deterministic length-`m` overwrite duplex squeeze sequence over any
  state permutation `π : Rate × Cap → Rate × Cap`: link `0` queries `π (r₀, c₀)` and each
  subsequent link `j + 1` overwrites the rate with `0` and feeds the previous capacity
  `(0, y_j.2)`.
* `Quantum.duplexDatabaseChain`: partial-database evaluation of a duplex squeeze chain over
  `PermDatabase (Rate × Cap)`.
* `Quantum.duplexChainQComp`: the `m`-query quantum program in `qrpmSpec (Rate × Cap)`
  executing `duplexChain` via `.forward` calls, proved lossless and `IsTotalQueryBound m`.
* `Quantum.DuplexGrindingProtocol`: an interactive `k`-group grinding protocol instantiated over
  the duplex sponge (nonzero group-start rates matching `PQBridge.lean` lemma L7, per-group
  chain lengths `chainLen i ≥ 1`, first-link PoW check `grindOk`, and RBR/grinding escape bound
  `epsStar`).
* `Quantum.q2_duplex_state_restoration_target`: **open target statement (left as `sorry`)**
  asserting that the QRPM state-restoration advantage of any `t`-query quantum adversary is
  bounded by `c₁ (t + k + 1)(t + k) ε*` plus lower-order challenge, capacity, and CM26
  simulation terms, with leading state-restoration loss **independent of chain lengths `m_i`**.

## References

* Aria Naraghi, *Post-quantum soundness of leanVM* (`https://ethresear.ch/t/26382`;
  `https://github.com/aryaethn/leanvm-pq-soundness`), §4 Lemma G, §5 Lemma C1, §7.4 K5, §7.6 Q2.
* `PQBridge.lean`
  ([aryaethn/leanVM](https://github.com/aryaethn/leanVM/blob/fa8ac52eba602f13874bc84b629cae4094363dcb/formal/lean_vm/LeanVM/Protocol/PQBridge.lean)),
  Lemma L7 (`group_start_block`).
* Chiesa, Di, Hu, and Zheng, ePrint 2025/2166, §6 (state restoration).
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v w

namespace Quantum

/-! ## Overwrite duplex-sponge squeeze chains -/

section DuplexChain

variable {Rate Cap : Type}

/-- Evaluate a length-`m` overwrite-mode duplex squeeze chain along `π : Rate × Cap → Rate × Cap`,
starting at `(r₀, c₀)` and overwriting the rate with `0` before every subsequent call `2..m`. -/
@[expose]
def duplexChain [Zero Rate] (π : Rate × Cap → Rate × Cap) :
    ℕ → Rate × Cap → List (Rate × Cap)
  | 0, _ => []
  | m + 1, x =>
    let y := π x
    y :: duplexChain π m (0, y.2)

@[simp]
theorem duplexChain_zero [Zero Rate] (π : Rate × Cap → Rate × Cap) (x : Rate × Cap) :
    duplexChain π 0 x = [] :=
  rfl

@[simp]
theorem duplexChain_one [Zero Rate] (π : Rate × Cap → Rate × Cap) (x : Rate × Cap) :
    duplexChain π 1 x = [π x] :=
  rfl

theorem duplexChain_succ [Zero Rate] (π : Rate × Cap → Rate × Cap) (m : ℕ) (x : Rate × Cap) :
    duplexChain π (m + 1) x = π x :: duplexChain π m (0, (π x).2) :=
  rfl

/-- A length-`m` duplex chain always returns `m` state outputs. -/
@[simp]
theorem duplexChain_length [Zero Rate] (π : Rate × Cap → Rate × Cap) (m : ℕ) (x : Rate × Cap) :
    (duplexChain π m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [duplexChain_succ, ih]

/-- Evaluate a length-`m` duplex chain inside a partial permutation database
`D : PermDatabase (Rate × Cap)`, returning `none` if any link is missing. -/
@[expose]
def duplexDatabaseChain [Zero Rate] (D : PermDatabase (Rate × Cap)) :
    ℕ → Rate × Cap → Option (List (Rate × Cap))
  | 0, _ => some []
  | m + 1, x => do
    let y ← D.apply x
    let rest ← duplexDatabaseChain D m (0, y.2)
    pure (y :: rest)

/-- Against a complete permutation database `PermDatabase.ofPerm φ`, database-chain evaluation
agrees with `duplexChain φ`. -/
theorem duplexDatabaseChain_ofPerm [Zero Rate] (φ : Equiv.Perm (Rate × Cap))
    (m : ℕ) (x : Rate × Cap) :
    duplexDatabaseChain (PermDatabase.ofPerm φ) m x = some (duplexChain φ m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    unfold duplexDatabaseChain
    rw [show (PermDatabase.ofPerm φ).apply x = some (φ x) from PermDatabase.ofPerm_apply φ x]
    simp [duplexChain_succ, ih]

/-- Absorb a list of blocks through `π` starting from capacity `cap`. -/
@[expose]
def duplexAbsorbBlocks (π : Rate × Cap → Rate × Cap) (blocks : List Rate) (cap : Cap) : Cap :=
  blocks.foldl (fun c r ↦ (π (r, c)).2) cap

@[simp]
theorem duplexAbsorbBlocks_nil (π : Rate × Cap → Rate × Cap) (cap : Cap) :
    duplexAbsorbBlocks π [] cap = cap :=
  rfl

@[simp]
theorem duplexAbsorbBlocks_cons (π : Rate × Cap → Rate × Cap) (r : Rate) (rs : List Rate)
    (cap : Cap) :
    duplexAbsorbBlocks π (r :: rs) cap = duplexAbsorbBlocks π rs (π (r, cap)).2 :=
  rfl

/-! ### Quantum query program for a chained duplex squeeze -/

variable [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]

/-- A single classical forward query to `qrpmSpec S`: prepare `|(x, 0)⟩`, call `.forward`,
measure the response `S` in the computational basis, and return it. -/
@[expose]
noncomputable def permForwardQuery {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (x : S) : QComp (qrpmSpec S) (QReg.of Unit) (QReg.of Unit) S :=
  (QComp.act (B := QReg.of (S × S))
      (DSubInstrument.classical (B := fun _ ↦ S × S) (fun _ : Unit ↦ ())
        (fun _ ↦ (x, (0 : S))))).bind fun _ ↦
    (QuantumComp₂.query (L := LocalSig.instruments) (spec := qrpmSpec S)
        PermutationPort.forward (QReg.of Unit) (Equiv.prodPUnit (S × S)).symm).bind fun _ ↦
      QComp.act (A := QReg.of ((S × S) × Unit))
        (DSubInstrument.classical (B := fun _ ↦ Unit) (fun m : (S × S) × Unit ↦ m.1.2)
          (fun _ ↦ ()))

theorem lossless_permForwardQuery {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (x : S) : (permForwardQuery x).Lossless .instruments :=
  QuantumComp₂.lossless_bind (QComp.lossless_act (DSubInstrument.lossless_classical _ _)) fun _ ↦
    QuantumComp₂.lossless_bind (QuantumComp₂.lossless_query _ _ _) fun _ ↦
      QComp.lossless_act (DSubInstrument.lossless_classical _ _)

private theorem isTotalQueryBound_act {spec : QuantumOracleSpec.{u, v}} {A B : QReg}
    {α : Type w} (p : SubInstrument A B α) :
    (QComp.act (spec := spec) p).IsTotalQueryBound 0 := by
  unfold QComp.act QuantumComp₂.primBind
  exact (QuantumComp.isTotalQueryBound_primBind_iff _ _ 0).mpr fun _ ↦
    QuantumComp.isTotalQueryBound_pure _ 0

private theorem isTotalQueryBound_bind₂ {L : LocalSig.{u, v}}
    {spec : QuantumOracleSpec.{0, 0}} {A B C : QReg} {α β : Type w}
    {x : QuantumComp₂ L spec A B α} {k : α → QuantumComp₂ L spec B C β} {n m : ℕ}
    (hx : x.IsTotalQueryBound n) (hk : ∀ a, (k a).IsTotalQueryBound m) :
    (x.bind k).IsTotalQueryBound (n + m) := by
  induction x using QuantumComp₂.inductionOn generalizing n with
  | pure _ a =>
    rw [QuantumComp₂.pure_bind]
    exact (hk a).mono (Nat.le_add_left m n)
  | primBind _ _ o f ih =>
    rw [QuantumComp₂.primBind_bind]
    have hx' : ∀ b, (f b).IsTotalQueryBound n :=
      (QuantumComp.isTotalQueryBound_primBind_iff o f n).mp hx
    exact (QuantumComp.isTotalQueryBound_primBind_iff o (fun b ↦ (f b).bind k) (n + m)).mpr
      fun b ↦ ih b (hx' b) hk
  | queryBind _ _ i E ℓ f ih =>
    rw [QuantumComp₂.queryBind_bind]
    have hx' : 0 < n ∧ ∀ r, (f r).IsTotalQueryBound (n - 1) :=
      (QuantumComp.isTotalQueryBound_queryBind_iff i E ℓ f n).mp hx
    refine (QuantumComp.isTotalQueryBound_queryBind_iff i E ℓ (fun r ↦ (f r).bind k)
      (n + m)).mpr ⟨Nat.add_pos_left hx'.1 m, fun r ↦ ?_⟩
    rw [Nat.sub_add_comm (Nat.succ_le_of_lt hx'.1)]
    exact ih r (hx'.2 r) hk

theorem isTotalQueryBound_permForwardQuery {S : Type} [Fintype S] [DecidableEq S]
    [AddCommGroup S] (x : S) : (permForwardQuery x).IsTotalQueryBound 1 := by
  rw [permForwardQuery, QComp.isTotalQueryBound_act_bind_iff]
  intro _
  refine (QuantumComp₂.isTotalQueryBound_query_bind_iff _ _ _ _ 1).mpr ⟨Nat.one_pos, fun _ ↦ ?_⟩
  exact isTotalQueryBound_act _

/-- A length-`m` chained duplex-sponge squeeze over `qrpmSpec (Rate × Cap)` starting at `(r₀, c₀)`,
using `m` forward permutation calls. -/
@[expose]
noncomputable def duplexChainQComp : ℕ → Rate × Cap →
    QComp (qrpmSpec (Rate × Cap)) (QReg.of Unit) (QReg.of Unit) (List (Rate × Cap))
  | 0, _ => QuantumComp₂.pure []
  | m + 1, x =>
    (permForwardQuery x).bind fun y ↦
      (duplexChainQComp m (0, y.2)).map fun rest ↦ y :: rest

theorem lossless_duplexChainQComp (m : ℕ) (x : Rate × Cap) :
    (duplexChainQComp m x).Lossless .instruments := by
  induction m generalizing x with
  | zero => exact QuantumComp₂.lossless_pure []
  | succ m ih =>
    refine QuantumComp₂.lossless_bind (lossless_permForwardQuery x) fun y ↦ ?_
    rw [QuantumComp₂.map_eq_bind_pure]
    exact QuantumComp₂.lossless_bind (ih (0, y.2)) fun _ ↦ QuantumComp₂.lossless_pure _

theorem isTotalQueryBound_duplexChainQComp (m : ℕ) (x : Rate × Cap) :
    (duplexChainQComp m x).IsTotalQueryBound m := by
  induction m generalizing x with
  | zero => exact QuantumComp.isTotalQueryBound_pure _ 0
  | succ m ih =>
    rw [duplexChainQComp, Nat.add_comm m 1]
    exact isTotalQueryBound_bind₂ (isTotalQueryBound_permForwardQuery x) fun y ↦ by
      rw [QuantumComp₂.map_eq_bind_pure, ← Nat.add_zero m]
      exact isTotalQueryBound_bind₂ (ih (0, y.2)) fun _ ↦ QuantumComp.isTotalQueryBound_pure _ 0

end DuplexChain

/-! ## Duplex-sponge grinding protocol and quantum state restoration -/

section StateRestoration

/-- A `k`-group interactive grinding protocol compiled through an overwrite-mode duplex sponge
over `Rate × Cap`.

Each group `i : Fin k` absorbs `Msg i` and a PoW nonce `Nonce i` ending in a **nonzero**
group-start rate block (`startRate_ne_zero`, matching `PQBridge.lean` lemma L7), then executes a
length-`chainLen i` chained duplex squeeze (`chainLen_pos : 1 ≤ chainLen i`), checks grinding on
the first block `grindOk i n y₀`, and extracts a challenge in `Chal i`. -/
structure DuplexGrindingProtocol (Rate Cap Stmt : Type) (k absorbMax : ℕ)
    [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
    [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap] where
  /-- Number of permutation calls `m_i ≥ 1` in group `i`'s duplex squeeze chain. -/
  chainLen : Fin k → ℕ
  /-- Every group makes at least one squeeze permutation call. -/
  chainLen_pos : ∀ i, 1 ≤ chainLen i
  /-- Prover messages at each round. -/
  Msg : Fin k → Type
  /-- Proof-of-work nonces supplied at each round. -/
  Nonce : Fin k → Type
  /-- Challenge alphabet at each round. -/
  Chal : Fin k → Type
  /-- Final prover message after all `k` challenge groups. -/
  FinalMsg : Type
  chalFintype : ∀ i, Fintype (Chal i)
  chalDecidableEq : ∀ i, DecidableEq (Chal i)
  /-- Minimum challenge space cardinality `2^{r_min} ≤ |Chal i|`. -/
  minChalSize : ℕ
  minChalSize_pos : 0 < minChalSize
  card_chal_ge : ∀ i, minChalSize ≤ @Fintype.card (Chal i) (chalFintype i)
  /-- Protocol state contexts from stage `0` through `Fin.last k`. -/
  Context : Fin (k + 1) → Type
  /-- Projected statement from any stage context. -/
  statement : (stage : Fin (k + 1)) → Context stage → Stmt
  /-- Initial context holding only `stmt`. -/
  initialContext : Stmt → Context 0
  /-- Extend context by one prover message and verifier challenge. -/
  extend : (i : Fin k) → Context i.castSucc → Msg i → Chal i → Context i.succ
  statement_initial (stmt : Stmt) : statement 0 (initialContext stmt) = stmt
  statement_extend (i : Fin k) (ctx : Context i.castSucc) (m : Msg i) (c : Chal i) :
    statement i.succ (extend i ctx m c) = statement i.castSucc ctx
  /-- Language non-membership / bad-statement predicate. -/
  BadStmt : Stmt → Prop
  /-- Round-by-round doomed state predicate (CDHZ Definition 3.4). -/
  doomed : (stage : Fin (k + 1)) → Context stage → Prop
  /-- Seed permutation input block for `stmt` (nonzero rate, encoding the initial statement). -/
  seedBlock : Stmt → Rate × Cap
  seedRate_ne_zero : ∀ stmt, (seedBlock stmt).1 ≠ 0
  seedBlock_injective : Function.Injective seedBlock
  /-- Absorbed prefix blocks `(extraBlocks, startRate)` for `(i, ctx, m, n)`. -/
  absorbGroup : (i : Fin k) → Context i.castSucc → Msg i → Nonce i → List Rate × Rate
  /-- Every group-start block carries a nonzero rate (`PQBridge.lean` lemma L7). -/
  startRate_ne_zero : ∀ i ctx m n, (absorbGroup i ctx m n).2 ≠ 0
  /-- At each prefix context, `(m, n) ↦ absorbGroup i ctx m n` is injective. -/
  absorbGroup_injective : ∀ i ctx,
    Function.Injective (fun p : Msg i × Nonce i ↦ absorbGroup i ctx p.1 p.2)
  /-- Number of extra prefix absorb blocks per group is bounded by `absorbMax`. -/
  absorbGroup_length_le : ∀ i ctx m n, (absorbGroup i ctx m n).1.length ≤ absorbMax
  /-- Challenge extraction from the `chainLen i` squeezed state outputs. -/
  extractChallenge : (i : Fin k) → (Fin (chainLen i) → Rate × Cap) → Chal i
  /-- Grinding predicate checked on the first block `y₀` of the group's squeeze chain. -/
  grindOk : (i : Fin k) → Nonce i → Rate × Cap → Bool
  /-- Deterministic final verifier decision. -/
  verify : Context (Fin.last k) → FinalMsg → Bool
  /-- RBR clause (initial): bad statements start doomed. -/
  initial_doomed : ∀ stmt, BadStmt stmt → doomed 0 (initialContext stmt)
  /-- RBR clause (terminal): an accepting bad statement cannot end doomed. -/
  accept_not_doomed : ∀ ctx fm, BadStmt (statement (Fin.last k) ctx) →
    verify ctx fm = true → ¬ doomed (Fin.last k) ctx

namespace DuplexGrindingProtocol

variable {Rate Cap Stmt : Type} {k absorbMax : ℕ}
  [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
  (P : DuplexGrindingProtocol Rate Cap Stmt k absorbMax)

/-- Prover transcript supplied to the duplex verifier: message/nonce per group and final message. -/
structure Claim where
  /-- Claimed statement. -/
  stmt : Stmt
  /-- Message and grinding nonce at each group. -/
  moves : ∀ i : Fin k, P.Msg i × P.Nonce i
  /-- Final prover message. -/
  finalMsg : P.FinalMsg

open Classical in
/-- Per-round RBR escape + grinding bound `ε*`: over uniform independent squeeze vectors
`ys : Fin (P.chainLen i) → Rate × Cap`, from any doomed prefix context and any `(m, n)`, the
probability that `grindOk i n (ys 0)` passes AND the next context escapes `doomed` is at most
`epsStar` (`Lemma G`: `2^{-b_i} ε_i ≤ ε*`). -/
@[expose]
def IsRBREscapeBounded (epsStar : ℝ≥0∞) : Prop :=
  ∀ (i : Fin k) (ctx : P.Context i.castSucc), P.doomed i.castSucc ctx →
    ∀ (m : P.Msg i) (n : P.Nonce i),
      ((Finset.univ.filter fun ys : Fin (P.chainLen i) → Rate × Cap ↦
        P.grindOk i n (ys ⟨0, P.chainLen_pos i⟩) = true ∧
          ¬ P.doomed i.succ (P.extend i ctx m (P.extractChallenge i ys))).card : ℝ≥0∞) /
          Fintype.card (Fin (P.chainLen i) → Rate × Cap) ≤ epsStar

@[expose]
def replayRoundsAux (φ : Equiv.Perm (Rate × Cap)) (stmt : Stmt)
    (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) :
    (j : ℕ) → (hj : j ≤ k) → P.Context ⟨j, Nat.lt_succ_of_le hj⟩ × Cap × Bool
  | 0, _ => (P.initialContext stmt, (φ (P.seedBlock stmt)).2, true)
  | j + 1, hj =>
    let prev := replayRoundsAux φ stmt moves j (Nat.le_of_lt hj)
    let i : Fin k := ⟨j, hj⟩
    let ctx : P.Context i.castSucc := prev.1
    let cap : Cap := prev.2.1
    let ok : Bool := prev.2.2
    let mn := moves i
    let grp := P.absorbGroup i ctx mn.1 mn.2
    let cap' := duplexAbsorbBlocks φ grp.1 cap
    let ys := duplexChain φ (P.chainLen i) (grp.2, cap')
    have hlen : ys.length = P.chainLen i := duplexChain_length φ _ _
    have hpos : 0 < ys.length := by rw [hlen]; exact P.chainLen_pos i
    let y₀ := ys[0]'hpos
    let chal := P.extractChallenge i fun idx ↦ ys[idx.1]'(by rw [hlen]; exact idx.isLt)
    let nextCtx : P.Context i.succ := P.extend i ctx mn.1 chal
    let nextCap : Cap := (ys[ys.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2
    (nextCtx, nextCap, ok && P.grindOk i mn.2 y₀)

/-- Replay all `k` rounds of the duplex-sponge verifier against `φ : Equiv.Perm (Rate × Cap)` and
return the final context, final capacity, and conjunction of all first-link grinding checks. -/
@[expose]
def replayRounds (φ : Equiv.Perm (Rate × Cap)) (stmt : Stmt)
    (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) :
    P.Context (Fin.last k) × Cap × Bool :=
  replayRoundsAux P φ stmt moves k le_rfl

/-- Deterministic verifier decision on a state-restoration claim `(stmt, moves, finalMsg)` against
the permutation `φ : Equiv.Perm (Rate × Cap)`. -/
@[expose]
def duplexStateRestorationVerify (φ : Equiv.Perm (Rate × Cap)) (claim : P.Claim) : Bool :=
  let res := P.replayRounds φ claim.stmt claim.moves
  res.2.2 && P.verify res.1 claim.finalMsg

/-- State-restoration advantage in the QRPM (`qrpmSpec (Rate × Cap)`): probability that a quantum
adversary `𝒜` outputs a bad statement together with a transcript whose duplex replay passes all
grinding checks and `P.verify`. -/
@[expose]
noncomputable def stateRestorationAdvantage {A : QReg} {W : QReg → Type w}
    (𝒜 : QuantumComp LocalSig.instruments.{v} (qrpmSpec (Rate × Cap)) W A)
    (out : (Σ u, W u) → P.Claim) (ρ : SubState A) : ℝ≥0∞ :=
  qrpmEvalDistMap .instruments 𝒜 ρ (fun φ p ↦
    let c := out p
    P.BadStmt c.stmt ∧ P.duplexStateRestorationVerify φ c = true) {True}

/-- Total permutation calls made by the duplex verifier replay across seed, absorbed prefix blocks,
and chained squeezes. -/
@[expose]
def verifierCallCount : ℕ :=
  1 + k * absorbMax + ∑ i : Fin k, P.chainLen i

/-- State-restoration error bound for Q2:
`c₁ (t + k + 1)(t + k) ε* + c₂ (t + k + 1) k / minChalSize + c₃ T³ / |Cap| + cm26SimError(N, 2T)`.
Crucially, `c₁ (t + k + 1)(t + k) ε*` and `c₂ (t + k + 1) k / minChalSize` do not depend on the
squeeze chain lengths `P.chainLen i`; chain lengths enter only inside `T = t + verifierCallCount`
in the lower-order capacity and simulation terms. -/
@[expose]
noncomputable def stateRestorationError (c₁ c₂ c₃ : ℝ) (epsStar : ℝ≥0∞) (t : ℕ) : ℝ≥0∞ :=
  let T := t + P.verifierCallCount
  min 1 (ENNReal.ofReal c₁ * (t + k + 1 : ℕ) * (t + k : ℕ) * epsStar +
    ENNReal.ofReal c₂ * ((t + k + 1) * k : ℕ) / P.minChalSize +
    ENNReal.ofReal c₃ * (T ^ 3 : ℕ) / Fintype.card Cap +
    cm26SimError (Fintype.card (Rate × Cap)) (2 * T))

@[simp]
theorem stateRestorationError_le_one (c₁ c₂ c₃ : ℝ) (epsStar : ℝ≥0∞) (t : ℕ) :
    P.stateRestorationError c₁ c₂ c₃ epsStar t ≤ 1 :=
  min_le_left _ _

end DuplexGrindingProtocol

/-- **Target (Q2): length-independent quantum state-restoration bound for chained duplex squeezes
in the QRPM.**

There exist universal constants `c₁, c₂, c₃ > 0` such that for every finite `Rate`, `Cap`, `Stmt`,
every duplex-grinding protocol `P` with nonzero group-start rates and per-group escape+grind
error `epsStar`, and every `t`-query quantum adversary `𝒜` against `qrpmSpec (Rate × Cap)`, the
QRPM state-restoration advantage is bounded by `P.stateRestorationError c₁ c₂ c₃ epsStar t`, whose
leading `(t + k + 1)(t + k) epsStar` term does not grow with the chain lengths `P.chainLen i`
(`https://ethresear.ch/t/26382` §6 & §8; `https://github.com/aryaethn/leanvm-pq-soundness`
§7.6 Q2). -/
theorem q2_duplex_state_restoration_target :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (Rate Cap Stmt : Type) [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
        [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
        {k absorbMax : ℕ} (P : DuplexGrindingProtocol Rate Cap Stmt k absorbMax)
        (epsStar : ℝ≥0∞), P.IsRBREscapeBounded epsStar →
        ∀ (t : ℕ) {A : QReg} {W : QReg → Type w}
          (𝒜 : QuantumComp LocalSig.instruments.{v} (qrpmSpec (Rate × Cap)) W A)
          (out : (Σ u, W u) → P.Claim) (ρ : SubState A),
          𝒜.IsTotalQueryBound t →
          P.stateRestorationAdvantage 𝒜 out ρ ≤
            P.stateRestorationError c₁ c₂ c₃ epsStar t := by
  sorry

end StateRestoration

end Quantum
