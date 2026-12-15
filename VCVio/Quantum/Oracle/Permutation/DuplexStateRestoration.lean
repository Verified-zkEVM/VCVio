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
# Chained duplex-sponge squeeze queries and state restoration (Q2)

This module formalizes the overwrite-mode duplex-sponge squeeze chain and quantum
state-restoration experiments over a unified permutation state `S` equipped with
`split : S ≃ Rate × Cap`, capturing open lemma Q2 of Aria Naraghi's post-quantum soundness analysis
for leanVM (`https://ethresear.ch/t/26382`, §§6 & 8;
`https://github.com/aryaethn/leanvm-pq-soundness`, §§7.3–7.6):

* `Quantum.duplexChain`: deterministic length-`m` overwrite duplex squeeze sequence over any
  state transition `π : S → S` and splitting `split : S ≃ Rate × Cap`: link `0` queries `π x`,
  and each subsequent link `j + 1` overwrites the rate with `0` and feeds the previous capacity
  `split.symm (0, (split y_j).2)`.
* `Quantum.duplexDatabaseChain`: partial-database evaluation of a duplex squeeze chain over
  `PermDatabase S`.
* `Quantum.duplexChainQComp`: the `m`-query quantum program in `qrpmSpec S` executing
  `duplexChain` via `.forward` calls, proved lossless and `IsTotalQueryBound m`.
* `Quantum.DuplexGrindingProtocol`: an interactive `k`-group grinding protocol instantiated over
  `split : S ≃ Rate × Cap` (nonzero group-start rates matching `PQBridge.lean` lemma L7, per-group
  chain lengths `chainLen i ≥ 1`, first-link PoW check `grindOk`, and RBR/grinding escape bound
  `epsStar`).
* `Quantum.q2_duplex_state_restoration_target`: **open target statement (left as `sorry`)** in the
  two-sided QRPM (`qrpmSpec S`), whose leading `c₁ (t + k + 1)(t + k) ε*` term is **independent of
  chain lengths `m_i`**.
* `Quantum.q2_duplex_state_restoration_qrom_target`: **open target statement (left as `sorry`)**
  for the same `DuplexGrindingProtocol` against a forward-only full-state random function `S → S`
  over `qromSpec S S`, separating the chain argument from inverse queries (e.g. via a direct
  compressed-function-oracle argument or quantum sponge indifferentiability, ePrint 2019/428).

## Standalone soundness vs. composition notes

* **Soundness vs. knowledge soundness:** Both standalone Q2 targets above assert **plain soundness**
  (`BadStmt` / `doomed`) with an **oracle-free** `verify : Context (Fin.last k) → FinalMsg → Bool`.
  The composed end-to-end leanVM theorem (CDHZ Thm. 11.3 in the QRPM, Theorem `A_P`) upgrades
  `doomed` to **knowledge soundness** using `KState` from `PQBridge.lean` and equips the terminal
  decision with an **oracle-querying verifier** (`q_V ≤ 13708` Merkle path checks against the same
  `qrpmSpec S`).
* **Unified state and cross-sponge domain separation:** Stating Q1b and Q2 over a single state `S`
  (Keccak-`f[1600]`) with two splits (`1088/512` for Keccak-256 and `1024/576` for the transcript
  duplex) places both sponges on one shared `qrpmSpec S` oracle. The composed theorem additionally
  requires cross-sponge domain separation (disjoint permutation inputs up to capacity hits) between
  the Keccak-256 Merkle/IV sponge and the transcript duplex sponge.

## References

* Aria Naraghi, *Post-quantum soundness of leanVM* (`https://ethresear.ch/t/26382`;
  `https://github.com/aryaethn/leanvm-pq-soundness`), §4 Lemma G, §5 Lemma C1, §7.4 K5, §7.6 Q2.
* `PQBridge.lean`
  ([aryaethn/leanVM](https://github.com/aryaethn/leanVM/blob/fa8ac52eba602f13874bc84b629cae4094363dcb/formal/lean_vm/LeanVM/Protocol/PQBridge.lean)),
  Lemma L7 (`group_start_block`) and `KState`.
* Chiesa, Di, Hu, and Zheng, ePrint 2025/2166, §6 (state restoration) and Theorem 11.3.
* Czajkowski, Majenz, Schaffner, and Zur, ePrint 2019/428 (quantum sponge indifferentiability).
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v w

namespace Quantum

/-! ## Overwrite duplex-sponge squeeze chains -/

section DuplexChain

variable {S Rate Cap : Type}

/-- Evaluate a length-`m` overwrite-mode duplex squeeze chain along `π : S → S` and state splitting
`split : S ≃ Rate × Cap`, starting at `x : S` and overwriting the rate with `0` before every
subsequent call `2..m`. -/
@[expose]
def duplexChain (split : S ≃ Rate × Cap) [Zero Rate] (π : S → S) :
    ℕ → S → List (Rate × Cap)
  | 0, _ => []
  | m + 1, x =>
    let y := split (π x)
    y :: duplexChain split π m (split.symm (0, y.2))

@[simp]
theorem duplexChain_zero (split : S ≃ Rate × Cap) [Zero Rate] (π : S → S) (x : S) :
    duplexChain split π 0 x = [] :=
  rfl

@[simp]
theorem duplexChain_one (split : S ≃ Rate × Cap) [Zero Rate] (π : S → S) (x : S) :
    duplexChain split π 1 x = [split (π x)] :=
  rfl

theorem duplexChain_succ (split : S ≃ Rate × Cap) [Zero Rate] (π : S → S) (m : ℕ) (x : S) :
    duplexChain split π (m + 1) x =
      split (π x) :: duplexChain split π m (split.symm (0, (split (π x)).2)) :=
  rfl

/-- A length-`m` duplex chain always returns `m` split `(Rate × Cap)` outputs. -/
@[simp]
theorem duplexChain_length (split : S ≃ Rate × Cap) [Zero Rate] (π : S → S) (m : ℕ) (x : S) :
    (duplexChain split π m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [duplexChain_succ, ih]

/-- Evaluate a length-`m` duplex chain inside a partial permutation database
`D : PermDatabase S`, returning `none` if any link is missing. -/
@[expose]
def duplexDatabaseChain (split : S ≃ Rate × Cap) [Zero Rate] (D : PermDatabase S) :
    ℕ → S → Option (List (Rate × Cap))
  | 0, _ => some []
  | m + 1, x => do
    let yRaw ← D.apply x
    let y := split yRaw
    let rest ← duplexDatabaseChain split D m (split.symm (0, y.2))
    pure (y :: rest)

/-- Against a complete permutation database `PermDatabase.ofPerm φ`, database-chain evaluation
agrees with `duplexChain split φ`. -/
theorem duplexDatabaseChain_ofPerm (split : S ≃ Rate × Cap) [Zero Rate] (φ : Equiv.Perm S)
    (m : ℕ) (x : S) :
    duplexDatabaseChain split (PermDatabase.ofPerm φ) m x = some (duplexChain split φ m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    unfold duplexDatabaseChain
    rw [show (PermDatabase.ofPerm φ).apply x = some (φ x) from PermDatabase.ofPerm_apply φ x]
    simp [duplexChain_succ, ih]

/-- Absorb a list of blocks through `π : S → S` along `split : S ≃ Rate × Cap`, starting from
capacity `cap`. -/
@[expose]
def duplexAbsorbBlocks (split : S ≃ Rate × Cap) (π : S → S) (blocks : List Rate) (cap : Cap) :
    Cap :=
  blocks.foldl (fun c r ↦ (split (π (split.symm (r, c)))).2) cap

@[simp]
theorem duplexAbsorbBlocks_nil (split : S ≃ Rate × Cap) (π : S → S) (cap : Cap) :
    duplexAbsorbBlocks split π [] cap = cap :=
  rfl

@[simp]
theorem duplexAbsorbBlocks_cons (split : S ≃ Rate × Cap) (π : S → S) (r : Rate)
    (rs : List Rate) (cap : Cap) :
    duplexAbsorbBlocks split π (r :: rs) cap =
      duplexAbsorbBlocks split π rs (split (π (split.symm (r, cap)))).2 :=
  rfl

/-! ### Quantum query program for a chained duplex squeeze -/

variable [Fintype S] [DecidableEq S] [AddCommGroup S]

/-- A single classical forward query to `qrpmSpec S`: prepare `|(x, 0)⟩`, call `.forward`,
measure the response `S` in the computational basis, and return it. -/
@[expose]
noncomputable def permForwardQuery (x : S) : QComp (qrpmSpec S) (QReg.of Unit) (QReg.of Unit) S :=
  (QComp.act (B := QReg.of (S × S))
      (DSubInstrument.classical (B := fun _ ↦ S × S) (fun _ : Unit ↦ ())
        (fun _ ↦ (x, (0 : S))))).bind fun _ ↦
    (QuantumComp₂.query (L := LocalSig.instruments) (spec := qrpmSpec S)
        PermutationPort.forward (QReg.of Unit) (Equiv.prodPUnit (S × S)).symm).bind fun _ ↦
      QComp.act (A := QReg.of ((S × S) × Unit))
        (DSubInstrument.classical (B := fun _ ↦ Unit) (fun m : (S × S) × Unit ↦ m.1.2)
          (fun _ ↦ ()))

theorem lossless_permForwardQuery (x : S) : (permForwardQuery x).Lossless .instruments :=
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

theorem isTotalQueryBound_permForwardQuery (x : S) :
    (permForwardQuery x).IsTotalQueryBound 1 := by
  rw [permForwardQuery, QComp.isTotalQueryBound_act_bind_iff]
  intro _
  refine (QuantumComp₂.isTotalQueryBound_query_bind_iff _ _ _ _ 1).mpr ⟨Nat.one_pos, fun _ ↦ ?_⟩
  exact isTotalQueryBound_act _

/-- A length-`m` chained duplex-sponge squeeze over `qrpmSpec S` starting at `x : S`, using `m`
forward permutation calls along `split : S ≃ Rate × Cap`. -/
@[expose]
noncomputable def duplexChainQComp (split : S ≃ Rate × Cap) [Zero Rate] : ℕ → S →
    QComp (qrpmSpec S) (QReg.of Unit) (QReg.of Unit) (List (Rate × Cap))
  | 0, _ => QuantumComp₂.pure []
  | m + 1, x =>
    (permForwardQuery x).bind fun yRaw ↦
      let y := split yRaw
      (duplexChainQComp split m (split.symm (0, y.2))).map fun rest ↦ y :: rest

theorem lossless_duplexChainQComp (split : S ≃ Rate × Cap) [Zero Rate] (m : ℕ) (x : S) :
    (duplexChainQComp split m x).Lossless .instruments := by
  induction m generalizing x with
  | zero => exact QuantumComp₂.lossless_pure []
  | succ m ih =>
    refine QuantumComp₂.lossless_bind (lossless_permForwardQuery x) fun yRaw ↦ ?_
    rw [QuantumComp₂.map_eq_bind_pure]
    exact QuantumComp₂.lossless_bind (ih (split.symm (0, (split yRaw).2))) fun _ ↦
      QuantumComp₂.lossless_pure _

theorem isTotalQueryBound_duplexChainQComp (split : S ≃ Rate × Cap) [Zero Rate] (m : ℕ) (x : S) :
    (duplexChainQComp split m x).IsTotalQueryBound m := by
  induction m generalizing x with
  | zero => exact QuantumComp.isTotalQueryBound_pure _ 0
  | succ m ih =>
    rw [duplexChainQComp, Nat.add_comm m 1]
    exact isTotalQueryBound_bind₂ (isTotalQueryBound_permForwardQuery x) fun yRaw ↦ by
      rw [QuantumComp₂.map_eq_bind_pure, ← Nat.add_zero m]
      exact isTotalQueryBound_bind₂ (ih (split.symm (0, (split yRaw).2))) fun _ ↦
        QuantumComp.isTotalQueryBound_pure _ 0

end DuplexChain

/-! ## Duplex-sponge grinding protocol and quantum state restoration -/

section StateRestoration

/-- A `k`-group interactive grinding protocol compiled through an overwrite-mode duplex sponge
over one state type `S` with splitting `split : S ≃ Rate × Cap`.

Each group `i : Fin k` absorbs `Msg i` and a PoW nonce `Nonce i` ending in a **nonzero**
group-start rate block (`startRate_ne_zero`, matching `PQBridge.lean` lemma L7), then executes a
length-`chainLen i` chained duplex squeeze (`chainLen_pos : 1 ≤ chainLen i`), checks grinding on
the first block `grindOk i n y₀`, and extracts a challenge in `Chal i`. -/
structure DuplexGrindingProtocol (S Rate Cap Stmt : Type) (k absorbMax : ℕ)
    [Fintype S] [DecidableEq S] [AddCommGroup S]
    [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
    [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap] where
  /-- Splitting equivalence `S ≃ Rate × Cap` (e.g. `1024/576` over Keccak-`f[1600]`). -/
  split : S ≃ Rate × Cap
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
  /-- Deterministic oracle-free final verifier decision for standalone Q2. -/
  verify : Context (Fin.last k) → FinalMsg → Bool
  /-- RBR clause (initial): bad statements start doomed. -/
  initial_doomed : ∀ stmt, BadStmt stmt → doomed 0 (initialContext stmt)
  /-- RBR clause (terminal): an accepting bad statement cannot end doomed. -/
  accept_not_doomed : ∀ ctx fm, BadStmt (statement (Fin.last k) ctx) →
    verify ctx fm = true → ¬ doomed (Fin.last k) ctx

namespace DuplexGrindingProtocol

variable {S Rate Cap Stmt : Type} {k absorbMax : ℕ}
  [Fintype S] [DecidableEq S] [AddCommGroup S]
  [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
  (P : DuplexGrindingProtocol S Rate Cap Stmt k absorbMax)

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
def replayRoundsAux (π : S → S) (stmt : Stmt)
    (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) :
    (j : ℕ) → (hj : j ≤ k) → P.Context ⟨j, Nat.lt_succ_of_le hj⟩ × Cap × Bool
  | 0, _ => (P.initialContext stmt, (P.split (π (P.split.symm (P.seedBlock stmt)))).2, true)
  | j + 1, hj =>
    let prev := replayRoundsAux π stmt moves j (Nat.le_of_lt hj)
    let i : Fin k := ⟨j, hj⟩
    let ctx : P.Context i.castSucc := prev.1
    let cap : Cap := prev.2.1
    let ok : Bool := prev.2.2
    let mn := moves i
    let grp := P.absorbGroup i ctx mn.1 mn.2
    let cap' := duplexAbsorbBlocks P.split π grp.1 cap
    let ys := duplexChain P.split π (P.chainLen i) (P.split.symm (grp.2, cap'))
    have hlen : ys.length = P.chainLen i := duplexChain_length P.split π _ _
    have hpos : 0 < ys.length := by rw [hlen]; exact P.chainLen_pos i
    let y₀ := ys[0]'hpos
    let chal := P.extractChallenge i fun idx ↦ ys[idx.1]'(by rw [hlen]; exact idx.isLt)
    let nextCtx : P.Context i.succ := P.extend i ctx mn.1 chal
    let nextCap : Cap := (ys[ys.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2
    (nextCtx, nextCap, ok && P.grindOk i mn.2 y₀)

/-- Replay all `k` rounds of the duplex-sponge verifier against any forward state transition
`π : S → S` (whether a permutation `φ : Equiv.Perm S` or a random function `f : S → S`) and return
the final context, final capacity, and conjunction of all first-link grinding checks. -/
@[expose]
def replayRounds (π : S → S) (stmt : Stmt)
    (moves : ∀ i : Fin k, P.Msg i × P.Nonce i) :
    P.Context (Fin.last k) × Cap × Bool :=
  replayRoundsAux P π stmt moves k le_rfl

/-- Deterministic verifier decision on a state-restoration claim `(stmt, moves, finalMsg)` against
any forward state transition `π : S → S`. -/
@[expose]
def duplexStateRestorationVerify (π : S → S) (claim : P.Claim) : Bool :=
  let res := P.replayRounds π claim.stmt claim.moves
  res.2.2 && P.verify res.1 claim.finalMsg

/-- State-restoration advantage in the two-sided QRPM (`qrpmSpec S`): probability that a quantum
adversary `𝒜` outputs a bad statement together with a transcript whose duplex replay passes all
grinding checks and `P.verify`. -/
@[expose]
noncomputable def stateRestorationAdvantage {A : QReg} {W : QReg → Type w}
    (𝒜 : QuantumComp LocalSig.instruments.{v} (qrpmSpec S) W A)
    (out : (Σ u, W u) → P.Claim) (ρ : SubState A) : ℝ≥0∞ :=
  qrpmEvalDistMap .instruments 𝒜 ρ (fun φ p ↦
    let c := out p
    P.BadStmt c.stmt ∧ P.duplexStateRestorationVerify φ c = true) {True}

/-- State-restoration advantage against a forward-only random function `f : S → S` in the QROM
(`qromSpec S S`). -/
@[expose]
noncomputable def qromStateRestorationAdvantage {A : QReg} {W : QReg → Type w}
    (𝒜 : QuantumComp LocalSig.instruments.{v} (qromSpec S S) W A)
    (out : (Σ u, W u) → P.Claim) (ρ : SubState A) : ℝ≥0∞ :=
  qromEvalDistMap .instruments 𝒜 ρ (fun f p ↦
    let c := out p
    P.BadStmt c.stmt ∧ P.duplexStateRestorationVerify f c = true) {True}

/-- Total permutation/function calls made by the duplex verifier replay across seed, absorbed
prefix blocks, and chained squeezes. -/
@[expose]
def verifierCallCount : ℕ :=
  1 + k * absorbMax + ∑ i : Fin k, P.chainLen i

/-- Two-sided QRPM state-restoration error bound for Q2:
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
    cm26SimError (Fintype.card S) (2 * T))

/-- Forward-only QROM (`qromSpec S S`) state-restoration error bound for Q2: omits the CM26
permutation simulation error while preserving the chain-length-independent leading state-restoration
term `c₁ (t + k + 1)(t + k) ε*`. -/
@[expose]
noncomputable def qromStateRestorationError (c₁ c₂ c₃ : ℝ) (epsStar : ℝ≥0∞) (t : ℕ) : ℝ≥0∞ :=
  let T := t + P.verifierCallCount
  min 1 (ENNReal.ofReal c₁ * (t + k + 1 : ℕ) * (t + k : ℕ) * epsStar +
    ENNReal.ofReal c₂ * ((t + k + 1) * k : ℕ) / P.minChalSize +
    ENNReal.ofReal c₃ * (T ^ 3 : ℕ) / Fintype.card Cap)

@[simp]
theorem stateRestorationError_le_one (c₁ c₂ c₃ : ℝ) (epsStar : ℝ≥0∞) (t : ℕ) :
    P.stateRestorationError c₁ c₂ c₃ epsStar t ≤ 1 :=
  min_le_left _ _

@[simp]
theorem qromStateRestorationError_le_one (c₁ c₂ c₃ : ℝ) (epsStar : ℝ≥0∞) (t : ℕ) :
    P.qromStateRestorationError c₁ c₂ c₃ epsStar t ≤ 1 :=
  min_le_left _ _

theorem qromStateRestorationError_le_stateRestorationError (c₁ c₂ c₃ : ℝ) (epsStar : ℝ≥0∞)
    (t : ℕ) :
    P.qromStateRestorationError c₁ c₂ c₃ epsStar t ≤
      P.stateRestorationError c₁ c₂ c₃ epsStar t := by
  unfold qromStateRestorationError stateRestorationError
  refine min_le_min le_rfl ?_
  exact le_self_add

end DuplexGrindingProtocol

/-- **Target (Q2, two-sided QRPM): length-independent quantum state-restoration bound for chained
duplex squeezes in the QRPM.**

There exist universal constants `c₁, c₂, c₃ > 0` such that for every finite state `S` with splitting
`split : S ≃ Rate × Cap`, every duplex-grinding protocol `P` with nonzero group-start rates and
per-group escape+grind error `epsStar`, and every `t`-query quantum adversary `𝒜` against
`qrpmSpec S`, the QRPM state-restoration advantage is bounded by `P.stateRestorationError`, whose
leading `(t + k + 1)(t + k) epsStar` term does not grow with the chain lengths `P.chainLen i`.

Standalone Q2 here is plain soundness (`BadStmt` / `doomed`) with an oracle-free final `verify`;
the composed theorem (`Theorem A_P`) upgrades `doomed` to knowledge soundness (`KState` from
`PQBridge.lean`) and adds oracle-querying Merkle path verification (`q_V ≤ 13708` calls) sharing
the same `qrpmSpec S`. -/
theorem q2_duplex_state_restoration_target :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (S Rate Cap Stmt : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
        [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
        [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
        {k absorbMax : ℕ} (P : DuplexGrindingProtocol S Rate Cap Stmt k absorbMax)
        (epsStar : ℝ≥0∞), P.IsRBREscapeBounded epsStar →
        ∀ (t : ℕ) {A : QReg} {W : QReg → Type w}
          (𝒜 : QuantumComp LocalSig.instruments.{v} (qrpmSpec S) W A)
          (out : (Σ u, W u) → P.Claim) (ρ : SubState A),
          𝒜.IsTotalQueryBound t →
          P.stateRestorationAdvantage 𝒜 out ρ ≤
            P.stateRestorationError c₁ c₂ c₃ epsStar t := by
  sorry

/-- **Target (Q2, forward-only QROM): length-independent quantum state-restoration bound for
chained duplex squeezes against a random function `S → S` over `qromSpec S S`.**

Reuses `DuplexGrindingProtocol` over forward-only random-function access `qromSpec S S`,
separating the chain-length-independent lifting argument from two-sided inverse permutation
queries (cf. compressed-function-oracle lifting or quantum sponge indifferentiability,
ePrint 2019/428). -/
theorem q2_duplex_state_restoration_qrom_target :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (S Rate Cap Stmt : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
        [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
        [Fintype Cap] [DecidableEq Cap] [AddCommGroup Cap]
        {k absorbMax : ℕ} (P : DuplexGrindingProtocol S Rate Cap Stmt k absorbMax)
        (epsStar : ℝ≥0∞), P.IsRBREscapeBounded epsStar →
        ∀ (t : ℕ) {A : QReg} {W : QReg → Type w}
          (𝒜 : QuantumComp LocalSig.instruments.{v} (qromSpec S S) W A)
          (out : (Σ u, W u) → P.Claim) (ρ : SubState A),
          𝒜.IsTotalQueryBound t →
          P.qromStateRestorationAdvantage 𝒜 out ρ ≤
            P.qromStateRestorationError c₁ c₂ c₃ epsStar t := by
  sorry

end StateRestoration

end Quantum
