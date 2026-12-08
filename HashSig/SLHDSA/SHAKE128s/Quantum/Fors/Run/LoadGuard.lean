/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Wire
public import HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Load
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Scores.Adaptive

/-!
# Stopping the deferred coverage experiment at the load guard

The stopped interpreter follows the actual deferred nonce choices and physical
branch posts. Its payoff splits exactly into first-guard trace mass and the live
terminal payoff. Charging the original trace at a stopped prefix also covers
continuations that would subsequently lose mass.

The per-tree disclosure ledger is the parsed projection of the canonical
`CanonicalAvailability.disclosed` sets. On a live ledger, the current backward coverage mean
and every successor mean are at most `2⁻⁹¹`, for an explicit horizon at most
`2⁶⁴`. This includes the successor that first crosses the guard, so the scaled
read estimate retains its `5 * 2⁻⁹¹` occupied-mass rate.

The guard and live payoff terms can be bounded separately.
-/

public section

open Quantum OracleComp OracleSpec IPFunctor MeasureTheory
open scoped ENNReal BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay
open QuantumComp QuantumGame ForsCoverage AdaptiveFors CanonicalAvailability

/-- Pointwise continuation bounds persist through a deferred nonce choice. -/
theorem withSigningNonce_mono (S : Finset Bytes) (c : NonceCache) (frame : Option Bytes)
    {f g : NonceCache → ℝ≥0∞} (le : ∀ c', f c' ≤ g c') :
    withSigningNonce S c frame f ≤ withSigningNonce S c frame g := by
  classical
  cases frame with
  | none => exact le c
  | some k =>
    simp only [withSigningNonce]
    split_ifs
    · exact tsum_le_tsum fun v => mul_le_mul_of_nonneg_left (le _) zero_le
    · exact le c

/-- A deferred nonce choice distributes over the sum of two unnormalized payoffs. -/
theorem withSigningNonce_add (S : Finset Bytes) (c : NonceCache) (frame : Option Bytes)
    (f g : NonceCache → ℝ≥0∞) :
    withSigningNonce S c frame (fun c' => f c' + g c') =
      withSigningNonce S c frame f + withSigningNonce S c frame g := by
  classical
  cases frame with
  | none => rfl
  | some k =>
    simp only [withSigningNonce]
    split_ifs
    · simp only [expectMass, mul_add, tsum_add]
    · rfl

/-- A nonce choice preserves a constant payoff, including on a fresh frame. -/
theorem withSigningNonce_const (S : Finset Bytes) (c : NonceCache)
    (frame : Option Bytes) (v : ℝ≥0∞) :
    withSigningNonce S c frame (fun _ => v) = v := by
  classical
  cases frame with
  | none => rfl
  | some k =>
    simp only [withSigningNonce]
    split_ifs
    · exact tsum_prEvent_mul_of_const_on_support ($ᵗ Digest : ProbComp _) (fun _ _ => rfl)
    · rfl

/-- A deferred nonce choice commutes with a constant factor of the payoff. -/
theorem withSigningNonce_mul_left (S : Finset Bytes) (c : NonceCache) (frame : Option Bytes)
    (k : ℝ≥0∞) (f : NonceCache → ℝ≥0∞) :
    withSigningNonce S c frame (fun c' => k * f c') = k * withSigningNonce S c frame f := by
  classical
  cases frame with
  | none => rfl
  | some x =>
    simp only [withSigningNonce]
    split_ifs
    · simp only [expectMass, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => by ring
    · rfl

/-- The traces of the outcomes of an instrument sum to at most the incoming trace. -/
theorem tsum_ofReal_trace_post_le {A : Type} [Fintype A] {ι : Type} {B : ι → Type}
    [∀ i, Fintype (B i)] (step : DSubInstrument A ι B) (ρ : SubState A) :
    (∑' r, ENNReal.ofReal (step.post ρ r).matrix.trace.re) ≤
      ENNReal.ofReal ρ.matrix.trace.re := by
  simp only [DSubInstrument.matrix_post]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun r => step.trace_re_branch_apply_nonneg r ρ.posSemidef)
    (step.isCPTNIFamily.summable_trace_re_apply ρ.posSemidef)]
  exact ENNReal.ofReal_le_ofReal (step.tsum_trace_re_le ρ.posSemidef)

variable {B : ℕ} (D : Finset Bytes) (inside : ∀ x : QuantumGame.Address B, x.bytes ∈ D)
  (setup : Setup) (R : QuantumRuntime (qromSpec D DigestBits)) (S : Finset Bytes)

/-- The actual deferred interpreter stopped at its first guarded ledger.
The stopped payoff and the live terminal payoff may depend on the full joint substate. -/
noncomputable def stoppedDeferredMemoRun {Z : QReg → Type} {A : QReg}
    (stop : List HashOutput → Bool)
    (atStop : ∀ U : QReg, SubState (U × R.D) → ℝ≥0∞)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A) :
    NonceCache → List HashOutput → SubState (A × R.D) → ℝ≥0∞ :=
  IFreeM.fold (P := QuantumComp.toIPFunctor LocalSig.instruments.{0}
      (referenceSpec (QuantumGame.Address B)))
    (D := fun U => NonceCache → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (fun U y _ h ρ => if stop h then atStop U ρ else finish U y h ρ)
    (fun U cmd next => match cmd with
      | .prim o => fun c h ρ => if stop h then atStop U ρ else
          ∑' b, next (ULift.up b) c h
            (((LocalSig.Interp.instruments o).frame R.D).post ρ b)
      | .query i E e => fun c h ρ => if stop h then atStop U ρ else
          withSigningNonce S c (portFrame i) fun c' =>
            ∑' r, next (ULift.up r) c' (referenceLedger _ i r h)
              ((R.run₂ .instruments
                (coveragePort D inside setup (NonceCache.installed c') i E e h)).post ρ r)) x

/-- At termination, the stopped payoff takes precedence over the terminal observer. -/
theorem stoppedDeferredMemoRun_pure {Z : QReg → Type} {A : QReg}
    (stop : List HashOutput → Bool) (atStop : ∀ U : QReg, SubState (U × R.D) → ℝ≥0∞)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞) (y : Z A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    stoppedDeferredMemoRun D inside setup R S stop atStop finish (QuantumComp.pure y) c h ρ =
      if stop h then atStop A ρ else finish A y h ρ := by
  unfold stoppedDeferredMemoRun
  rfl

/-- A live local operation continues on each unnormalized post.
A guarded one stops immediately. -/
theorem stoppedDeferredMemoRun_primBind {Z : QReg → Type} {A : QReg}
    (stop : List HashOutput → Bool) (atStop : ∀ U : QReg, SubState (U × R.D) → ℝ≥0∞)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (o : LocalSig.instruments.Op A)
    (k : ∀ b, QuantumComp _ (referenceSpec (QuantumGame.Address B))
      Z (LocalSig.instruments.next o b)) (c : NonceCache) (h : List HashOutput)
    (ρ : SubState (A × R.D)) :
    stoppedDeferredMemoRun D inside setup R S stop atStop finish (QuantumComp.primBind o k) c h ρ =
      if stop h then atStop A ρ else ∑' b,
        stoppedDeferredMemoRun D inside setup R S stop atStop finish (k b) c h
          (((LocalSig.Interp.instruments o).frame R.D).post ρ b) := by
  unfold stoppedDeferredMemoRun
  rfl

/-- A live source port uses the actual deferred nonce choice and physical macro posts.
The updated disclosure ledger is tested before the next continuation. -/
theorem stoppedDeferredMemoRun_queryBind {Z : QReg → Type} {A : QReg}
    (stop : List HashOutput → Bool) (atStop : ∀ U : QReg, SubState (U × R.D) → ℝ≥0∞)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (i : (referenceSpec (QuantumGame.Address B)).Port) (E : QReg)
    (e : A ≃ (referenceSpec (QuantumGame.Address B)).In i × E)
    (k : ∀ _ : (referenceSpec (QuantumGame.Address B)).Result i,
      QuantumComp _ _ Z (QReg.of ((referenceSpec (QuantumGame.Address B)).Out i × E)))
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    stoppedDeferredMemoRun D inside setup R S stop atStop finish (QuantumComp.queryBind i E e k)
      c h ρ = if stop h then atStop A ρ else
        withSigningNonce S c (portFrame i) fun c' => ∑' r,
          stoppedDeferredMemoRun D inside setup R S stop atStop finish (k r) c'
            (referenceLedger _ i r h) ((R.run₂ .instruments
              (coveragePort D inside setup (NonceCache.installed c') i E e h)).post ρ r) := by
  unfold stoppedDeferredMemoRun
  rfl

/-- Disabling the guard recovers the original deferred interpreter exactly. -/
theorem stoppedDeferredMemoRun_false {Z : QReg → Type} {A : QReg}
    (atStop : ∀ U : QReg, SubState (U × R.D) → ℝ≥0∞)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (x : QuantumComp LocalSig.instruments.{0}
      (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    stoppedDeferredMemoRun D inside setup R S (fun _ => false) atStop finish x c h ρ =
      deferredMemoRun D inside setup R S finish x c h ρ := by
  unfold stoppedDeferredMemoRun deferredMemoRun
  rfl

/-- Trace-bounded stopped and terminal payoffs remain bounded by the incoming trace. -/
theorem stoppedDeferredMemoRun_le_trace {Z : QReg → Type} {A : QReg}
    (stop : List HashOutput → Bool)
    (atStop : ∀ U : QReg, SubState (U × R.D) → ℝ≥0∞)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (boundedStop : ∀ U σ, atStop U σ ≤ ENNReal.ofReal σ.matrix.trace.re)
    (boundedFinish : ∀ U y h σ, finish U y h σ ≤ ENNReal.ofReal σ.matrix.trace.re)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    stoppedDeferredMemoRun D inside setup R S stop atStop finish x c h ρ ≤
      ENNReal.ofReal ρ.matrix.trace.re := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y =>
    rw [stoppedDeferredMemoRun_pure]
    split_ifs
    · exact boundedStop A ρ
    · exact boundedFinish A y h ρ
  | primBind A o k ih =>
    rw [stoppedDeferredMemoRun_primBind]
    split_ifs
    · exact boundedStop A ρ
    · exact (tsum_le_tsum fun b => ih b c h _).trans (tsum_ofReal_trace_post_le _ ρ)
  | queryBind A i E e k ih =>
    rw [stoppedDeferredMemoRun_queryBind]
    split_ifs
    · exact boundedStop A ρ
    · refine (withSigningNonce_mono S c (portFrame i) (fun c' =>
        (tsum_le_tsum fun r => ih r c' _ _).trans (tsum_ofReal_trace_post_le _ ρ))).trans ?_
      exact le_of_eq (withSigningNonce_const S c (portFrame i) _)

/-- A trace-bounded terminal observer gives a trace-bounded payoff for the actual deferred run. -/
theorem deferredMemoRun_le_trace {Z : QReg → Type} {A : QReg}
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (bounded : ∀ U y h σ, finish U y h σ ≤ ENNReal.ofReal σ.matrix.trace.re)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    deferredMemoRun D inside setup R S finish x c h ρ ≤ ENNReal.ofReal ρ.matrix.trace.re := by
  rw [← stoppedDeferredMemoRun_false D inside setup R S (fun _ _ => 0) finish x c h ρ]
  exact stoppedDeferredMemoRun_le_trace D inside setup R S _ _ finish
    (fun _ _ => zero_le) bounded x c h ρ

/-- A guarded incoming ledger returns its stopped payoff before any further operation. -/
theorem stoppedDeferredMemoRun_eq_stop {Z : QReg → Type} {A : QReg}
    (stop : List HashOutput → Bool) (atStop : ∀ U : QReg, SubState (U × R.D) → ℝ≥0∞)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) (hit : stop h = true) :
    stoppedDeferredMemoRun D inside setup R S stop atStop finish x c h ρ = atStop A ρ := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y => rw [stoppedDeferredMemoRun_pure, ite_eq_left hit]
  | primBind A o k ih => rw [stoppedDeferredMemoRun_primBind, ite_eq_left hit]
  | queryBind A i E e k ih => rw [stoppedDeferredMemoRun_queryBind, ite_eq_left hit]

/-- The stopped payoff splits exactly into its first-stop contribution and
its live terminal contribution. -/
theorem stoppedDeferredMemoRun_split {Z : QReg → Type} {A : QReg}
    (stop : List HashOutput → Bool) (atStop : ∀ U : QReg, SubState (U × R.D) → ℝ≥0∞)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    stoppedDeferredMemoRun D inside setup R S stop atStop finish x c h ρ =
      stoppedDeferredMemoRun D inside setup R S stop atStop (fun _ _ _ _ => 0) x c h ρ +
        stoppedDeferredMemoRun D inside setup R S stop (fun _ _ => 0) finish x c h ρ := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y =>
    simp only [stoppedDeferredMemoRun_pure]
    split_ifs <;> simp
  | primBind A o k ih =>
    simp only [stoppedDeferredMemoRun_primBind]
    split_ifs with hit
    · simp
    · simpa only [tsum_add] using congrArg (fun f => ∑' b, f b)
        (funext fun b => ih b c h (((LocalSig.Interp.instruments o).frame R.D).post ρ b))
  | queryBind A i E e k ih =>
    simp only [stoppedDeferredMemoRun_queryBind]
    split_ifs with hit
    · simp
    · rw [← withSigningNonce_add]
      apply congrArg (withSigningNonce S c (portFrame i))
      funext c'
      simpa only [tsum_add] using congrArg (fun f => ∑' r, f r)
        (funext fun r => ih r c' (referenceLedger _ i r h)
          ((R.run₂ .instruments
            (coveragePort D inside setup (NonceCache.installed c') i E e h)).post ρ r))

/-- Charging the incoming trace at the first guarded prefix bounds every later
successful outcome. -/
theorem deferredMemoRun_le_stopped {Z : QReg → Type} {A : QReg}
    (stop : List HashOutput → Bool)
    (finish : ∀ U, Z U → List HashOutput → SubState (U × R.D) → ℝ≥0∞)
    (bounded : ∀ U y h σ, finish U y h σ ≤ ENNReal.ofReal σ.matrix.trace.re)
    (x : QuantumComp LocalSig.instruments.{0} (referenceSpec (QuantumGame.Address B)) Z A)
    (c : NonceCache) (h : List HashOutput) (ρ : SubState (A × R.D)) :
    deferredMemoRun D inside setup R S finish x c h ρ ≤
      stoppedDeferredMemoRun D inside setup R S stop
        (fun _ σ => ENNReal.ofReal σ.matrix.trace.re) finish x c h ρ := by
  induction x using QuantumComp.inductionOn generalizing c h with
  | pure A y =>
    rw [deferredMemoRun_pure, stoppedDeferredMemoRun_pure]
    split_ifs
    · exact bounded A y h ρ
    · rfl
  | primBind A o k ih =>
    by_cases hit : stop h = true
    · rw [stoppedDeferredMemoRun_eq_stop D inside setup R S stop _ _ _ _ _ _ hit]
      exact deferredMemoRun_le_trace D inside setup R S finish bounded _ _ _ _
    · rw [deferredMemoRun_primBind, stoppedDeferredMemoRun_primBind, ite_eq_right hit]
      exact tsum_le_tsum fun b => ih b c h _
  | queryBind A i E e k ih =>
    by_cases hit : stop h = true
    · rw [stoppedDeferredMemoRun_eq_stop D inside setup R S stop _ _ _ _ _ _ hit]
      exact deferredMemoRun_le_trace D inside setup R S finish bounded _ _ _ _
    · rw [deferredMemoRun_queryBind, stoppedDeferredMemoRun_queryBind, ite_eq_right hit]
      exact withSigningNonce_mono S c (portFrame i) fun c' =>
        tsum_le_tsum fun r => ih r c' _ _

open Classical in
/-- The distinct leaf indices disclosed by the actual served digests, indexed by
parsed instance and tree. -/
noncomputable def servedDisclosures (served : List HashOutput) : Disclosures := fun i j =>
  (served.toFinset.filter (fun y => (MessageDigest.parse y).1 = i)).image
    (fun y => (MessageDigest.parse y).2 j)

/-- A projected leaf has a witnessing digest in the actual served list. -/
theorem mem_servedDisclosures (served : List HashOutput) (i : Instance) (j : ForsCoverage.Tree)
    (leaf : Leaf) : leaf ∈ servedDisclosures served i j ↔
      ∃ y ∈ served, (MessageDigest.parse y).1 = i ∧ (MessageDigest.parse y).2 j = leaf := by
  classical
  simp only [servedDisclosures, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  aesop

private theorem forsIndex_injective {left right : Fors.Indices}
    {treeLeft treeRight : Fin forsTrees}
    (same : forsIndex left treeLeft = forsIndex right treeRight) :
    treeLeft = treeRight ∧ left treeLeft = right treeRight := by
  have h := congrArg Fin.val same
  change treeLeft.val * 2 ^ forsHeight + (left treeLeft).val =
    treeRight.val * 2 ^ forsHeight + (right treeRight).val at h
  have hleft := (left treeLeft).isLt
  have hright := (right treeRight).isLt
  norm_num [forsHeight] at h hleft hright
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem parse_instance_eq_iff (left right : HashOutput) :
    (MessageDigest.parse left).1 = (MessageDigest.parse right).1 ↔
      MessageDigest.treeIndex left = MessageDigest.treeIndex right ∧
        MessageDigest.leafIndex left = MessageDigest.leafIndex right := by
  constructor
  · intro h
    have packed : MessageDigest.treeIndex left ++ MessageDigest.leafIndex left =
        MessageDigest.treeIndex right ++ MessageDigest.leafIndex right :=
      BitVec.toFin_injective h
    exact
      ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using
          congrArg (fun v => v.extractLsb' subtreeHeight (totalHeight - subtreeHeight)) packed,
        by simpa only [BitVec.extractLsb'_append_eq_right] using
          congrArg (fun v => v.extractLsb' 0 subtreeHeight) packed⟩
  · rintro ⟨tree, leaf⟩
    simp only [MessageDigest.parse, tree, leaf]
    rfl

private theorem parse_instance_eq_of_forsKey_eq {left right : HashOutput}
    (same : HonestProbes.forsKeyOf left = HonestProbes.forsKeyOf right) :
    (MessageDigest.parse left).1 = (MessageDigest.parse right).1 :=
  (parse_instance_eq_iff left right).mpr
    ⟨BitVec.toFin_injective (congrArg CanonicalGraph.ForsKey.tree same),
      BitVec.toFin_injective (congrArg CanonicalGraph.ForsKey.leaf same)⟩

/-- The per-tree projection selects exactly the corresponding flattened canonical
disclosure positions. -/
theorem mem_servedDisclosures_iff_disclosed (served : List HashOutput)
    (digest : HashOutput) (tree : ForsCoverage.Tree) (leaf : Leaf) :
    leaf ∈ servedDisclosures served (MessageDigest.parse digest).1 tree ↔
      forsIndex (fun _ => leaf) tree ∈
        disclosed served (HonestProbes.forsKeyOf digest) := by
  classical
  rw [mem_servedDisclosures]
  simp only [disclosed, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨answer, mem, inst, hleaf⟩
    obtain ⟨ht, hl⟩ := (parse_instance_eq_iff answer digest).mp inst
    have key : HonestProbes.forsKeyOf answer = HonestProbes.forsKeyOf digest := by
      simp only [HonestProbes.forsKeyOf, ht, hl]
    refine ⟨answer, mem, key, tree, ?_⟩
    apply Fin.ext
    change tree.val * 2 ^ forsHeight + (MessageDigest.forsIndices answer tree).val =
      tree.val * 2 ^ forsHeight + leaf.val
    exact congrArg (fun l : Leaf => tree.val * 2 ^ forsHeight + l.val) hleaf
  · rintro ⟨answer, mem, key, other, pos⟩
    obtain ⟨same, leafEq⟩ := forsIndex_injective pos
    subst other
    exact ⟨answer, mem, parse_instance_eq_of_forsKey_eq key, leafEq⟩

/-- Parsed coverage is precisely coverage by the canonical disclosed positions
at the digest's FORS key. -/
theorem covered_servedDisclosures_iff_disclosed (served : List HashOutput)
    (digest : HashOutput) :
    Covered (servedDisclosures served) (MessageDigest.parse digest) ↔
      ∀ tree : ForsCoverage.Tree,
        forsIndex (MessageDigest.forsIndices digest) tree ∈
          disclosed served (HonestProbes.forsKeyOf digest) := by
  apply forall_congr'
  intro tree
  exact mem_servedDisclosures_iff_disclosed served digest tree _

/-- The empty served history has no disclosed leaves. -/
theorem servedDisclosures_empty : servedDisclosures [] = (fun _ _ => ∅) := by
  classical
  funext i j
  simp [servedDisclosures]

/-- A signing digest updates the projected ledger by its fourteen parsed leaf indices. -/
theorem servedDisclosures_append (served : List HashOutput) (y : HashOutput) :
    servedDisclosures (served ++ [y]) =
      disclose (servedDisclosures served) (MessageDigest.parse y) := by
  classical
  ext i j leaf
  simp only [mem_servedDisclosures, List.mem_append, List.mem_singleton, disclose]
  split_ifs <;> simp_all [mem_servedDisclosures, eq_comm, or_comm]

/-- Repeating a previously served digest preserves the projected disclosure sets. -/
theorem servedDisclosures_append_of_mem (served : List HashOutput) (y : HashOutput)
    (mem : y ∈ served) : servedDisclosures (served ++ [y]) = servedDisclosures served := by
  classical
  funext i j
  simp [servedDisclosures, List.toFinset_append, mem]

open Classical in
/-- The actual signing ledger reaches the load guard when one tree has forty-one distinct leaves. -/
noncomputable def servedLoadGuard (served : List HashOutput) : Bool :=
  decide (LoadOverflow (servedDisclosures served))

/-- The load guard reads only the disclosures of the ledger. -/
theorem servedLoadGuard_congr {served served' : List HashOutput}
    (same : servedDisclosures served' = servedDisclosures served) :
    servedLoadGuard served' = servedLoadGuard served := by
  unfold servedLoadGuard
  rw [same]

/-- The empty ledger is within the load guard. -/
theorem servedLoadGuard_nil : servedLoadGuard [] = false := by
  unfold servedLoadGuard
  rw [servedDisclosures_empty, decide_eq_false_iff_not, not_loadOverflow_iff]
  simp

open Classical in
/-- Once reached, the load guard stays reached along the reference ledger. -/
theorem servedLoadGuard_referenceLedger {served : List HashOutput}
    (hit : servedLoadGuard served = true) (i : (referenceSpec (QuantumGame.Address B)).Port)
    (r : (referenceSpec (QuantumGame.Address B)).Result i) :
    servedLoadGuard (referenceLedger _ i r served) = true := by
  cases i with
  | inl u => rwa [referenceLedger_inl]
  | inr m =>
    rw [referenceLedger_inr]
    generalize r.1 = draw
    cases draw with
    | none => rwa [serveSigningDigest_none]
    | some pair =>
      rw [serveSigningDigest_some]
      unfold servedLoadGuard at hit ⊢
      rw [servedDisclosures_append]
      exact decide_eq_true (loadOverflow_disclose _ (of_decide_eq_true hit))

/-- A served ledger is live exactly when no tree has forty-one distinct disclosed leaves. -/
theorem servedLoadGuard_eq_false_iff (served : List HashOutput) :
    servedLoadGuard served = false ↔ ¬ LoadOverflow (servedDisclosures served) := by
  classical
  simp [servedLoadGuard]

/-- A live served ledger has backward mean at most `2⁻⁹¹` at every horizon up to `2⁶⁴`. -/
theorem meanCandidatePotential_served_le_of_live {Y : Type} [Fintype Y]
    (enc : Y ≃ HashOutput) (n : ℕ) (hn : n ≤ 2 ^ 64) (served : List HashOutput)
    (live : servedLoadGuard served = false) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) n (servedDisclosures served) ≤
      1 / 2 ^ 91 := by
  have cap : ∀ i j, (servedDisclosures served i j).card ≤ 40 :=
    (not_loadOverflow_iff _).mp (by simpa [servedLoadGuard] using live)
  cases served with
  | nil =>
    rw [servedDisclosures_empty]
    exact (meanCandidatePotential_empty_le enc n hn).trans (by norm_num)
  | cons y ys =>
    have same : disclose (servedDisclosures (y :: ys)) (MessageDigest.parse y) =
        servedDisclosures (y :: ys) := by
      rw [← servedDisclosures_append, servedDisclosures_append_of_mem _ y (List.mem_cons_self)]
    simpa only [same] using meanCandidatePotential_disclose_le enc n hn
      (servedDisclosures (y :: ys)) cap (MessageDigest.parse y)

/-- Every source-port successor of a live ledger obeys the same backward-mean ceiling,
including a signing answer that first crosses the load guard. -/
theorem meanCandidatePotential_referenceLedger_le_of_live {Y : Type} [Fintype Y]
    (enc : Y ≃ HashOutput) (n : ℕ) (hn : n ≤ 2 ^ 64) (served : List HashOutput)
    (live : servedLoadGuard served = false)
    (i : (referenceSpec (QuantumGame.Address B)).Port)
    (r : (referenceSpec (QuantumGame.Address B)).Result i) :
    meanCandidatePotential (fun y => MessageDigest.parse (enc y)) n
      (servedDisclosures (referenceLedger _ i r served)) ≤ 1 / 2 ^ 91 := by
  have cap : ∀ i j, (servedDisclosures served i j).card ≤ 40 :=
    (not_loadOverflow_iff _).mp (by simpa [servedLoadGuard] using live)
  cases i with
  | inl u => exact meanCandidatePotential_served_le_of_live enc n hn served live
  | inr request =>
    change meanCandidatePotential _ n (servedDisclosures (serveSigningDigest served r.1)) ≤ _
    cases hv : r.1 with
    | none => exact meanCandidatePotential_served_le_of_live enc n hn served live
    | some pair =>
      simpa [serveSigningDigest, servedDisclosures_append] using
        meanCandidatePotential_disclose_le enc n hn (servedDisclosures served) cap
          (MessageDigest.parse pair.2)

private theorem outcomeMeasure_le_trace {A W : Type} [Fintype A] [Fintype W] {α : Type}
    [MeasurableSpace α] (step : SubInstrument A W α) (ρ : SubState A) (event : Set α) :
    step.outcomeMeasure ρ event ≤ ENNReal.ofReal ρ.matrix.trace.re := by
  refine (measure_mono (Set.subset_univ event)).trans ?_
  rw [SubInstrument.outcomeMeasure_apply_univ]
  exact ENNReal.ofReal_le_ofReal (step.isTNI_total _ ρ.posSemidef)

variable {E : QReg}
/-- First-load-guard trace mass of the actual wire adversary with deferred signing nonces. -/
noncomputable def deferredWireGuardMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) : ℝ≥0∞ :=
  let C := compressedRuntime D DigestBits
  stoppedDeferredMemoRun D inside setup C S servedLoadGuard
    (fun _ σ => ENNReal.ofReal σ.matrix.trace.re) (fun _ _ _ _ => 0)
    (wireProgram (a.main (Bridge.pkMap setup.pk)) []) (fun _ => none) [] (a.initial.prod C.init)

/-- The actual terminal fresh covered-digest payoff on branches that never reach the load guard. -/
noncomputable def deferredWireLiveMass
    (a : Adversary B E (PublicKeyCore FIPS205.core)) : ℝ≥0∞ :=
  let C := compressedRuntime D DigestBits
  stoppedDeferredMemoRun D inside setup C S servedLoadGuard (fun _ _ => 0)
    (fun U y h σ => (C.run₂ .instruments (finishLogged D setup U y h)).outcomeMeasure σ {true})
    (wireProgram (a.main (Bridge.pkMap setup.pk)) []) (fun _ => none) [] (a.initial.prod C.init)

/-- The true deferred wire success is bounded by its first-guard mass plus live terminal success. -/
theorem deferredWireMass_le_guard_add_live
    (a : Adversary B E (PublicKeyCore FIPS205.core)) :
    deferredWireMass D inside setup S a ≤
      deferredWireGuardMass D inside setup S a + deferredWireLiveMass D inside setup S a := by
  rw [deferredWireMass_eq]
  let C := compressedRuntime D DigestBits
  let finish := fun (U : QReg)
    (y : QuantumComp₂.Leaf (QReg.of (Workspace B E)) (Game.Forgery × Game.SigningLog) U)
    h (σ : SubState (U × C.D)) =>
    (C.run₂ .instruments (finishLogged D setup U y h)).outcomeMeasure σ {true}
  have bound := deferredMemoRun_le_stopped D inside setup C S servedLoadGuard finish
    (fun U y h σ => outcomeMeasure_le_trace _ σ {true})
    (wireProgram (a.main (Bridge.pkMap setup.pk)) []) (fun _ => none) [] (a.initial.prod C.init)
  exact bound.trans_eq (stoppedDeferredMemoRun_split D inside setup C S servedLoadGuard
    (fun _ σ => ENNReal.ofReal σ.matrix.trace.re) finish _ _ _ _)

end SLHDSA.SHAKE128s.CanonicalOverlay
