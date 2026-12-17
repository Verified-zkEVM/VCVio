/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Memo.JointProjected

/-!
# Release charges of the projected reference

A signing call of the projected reference (`projectedSteps`) releases rows (`releasedRows`) whose
targets (`releasedTargets`) it adds to the good projector. Its release charge (`releaseCharge`) is
the weight of each output outside the good projector of the released targets, and its release
weight (`releaseWeight`) is the release constant times the occupancy of the released rows.

* **Redraw invariance.** Redrawing a graph coordinate unavailable at a ledger changes neither the
  unreleased nor the released rows, and changes the released targets only at the redrawn parent
  (`unreleasedRows_redraw`, `releasedRows_redraw`, `releasedTargets_redraw`). The ledger after a
  signing branch depends on the setup only through its public key (`signBranch_fst`).
* **Release average.** Averaged over uniform graph cells, the weight outside the good projector of
  the released targets is at most the release constant times the recorded weight of the released
  rows (`sum_re_trace_releasedTargets_le`). Summed over the signing arrivals of a run, the release
  charges are at most the release weights (`sum_releaseCharge_le_sum_releaseWeight`), with any
  weighting of the cells by a set closed under redrawing unavailable coordinates.
* **Finiteness.** On a publicly separated setup, the release weights of a run are at most the
  release constant times the traces of its direct-call inputs
  (`historyArrivalWeight_releaseWeight_le`).
-/

public section

open Quantum Matrix SLHDSA.SHAKE128s.CanonicalGraph SLHDSA.SHAKE128s.ForsCoverage
open scoped ENNReal Kronecker ComplexOrder BigOperators

namespace SLHDSA.SHAKE128s.CanonicalOverlay

open QuantumRuntime AdaptiveFors

variable (D : Finset Bytes)

/-- Unreleased rows are invariant under redrawing a coordinate unavailable at some ledger. -/
theorem unreleasedRows_redraw (setup : Setup) (served served' : List HashOutput) (i : Node)
    (v : Digest) (hi : ¬ available setup served i) :
    unreleasedRows D (redraw setup i v) served' = unreleasedRows D setup served' := by
  classical
  unfold unreleasedRows
  rw [available_redraw setup served i v hi]
  rfl

/-- Released rows are invariant under redrawing a coordinate unavailable at some ledger. -/
theorem releasedRows_redraw (setup : Setup) (served h h' : List HashOutput) (i : Node)
    (v : Digest) (hi : ¬ available setup served i) :
    releasedRows D (redraw setup i v) h h' = releasedRows D setup h h' := by
  simp only [releasedRows, unreleasedRows_redraw D setup served _ _ _ hi]

/-- The parent of a released row is available at the larger ledger. -/
theorem available_of_mem_releasedRows {setup : Setup} {h h' : List HashOutput} {x : D}
    (hx : x ∈ releasedRows D setup h h') {parsed : ParsedInput}
    (hparse : parseInput setup.publicSeed x.1 = some parsed) :
    available setup h' (.structural parsed.parent) := by
  classical
  simp only [releasedRows, unreleasedRows, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, not_exists, not_and, not_not] at hx
  exact hx.2 parsed hparse

/-- The parent of a released row is unavailable at the smaller ledger. -/
theorem not_available_of_mem_releasedRows {setup : Setup} {h h' : List HashOutput} {x : D}
    (hx : x ∈ releasedRows D setup h h') {parsed : ParsedInput}
    (hparse : parseInput setup.publicSeed x.1 = some parsed) :
    ¬ available setup h (.structural parsed.parent) := by
  classical
  simp only [releasedRows, unreleasedRows, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx
  obtain ⟨⟨parsed', hparse', hclosed⟩, -⟩ := hx
  rw [hparse] at hparse'
  cases hparse'
  exact hclosed

/-- A released row parses. -/
theorem exists_parse_of_mem_releasedRows {setup : Setup} {h h' : List HashOutput} {x : D}
    (hx : x ∈ releasedRows D setup h h') :
    ∃ parsed, parseInput setup.publicSeed x.1 = some parsed := by
  classical
  simp only [releasedRows, unreleasedRows, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx
  obtain ⟨⟨parsed, hparse, -⟩, -⟩ := hx
  exact ⟨parsed, hparse⟩

/-- Redrawing an unavailable structural cell gives each row released at that cell the truncation
fibre of the redrawn value as its target, and leaves the targets of the other rows unchanged. -/
theorem releasedTargets_redraw (setup : Setup) (h h' : List HashOutput) (b : StructuralNode)
    (v : Digest) (hb : ¬ available setup h (.structural b)) {x : D} {parsed : ParsedInput}
    (hparse : parseInput setup.publicSeed x.1 = some parsed) :
    releasedTargets D (redraw setup (.structural b) v) h h' x =
      if parsed.parent = b ∧ x ∈ releasedRows D setup h h' then some (targetFiber v)
      else releasedTargets D setup h h' x := by
  classical
  unfold releasedTargets
  rw [releasedRows_redraw D setup h h h' _ v hb]
  by_cases hx : x ∈ releasedRows D setup h h'
  · simp only [hx, ite_true, and_true, projectedTargets]
    rw [availableParentTarget_redraw_of_parse setup h h' b v hb hparse]
    by_cases hp : parsed.parent = b
    · rw [ite_eq_left hp, ite_eq_left hp,
        ite_eq_left (hp ▸ available_of_mem_releasedRows D hx hparse)]
      rfl
    · rw [ite_eq_right hp, ite_eq_right hp]
  · simp [hx]

/-! ## The release average -/

open Classical in
/-- **The release average.** Fix a ledger `h` and let a weight `g`, a later ledger `h' c` and a
state `τ c` depend on the graph cells only through coordinates available at `h`. If no state has
a component along `|φ₀⟩`, then, averaged over uniform graph cells with the weight `g`, the weight
of the states outside the good projector of the targets released between `h` and `h' c` is at
most the release constant times the recorded weight of the released rows.

The released rows are grouped by their parent. For each parent the average over its redrawn value
is `Quantum.expect_re_trace_one_sub_goodProjector_release_le`, with the targets of the parents
already handled as the fixed targets. -/
theorem sum_re_trace_releasedTargets_le {A : Type} [Fintype A] [DecidableEq A]
    (prf publicSeed : Digest) (padding : Padding) (h : List HashOutput)
    (h' : Cells → List HashOutput)
    (τ : Cells → Matrix (A × Database D DigestBits) (A × Database D DigestBits) ℂ)
    (g : Cells → ℝ) (hg : ∀ c, 0 ≤ g c)
    (redrawn : ∀ c i v, ¬ available ⟨prf, publicSeed, (c, padding)⟩ h i →
      g (Function.update c i v) = g c ∧ h' (Function.update c i v) = h' c ∧
        τ (Function.update c i v) = τ c)
    (hτ : ∀ c, (τ c).PosSemidef)
    (hV : ∀ c x, τ c * ((1 : Matrix A A ℂ) ⊗ₖ uniformAt DigestBits x) = 0) :
    ∑ c, g c * (((1 : Matrix A A ℂ) ⊗ₖ (1 - goodProjector
        (releasedTargets D ⟨prf, publicSeed, (c, padding)⟩ h (h' c)))) * τ c).trace.re ≤
      ∑ c, g c * (releaseConstant *
        ∑ x ∈ releasedRows D ⟨prf, publicSeed, (c, padding)⟩ h (h' c),
          (((1 : Matrix A A ℂ) ⊗ₖ labelProjector (fun d : Database D DigestBits ↦ (d x).isSome)
            true) * τ c).trace.re) := by
  let setup : Cells → Setup := fun c => ⟨prf, publicSeed, (c, padding)⟩
  have hsetup (c : Cells) (i : Node) (v : Digest) :
      setup (Function.update c i v) = redraw (setup c) i v := rfl
  let R := fun c => releasedRows D (setup c) h (h' c)
  let parentIn := fun (S : Finset StructuralNode) (x : D) =>
    ∃ parsed, parseInput publicSeed x.1 = some parsed ∧ parsed.parent ∈ S
  let rows := fun c S => (R c).filter (parentIn S)
  let tgt := fun c S (x : D) => if x ∈ rows c S then releasedTargets D (setup c) h (h' c) x
    else none
  let a := fun (T : D → Option (Finset DigestBits)) c =>
    (((1 : Matrix A A ℂ) ⊗ₖ (1 - goodProjector T)) * τ c).trace.re
  let r := fun (x : D) c => (((1 : Matrix A A ℂ) ⊗ₖ
    labelProjector (fun d : Database D DigestBits ↦ (d x).isSome) true) * τ c).trace.re
  have parse_unique {x : D} {p p' : ParsedInput} (hp : parseInput publicSeed x.1 = some p)
      (hp' : parseInput publicSeed x.1 = some p') : p = p' :=
    Option.some.inj (hp.symm.trans hp')
  -- the claim for the rows released at the parents of `S`
  have claim (S : Finset StructuralNode) :
      ∑ c, g c * a (tgt c S) c ≤ ∑ c, g c * (releaseConstant * ∑ x ∈ rows c S, r x c) := by
    induction S using Finset.induction_on with
    | empty =>
      have hgood (c : Cells) : goodProjector (tgt c ∅) = 1 := by
        have : tgt c ∅ = fun _ => none := funext fun x => by
          simp [tgt, rows, parentIn]
        rw [this, goodProjector]
        simp [goodCell_none, piKron_one]
      have hrows (c : Cells) : rows c ∅ = ∅ := by
        simp [rows, parentIn]
      simp [a, hgood, hrows]
    | insert b S hb ih =>
      let rowsB := fun c => rows c {b}
      have hsplit (c : Cells) : rows c (insert b S) = rows c S ∪ rowsB c := by
        ext x
        simp only [rows, rowsB, parentIn, Finset.mem_union, Finset.mem_filter,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, parsed, hp, hb' | hS⟩
          · exact Or.inr ⟨hx, parsed, hp, hb'⟩
          · exact Or.inl ⟨hx, parsed, hp, hS⟩
        · rintro (⟨hx, parsed, hp, hS⟩ | ⟨hx, parsed, hp, hb'⟩)
          · exact ⟨hx, parsed, hp, Or.inr hS⟩
          · exact ⟨hx, parsed, hp, Or.inl hb'⟩
      have hdisj (c : Cells) : Disjoint (rows c S) (rowsB c) := by
        refine Finset.disjoint_left.2 fun x hx hx' => ?_
        simp only [rows, rowsB, parentIn, Finset.mem_filter, Finset.mem_singleton] at hx hx'
        obtain ⟨-, p, hp, hpS⟩ := hx
        obtain ⟨-, p', hp', rfl⟩ := hx'
        exact hb (parse_unique hp hp' ▸ hpS)
      have hfresh (c : Cells) : ∀ x ∈ rowsB c, tgt c S x = none := fun x hx =>
        ite_eq_right (Finset.disjoint_right.1 (hdisj c) hx)
      -- a single parent costs at most the recorded weight of its rows on average
      let F := fun c => g c * (a (tgt c (insert b S)) c - a (tgt c S) c -
        releaseConstant * ∑ x ∈ rowsB c, r x c)
      have hzero (c : Cells) (hc : available (setup c) h (.structural b)) : F c = 0 := by
        have hB : rowsB c = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
          simp only [rowsB, rows, parentIn, Finset.mem_filter, Finset.mem_singleton] at hx
          obtain ⟨hx, p, hp, rfl⟩ := hx
          exact not_available_of_mem_releasedRows D hx hp hc
        have ht : tgt c (insert b S) = tgt c S := by
          simp only [tgt, hsplit c, hB, Finset.union_empty]
        simp [F, hB, ht]
      have havg (c : Cells) : (Fintype.card Digest : ℝ)⁻¹ *
          ∑ v, F (Function.update c (.structural b) v) ≤ 0 := by
        by_cases hc : available (setup c) h (.structural b)
        · refine le_of_eq ?_
          rw [Finset.sum_eq_zero fun v _ => hzero _ ?_, mul_zero]
          by_contra hv
          have heq := available_redraw (setup (Function.update c (.structural b) v)) h
            (.structural b) (c (.structural b)) hv
          rw [← hsetup, Function.update_idem, Function.update_eq_self] at heq
          exact hv (heq ▸ hc)
        · have hred (v : Digest) := redrawn c (.structural b) v hc
          have hR (v : Digest) : R (Function.update c (.structural b) v) = R c := by
            change releasedRows D (setup (Function.update c (.structural b) v)) h
              (h' (Function.update c (.structural b) v)) = _
            rw [(hred v).2.1, hsetup]
            exact releasedRows_redraw D (setup c) h h (h' c) _ v hc
          have hrows' (v : Digest) (S' : Finset StructuralNode) :
              rows (Function.update c (.structural b) v) S' = rows c S' := by
            simp only [rows, hR v]
          have htv (v : Digest) {x : D} {p : ParsedInput}
              (hp : parseInput publicSeed x.1 = some p) :
              releasedTargets D (setup (Function.update c (.structural b) v)) h
                  (h' (Function.update c (.structural b) v)) x =
                if p.parent = b ∧ x ∈ R c then some (targetFiber v)
                else releasedTargets D (setup c) h (h' c) x := by
            rw [(hred v).2.1, hsetup]
            exact releasedTargets_redraw D (setup c) h (h' c) b v hc hp
          have hS (v : Digest) : tgt (Function.update c (.structural b) v) S = tgt c S := by
            funext x
            simp only [tgt, hrows' v]
            split_ifs with hx
            · have hx' := hx
              simp only [rows, parentIn, Finset.mem_filter] at hx'
              obtain ⟨-, p, hp, hpS⟩ := hx'
              rw [htv v hp, ite_eq_right fun (hpb : p.parent = b ∧ x ∈ R c) => hb (hpb.1 ▸ hpS)]
            · rfl
          have hT (v : Digest) : tgt (Function.update c (.structural b) v) (insert b S) =
              fun x => if x ∈ rowsB c then some (Finset.univ.filter (digestLabel · = v))
                else tgt c S x := by
            funext x
            simp only [tgt, hrows' v, hsplit c, Finset.mem_union]
            by_cases hxB : x ∈ rowsB c
            · have hx' := hxB
              simp only [rowsB, rows, parentIn, Finset.mem_filter, Finset.mem_singleton] at hx'
              obtain ⟨hxR, p, hp, rfl⟩ := hx'
              rw [ite_eq_left (Or.inr hxB), ite_eq_left hxB, htv v hp, ite_eq_left ⟨rfl, hxR⟩]
              rfl
            · rw [ite_eq_right hxB]
              by_cases hxS : x ∈ rows c S
              · rw [ite_eq_left (Or.inl hxS), ite_eq_left hxS]
                have hx' := hxS
                simp only [rows, parentIn, Finset.mem_filter] at hx'
                obtain ⟨-, p, hp, hpS⟩ := hx'
                rw [htv v hp, ite_eq_right fun (hpb : p.parent = b ∧ x ∈ R c) => hb (hpb.1 ▸ hpS)]
              · rw [ite_eq_right (not_or.2 ⟨hxS, hxB⟩), ite_eq_right hxS]
          have hFv (v : Digest) : F (Function.update c (.structural b) v) =
              g c * (a (fun x => if x ∈ rowsB c then some (Finset.univ.filter (digestLabel · = v))
                else tgt c S x) c - a (tgt c S) c - releaseConstant * ∑ x ∈ rowsB c, r x c) := by
            simp only [F, hT v, hS v, (hred v).1, rowsB, hrows' v, a, r, (hred v).2.2]
          have hfib : ∀ k : Digest, ((Finset.univ.filter (digestLabel · = k)).card : ℝ) /
              Fintype.card DigestBits = (2 : ℝ)⁻¹ ^ 128 := card_targetFiber_div
          have key : (Fintype.card Digest : ℝ)⁻¹ * ∑ v : Digest, a (fun x => if x ∈ rowsB c then
                some (Finset.univ.filter (digestLabel · = v)) else tgt c S x) c ≤
              a (tgt c S) c + releaseConstant * ∑ x ∈ rowsB c, r x c :=
            expect_re_trace_one_sub_goodProjector_release_le (X := D) (A := A) digestLabel _
              (pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)) hfib (tgt c S) (rowsB c)
              (hfresh c) (hτ c) (fun x _ => hV c x)
          have hcard : (Fintype.card Digest : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
          rw [Finset.sum_congr rfl fun v _ => hFv v, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, nsmul_eq_mul]
          have hsplit' : (Fintype.card Digest : ℝ)⁻¹ * (g c * (∑ v : Digest, a (fun x =>
                if x ∈ rowsB c then some (Finset.univ.filter (digestLabel · = v))
                else tgt c S x) c - Fintype.card Digest * a (tgt c S) c -
                Fintype.card Digest * (releaseConstant * ∑ x ∈ rowsB c, r x c))) =
              g c * ((Fintype.card Digest : ℝ)⁻¹ * ∑ v : Digest, a (fun x =>
                if x ∈ rowsB c then some (Finset.univ.filter (digestLabel · = v))
                else tgt c S x) c - (a (tgt c S) c + releaseConstant * ∑ x ∈ rowsB c, r x c)) := by
            field_simp
            ring
          rw [hsplit']
          exact mul_nonpos_of_nonneg_of_nonpos (hg c) (sub_nonpos.2 key)
      have hF : ∑ c, F c ≤ 0 := by
        rw [HiddenRelease.sum_eq_sum_mul_sum_update (.structural b)]
        exact Finset.sum_nonpos fun c _ => havg c
      have hexpand (c : Cells) : g c * (releaseConstant * ∑ x ∈ rows c (insert b S), r x c) =
          g c * (releaseConstant * ∑ x ∈ rows c S, r x c) +
            g c * (releaseConstant * ∑ x ∈ rowsB c, r x c) := by
        rw [hsplit c, Finset.sum_union (hdisj c)]
        ring
      simp only [hexpand, Finset.sum_add_distrib]
      have hF' : ∑ c, g c * a (tgt c (insert b S)) c ≤ ∑ c, g c * a (tgt c S) c +
          ∑ c, g c * (releaseConstant * ∑ x ∈ rowsB c, r x c) := by
        have : ∑ c, F c = ∑ c, g c * a (tgt c (insert b S)) c - ∑ c, g c * a (tgt c S) c -
            ∑ c, g c * (releaseConstant * ∑ x ∈ rowsB c, r x c) := by
          simp only [F, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
        linarith
      linarith
  have hrows (c : Cells) : rows c Finset.univ = R c :=
    Finset.filter_true_of_mem fun x hx => by
      obtain ⟨p, hp⟩ := exists_parse_of_mem_releasedRows D hx
      exact ⟨p, hp, Finset.mem_univ _⟩
  have htgt (c : Cells) : tgt c Finset.univ = releasedTargets D (setup c) h (h' c) := by
    funext x
    simp only [tgt, hrows c]
    split_ifs with hx
    · rfl
    · exact (ite_eq_right hx).symm
  simpa only [htgt, hrows] using claim Finset.univ

/-! ## Release charges against release weights -/

variable {X : Type} [Fintype X] [DecidableEq X] (address : X → D)

private theorem potential_conj_tsum {J Z : Type*} [Fintype J] [Fintype Z]
    (K : Matrix Z (Database D DigestBits) ℂ)
    (M : Matrix (J × Database D DigestBits) (J × Database D DigestBits) ℂ) {ι : Type*}
    {g : ι → Matrix (J × Database D DigestBits) (J × Database D DigestBits) ℂ}
    (hg : Summable g) (hpos : ∀ b, (g b).PosSemidef) :
    potential K (MatrixMap.conj M (∑' b, g b)) = ∑' b, potential K (MatrixMap.conj M (g b)) := by
  rw [MatrixMap.map_tsum _ hg]
  exact potential_tsum K (MatrixMap.summable_comp _ hg) fun b => by
    rw [MatrixMap.conj_apply]
    exact (hpos b).mul_mul_conjTranspose_same _

open Classical in
/-- At one signing arrival, occupancy pays for the newly released targets on average.
The weight and input may depend on all coordinates available before this request.
A total-table input has zero potential along the uniform answer direction. -/
theorem sum_releaseCharge_le_of_redraw (prf publicSeed : Digest) (padding : Padding)
    (memo : Bytes → Digest) (hist : List HashOutput) (request : Message)
    (σ : Cells → Matrix (Unit × Database D DigestBits) (Unit × Database D DigestBits) ℂ)
    (g : Cells → ℝ) (hg : ∀ c, 0 ≤ g c)
    (hσ : ∀ c, (σ c).PosSemidef)
    (ht : ∀ c z, potential (uniformAt DigestBits z) (σ c) = 0)
    (hr : ∀ c i v, ¬ available ⟨prf, publicSeed, (c, padding)⟩ hist i →
      g (Function.update c i v) = g c ∧ σ (Function.update c i v) = σ c) :
    let setup : Cells → Setup := fun c => ⟨prf, publicSeed, (c, padding)⟩
    ∑ c, ENNReal.ofReal (g c) * releaseCharge D X (setup c) memo hist (.inr request) (σ c) ≤
      ∑ c, ENNReal.ofReal (g c) * releaseWeight D X (setup c) memo hist (.inr request) (σ c) := by
  intro setup
  let ledger := fun c y => serveSigningDigest hist (signBranch D (setup c) memo request y).1
  let τ := fun c y => MatrixMap.conj (signBranchKraus D (setup c).pk memo request y) (σ c)
  have hτ (c : Cells) (y : DigestBits) : (τ c y).PosSemidef := by
    simp only [τ]
    exact (hσ c).mul_mul_conjTranspose_same _
  have hV (c : Cells) (y : DigestBits) (z : D) :
      τ c y * ((1 : Matrix Unit Unit ℂ) ⊗ₖ uniformAt DigestBits z) = 0 := by
    exact mul_one_kronecker_eq_zero_of_potential_eq_zero _
      (isStarProjection_uniformAt z).isSelfAdjoint (hτ c y)
      (potential_conj_eq_zero_of_commute _ _
        (commute_signBranchKraus_uniformAt D (setup c).pk memo request y z) (hσ c) (ht c z))
  have redrawn (y : DigestBits) (c : Cells) (i : Node) (v : Digest)
      (hi : ¬ available (setup c) hist i) :
      g (Function.update c i v) = g c ∧ ledger (Function.update c i v) y = ledger c y ∧
        τ (Function.update c i v) y = τ c y := by
    have hpk : (setup (Function.update c i v)).pk = (setup c).pk :=
      pk_redraw (setup c) hist i v hi
    obtain ⟨hg', hσ'⟩ := hr c i v hi
    refine ⟨hg', ?_, ?_⟩
    · simp only [ledger, signBranch_fst, hpk]
    · simp only [τ, hpk, hσ']
  let charge := fun c y => (((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 - goodProjector
    (releasedTargets D (setup c) hist (ledger c y)))) * τ c y).trace.re
  let weight := fun c y => releaseConstant * ∑ z ∈ releasedRows D (setup c) hist (ledger c y),
    (((1 : Matrix Unit Unit ℂ) ⊗ₖ labelProjector (fun d : Database D DigestBits ↦ (d z).isSome)
      true) * τ c y).trace.re
  have charge_nonneg (c : Cells) (y : DigestBits) : 0 ≤ charge c y := by
    simp only [charge]
    rw [one_kronecker_one_sub]
    exact MatrixMap.re_trace_mul_nonneg
      (isStarProjection_one_kronecker_goodProjector _).one_sub (hτ c y)
  have weight_nonneg (c : Cells) (y : DigestBits) : 0 ≤ weight c y :=
    mul_nonneg releaseConstant_nonneg (AdaptiveFors.sum_re_trace_labelProjector_nonneg _ (hτ c y))
  have hl (c : Cells) (y : DigestBits) :
      referenceLedger X (.inr request) (signBranch D (setup c) memo request y) hist =
        ledger c y :=
    referenceLedger_inr X request _ hist
  have hC (c : Cells) : releaseCharge D X (setup c) memo hist (.inr request) (σ c) =
      ∑ y, ENNReal.ofReal (charge c y) := by
    refine (releaseCharge_inr_eq_sum D (setup c) memo request hist (σ c)).trans
      (Finset.sum_congr rfl fun y _ => ?_)
    rw [hl, potential_one_sub_eq (isStarProjection_goodProjector _),
      ← one_kronecker_one_sub]
  have hW (c : Cells) : releaseWeight D X (setup c) memo hist (.inr request) (σ c) =
      ∑ y, ENNReal.ofReal (weight c y) := by
    refine (releaseWeight_inr_eq_sum D (setup c) memo request hist (σ c)).trans
      (Finset.sum_congr rfl fun y _ => ?_)
    rw [hl, AdaptiveFors.potential_occupancyFactor_eq_sum,
      ← ENNReal.ofReal_mul releaseConstant_nonneg]
  have hsum (F : Cells → DigestBits → ℝ) (hF : ∀ c y, 0 ≤ F c y) :
      ∑ c, ENNReal.ofReal (g c) * ∑ y, ENNReal.ofReal (F c y) =
        ∑ y, ENNReal.ofReal (∑ c, g c * F c y) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (hg c) (hF c y)]
    exact Finset.sum_congr rfl fun c _ => (ENNReal.ofReal_mul (hg c)).symm
  simp only [hC, hW]
  rw [hsum charge charge_nonneg, hsum weight weight_nonneg]
  exact Finset.sum_le_sum fun y _ => ENNReal.ofReal_le_ofReal
    (sum_re_trace_releasedTargets_le D prf publicSeed padding hist (fun c => ledger c y)
      (fun c => τ c y) g hg (redrawn y) (fun c => hτ c y) (fun c => hV c y))

open Classical QuantumComp in
/-- **Release charges against release weights.** Run any program against the projected reference
from the empty database, over uniformly sampled graph cells. On average over the cells, with the
indicator of a set of cells closed under redrawing coordinates unavailable at a ledger, the release
charges of the signing calls are at most their release weights.

Both sides are sums over the signing arrivals and the digest branches of their reads. At a fixed
arrival and branch, the state and the released rows depend on the cells only through coordinates
available at the arrival's ledger (`projectedPrefix_branch_redraw`, `signBranch_fst`), and the
state has no component along `|φ₀⟩` (`potential_projectedPrefix_branch_uniformAt_eq_zero`), so
`sum_re_trace_releasedTargets_le` applies. -/
theorem sum_releaseCharge_le_sum_releaseWeight (prf publicSeed : Digest) (padding : Padding)
    (memo : Bytes → Digest) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : PublicKey → QuantumComp L (referenceSpec X) Z A) (served : List HashOutput)
    (initial : SubState A) (good : Cells → Prop) [DecidablePred good]
    (hgood : ∀ c h i v, ¬ available ⟨prf, publicSeed, (c, padding)⟩ h i →
      (good (Function.update c i v) ↔ good c)) :
    let setup : Cells → Setup := fun c => ⟨prf, publicSeed, (c, padding)⟩
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    ∑ c, (if good c then historyArrivalWeight (D := QReg.of (Database D DigestBits)) I
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address (setup c) memo) (releaseCharge D X (setup c) memo)
        (x (setup c).pk) served start.matrix else 0) ≤
      ∑ c, (if good c then historyArrivalWeight (D := QReg.of (Database D DigestBits)) I
        (fun _ _ h => h) (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address (setup c) memo) (releaseWeight D X (setup c) memo)
        (x (setup c).pk) served start.matrix else 0) := by
  intro setup start
  let signing : (referenceSpec X).Port → Bool := fun i => !referenceDirect X i
  let run := fun c n => projectedPrefix D address I signing (setup c) memo (x (setup c).pk)
    served n
  let Weight := List HashOutput → ∀ i : (referenceSpec X).Port,
    Matrix ((referenceSpec X).In i × Database D DigestBits)
      ((referenceSpec X).In i × Database D DigestBits) ℂ → ℝ≥0∞
  have hstart : start.matrix.PosSemidef := start.posSemidef
  have ranks (c : Cells) (wt : Weight) (hinl : ∀ h u σ, wt h (.inl u) σ = 0)
      (additive : ∀ h i {ι : Type _}
        (g : ι → Matrix ((referenceSpec X).In i × Database D DigestBits)
          ((referenceSpec X).In i × Database D DigestBits) ℂ),
          Summable g → (∀ b, (g b).PosSemidef) → wt h i (∑' b, g b) = ∑' b, wt h i (g b)) :
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
          (referenceLedger X) (SubState.basis Database.empty)
          (projectedSteps D address (setup c) memo) wt (x (setup c).pk) served start.matrix =
        ∑' n, ∑' a, wt a.history a.port
          (callInput a.expose (Database D DigestBits) ((run c n).branch a start.matrix)) := by
    have h := tsum_rankPrefix_branchWeight_eq (spec := referenceSpec X)
      (H := List HashOutput) (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
      (referenceLedger X)
      (SubState.basis Database.empty) (projectedSteps D address (setup c) memo) wt signing
      additive (x (setup c).pk) served hstart
    have hsel : (fun h i σ => if signing i then wt h i σ else 0) = wt := by
      funext h i σ
      cases i with
      | inl u => simp [signing, hinl]
      | inr request => simp [signing]
    rw [hsel] at h
    rw [← h]
    refine tsum_congr fun n => ?_
    rw [DSubInstrument.branchWeight_eq_tsum]
    rfl
  have eC (c : Cells) := ranks c (releaseCharge D X (setup c) memo) (fun _ _ _ => rfl)
    fun h i _ g hg hpos => by
      cases i with
      | inl u =>
        change (0 : ℝ≥0∞) = ∑' _, (0 : ℝ≥0∞)
        simp
      | inr request =>
        simp only [releaseCharge]
        rw [tsum_comm]
        exact tsum_congr fun r => potential_conj_tsum D (J := Unit) _ _ hg hpos
  have eW (c : Cells) := ranks c (releaseWeight D X (setup c) memo) (fun _ _ _ => rfl)
    fun h i _ g hg hpos => by
      cases i with
      | inl u =>
        change (0 : ℝ≥0∞) = ∑' _, (0 : ℝ≥0∞)
        simp
      | inr request =>
        simp only [releaseWeight]
        rw [tsum_comm]
        exact tsum_congr fun r => (congrArg (ENNReal.ofReal releaseConstant * ·)
          (potential_conj_tsum D (J := Unit) _ _ hg hpos)).trans ENNReal.tsum_mul_left.symm
  let g : Cells → ℝ := fun c => if good c then 1 else 0
  have hg (c : Cells) : 0 ≤ g c := by simp only [g]; split_ifs <;> norm_num
  have hite (c : Cells) (S : ℝ≥0∞) : (if good c then S else 0) = ENNReal.ofReal (g c) * S := by
    simp only [g]; split_ifs <;> simp
  have swap (F : Cells → ℕ → QueryArrival (referenceSpec X) (List HashOutput) → ℝ≥0∞) :
      ∑ c, ENNReal.ofReal (g c) * ∑' n, ∑' a, F c n a =
        ∑' n, ∑' a, ∑ c, ENNReal.ofReal (g c) * F c n a := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun n => ?_
    exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
  simp only [eC, eW, hite, swap]
  refine tsum_le_tsum fun n => tsum_le_tsum fun a => ?_
  rcases a with ⟨hist, B, port, E, e⟩
  cases port with
  | inl u =>
    change ∑ c, ENNReal.ofReal (g c) * 0 ≤ ∑ c, ENNReal.ofReal (g c) * 0
    exact le_rfl
  | inr request =>
    let a : QueryArrival (referenceSpec X) (List HashOutput) := ⟨hist, B, .inr request, E, e⟩
    let σ := fun c => callInput e (Database D DigestBits) ((run c n).branch a start.matrix)
    have hσ (c : Cells) : (σ c).PosSemidef :=
      posSemidef_callInput e ((run c n).posSemidef_branch_apply _ hstart)
    refine sum_releaseCharge_le_of_redraw D (X := X) prf publicSeed padding memo hist request σ g
      hg hσ ?_ ?_
    · intro c z
      simp only [σ]
      erw [potential_callInput]
      exact potential_projectedPrefix_branch_uniformAt_eq_zero D address I signing (setup c)
        memo (x (setup c).pk) served n z hstart
        (potential_uniformAt_kronecker_single_empty initial.matrix z) a
    · intro c i v hi
      refine ⟨by simp only [g, hgood c hist i v hi], ?_⟩
      have hbranch := projectedPrefix_branch_redraw D address I signing (setup c) memo x served n
        a i v hi
      change callInput e (Database D DigestBits) ((projectedPrefix D address I signing
        (redraw (setup c) i v) memo (x (redraw (setup c) i v).pk) served n).branch a
          start.matrix) = callInput e (Database D DigestBits) ((projectedPrefix D address I
            signing (setup c) memo (x (setup c).pk) served n).branch a start.matrix)
      rw [hbranch]

/-! ## Finiteness of the release weights -/

/-- **The release weights are paid by the direct calls.** On a publicly separated setup, the
release weights of all signing calls of a run from the empty database are at most the release
constant times the traces of the inputs of its direct calls. The occupancy of the unreleased rows,
scaled by the release constant, is a history potential: a direct call raises it by at most the
release constant times its trace, and a signing call releases exactly its release weight. -/
theorem historyArrivalWeight_releaseWeight_le (setup : Setup)
    (separated : ¬ HashSeparation.Possible (setup.publicSeed, setup.pk.root))
    (memo : Bytes → Digest) {L : LocalSig} (I : L.Interp) {Z : QReg → Type} {A : QReg}
    (x : QuantumComp L (referenceSpec X) Z A) (served : List HashOutput) (initial : SubState A) :
    let start := initial.prod (SubState.basis (Database.empty : Database D DigestBits))
    historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo) (releaseWeight D X setup memo) x served
        start.matrix ≤
      historyArrivalWeight (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
        (referenceLedger X) (SubState.basis Database.empty)
        (projectedSteps D address setup memo)
        (fun _ i σ => if referenceDirect X i then
          ENNReal.ofReal releaseConstant * ENNReal.ofReal σ.trace.re else 0) x served
        start.matrix := by
  intro start
  let w := ENNReal.ofReal releaseConstant
  let K := fun h : List HashOutput =>
    ((√releaseConstant : ℝ) : ℂ) • occupancyFactor (Y := DigestBits) (unreleasedRows D setup h)
  have hK (h : List HashOutput) {B : Type} [Fintype B]
      (ρ : Matrix (B × Database D DigestBits) (B × Database D DigestBits) ℂ) :
      potential (K h) ρ = w * potential (occupancyFactor (Y := DigestBits)
        (unreleasedRows D setup h)) ρ :=
    potential_sqrt_smul _ releaseConstant_nonneg _ ρ
  have telescope := historyArrivalWeight_le_potential (spec := referenceSpec X)
    (H := List HashOutput) (D := QReg.of (Database D DigestBits)) I (fun _ _ h => h)
    (referenceLedger X) (SubState.basis Database.empty) (projectedSteps D address setup memo) K
    (fun _ _ _ _ _ => le_rfl) (releaseWeight D X setup memo)
    (fun _ i σ => if referenceDirect X i then w * ENNReal.ofReal σ.trace.re else 0)
    (fun h i σ hσ => by
      simp only [projectedSteps_kraus, hK]
      cases i with
      | inl u =>
        cases u
        simp only [releaseWeight_inl, zero_add, referenceDirect_inl, ↓reduceIte,
          referenceLedger_inl, projectedKraus_inl]
        change ∑' _ : Unit, _ ≤ _
        rw [tsum_fintype, Fintype.sum_unique, ← mul_add]
        refine mul_le_mul_right ((potential_occupancyFactor_projectedDirectKraus_le D address
          setup h hσ).trans (add_le_add le_rfl (rowWeight_le_trace _ hσ))) w
      | inr request =>
        simp only [referenceDirect_inr, Bool.false_eq_true, ↓reduceIte, add_zero,
          projectedKraus_inr]
        have hsub (r : SigningResult) : ∀ d ∈ h, d ∈ referenceLedger X (.inr request) r h :=
          fun d hd => by
            rw [referenceLedger_inr (X := X) request r h]
            exact mem_serveSigningDigest_of_mem _ hd
        have hout (r : SigningResult) :
            (MatrixMap.conj (signKraus D setup memo request r) σ).PosSemidef :=
          (MatrixMap.isCP_conj _).posSemidef hσ
        change (∑' r, w * potential (occupancyFactor (Y := DigestBits) (releasedRows D setup h
            (referenceLedger X (.inr request) r h)))
            (MatrixMap.conj (signKraus D setup memo request r) σ)) + _ ≤ _
        rw [← tsum_add]
        calc _ = ∑' r, w * potential (occupancyFactor (Y := DigestBits)
              (unreleasedRows D setup h)) (MatrixMap.conj (signKraus D setup memo request r) σ) :=
              tsum_congr fun r => by
                rw [potential_occupancyFactor_unreleasedRows D setup (hsub r) (hout r), mul_add]
                exact add_comm _ _
          _ ≤ _ := by
              rw [ENNReal.tsum_mul_left]
              exact mul_le_mul_right (tsum_potential_branch_le_of_commute
                (signStep D setup memo request) _ (branch_signStep D setup memo request) _
                (fun r => commute_signKraus_occupancyFactor D setup separated memo request r h)
                hσ) w)
    x served start.posSemidef
  have hzero : potential (K served) start.matrix = 0 := by
    change potential (K served) (initial.matrix ⊗ₖ
      Matrix.single (Database.empty : Database D DigestBits) Database.empty 1) = 0
    rw [potential_kronecker_single_eq_zero]
    rw [Matrix.smul_mul, occupancyFactor_mul_single_empty, smul_zero]
  rw [hzero, zero_add] at telescope
  exact telescope

end SLHDSA.SHAKE128s.CanonicalOverlay
