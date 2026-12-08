/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module
public import HashSig.SLHDSA.SHAKE128s.Quantum.Game
import all HashSig.SLHDSA.SHAKE128s.Quantum.Game
import QuantumFoundations.Pure.Instrument
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coherent search in the SHAKE-128s game

A Grover round reads the oracle, marks the response by a phase, uncomputes the response,
and applies diffusion. A fixed number of rounds uses two direct calls per round. On the
fixture's table one round concentrates the uniform superposition on the marked address.
-/

public section

open Quantum OracleComp OracleSpec Matrix WithLp
open scoped ENNReal ComplexOrder InnerProductSpace

namespace SLHDSA.SHAKE128s.QuantumGame.InterferenceFixture

private abbrev W := Workspace 1 Unit

private def zeroAnswer : FIPS205.Answer := Vector.replicate _ 0
private def marker : FIPS205.Answer := Vector.replicate _ 1

private def point (i : Fin 4) : W :=
  ((⟨1, fun _ => UInt8.ofNat i.val⟩, zeroAnswer), ())

private theorem point_bytes (i : Fin 4) : (point i).1.1.bytes = [UInt8.ofNat i.val] := by
  fin_cases i <;> rfl

private theorem point_injective : Function.Injective point := by
  intro i j h
  have hbytes := congrArg (fun x : W => x.1.1.bytes) h
  rw [point_bytes, point_bytes] at hbytes
  fin_cases i <;> fin_cases j <;> simp_all

private noncomputable def searchPoints : Finset W :=
  Finset.univ.map ⟨point, point_injective⟩

private theorem point_mem (i : Fin 4) : point i ∈ searchPoints :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private noncomputable def uniformVec : EuclideanSpace ℂ W :=
  toLp 2 (fun w => if w ∈ searchPoints then 1 / 2 else 0)

private noncomputable def markedVec : EuclideanSpace ℂ W :=
  toLp 2 (fun w => if w = point 0 then -(1 / 2) else uniformVec.ofLp w)

private theorem uniform_inner : ⟪uniformVec, uniformVec⟫_ℂ = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  rw [← Finset.sum_subset (Finset.subset_univ searchPoints)]
  · rw [searchPoints, Finset.sum_map, Fin.sum_univ_four]
    norm_num [uniformVec, point_mem]
  · intro w _ hw
    simp [uniformVec, hw]

private theorem uniform_marked_inner : ⟪uniformVec, markedVec⟫_ℂ = 1 / 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  rw [← Finset.sum_subset (Finset.subset_univ searchPoints)]
  · rw [searchPoints, Finset.sum_map, Fin.sum_univ_four]
    norm_num [uniformVec, markedVec, point_mem, point_injective.eq_iff]
  · intro w _ hw
    simp [uniformVec, hw]

private theorem uniform_norm : ‖uniformVec‖ ≤ 1 := by
  have h : ‖uniformVec‖ ^ 2 = 1 := by
    rw [← trace_re_ketBra_self, trace_ketBra, uniform_inner, Complex.one_re]
  nlinarith [norm_nonneg uniformVec]

private noncomputable def uniformState : SubState W :=
  SubState.ofVector uniformVec uniform_norm

private noncomputable def phaseValue (w : W) : ℂ :=
  if w.1.2 = marker then -1 else 1

private noncomputable def phaseMatrix : Matrix W W ℂ := diagonal phaseValue

private theorem phase_isometry : phaseMatrixᴴ * phaseMatrix = 1 := by
  rw [phaseMatrix, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    simp only [diagonal_apply_eq, one_apply_eq]
    by_cases hm : x.1.2 = marker <;> simp [phaseValue, hm]
  · simp [diagonal_apply_ne _ h, one_apply_ne h]

private noncomputable def projector : Matrix W W ℂ := ketBra uniformVec uniformVec

private theorem projector_sq : projector * projector = projector := by
  rw [show projector * projector = projector * ketBra uniformVec uniformVec from rfl,
    mul_ketBra, projector, ketBra_applyVec, uniform_inner, one_smul]

private noncomputable def diffusionMatrix : Matrix W W ℂ := (2 : ℂ) • projector - 1

private theorem diffusion_isometry : diffusionMatrixᴴ * diffusionMatrix = 1 := by
  have hstar : projectorᴴ = projector := conjTranspose_ketBra uniformVec uniformVec
  rw [diffusionMatrix, conjTranspose_sub, conjTranspose_smul, hstar, conjTranspose_one]
  rw [show star (2 : ℂ) = 2 by simp]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, projector_sq]
  module

private noncomputable def gate (K : Matrix W W ℂ) (hK : Kᴴ * K = 1) :
    SubInstrument W W (Fin 1) :=
  (SubInstrument.ofIsometry K hK).map (fun _ => 0)

private theorem gate_matrix (K : Matrix W W ℂ) (hK : Kᴴ * K = 1) (ρ : SubState W) :
    ((gate K hK).post ρ 0).matrix = MatrixMap.conj K ρ.matrix := by
  rw [DSubInstrument.matrix_post, gate, DSubInstrument.branch_map_apply_univ]
  simp [SubInstrument.branch_ofIsometry_apply]

/-- Apply a fixed number of compute–phase–uncompute and diffusion rounds before continuing. -/
noncomputable def groverRounds : ℕ → Program 1 Unit → Program 1 Unit
  | 0, next => next
  | n + 1, next =>
    .hash (.act (gate phaseMatrix phase_isometry) fun _ =>
      .hash (.act (gate diffusionMatrix diffusion_isometry) fun _ => groverRounds n next))

/-- A fixed-round search followed by a submission uses two direct calls per round. -/
theorem groverRounds_finish_within (rounds : ℕ) (g : Game.Forgery) :
    (groverRounds rounds (.finish g)).Within (2 * rounds) 0 := by
  induction rounds with
  | zero => trivial
  | succ n ih =>
    have hq : 0 < 2 * (n + 1) := by omega
    have hq' : 0 < 2 * (n + 1) - 1 := by omega
    have hsub : 2 * (n + 1) - 1 - 1 = 2 * n := by omega
    simpa only [groverRounds, Program.Within, hq, hq', hsub, true_and, forall_const] using ih

private def table (bytes : Bytes) : FIPS205.Answer :=
  if bytes = [0] then marker else zeroAnswer

private noncomputable def hashState (ρ : SubState W) : SubState W :=
  (((SubInstrument.relabel (queryPerm (fun x => table x.bytes))).frame Unit).post ρ ())

private theorem hash_matrix (ρ : SubState W) (x y : W) :
    (hashState ρ).matrix x y =
      ρ.matrix ((x.1.1, xorAnswer x.1.2 (table x.1.1.bytes)), x.2)
        ((y.1.1, xorAnswer y.1.2 (table y.1.1.bytes)), y.2) :=
  query_matrix _ _ _ _

private def queriedPoint (i : Fin 4) : W :=
  (queryPerm (fun x => table x.bytes) (point i).1, ())

-- Measuring the address during the query would zero this off-diagonal entry.
example : (hashState uniformState).matrix (queriedPoint 0) (queriedPoint 1) = 1 / 4 := by
  rw [hash_matrix]
  simp only [queriedPoint, queryPerm, Equiv.coe_fn_mk, xorAnswer_cancel]
  change uniformState.matrix (point 0) (point 1) = _
  norm_num [uniformState, uniformVec, point_mem]

private theorem phase_after_xor (x : W) :
    phaseValue ((x.1.1, xorAnswer x.1.2 (table x.1.1.bytes)), x.2) *
      uniformVec.ofLp x = markedVec.ofLp x := by
  by_cases hw : x ∈ searchPoints
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
    have hzero (a : FIPS205.Answer) : xorAnswer zeroAnswer a = a := by
      ext j hj
      simp [zeroAnswer, xorAnswer]
    have hne : zeroAnswer ≠ marker := by
      intro h
      have hh := congrArg (fun (a : FIPS205.Answer) => a[0]) h
      simp [zeroAnswer, marker] at hh
    change phaseValue (((point i).1.1, xorAnswer zeroAnswer (table (point i).1.1.bytes)),
      (point i).2) * uniformVec.ofLp (point i) = markedVec.ofLp (point i)
    simp only [phaseValue, hzero, table, point_bytes, markedVec, ofLp_toLp,
      uniformVec, point_mem, ite_true, point_injective.eq_iff]
    fin_cases i <;> norm_num [hne]
  · have hnot : x ≠ point 0 := fun h => hw (h ▸ point_mem 0)
    simp [uniformVec, markedVec, hw, hnot]

private theorem phase_step_matrix :
    (hashState ((gate phaseMatrix phase_isometry).post (hashState uniformState) 0)).matrix =
      ketBra markedVec markedVec := by
  ext x y
  rw [hash_matrix, gate_matrix]
  simp only [MatrixMap.conj_apply, phaseMatrix, diagonal_conjTranspose,
    diagonal_mul, mul_diagonal, Pi.star_apply]
  rw [hash_matrix]
  simp only [xorAnswer_cancel, uniformState, SubState.matrix_ofVector, ketBra_apply]
  rw [← phase_after_xor x, ← phase_after_xor y, star_mul']
  ring

private noncomputable def targetVec : EuclideanSpace ℂ W :=
  toLp 2 (Pi.single (point 0) 1)

private theorem diffuse_marked : diffusionMatrix •ᵥ markedVec = targetVec := by
  rw [diffusionMatrix, sub_applyVec, one_applyVec]
  have h : ((2 : ℂ) • projector) •ᵥ markedVec = uniformVec := by
    have hscale (c : ℂ) (M : Matrix W W ℂ) (v : EuclideanSpace ℂ W) :
        (c • M) •ᵥ v = c • (M •ᵥ v) := by
      ext w
      simp
    rw [hscale, projector]
    rw [ketBra_applyVec, uniform_marked_inner, smul_smul]
    norm_num
  rw [h]
  ext w
  by_cases hw : w = point 0
  · subst w
    norm_num [uniformVec, markedVec, targetVec, point_mem]
  · simp [markedVec, targetVec, hw]

private theorem target_matrix : ketBra targetVec targetVec = (SubState.basis (point 0)).matrix := by
  ext x y
  by_cases hx : x = point 0 <;> by_cases hy : y = point 0 <;>
    simp_all [ketBra_apply, targetVec, SubState.matrix_basis, eq_comm]

private theorem grover_step :
    (gate diffusionMatrix diffusion_isometry).post
        (hashState ((gate phaseMatrix phase_isometry).post (hashState uniformState) 0)) 0 =
      SubState.basis (point 0) := by
  apply SubState.ext
  rw [gate_matrix, phase_step_matrix, conj_ketBra_self, diffuse_marked, target_matrix]


private def fixedCache : Cache := QueryCache.ofFn (fun bytes => some (table bytes))

private theorem readAddresses (n : ℕ) (addresses : Fin n → Address 1) :
    (simulateQ (RandomOracleModel.impl Bytes FIPS205.Answer)
      (Fin.mOfFn n fun i => liftM
        ((Game.World FIPS205.Answer).query (.inr (addresses i).bytes)))).run fixedCache =
      pure ((fun i => table (addresses i).bytes), fixedCache) := by
  induction n with
  | zero =>
    simp only [Fin.mOfFn, simulateQ_pure, StateT.run_pure]
    exact congrArg (fun f => pure (f, fixedCache)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Fin.mOfFn, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    change
      (((Bytes →ₒ FIPS205.Answer).randomOracle (addresses 0).bytes).run fixedCache >>= _) = _
    have hhit : fixedCache (addresses 0).bytes = some (table (addresses 0).bytes) := rfl
    rw [randomOracle.run_eq, hhit]
    simp only [pure_bind, simulateQ_bind, StateT.run_bind]
    rw [ih (fun i => addresses i.succ)]
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    congr 1
    refine Prod.ext ?_ rfl
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem observe_window (f : (Address 1 → FIPS205.Answer) → Cache → ℝ≥0∞) :
    observe fixedCache (readWindow 1) f = f (fun x => table x.bytes) fixedCache := by
  classical
  unfold observe readWindow
  rw [simulateQ_map, StateT.run_map, readAddresses, map_pure]
  simpa only [Equiv.symm_apply_apply] using
    (tsum_prEvent_pure_mul ((fun x : Address 1 => table x.bytes), fixedCache)
      (fun z => f z.1 z.2))

private noncomputable def measureMarked : SubInstrument W W (Fin 2) :=
  DSubInstrument.classical (fun w => if w = point 0 then 1 else 0) (fun w => w)

private def toyScheme : Game.ExternalScheme FIPS205.Answer Unit Unit where
  keygen := pure ((), ())
  sign _ _ := pure none
  verify _ _ bytes := pure (bytes == [1])

private def submit (result : Fin 2) : Game.Forgery :=
  ⟨⟨[], []⟩, if result = 1 then [1] else [0]⟩

private noncomputable def search : Program 1 Unit :=
  groverRounds 1 (.act measureMarked (fun result => .finish (submit result)))

-- There are two direct queries and no signing attempts on every branch, including failure.
example : search.Within 2 0 := by
  simp [search, groverRounds, Program.Within]

-- The fixed-table evaluator observes the winning output with exactly two charged direct calls.
example :
    search.eval toyScheme ((), ()) 0
      (fun z => if Game.Wins z.1 ∧ z.2 .hash = 2 then 1 else 0)
      fixedCache [] 0 0 uniformState = 1 := by
  simp only [search, groverRounds, Program.eval, observe_window, Fin.sum_univ_one]
  have step := grover_step
  unfold hashState at step
  rw [step, Fin.sum_univ_two]
  simp [toyScheme, submit, countHashes_pure, observe_pure, Game.countQueries,
    DSubInstrument.matrix_post, measureMarked, SubState.matrix_basis,
    DSubInstrument.branch_classical_basis, Game.Wins, Game.Fresh, Game.sourceCounts,
    Game.Counts.single]

end SLHDSA.SHAKE128s.QuantumGame.InterferenceFixture
