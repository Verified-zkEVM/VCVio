/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/

module

public import PolyFun.PFunctor.Handler.Stateful
public import PolyFun.Realizability.Substitute
public import VCVio.OracleComp.QueryTracking.ListCache

/-!
# Stateful handler closure and Option-safe list-cache refinement

This file adds three building blocks for step-class realizability (`IsPolyRealizableWithSilentOn`)
of cryptographic reductions:

1. **Stateful handler closure (`simulateQ_stateT`):** `PolyFun.Realizability.Substitute` covers
   stateless handlers `Handler (FreeM r) p`. Here we lift polynomial realizability to stateful
   handlers `impl : Handler (StateT σ (FreeM r)) p` via `PolyRun.loop` over the product loop
   state `σ × R.machine.State`.

   Strictly additive state growth `size σ' ≤ size σ + g (size q)` alone is **unsound** under
   adaptive response-to-query feedback: `leakStep (s, q) = (s + q, s + q)` with an echo caller
   drives `s_t = 2 ^ t * s_0` (`stateT_feedback_blowup_exp`). Therefore the theorem requires all
   three invariants:
   * (H1) the outer program has a polynomial run over `allowsP` and calls only positions in `t`;
   * (H2) every answer `r.1` returned by `impl` along `allows` satisfies `allowsP` uniformly in `σ`;
   * (H3) each step preserves `stateInv input` and grows `size σ` by at most `stepGrow input`,
     polynomially bounded in the input.

2. **List-state and logging specializations:** clean wrappers for `List ε` state (such as
   `EncryptThenMac.forger`) and `QueryLog` accumulation.

3. **Option-safe `ListCache` refinement:** wrappers around `QueryImpl.ListCache.handler` showing
   that head-cons prepend and `List.lookup` handle overwrites and `Range = Option β` without
   sentinel conflation (`listCache_option_some_none`, `option_flatten_counterexample`).
-/

public section

universe u v

namespace PFunctor

namespace Handler.Stateful

/-- Append a call to `tick` after each step of a stateful free handler, preserving both the
returned answer and the successor state. -/
@[expose] def thenTick {p : PFunctor.{u, u}} {r : PFunctor.{u, u}} {σ : Type u}
    (impl : Stateful (FreeM r) σ p) (tick : r.A) : Stateful (FreeM r) σ p where
  toFun pos := StateT.mk fun state =>
    (impl pos).run state >>= fun res =>
      (FreeM.lift tick).bind fun _ => FreeM.pure res

@[simp] theorem thenTick_run {p : PFunctor.{u, u}} {r : PFunctor.{u, u}} {σ : Type u}
    (impl : Stateful (FreeM r) σ p) (tick : r.A) (pos : p.A) (state : σ) :
    (impl.thenTick tick pos).run state =
      (impl pos).run state >>= fun res =>
        (FreeM.lift tick).bind fun _ => FreeM.pure res := rfl

/-- Running a lifted stateful handler with silent ticks and erasing the silent calls gives the
exact run of the original stateful handler. -/
theorem liftM_eraseSilent_run_thenTick {p : PFunctor.{u, u}} {q : PFunctor.{u, u}} {σ : Type u}
    {α : Type u} (impl : Stateful (FreeM q) σ p) (prog : FreeM p α) (state : σ) :
    let lifted : Stateful (FreeM (q + y.{u, u})) σ p :=
      ⟨fun pos => StateT.mk fun s =>
        ((impl pos).run s).mapLens (Lens.inl (Q := y.{u, u}))⟩
    ((lifted.thenTick (.inr PUnit.unit)).run prog state).liftM (Handler.eraseSilent q) =
      impl.run prog state := by
  intro lifted
  induction prog using FreeM.rec generalizing state with
  | pure value => rfl
  | liftBind pos next ih =>
      rw [run_liftBind, run_liftBind, FreeM.liftM_bind]
      simp only [thenTick_run, lifted, StateT.run_mk, FreeM.liftM_bind,
        Handler.liftM_mapLens_inl_eraseSilent]
      have htick : ∀ res : p.B pos × σ,
          FreeM.liftM (Handler.eraseSilent q)
            ((FreeM.lift (Sum.inr PUnit.unit)).bind fun _ => FreeM.pure res) =
          FreeM.pure res := fun res => by
        change FreeM.liftM (Handler.eraseSilent q)
          (FreeM.lift (P := q + y.{u, u}) (Sum.inr PUnit.unit) >>= fun _ => pure res) = pure res
        rw [FreeM.liftM_lift_bind, Handler.eraseSilent_inr]
        rfl
      simp_rw [htick]
      change (((impl pos).run state >>= fun res => pure res) >>= _) = _
      rw [bind_assoc]
      exact congrArg (FreeM.bind ((impl pos).run state))
        (funext fun res => by rw [pure_bind]; exact ih res.1 res.2)

/-- Running a stateful handler extended with `Handler.silent` on a program over `p + y` equals
running the original stateful handler on the erased program. -/
theorem run_sum_silent {p : PFunctor.{u, u}} {q : PFunctor.{u, u}} {σ : Type u} {α : Type u}
    (impl : Stateful (FreeM q) σ p) (prog : FreeM (p + y.{u, u}) α) (state : σ) :
    let ext : Stateful (FreeM q) σ (p + y.{u, u}) :=
      ⟨fun pos => match pos with
        | .inl pos => impl pos
        | .inr _ => StateT.mk fun s => FreeM.pure (PUnit.unit, s)⟩
    ext.run prog state = impl.run (prog.liftM (Handler.eraseSilent p)) state := by
  intro ext
  induction prog using FreeM.rec generalizing state with
  | pure value => rfl
  | liftBind pos next ih =>
      cases pos with
      | inl pos =>
          rw [run_liftBind, show (FreeM.liftBind (Sum.inl pos) next).liftM (Handler.eraseSilent p) =
              FreeM.liftBind pos fun d => (next d).liftM (Handler.eraseSilent p) from rfl,
            run_liftBind]
          exact congrArg (FreeM.bind ((impl pos).run state)) (funext fun res => ih res.1 res.2)
      | inr pos =>
          rw [run_liftBind, show (FreeM.liftBind (Sum.inr pos) next).liftM (Handler.eraseSilent p) =
              (next PUnit.unit).liftM (Handler.eraseSilent p) from by
                change (FreeM.lift (P := p + y.{u, u}) (Sum.inr pos) >>= next).liftM _ = _
                rw [FreeM.liftM_lift_bind, Handler.eraseSilent_inr]
                rfl]
          exact ih PUnit.unit state

end Handler.Stateful

namespace DynSystem.DynComputation

open StepClass

variable {p r : PFunctor.{u, u}} {α β σ : Type u}
  [DecidableEq p.A] [DecidableEq r.A]
  {C : StepClass.{u, v}} [P : C.HasProd] [S : C.HasSum] [O : C.HasOption]
  [C.HasSize] [C.IsDistributive] [C.IsPolySize] [C.HasOptionGetD]

omit [C.HasSize] [C.IsDistributive] [C.IsPolySize] in
private theorem updateFlat_mem' {bd : Boundary C p α β} (R : Realization C bd) :
    C.Hom (P.prod R.state bd.idx) R.state R.machine.updateFlat :=
  (C.comp_mem (P.pair_mem R.update_mem (P.fst_mem R.state bd.idx))
    (HasOptionGetD.getD_mem R.state)).congr fun _ ↦ rfl

/-- Boundary of a stateful handler family taking `(σ, pos)` and returning `(idx, σ')`. -/
@[expose, implicit_reducible]
def Boundary.statefulImpl (bd : Boundary C p α β) (stateRep : C.Str σ)
    (posRep : C.Str r.A) (idxRep : C.Str r.Idx) :
    Boundary C r (σ × p.A) (p.Idx × σ) :=
  ⟨P.prod stateRep bd.pos, P.prod bd.idx stateRep, posRep, idxRep⟩

namespace PolyRun

variable {bd : Boundary C p α β} {stateRep : C.Str σ}
  {posRep : C.Str r.A} {idxRep : C.Str r.Idx}
  {allowsP : ∀ pos, p.B pos → Prop} {allows : ∀ pos, r.B pos → Prop}
  {s : Set α} {t : Set p.A} {u : Set (σ × p.A)}
  {program : α → FreeM p β} {impl : Handler.Stateful (FreeM r) σ p}

omit [C.HasSize] [C.IsPolySize] [C.HasOptionGetD] in
/-- Case split on the product loop state `(σ, st)` of a stateful handler simulation. -/
private theorem stateTest_mem (R : Realization C bd) :
    C.Hom (P.prod stateRep R.state)
      (S.sum (P.prod bd.out stateRep) (P.prod (P.prod stateRep bd.pos) R.state))
      fun x => Sum.map (fun v => (v, x.1)) (fun pos => ((x.1, pos), x.2)) (R.machine.head x.2) := by
  have hfst_head : C.Hom (P.prod stateRep R.state) (S.sum bd.out bd.pos)
      fun x => R.machine.head x.2 :=
    (C.comp_mem (P.snd_mem stateRep R.state) R.head_mem).congr fun _ => rfl
  have hhead : C.Hom (P.prod stateRep R.state)
      (P.prod (S.sum bd.out bd.pos) (P.prod stateRep R.state))
      fun x => (R.machine.head x.2, x) :=
    P.pair_mem hfst_head (C.id_mem (P.prod stateRep R.state))
  have hl : C.Hom (P.prod bd.out (P.prod stateRep R.state))
      (S.sum (P.prod bd.out stateRep) (P.prod (P.prod stateRep bd.pos) R.state))
      fun y => Sum.inl (y.1, y.2.1) :=
    C.comp_mem (P.pair_mem (P.fst_mem _ _) (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)))
      (S.inl_mem _ _)
  have hr : C.Hom (P.prod bd.pos (P.prod stateRep R.state))
      (S.sum (P.prod bd.out stateRep) (P.prod (P.prod stateRep bd.pos) R.state))
      fun y => Sum.inr ((y.2.1, y.1), y.2.2) :=
    C.comp_mem
      (P.pair_mem
        (P.pair_mem (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)) (P.fst_mem _ _))
        (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _)))
      (S.inr_mem _ _)
  refine (C.comp_mem hhead (IsDistributive.elimCtx_mem hl hr)).congr ?_
  rintro ⟨σ₀, st⟩
  dsimp only [Function.comp_apply]
  cases R.machine.head st <;> simp

omit [C.HasSize] [C.IsDistributive] [C.IsPolySize] in
/-- Combine the handler output `(idx, σ')` with the saved outer state `st` to form the next loop
state `Sum.inl (σ', updateFlat (st, idx))`. -/
private theorem stateNext_mem (R : Realization C bd) :
    C.Hom (P.prod (P.prod bd.idx stateRep) (P.prod (P.prod stateRep bd.pos) R.state))
      (S.sum (P.prod stateRep R.state) (P.prod bd.out stateRep))
      fun y => Sum.inl (y.1.2, R.machine.updateFlat (y.2.2, y.1.1)) :=
  C.comp_mem
    (P.pair_mem
      (C.comp_mem (P.fst_mem _ _) (P.snd_mem _ _))
      (C.comp_mem
        (P.pair_mem (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _))
          (C.comp_mem (P.fst_mem _ _) (P.fst_mem _ _)))
        (updateFlat_mem' R)))
    (S.inl_mem _ _)

/-- One iteration of a stateful handler simulation on loop state `(σ, st)`. -/
noncomputable def stateBody (R : Realization C bd)
    (RN : PolyRun C (bd.statefulImpl stateRep posRep idxRep) allows u) :
    PolyRun C ((((bd.withInterface posRep idxRep).withOut (P.prod bd.out stateRep)).withInput
      (P.prod stateRep R.state)).withOut
        (S.sum (P.prod stateRep R.state) (P.prod bd.out stateRep))) allows
      {x | ∀ pos, R.machine.head x.2 = Sum.inr pos → (x.1, pos) ∈ u} :=
  let bdLoop := ((bd.withInterface posRep idxRep).withOut (P.prod bd.out stateRep))
  let leftRun := ofFn (bd := (bdLoop.withInput (P.prod bd.out stateRep)).withOut
      (S.sum (P.prod stateRep R.state) (P.prod bd.out stateRep))) (s := Set.univ)
    (S.inr_mem (P.prod stateRep R.state) (P.prod bd.out stateRep))
  let rightRun := (RN.precomp (P.fst_mem (P.prod stateRep bd.pos) R.state)).withInput.mapResult
    (stateNext_mem R)
  (leftRun.branch rightRun (stateTest_mem R)).mono (by
    rintro ⟨σ₀, st⟩ hst
    change Sum.elim (· ∈ Set.univ) (· ∈ Prod.fst ⁻¹' u)
      (Sum.map (fun v => (v, σ₀)) (fun pos => ((σ₀, pos), st)) (R.machine.head st))
    cases hhead : R.machine.head st with
    | inl v => exact Set.mem_univ _
    | inr pos => exact hst pos hhead)

/-- The program implemented by `stateBody`. -/
theorem implements_stateBody (R : Realization C bd)
    (RN : PolyRun C (bd.statefulImpl stateRep posRep idxRep) allows u)
    (hRN : RN.machine.Implements fun x =>
      (fun res => ((⟨x.2, res.1⟩ : p.Idx), res.2)) <$> (impl x.2).run x.1) :
    (stateBody R RN).machine.Implements fun x =>
      Sum.elim (fun v => FreeM.pure (Sum.inr v))
        (fun y => FreeM.map (fun z => Sum.inl (z.1.2, R.machine.updateFlat (z.2.2, z.1.1)))
          (FreeM.map (fun res => (res, y))
            ((fun res => ((⟨y.1.2, res.1⟩ : p.Idx), res.2)) <$> (impl y.1.2).run y.1.1)))
        (Sum.map (fun v => (v, x.1)) (fun pos => ((x.1, pos), x.2)) (R.machine.head x.2)) :=
  implements_branch (allows := allows) _ _ (stateTest_mem R) (implements_ofFn _)
    (implements_mapResult _ _ (implements_withInput _ (implements_precomp _ _ hRN)))

/-- The polynomial run of `program` simulated under a stateful handler `impl` starting from
`initState`, under the three verified conditions:
* (H1) `R` resolves over `allowsP` and calls only positions in `t`;
* (H2) answers of `impl` along `allows` satisfy `allowsP` uniformly in `σ`;
* (H3) `impl` preserves `stateInv` and adds at most `stepGrow input` to `HasSize.size stateRep`.
-/
noncomputable def simulateQ_stateT
    (R : PolyRun C bd allowsP s) (hR : R.machine.Implements program)
    (RN : PolyRun C (bd.statefulImpl stateRep posRep idxRep) allows u)
    (hRN : RN.machine.Implements fun x =>
      (fun res => ((⟨x.2, res.1⟩ : p.Idx), res.2)) <$> (impl x.2).run x.1)
    {initState : α → σ} (hinit : C.Hom bd.input stateRep initState)
    (stateInv : α → σ → Prop)
    (hinv_init : ∀ input ∈ s, stateInv input (initState input))
    (hcalls : ∀ input ∈ s, ((program input).restrict allowsP).CallsIn t)
    (hmem : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t, (st, pos) ∈ u)
    (hresp : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t,
      ∀ res ∈ ((impl pos).run st).reachableUnder allows, allowsP pos res.1)
    {stepGrow : α → ℕ} (hgrowPoly : IsPolyBounded bd.input stepGrow)
    (hgrow : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t,
      ∀ res ∈ ((impl pos).run st).reachableUnder allows,
        stateInv input res.2 ∧
          HasSize.size stateRep res.2 ≤ HasSize.size stateRep st + stepGrow input)
    {tick : r.A} (htick : C.Hom (P.prod stateRep R.state) posRep fun _ => tick)
    (htag : (Lens.id r).IsAdmissible C
      ((bd.withInterface posRep idxRep).withOut (P.prod bd.out stateRep)) posRep idxRep) :
    PolyRun C ((bd.withInterface posRep idxRep).withOut (P.prod bd.out stateRep)) allows s := by
  let inv : α → σ × R.machine.State → Prop := fun input x =>
    R.machine.ReachableUnder allowsP (R.machine.init input) x.2 ∧
      stateInv input x.1 ∧
      HasSize.size stateRep x.1 +
        sInf {k | R.machine.ResolvesInUnder allowsP k x.2} * stepGrow input ≤
        HasSize.size stateRep (initState input) + R.rounds input * stepGrow input
  let meas : σ × R.machine.State → ℕ :=
    fun x => sInf {k | R.machine.ResolvesInUnder allowsP k x.2}
  have hstart : C.Hom bd.input (P.prod stateRep R.state)
      fun input => (initState input, R.machine.init input) :=
    P.pair_mem hinit R.init_mem
  have hinv_start : ∀ input ∈ s, inv input (initState input, R.machine.init input) := by
    intro input hinput
    refine ⟨.refl _, hinv_init input hinput, ?_⟩
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.sInf_le (R.resolves input hinput))) _
  have hinv_mem : ∀ input ∈ s, ∀ x, inv input x →
      ∀ pos, R.machine.head x.2 = Sum.inr pos → (x.1, pos) ∈ u := by
    rintro input hinput ⟨st, mst⟩ ⟨hreach, hsinv, _⟩ pos hhead
    cases hview : R.machine.view mst with
    | inl v => rw [R.machine.head_eq_inl_of_view hview] at hhead; cases hhead
    | inr q =>
      rcases q with ⟨req, next⟩
      rw [R.machine.head_eq_inr_of_view hview] at hhead
      cases hhead
      exact hmem input hinput st hsinv req
        (hR.mem_of_reachableUnder (hcalls input hinput) hreach hview)
  have hstep : ∀ input ∈ s, ∀ x, inv input x →
      FreeM.wpFold (OpSpec.demonicUnder allows)
        (Sum.elim (fun v => FreeM.pure (Sum.inr v))
          (fun y => FreeM.map (fun z => Sum.inl (z.1.2, R.machine.updateFlat (z.2.2, z.1.1)))
            (FreeM.map (fun res => (res, y))
              ((fun res => ((⟨y.1.2, res.1⟩ : p.Idx), res.2)) <$> (impl y.1.2).run y.1.1)))
          (Sum.map (fun v => (v, x.1)) (fun pos => ((x.1, pos), x.2)) (R.machine.head x.2)))
        (Sum.elim (fun next => inv input next ∧ meas next < meas x) fun _ => True) := by
    rintro input hinput ⟨st, mst⟩ ⟨hreach, hsinv, hsize⟩
    cases hview : R.machine.view mst with
    | inl v =>
      rw [R.machine.head_eq_inl_of_view hview]
      trivial
    | inr q =>
      rcases q with ⟨pos, next⟩
      rw [R.machine.head_eq_inr_of_view hview]
      have hpos : pos ∈ t := hR.mem_of_reachableUnder (hcalls input hinput) hreach hview
      change FreeM.LeavesSatisfyUnder allows _ (FreeM.map _ (FreeM.map _ (FreeM.map _ _)))
      rw [FreeM.leavesSatisfyUnder_map_iff, FreeM.leavesSatisfyUnder_map_iff,
        FreeM.leavesSatisfyUnder_map_iff, FreeM.leavesSatisfyUnder_iff_forall_reachable]
      intro res hres
      have hall : allowsP pos res.1 := hresp input hinput st hsinv pos hpos res hres
      have ⟨hsinv', hsz'⟩ := hgrow input hinput st hsinv pos hpos res hres
      change inv input (res.2, R.machine.updateFlat (mst, ⟨pos, res.1⟩)) ∧
        meas (res.2, R.machine.updateFlat (mst, ⟨pos, res.1⟩)) < meas (st, mst)
      rw [R.machine.updateFlat_of_view_query hview]
      have hlt : sInf {k | R.machine.ResolvesInUnder allowsP k (next res.1)} <
          sInf {k | R.machine.ResolvesInUnder allowsP k mst} := by
        have hmemInf : sInf {k | R.machine.ResolvesInUnder allowsP k mst} ∈
            {k | R.machine.ResolvesInUnder allowsP k mst} :=
          Nat.sInf_mem ⟨_, (R.resolves input hinput).of_reachableUnder hreach⟩
        generalize sInf {k | R.machine.ResolvesInUnder allowsP k mst} = k at hmemInf
        cases k with
        | zero =>
            exact absurd hmemInf (R.machine.not_resolvesInUnder_query_zero allowsP _ _ _ hview)
        | succ k =>
            exact Nat.lt_succ_of_le (Nat.sInf_le
              ((R.machine.resolvesInUnder_query_succ_iff allowsP k _ _ _ hview).mp hmemInf
                res.1 hall))
      refine ⟨⟨hreach.tail hview res.1 hall, hsinv', ?_⟩, hlt⟩
      have hmle : sInf {k | R.machine.ResolvesInUnder allowsP k (next res.1)} + 1 ≤
          sInf {k | R.machine.ResolvesInUnder allowsP k mst} := hlt
      calc HasSize.size stateRep res.2 +
            sInf {k | R.machine.ResolvesInUnder allowsP k (next res.1)} * stepGrow input
          ≤ (HasSize.size stateRep st + stepGrow input) +
            sInf {k | R.machine.ResolvesInUnder allowsP k (next res.1)} * stepGrow input :=
            Nat.add_le_add_right hsz' _
        _ = HasSize.size stateRep st +
            (sInf {k | R.machine.ResolvesInUnder allowsP k (next res.1)} + 1) * stepGrow input := by
            rw [Nat.add_mul, one_mul]; omega
        _ ≤ HasSize.size stateRep st +
            sInf {k | R.machine.ResolvesInUnder allowsP k mst} * stepGrow input :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hmle) _
        _ ≤ HasSize.size stateRep (initState input) + R.rounds input * stepGrow input := hsize
  have hinv_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ x, inv input x → HasSize.size (P.prod stateRep R.state) x ≤ bound input := by
    obtain ⟨c, d, hprod⟩ := IsPolySize.size_prod_le stateRep R.state
    have hsBound : IsPolyBounded bd.input
        fun input => HasSize.size stateRep (initState input) + R.rounds input * stepGrow input :=
      hinit.isPolyBounded_size.add (by
        obtain ⟨c1, d1, h1⟩ := R.rounds_poly
        obtain ⟨c2, d2, h2⟩ := hgrowPoly
        refine ⟨c1 * c2, d1 + d2, fun input => ?_⟩
        calc R.rounds input * stepGrow input
            ≤ (c1 * (HasSize.size bd.input input + 1) ^ d1) *
              (c2 * (HasSize.size bd.input input + 1) ^ d2) :=
              Nat.mul_le_mul (h1 input) (h2 input)
          _ = c1 * c2 * (HasSize.size bd.input input + 1) ^ (d1 + d2) := by
              rw [pow_add]; ring)
    refine ⟨fun input => c * ((HasSize.size stateRep (initState input) +
        R.rounds input * stepGrow input) + R.space input + 1) ^ d,
      (hsBound.add R.space_poly).mul_succ_pow c d, ?_⟩
    rintro input hinput ⟨st, mst⟩ ⟨hreach, _, hsize⟩
    refine (hprod st mst).trans ?_
    dsimp only
    gcongr
    · exact (Nat.le_add_right _ _).trans hsize
    · exact R.space_le input hinput mst hreach
  have hmeas_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, meas (initState input, R.machine.init input) ≤ bound input :=
    ⟨R.rounds, R.rounds_poly, fun input hinput => Nat.sInf_le (R.resolves input hinput)⟩
  exact loop (implements_stateBody R.toRealization RN hRN) htick htag hstart inv hinv_start
    hinv_mem meas hstep hinv_le hmeas_le

/-- `simulateQ_stateT` implements running `impl.thenTick tick` on `program` from `initState`. -/
theorem implements_simulateQ_stateT
    (R : PolyRun C bd allowsP s) (hR : R.machine.Implements program)
    (RN : PolyRun C (bd.statefulImpl stateRep posRep idxRep) allows u)
    (hRN : RN.machine.Implements fun x =>
      (fun res => ((⟨x.2, res.1⟩ : p.Idx), res.2)) <$> (impl x.2).run x.1)
    {initState : α → σ} (hinit : C.Hom bd.input stateRep initState)
    (stateInv : α → σ → Prop)
    (hinv_init : ∀ input ∈ s, stateInv input (initState input))
    (hcalls : ∀ input ∈ s, ((program input).restrict allowsP).CallsIn t)
    (hmem : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t, (st, pos) ∈ u)
    (hresp : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t,
      ∀ res ∈ ((impl pos).run st).reachableUnder allows, allowsP pos res.1)
    {stepGrow : α → ℕ} (hgrowPoly : IsPolyBounded bd.input stepGrow)
    (hgrow : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t,
      ∀ res ∈ ((impl pos).run st).reachableUnder allows,
        stateInv input res.2 ∧
          HasSize.size stateRep res.2 ≤ HasSize.size stateRep st + stepGrow input)
    {tick : r.A} (htick : C.Hom (P.prod stateRep R.state) posRep fun _ => tick)
    (htag : (Lens.id r).IsAdmissible C
      ((bd.withInterface posRep idxRep).withOut (P.prod bd.out stateRep)) posRep idxRep) :
    (simulateQ_stateT R hR RN hRN hinit stateInv hinv_init hcalls hmem hresp
      hgrowPoly hgrow htick htag).machine.Implements
      fun input => (impl.thenTick tick).run (program input) (initState input) := by
  classical
  intro input
  let finite : σ × R.machine.State → Prop := fun x =>
    ∃ residual, R.machine.toDynSystem.behavior x.2 = FreeM.toResumption residual
  let runState : σ × R.machine.State → FreeM r (β × σ) := fun x =>
    if h : finite x then (impl.thenTick tick).run (Classical.choose h) x.1
    else (impl.thenTick tick).run (program input) x.1
  have hrunState : ∀ st mst residual,
      R.machine.toDynSystem.behavior mst = FreeM.toResumption residual →
        runState (st, mst) = (impl.thenTick tick).run residual st := by
    intro st mst residual hres
    have hf : finite (st, mst) := ⟨residual, hres⟩
    simp only [runState, hf, ↓reduceDIte]
    rw [FreeM.toResumption_injective ((Classical.choose_spec hf).symm.trans hres)]
  refine (behavior_loop_init_eq_of_invariant tick (implements_stateBody R.toRealization RN hRN)
    finite ?_ (program := runState) ?_
    (state := (initState input, R.machine.init input)) ⟨program input, hR input⟩).trans
    (congrArg FreeM.toResumption (hrunState _ _ _ (hR input)))
  · rintro ⟨st, mst⟩ ⟨residual, hres⟩
    cases residual with
    | pure v =>
        rw [R.machine.head_eq_inl_of_view
          (R.machine.view_eq_inl_of_behavior_eq_toResumption_pure hres)]
        trivial
    | liftBind pos rest =>
        obtain ⟨succ, hview, hsucc⟩ :=
          R.machine.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hres
        rw [R.machine.head_eq_inr_of_view hview]
        change FreeM.LeavesSatisfyUnder _ _ (FreeM.map _ (FreeM.map _ (FreeM.map _ _)))
        rw [FreeM.leavesSatisfyUnder_map_iff, FreeM.leavesSatisfyUnder_map_iff,
          FreeM.leavesSatisfyUnder_map_iff]
        refine FreeM.wpFold_demonicUnder_of_forall _ (fun res => ?_) _
        change finite (res.2, R.machine.updateFlat (mst, ⟨pos, res.1⟩))
        rw [R.machine.updateFlat_of_view_query hview]
        exact ⟨rest res.1, hsucc res.1⟩
  · rintro ⟨st, mst⟩ ⟨residual, hres⟩
    rw [hrunState st mst residual hres]
    cases residual with
    | pure v =>
        rw [R.machine.head_eq_inl_of_view
          (R.machine.view_eq_inl_of_behavior_eq_toResumption_pure hres)]
        rfl
    | liftBind pos rest =>
        obtain ⟨succ, hview, hsucc⟩ :=
          R.machine.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hres
        rw [R.machine.head_eq_inr_of_view hview]
        rw [Handler.Stateful.run_liftBind]
        change ((impl pos).run st >>= fun res => (FreeM.lift tick).bind fun _ =>
            FreeM.pure res).bind (fun res => (impl.thenTick tick).run (rest res.1) res.2) =
          (FreeM.map _ (FreeM.map _ (FreeM.map _ ((impl pos).run st)))).bind _
        simp only [FreeM.bind_map, FreeM.map_map, Function.comp_def, Sum.elim_inl]
        change (((impl pos).run st >>= fun res => FreeM.lift tick >>= fun _ => pure res) >>=
            fun res => (impl.thenTick tick).run (rest res.1) res.2) =
          (impl pos).run st >>= fun x => FreeM.lift tick >>= fun _ =>
            runState (x.2, R.machine.updateFlat (mst, ⟨pos, x.1⟩))
        rw [bind_assoc]
        refine congrArg (FreeM.bind ((impl pos).run st)) (funext fun res => ?_)
        rw [bind_assoc]
        refine congrArg (FreeM.bind (FreeM.lift tick)) (funext fun _ => ?_)
        rw [pure_bind, R.machine.updateFlat_of_view_query hview,
          hrunState res.2 (succ res.1) (rest res.1) (hsucc res.1)]

end PolyRun

/-! ## Closure rules for stateful handlers -/

section Rules

variable {bd : Boundary C p α β} {stateRep : C.Str σ}
  {allowsP : ∀ pos, p.B pos → Prop} {s : Set α} {t : Set p.A} {u : Set (σ × p.A)}
  {program : α → FreeM p β}

/-- **Stateful handler closure (with silent calls).**
If `program` has a polynomial run with silent calls over `allowsP`, and `impl` is a stateful
handler over `q` satisfying (H1) `hcalls`, (H2) σ-uniform response decoupling `hresp`, and
(H3) additive state growth `hgrow` preserving `stateInv`, then running `program` through `impl`
from `initState` has a polynomial run with silent calls over `q + y`. -/
theorem IsPolyRealizableWithSilentOn.simulateQ_stateT {q : PFunctor.{u, u}} [DecidableEq q.A]
    {posQ : C.Str q.A} {idxQ : C.Str q.Idx}
    {posP : C.Str (p + y.{u, u}).A} {idxP : C.Str (p + y.{u, u}).Idx}
    {silentRep : C.Str y.{u, u}.A}
    {posRep : C.Str (q + y.{u, u}).A} {idxRep : C.Str (q + y.{u, u}).Idx}
    {allows : ∀ pos, q.B pos → Prop} {impl : Handler.Stateful (FreeM q) σ p}
    {initState : α → σ}
    (h : IsPolyRealizableWithSilentOn C (bd.withInterface posP idxP) allowsP s program)
    (himpl : IsPolyRealizableOn C (bd.statefulImpl stateRep posQ idxQ) allows u fun x =>
      (fun res => ((⟨x.2, res.1⟩ : p.Idx), res.2)) <$> (impl x.2).run x.1)
    (hinit : C.Hom bd.input stateRep initState)
    (stateInv : α → σ → Prop)
    (hinv_init : ∀ input ∈ s, stateInv input (initState input))
    (hcalls : ∀ input ∈ s, ((program input).restrict allowsP).CallsIn t)
    (hmem : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t, (st, pos) ∈ u)
    (hresp : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t,
      ∀ res ∈ ((impl pos).run st).reachableUnder allows, allowsP pos res.1)
    {stepGrow : α → ℕ} (hgrowPoly : IsPolyBounded bd.input stepGrow)
    (hgrow : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ t,
      ∀ res ∈ ((impl pos).run st).reachableUnder allows,
        stateInv input res.2 ∧
          HasSize.size stateRep res.2 ≤ HasSize.size stateRep st + stepGrow input)
    (hpos : C.Hom posP (S.sum bd.pos silentRep) fun pos => pos)
    (hidx : C.Hom bd.idx idxP fun index => (⟨.inl index.1, index.2⟩ : (p + y.{u, u}).Idx))
    (hsilent : C.Hom silentRep idxP
      fun pos => (⟨.inr pos, PUnit.unit⟩ : (p + y.{u, u}).Idx))
    (hlens : (Lens.inl (P := q) (Q := y.{u, u})).IsAdmissible C
      (bd.statefulImpl stateRep posQ idxQ) posRep idxRep)
    (htick : ∀ {T : Type u} (sRep : C.Str T),
      C.Hom sRep posRep fun _ => (.inr PUnit.unit : (q + y.{u, u}).A))
    (htag : (Lens.id (q + y.{u, u})).IsAdmissible C
      ((bd.withInterface posRep idxRep).withOut (P.prod bd.out stateRep)) posRep idxRep) :
    IsPolyRealizableWithSilentOn C
      ((bd.withInterface posRep idxRep).withOut (P.prod bd.out stateRep)) allows s
      fun input => impl.run (program input) (initState input) := by
  obtain ⟨ticked, ⟨R, hR⟩, herase⟩ := h
  let ext : Handler.Stateful (FreeM (q + y.{u, u})) σ (p + y.{u, u}) :=
    ⟨fun pos => match pos with
      | .inl pos => StateT.mk fun st => ((impl pos).run st).mapLens (Lens.inl (Q := y.{u, u}))
      | .inr _ => StateT.mk fun st => FreeM.pure (PUnit.unit, st)⟩
  have hleft : IsPolyRealizableOn C
      (((bd.withInterface posP idxP).statefulImpl stateRep posRep idxRep).withInput
        (P.prod stateRep bd.pos))
      (allowsLeft allows) u fun x =>
        (fun res => ((⟨.inl x.2, res.1⟩ : (p + y.{u, u}).Idx), res.2)) <$>
          ((impl x.2).run x.1).mapLens (Lens.inl (Q := y.{u, u})) :=
    (((himpl.wrap (allowsQ := allowsLeft allows) hlens fun _ _ hd => hd).mapResult
      (P.map_mem hidx (C.id_mem stateRep))).congr fun x => by
        exact (congrArg (FreeM.map _) (FreeM.mapLens_map _ _ _)).trans (FreeM.map_map _ _ _))
  have hright : IsPolyRealizableOn C
      (((bd.withInterface posP idxP).statefulImpl stateRep posRep idxRep).withInput
        (P.prod stateRep silentRep))
      (allowsLeft allows) Set.univ fun x =>
        FreeM.pure ((⟨.inr x.2, PUnit.unit⟩ : (p + y.{u, u}).Idx), x.1) :=
    isPolyRealizableOn_ofFn (P.pair_mem (C.comp_mem (P.snd_mem stateRep silentRep) hsilent)
      (P.fst_mem stateRep silentRep))
  have hsplit : C.Hom (P.prod stateRep posP)
      (S.sum (P.prod stateRep bd.pos) (P.prod stateRep silentRep))
      fun x => Sum.map (x.1, ·) (x.1, ·) x.2 := by
    have h1 : C.Hom (P.prod stateRep posP)
        (P.prod (S.sum bd.pos silentRep) stateRep)
        fun x => (x.2, x.1) :=
      P.pair_mem ((C.comp_mem (P.snd_mem stateRep posP) hpos).congr fun _ => rfl)
        (P.fst_mem stateRep posP)
    have hl : C.Hom (P.prod bd.pos stateRep)
        (S.sum (P.prod stateRep bd.pos) (P.prod stateRep silentRep))
        fun y => Sum.inl (y.2, y.1) :=
      C.comp_mem (P.swap_mem bd.pos stateRep) (S.inl_mem _ _)
    have hr : C.Hom (P.prod silentRep stateRep)
        (S.sum (P.prod stateRep bd.pos) (P.prod stateRep silentRep))
        fun y => Sum.inr (y.2, y.1) :=
      C.comp_mem (P.swap_mem silentRep stateRep) (S.inr_mem _ _)
    exact (C.comp_mem h1 (IsDistributive.elimCtx_mem hl hr)).congr fun ⟨_, pos⟩ => by
      cases pos <;> rfl
  let uExt : Set (σ × (p + y.{u, u}).A) :=
    {x | Sum.elim (fun pos => (x.1, pos) ∈ u) (fun _ => True) x.2}
  let tExt : Set (p + y.{u, u}).A :=
    {pos | Sum.elim (· ∈ t) (· ∈ Set.univ) pos}
  have hExtRun : IsPolyRealizableOn C
      (((bd.withInterface posP idxP).statefulImpl stateRep posRep idxRep))
      (allowsLeft allows) uExt fun x =>
        (fun res => ((⟨x.2, res.1⟩ : (p + y.{u, u}).Idx), res.2)) <$> (ext x.2).run x.1 := by
    have hbr := hleft.branch hright hsplit
    refine (hbr.mono ?_).congr ?_
    · rintro ⟨st, pos⟩ hx
      cases pos with
      | inl pos => exact hx
      | inr pos => exact Set.mem_univ pos
    · rintro ⟨st, pos⟩
      cases pos with
      | inl pos => rfl
      | inr pos => rfl
  obtain ⟨RN, hRN⟩ := hExtRun
  have hcallsExt : ∀ input ∈ s, ((ticked input).restrict (allowsLeft allowsP)).CallsIn tExt :=
    fun input hinput =>
      FreeM.callsIn_restrict_allowsLeft allowsP (ticked input)
        ((herase input).symm ▸ hcalls input hinput)
  have hmemExt : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ tExt, (st, pos) ∈ uExt := by
    intro input hinput st hsinv pos hpos
    cases pos with
    | inl pos => exact hmem input hinput st hsinv pos hpos
    | inr _ => trivial
  have hrespExt : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ tExt,
      ∀ res ∈ ((ext pos).run st).reachableUnder (allowsLeft allows),
        allowsLeft allowsP pos res.1 := by
    intro input hinput st hsinv pos hpos res hres
    cases pos with
    | inl pos =>
        change res ∈ (((impl pos).run st).mapLens (Lens.inl (Q := y.{u, u}))).reachableUnder
          (allowsLeft allows) at hres
        have hmap : (((impl pos).run st).mapLens (Lens.inl (Q := y.{u, u}))).reachableUnder
            (allowsLeft allows) = ((impl pos).run st).reachableUnder allows := by
          rw [FreeM.reachableUnder_allowsLeft_eraseSilent, Handler.liftM_mapLens_inl_eraseSilent]
        rw [hmap] at hres
        exact hresp input hinput st hsinv pos hpos res hres
    | inr _ => trivial
  have hgrowExt : ∀ input ∈ s, ∀ st, stateInv input st → ∀ pos ∈ tExt,
      ∀ res ∈ ((ext pos).run st).reachableUnder (allowsLeft allows),
        stateInv input res.2 ∧
          HasSize.size stateRep res.2 ≤ HasSize.size stateRep st + stepGrow input := by
    intro input hinput st hsinv pos hpos res hres
    cases pos with
    | inl pos =>
        change res ∈ (((impl pos).run st).mapLens (Lens.inl (Q := y.{u, u}))).reachableUnder
          (allowsLeft allows) at hres
        have hmap : (((impl pos).run st).mapLens (Lens.inl (Q := y.{u, u}))).reachableUnder
            (allowsLeft allows) = ((impl pos).run st).reachableUnder allows := by
          rw [FreeM.reachableUnder_allowsLeft_eraseSilent, Handler.liftM_mapLens_inl_eraseSilent]
        rw [hmap] at hres
        exact hgrow input hinput st hsinv pos hpos res hres
    | inr _ =>
        change res ∈ (pure (PUnit.unit, st) : FreeM (q + y.{u, u}) _).reachableUnder
          (allowsLeft allows) at hres
        rw [FreeM.reachableUnder_pure] at hres
        subst hres
        exact ⟨hsinv, Nat.le_add_right _ _⟩
  let Rcomp := PolyRun.simulateQ_stateT R hR RN hRN hinit stateInv hinv_init hcallsExt hmemExt
    hrespExt hgrowPoly hgrowExt (htick (P.prod stateRep R.state)) htag
  refine ⟨fun input => (ext.thenTick (.inr PUnit.unit)).run (ticked input) (initState input),
    ⟨Rcomp, PolyRun.implements_simulateQ_stateT R hR RN hRN hinit stateInv hinv_init hcallsExt
      hmemExt hrespExt hgrowPoly hgrowExt (htick (P.prod stateRep R.state)) htag⟩, fun input => ?_⟩
  have hEraseThenTick :
      ((ext.thenTick (.inr PUnit.unit)).run (ticked input) (initState input)).liftM
        (Handler.eraseSilent q) =
      (ext.run (ticked input) (initState input)).liftM (Handler.eraseSilent q) := by
    generalize ticked input = prog
    generalize initState input = st
    induction prog using FreeM.rec generalizing st with
    | pure v => rfl
    | liftBind pos next ih =>
        rw [Handler.Stateful.run_liftBind, Handler.Stateful.run_liftBind,
          FreeM.liftM_bind, FreeM.liftM_bind]
        simp only [Handler.Stateful.thenTick_run]
        have htick : ∀ res : (p + y.{u, u}).B pos × σ,
            FreeM.liftM (Handler.eraseSilent q)
              ((FreeM.lift (P := q + y.{u, u}) (Sum.inr PUnit.unit)).bind fun _ => FreeM.pure res) =
            FreeM.pure res := fun res => by
          change FreeM.liftM (Handler.eraseSilent q)
            (FreeM.lift (P := q + y.{u, u}) (Sum.inr PUnit.unit) >>= fun _ => pure res) = pure res
          rw [FreeM.liftM_lift_bind, Handler.eraseSilent_inr]
          rfl
        simp_rw [FreeM.liftM_bind, htick]
        change (_ >>= fun res => pure res) >>= _ = _
        rw [bind_assoc]
        exact congrArg (FreeM.bind _)
          (funext fun res : (p + y.{u, u}).B pos × σ => by rw [pure_bind]; exact ih res.1 res.2)
  have hEraseExt :
      (ext.run (ticked input) (initState input)).liftM (Handler.eraseSilent q) =
      impl.run (program input) (initState input) := by
    rw [← herase input]
    generalize ticked input = prog
    generalize initState input = st
    induction prog using FreeM.rec generalizing st with
    | pure v => rfl
    | liftBind pos next ih =>
        cases pos with
        | inl pos =>
            rw [Handler.Stateful.run_liftBind,
              show (FreeM.liftBind (Sum.inl pos) next).liftM (Handler.eraseSilent p) =
                FreeM.liftBind pos fun d => (next d).liftM (Handler.eraseSilent p) from rfl,
              Handler.Stateful.run_liftBind, FreeM.liftM_bind]
            have hstep : ((ext (Sum.inl pos)).run st).liftM (Handler.eraseSilent q) =
                (impl pos).run st := Handler.liftM_mapLens_inl_eraseSilent _
            rw [hstep]
            exact congrArg (FreeM.bind _) (funext fun res : p.B pos × σ => ih res.1 res.2)
        | inr pos =>
            rw [Handler.Stateful.run_liftBind,
              show (FreeM.liftBind (Sum.inr pos) next).liftM (Handler.eraseSilent p) =
                (next PUnit.unit).liftM (Handler.eraseSilent p) from by
                  change (FreeM.lift (P := p + y.{u, u}) (Sum.inr pos) >>= next).liftM _ = _
                  rw [FreeM.liftM_lift_bind, Handler.eraseSilent_inr]
                  rfl]
            exact ih PUnit.unit st
  exact hEraseThenTick.trans hEraseExt

end Rules

end DynSystem.DynComputation

end PFunctor

/-! ## Counterexample: additive growth without response bound blows up exponentially -/

namespace StatefulClosureExamples

/-- Echo-feedback model: `impl(s, q) = (s + q, s + q)` with caller `q_{t+1} = r_t`. -/
@[expose] def echoFeedback : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, s, q => (s, q)
  | t + 1, s, q => echoFeedback t (s + q) (s + q)

/-- Even though `s' = s + q` is strictly additive in `s`, response-to-query feedback drives
`s_t = 2 ^ t * s_0` (at `t = 20, s_0 = 1`, `s_20 = 1048576 > 21`). -/
theorem stateT_feedback_blowup_exp : ∀ t s : ℕ,
    (echoFeedback t s s).1 = 2 ^ t * s
  | 0, s => by simp [echoFeedback]
  | t + 1, s => by
      rw [echoFeedback, stateT_feedback_blowup_exp t (s + s), pow_succ]
      ring

theorem stateT_feedback_blowup_witness :
    (echoFeedback 20 1 1).1 = 1048576 ∧ 1 + 20 * 1 < (echoFeedback 20 1 1).1 := by
  rw [stateT_feedback_blowup_exp]
  norm_num

/-! ## Option-safe `ListCache` refinement -/

/-- `ListCache.decode` preserves `some none` rather than conflating it with an absent key `none`.
-/
theorem listCache_option_some_none :
    QueryImpl.ListCache.decode ([(0, (none : Option ℕ))] : List (ℕ × Option ℕ)) 0 = some none := by
  simp [QueryImpl.ListCache.decode]

/-- Flattening `Option (Option ℕ)` with `Option.join` loses the distinction between an absent key
and a cached `none` value, which `ListCache.decode` preserves. -/
theorem option_flatten_counterexample :
    Option.join (QueryImpl.ListCache.decode
      ([(0, (none : Option ℕ))] : List (ℕ × Option ℕ)) 0) = none ∧
    QueryImpl.ListCache.decode
      ([(0, (none : Option ℕ))] : List (ℕ × Option ℕ)) 0 ≠ none := by
  simp [QueryImpl.ListCache.decode]

end StatefulClosureExamples
