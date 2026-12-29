/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public meta import Lean.Elab.Tactic.Meta

/-!
# Reindexing a sum along a bijection in its body

The simproc `reindexSum` rewrites `∑ x, F x` to `∑ y, G y` when `F x = G (g x)` for a bijection
`g`, written in the body as a subterm `g x` that contains every occurrence of `x`. It reindexes
along `g` (`Function.Bijective.sum_comp`), so that `∑ x, post (m ^^^ x)` becomes `∑ y, post y`
and `∑ x, if a + x = c then 1 else 0` becomes `∑ y, if y = c then 1 else 0`. The simproc
`reindexTsum` does the same for an unconditional sum `∑' x, F x` over any type
(`Equiv.tsum_eq`).

It tries the subterms of the body whose type is the index type, outermost first, and proves `g`
bijective by the first of these that succeeds:

* a hypothesis `Function.Bijective g` in the context;
* `g` an equivalence applied to its argument (`Equiv.bijective`);
* a translation in a group: `x ↦ a + x`, `x ↦ x + a`, `x ↦ x - a`, `x ↦ a * x` or `x ↦ x * a`
  (`AddGroup.addLeft_bijective`, `Equiv.subRight`, `Group.mulLeft_bijective` and their
  siblings);
* an involution, checked by `simp` (`Function.Involutive.bijective`), such as `x ↦ m ^^^ x`,
  `x ↦ -x` or `x ↦ c - x`.

Neither is in the default simp set. Pass them before the body is simplified, as
`simp [↓reindexSum, ↓reindexTsum]`, so that they see the subterm before other lemmas rewrite
it.
-/

public meta section

open Lean Meta Elab

namespace Mathlib.Tactic.ReindexSum

/-- The subterms of `e` whose type is `α` and that contain the free variable `x`, other than `x`
itself, outermost first. -/
partial def candidates (x α e : Expr) : MetaM (Array Expr) := do
  let fv := x.fvarId!
  let rec go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    if !e.containsFVar fv then return acc
    let mut acc := acc
    if !e.hasLooseBVars && e != x && !acc.contains e then
      if ← withReducible (isDefEq (← inferType e) α) then
        acc := acc.push e
    match e with
    | .app f a => go a (← go f acc)
    | .lam _ d b _ | .forallE _ d b _ => go b (← go d acc)
    | .letE _ t v b _ => go b (← go v (← go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => return acc
  go e #[]

/-- The ways to write `f : α → β` as `fun x => G (g x)` with `g : α → α`, where `g x` is a
subterm of `f x` that contains every occurrence of `x`. Each is returned as the pair `(g, G)`. -/
def splits (f : Expr) : MetaM (Array (Expr × Expr)) := do
  let .forallE n α _ _ ← whnf (← inferType f) | return #[]
  withLocalDeclD n α fun x => do
    let body := (mkApp f x).headBeta
    let mut out := #[]
    for t in ← candidates x α body do
      let abst ← kabstract body t
      unless abst.hasLooseBVars do continue
      if abst.containsFVar x.fvarId! then continue
      let G := Expr.lam `y α abst .default
      unless ← isTypeCorrect G do continue
      out := out.push (← mkLambdaFVars #[x] t, G)
    return out

/-- A proof of `Function.Bijective g` from the context, an equivalence, a group translation or
an involution that `simp` checks. The attempt runs with errors as failures rather than `sorry`,
and leaves no messages behind. -/
def proveBijective? (g : Expr) : MetaM (Option Expr) := do
  let m ← mkFreshExprMVar (← mkAppM ``Function.Bijective #[g])
  let tac ← `(tactic| first
    | assumption
    | exact Equiv.bijective _
    | exact AddGroup.addLeft_bijective _
    | exact AddGroup.addRight_bijective _
    | exact (Equiv.subRight _).bijective
    | exact Group.mulLeft_bijective _
    | exact Group.mulRight_bijective _
    | (refine Function.Involutive.bijective ?_; intro _; simp; done))
  let msgs := (← getThe Core.State).messages
  try
    let (gs, _) ← withTransparency .default <|
      Lean.Elab.runTactic m.mvarId! tac { errToSorry := false }
    let pf ← instantiateMVars m
    unless gs.isEmpty && !pf.hasSorry do return none
    return some pf
  catch _ => return none
  finally modifyThe Core.State fun s => { s with messages := msgs }

/-- A bijection `g` along which to reindex a sum of `f`, a function `G` with `f x = G (g x)`, and
a proof that `g` is bijective. -/
def reindex? (f : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  if f.hasExprMVar then return none
  for (g, G) in ← splits f do
    if let some hg ← proveBijective? g then
      return some (g, G, hg)
  return none

end Mathlib.Tactic.ReindexSum

open Mathlib.Tactic.ReindexSum

/-- Reindex `∑ x, F x` along a bijection `g` when `F x = G (g x)`, with `g x` a subterm of the
body that contains every occurrence of `x`: the sum becomes `∑ y, G y`
(`Function.Bijective.sum_comp`). The module docstring lists how `g` is proved bijective. Use it
as `simp [↓reindexSum]`. -/
simproc_decl reindexSum (Finset.sum Finset.univ _) := fun e => do
  let_expr Finset.sum ι M instM s f := e | return .continue
  let_expr Finset.univ _ instF := s | return .continue
  let [u, v] := e.getAppFn.constLevels! | return .continue
  let some (g, G, hg) ← reindex? f | return .continue
  let pf := mkAppN (.const ``Function.Bijective.sum_comp [u, u, v])
    #[ι, ι, M, instF, instF, instM, g, hg, G]
  return .visit { expr := mkAppN e.getAppFn #[ι, M, instM, s, G], proof? := some pf }

/-- Reindex an unconditional sum `∑' x, F x` along a bijection `g` when `F x = G (g x)`, with
`g x` a subterm of the body that contains every occurrence of `x`: the sum becomes `∑' y, G y`
(`Equiv.tsum_eq`). The module docstring lists how `g` is proved bijective. Use it as
`simp [↓reindexTsum]`. -/
simproc_decl reindexTsum (tsum _) := fun e => do
  let_expr tsum M ι instM instT f L := e | return .continue
  unless L.isAppOfArity ``SummationFilter.unconditional 1 do return .continue
  let [u, v] := e.getAppFn.constLevels! | return .continue
  let some (g, G, hg) ← reindex? f | return .continue
  let eqv := mkAppN (.const ``Equiv.ofBijective [.succ v, .succ v]) #[ι, ι, g, hg]
  let pf := mkAppN (.const ``Equiv.tsum_eq [u, v, v]) #[M, ι, ι, instM, instT, eqv, G]
  return .visit { expr := mkAppN e.getAppFn #[M, ι, instM, instT, G, L], proof? := some pf }
