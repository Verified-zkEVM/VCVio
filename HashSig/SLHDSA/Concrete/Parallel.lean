/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Concrete.Approved
import all HashSig.SLHDSA.Concrete.Sha2Seed
import all HashSig.SLHDSA.Concrete.ShakeLanes
import all HashSig.SLHDSA.Primitives.Hom

/-!
# Opt-in parallel SLH-DSA

Key generation splits the top three levels into at most eight subtrees. Signing
can compute every XMSS authentication path from the digest before any layer's
message is known. It launches those paths and the independent FORS trees on
Lean's task pool. WOTS signatures and root recovery remain in layer order.
Verification uses the serial implementation.
-/

public section

namespace SLHDSA.Concrete

open GeneralScheme GeneralHypertree

namespace Parallel

private def root {Y : Type} (leaf : ℕ → Y) (node : ℕ → ℕ → Y → Y → Y) :
    ℕ → ℕ → ℕ → Y
  | 0, h, i => PerfectMerkleTree.merkleRootM (m := Id) leaf node h i
  | _ + 1, 0, i => leaf i
  | d + 1, h + 1, i =>
    let left := Task.spawn fun _ => root leaf node d h (2 * i)
    let right := root leaf node d h (2 * i + 1)
    node (h + 1) i left.get right

private theorem root_eq {Y : Type} (leaf : ℕ → Y) (node : ℕ → ℕ → Y → Y → Y)
    (d h i : ℕ) :
    root leaf node d h i = PerfectMerkleTree.merkleRootM (m := Id) leaf node h i := by
  induction d generalizing h i with
  | zero => rfl
  | succ d ih =>
    cases h with
    | zero => rfl
    | succ h =>
      change node (h + 1) i (root leaf node d h (2 * i)) (root leaf node d h (2 * i + 1)) = _
      rw [ih, ih]
      rfl

private def collect {n : ℕ} {Y : Type} (f : Fin n → Y) : Vector Y n :=
  let tasks := Vector.ofFn fun i => Task.spawn fun _ => f i
  tasks.map Task.get

private theorem collect_eq {n : ℕ} {Y : Type} (f : Fin n → Y) :
    collect f = Vector.ofFnM (m := Id) f := by
  rw [collect, Vector.map_ofFn]
  exact (Vector.ofFnM_pure (m := Id) (f := f)).symm

/-- The path tasks are data so that building a plan submits them all before the
first message is available. A function returning a signature can delay the work
until application. -/
private inductive Plan (Y Sig Path : Type) : ℕ → Type where
  | nil : Plan Y Sig Path 0
  | cons {n : ℕ} (path : Task Path) (sign : Path → Y → Sig) (recover : Sig → Y → Y)
      (rest : Plan Y Sig Path n) : Plan Y Sig Path (n + 1)

variable {P : ℕ → Type} {Y Sig Path : Type}

private def Plan.run : {n : ℕ} → Plan Y Sig Path n → Y → Vector Sig n
  | _, .nil, _ => #v[]
  | _, .cons path sign _ .nil, msg => #v[sign path.get msg]
  | _ + 2, .cons path sign recover rest, msg =>
    let sig := sign path.get msg
    (rest.run (recover sig msg)).insertIdx 0 sig

private def plan (next : (r : ℕ) → P (r + 2) → P (r + 1))
    (start : (r : ℕ) → P (r + 1) → Task Path)
    (sign : (r : ℕ) → P (r + 1) → Path → Y → Sig)
    (recover : (r : ℕ) → P (r + 1) → Sig → Y → Y) :
    (r : ℕ) → P r → Plan Y Sig Path r
  | 0, _ => .nil
  | 1, pos => .cons (start 0 pos) (sign 0 pos) (recover 0 pos) .nil
  | r + 2, pos =>
    .cons (start (r + 1) pos) (sign (r + 1) pos) (recover (r + 1) pos)
      (plan next start sign recover (r + 1) (next r pos))

private theorem plan_eq (next : (r : ℕ) → P (r + 2) → P (r + 1))
    (start : (r : ℕ) → P (r + 1) → Task Path)
    (sign : (r : ℕ) → P (r + 1) → Path → Y → Sig)
    (recover : (r : ℕ) → P (r + 1) → Sig → Y → Y)
    (flag : Bool) (n : ℕ) (pos : P n) (msg : Y) :
    (plan next start sign recover n pos).run msg =
      Hypertree.Program.signLayers (m := Id) next (fun r p => sign r p (start r p).get)
        recover flag n pos msg := by
  induction n generalizing flag msg with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => cases flag <;> rfl
    | succ r =>
      simp only [plan, Plan.run, Hypertree.Program.signLayers, ih false]
      rfl

variable (vp : ValidatedParams) (A : Primitives vp.params)

@[inline] private def scalar (pk : A.PkSeed) (sk : A.SkSeed) (a : Adrs) : A.Y :=
  wotsPkGenWith (m := Id) A.core (A.F pk) (A.Tl pk) sk pk a

variable (make : A.PkSeed → A.SkSeed → Adrs → A.Y)

@[inline] private def keygen (sk : A.SkSeed) (prf : A.SkPrf) (pk : A.PkSeed) :
    PublicKeyCore A.core × SecretKeyCore A.core :=
  let a := layerAdrs (vp.params.d - 1) 0
  let top := root (fun i => make pk sk (wotsLeafAdrs a i))
    (xmssNodeHashWith (m := Id) (A.H pk) a) 3 vp.params.hp 0
  (⟨pk, top⟩, ⟨sk, prf, pk, top⟩)

private theorem keygen_eq : keygen vp A (scalar vp A) = keygenInternal vp A := by
  rw [keygenInternal_eq_keygenInternalId]
  funext sk prf pk
  unfold keygen
  simp only [root_eq]
  rfl

@[inline] private def fors (md : List Byte) (sk : A.SkSeed) (pk : A.PkSeed) (a : Adrs) :
    ForsSigCore vp.params A.core :=
  collect fun i =>
    let idx := i.val * 2 ^ vp.params.a + forsIdx vp.params md i.val
    let path := PerfectMerkleTree.intrinsicAuthPathM (m := Id)
      (forsLeafWith A.core (A.F pk) sk pk a) (forsNodeHashWith (A.H pk) a) idx vp.params.a
    ⟨forsSkGenCore A.core sk pk a idx, path⟩

@[inline] private def layers (sk : A.SkSeed) (pk : A.PkSeed) (parts : DigestParts vp.params) :
    Plan A.Y (XmssSig vp.params A.core) (Vector A.Y vp.params.hp) vp.params.d :=
  let pos := LayerPosition.initial vp parts
  plan (nextRemainingPosition vp)
    (fun _ current => Task.spawn fun _ =>
      let a := current.val.toAdrs
      let idx := current.val.leaf.val
      PerfectMerkleTree.intrinsicAuthPathM (m := Id)
        (fun i => make pk sk (wotsLeafAdrs a i))
        (xmssNodeHashWith (A.H pk) a) idx vp.params.hp)
    (fun _ current path msg =>
      let a := wotsLeafAdrs current.val.toAdrs current.val.leaf.val
      ⟨wotsSignWith (m := Id) A.core (A.F pk) msg sk pk a, path⟩)
    (fun _ current sig msg => xmssPkFromSigWith (m := Id) A.core (A.F pk) (A.Tl pk)
      (A.H pk) current.val.leaf.val sig msg current.val.toAdrs)
    vp.params.d ⟨pos, by simp [pos]⟩

@[inline] private def sign (msg : List Byte) (sk : SecretKeyCore A.core) (rnd : A.Y) :
    SLHDSA.SignatureCore vp.params A.core :=
  let r := A.PRFmsg sk.skPrf rnd msg
  let pk := sk.pkSeed
  let parts := splitDigest vp.params (A.Hmsg r pk sk.pkRoot msg)
  let ht := layers vp A make sk.skSeed pk parts
  let fs := fors vp A parts.md.toList sk.skSeed pk parts.forsAdrs
  let y := forsPkFromSigWith (m := Id) A.core (A.F pk) (A.H pk) (A.Tl pk)
    fs parts.md.toList parts.forsAdrs
  ⟨r, fs, ht.run y⟩

private theorem sign_eq : sign vp A (scalar vp A) = signInternal vp A := by
  rw [signInternal_eq_signInternalId]
  funext msg sk rnd
  simp only [sign, layers, fors, collect_eq, plan_eq (flag := vp.params.d == 1)]
  rfl

@[inline] private def withWots [DecidableEq A.Y] : InternalAlgorithms vp A where
  keygen := keygen vp A make
  sign := sign vp A make
  verify := verifyInternal vp A

private def algorithms [DecidableEq A.Y] : InternalAlgorithms vp A :=
  withWots vp A (scalar vp A)

private theorem algorithms_eq [DecidableEq A.Y] :
    algorithms vp A = internalAlgorithms vp A := by
  rw [algorithms, withWots, keygen_eq, sign_eq]
  rfl

variable {vp : ValidatedParams} {A B : Primitives vp.params}

@[inline] private def transport (φ : A.Hom B) (f : B.Y → A.Y)
    (alg : InternalAlgorithms vp B) : InternalAlgorithms vp A where
  keygen sk prf pk :=
    let root := f (alg.keygen (φ.skSeed sk) (φ.skPrf prf) (φ.pkSeed pk)).1.pkRoot
    (⟨pk, root⟩, ⟨sk, prf, pk, root⟩)
  sign msg sk rnd := (alg.sign msg (φ.secretKey sk) (φ.node rnd)).map f
  verify msg sig pk := alg.verify msg (sig.map φ.node) (φ.publicKey pk)

private theorem transport_eq [DecidableEq B.Y] (φ : A.Hom B) (f : B.Y → A.Y) :
    transport φ f (algorithms vp B) = φ.algorithms (vp := vp) f := by
  rw [algorithms_eq]
  rfl

private theorem parallelLane_eq (vp : ValidatedParams) (hp : vp.params.n ≤ 32) :
    transport (laneHom hp) (LaneNode.bytes vp.params.n)
      (algorithms vp (lanePrimitives vp.params)) =
    internalAlgorithms vp (shakePrimitives vp.params) :=
  (transport_eq (vp := vp) (laneHom hp) (LaneNode.bytes vp.params.n)).trans
    (laneAlgorithms_eq vp hp)

private theorem parallelSeed_eq (vp : ValidatedParams) (hp : vp.params.n ≤ 32) :
    transport (seedHom hp) id (algorithms vp (prepared vp.params)) =
    internalAlgorithms vp (sha2Primitives vp.params) :=
  (transport_eq (vp := vp) (seedHom hp) id).trans (seedAlgorithms_eq vp hp)

end Parallel

open Parallel

/-- The approved algorithms using Lean tasks for top-level key generation subtrees,
FORS trees and XMSS paths. Use `approvedAlgorithms` to keep execution serial. -/
def parallelAlgorithms : (set : FipsParameterSet) →
    InternalAlgorithms set.validatedParams (approvedPrimitives set)
  | .SLHDSA_SHAKE_128s | .SLHDSA_SHAKE_128f | .SLHDSA_SHAKE_192s | .SLHDSA_SHAKE_192f
  | .SLHDSA_SHAKE_256s | .SLHDSA_SHAKE_256f =>
    transport (laneHom (by decide)) (LaneNode.bytes _) (algorithms _ _)
  | .SLHDSA_SHA2_128s | .SLHDSA_SHA2_128f | .SLHDSA_SHA2_192s | .SLHDSA_SHA2_192f
  | .SLHDSA_SHA2_256s | .SLHDSA_SHA2_256f =>
    transport (seedHom (by decide)) id (algorithms _ _)

/-- The parallel and serial algorithms agree on all inputs, including malformed signatures. -/
theorem parallelAlgorithms_eq : parallelAlgorithms = approvedAlgorithms := by
  funext set
  cases set with
  | SLHDSA_SHAKE_128s | SLHDSA_SHAKE_128f | SLHDSA_SHAKE_192s | SLHDSA_SHAKE_192f
  | SLHDSA_SHAKE_256s | SLHDSA_SHAKE_256f => exact parallelLane_eq _ _
  | _ => exact parallelSeed_eq _ _

end SLHDSA.Concrete
