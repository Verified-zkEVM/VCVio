/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.Concrete.Parallel
import all HashSig.SLHDSA.Concrete.Parallel
import all HashSig.SLHDSA.Concrete.ShakeLanes
import all HashSig.SLHDSA.Primitives.Hom
import all VCVio.Algorithms.Keccak.Lanes

/-!
# Four-way SHAKE WOTS+ public keys

This implementation uses the interleaved layout and two-round groups from
[lean-hashsig-tools](https://github.com/alexanderlhicks/lean-hashsig-tools)
at `4e227ee1`, module `HashSigTools.Fast.Four`.
It uses the FIPS 205 addresses and widths of the approved algorithms.
The final partial group runs on the scalar path. `wots_eq` proves the result for
every public seed, secret seed and address at each supported node width.
`wideAlgorithms_eq` lifts this to all three internal algorithms. The optional
`HashSigWide` library isolates LLVM vectorization settings from the proof libraries.
-/

open SLHDSA SLHDSA.Concrete VCVio.Algorithms.Keccak

namespace SLHDSA.Concrete

namespace Wide

structure Quad (α : Type) where
  (a b c d : α)

@[inline] def Quad.map {α β : Type} (f : α → β) (x : Quad α) : Quad β :=
  ⟨f x.a, f x.b, f x.c, f x.d⟩

/-- Four copies of each lane are adjacent in the same constructor. -/
structure Wide where
  (w0_0 w0_1 w0_2 w0_3 : UInt64)
  (w1_0 w1_1 w1_2 w1_3 : UInt64)
  (w2_0 w2_1 w2_2 w2_3 : UInt64)
  (w3_0 w3_1 w3_2 w3_3 : UInt64)
  (w4_0 w4_1 w4_2 w4_3 : UInt64)
  (w5_0 w5_1 w5_2 w5_3 : UInt64)
  (w6_0 w6_1 w6_2 w6_3 : UInt64)
  (w7_0 w7_1 w7_2 w7_3 : UInt64)
  (w8_0 w8_1 w8_2 w8_3 : UInt64)
  (w9_0 w9_1 w9_2 w9_3 : UInt64)
  (w10_0 w10_1 w10_2 w10_3 : UInt64)
  (w11_0 w11_1 w11_2 w11_3 : UInt64)
  (w12_0 w12_1 w12_2 w12_3 : UInt64)
  (w13_0 w13_1 w13_2 w13_3 : UInt64)
  (w14_0 w14_1 w14_2 w14_3 : UInt64)
  (w15_0 w15_1 w15_2 w15_3 : UInt64)
  (w16_0 w16_1 w16_2 w16_3 : UInt64)
  (w17_0 w17_1 w17_2 w17_3 : UInt64)
  (w18_0 w18_1 w18_2 w18_3 : UInt64)
  (w19_0 w19_1 w19_2 w19_3 : UInt64)
  (w20_0 w20_1 w20_2 w20_3 : UInt64)
  (w21_0 w21_1 w21_2 w21_3 : UInt64)
  (w22_0 w22_1 w22_2 w22_3 : UInt64)
  (w23_0 w23_1 w23_2 w23_3 : UInt64)
  (w24_0 w24_1 w24_2 w24_3 : UInt64)

@[inline] def pack (x : Quad State) : Wide :=
  ⟨x.a.a0, x.b.a0, x.c.a0, x.d.a0,
    x.a.a1, x.b.a1, x.c.a1, x.d.a1,
    x.a.a2, x.b.a2, x.c.a2, x.d.a2,
    x.a.a3, x.b.a3, x.c.a3, x.d.a3,
    x.a.a4, x.b.a4, x.c.a4, x.d.a4,
    x.a.a5, x.b.a5, x.c.a5, x.d.a5,
    x.a.a6, x.b.a6, x.c.a6, x.d.a6,
    x.a.a7, x.b.a7, x.c.a7, x.d.a7,
    x.a.a8, x.b.a8, x.c.a8, x.d.a8,
    x.a.a9, x.b.a9, x.c.a9, x.d.a9,
    x.a.a10, x.b.a10, x.c.a10, x.d.a10,
    x.a.a11, x.b.a11, x.c.a11, x.d.a11,
    x.a.a12, x.b.a12, x.c.a12, x.d.a12,
    x.a.a13, x.b.a13, x.c.a13, x.d.a13,
    x.a.a14, x.b.a14, x.c.a14, x.d.a14,
    x.a.a15, x.b.a15, x.c.a15, x.d.a15,
    x.a.a16, x.b.a16, x.c.a16, x.d.a16,
    x.a.a17, x.b.a17, x.c.a17, x.d.a17,
    x.a.a18, x.b.a18, x.c.a18, x.d.a18,
    x.a.a19, x.b.a19, x.c.a19, x.d.a19,
    x.a.a20, x.b.a20, x.c.a20, x.d.a20,
    x.a.a21, x.b.a21, x.c.a21, x.d.a21,
    x.a.a22, x.b.a22, x.c.a22, x.d.a22,
    x.a.a23, x.b.a23, x.c.a23, x.d.a23,
    x.a.a24, x.b.a24, x.c.a24, x.d.a24⟩

@[inline] def unpack (x : Wide) : Quad State :=
  ⟨⟨x.w0_0, x.w1_0, x.w2_0, x.w3_0, x.w4_0,
      x.w5_0, x.w6_0, x.w7_0, x.w8_0, x.w9_0,
      x.w10_0, x.w11_0, x.w12_0, x.w13_0, x.w14_0,
      x.w15_0, x.w16_0, x.w17_0, x.w18_0, x.w19_0,
      x.w20_0, x.w21_0, x.w22_0, x.w23_0, x.w24_0⟩,
    ⟨x.w0_1, x.w1_1, x.w2_1, x.w3_1, x.w4_1,
      x.w5_1, x.w6_1, x.w7_1, x.w8_1, x.w9_1,
      x.w10_1, x.w11_1, x.w12_1, x.w13_1, x.w14_1,
      x.w15_1, x.w16_1, x.w17_1, x.w18_1, x.w19_1,
      x.w20_1, x.w21_1, x.w22_1, x.w23_1, x.w24_1⟩,
    ⟨x.w0_2, x.w1_2, x.w2_2, x.w3_2, x.w4_2,
      x.w5_2, x.w6_2, x.w7_2, x.w8_2, x.w9_2,
      x.w10_2, x.w11_2, x.w12_2, x.w13_2, x.w14_2,
      x.w15_2, x.w16_2, x.w17_2, x.w18_2, x.w19_2,
      x.w20_2, x.w21_2, x.w22_2, x.w23_2, x.w24_2⟩,
    ⟨x.w0_3, x.w1_3, x.w2_3, x.w3_3, x.w4_3,
      x.w5_3, x.w6_3, x.w7_3, x.w8_3, x.w9_3,
      x.w10_3, x.w11_3, x.w12_3, x.w13_3, x.w14_3,
      x.w15_3, x.w16_3, x.w17_3, x.w18_3, x.w19_3,
      x.w20_3, x.w21_3, x.w22_3, x.w23_3, x.w24_3⟩⟩

@[inline] def step (rc : UInt64) (x : Wide) : Wide :=
  pack ((unpack x).map (State.round rc))

@[noinline] def pair (r s : UInt64) (x : Wide) : Wide := step s (step r x)

@[inline] def eight (i : ℕ) (x : Wide) : Wide :=
  pair roundConstants[i + 6]! roundConstants[i + 7]! <|
    pair roundConstants[i + 4]! roundConstants[i + 5]! <|
    pair roundConstants[i + 2]! roundConstants[i + 3]! <|
    pair roundConstants[i]! roundConstants[i + 1]! x

@[inline] def permute (x : Quad State) : Quad State :=
  unpack (eight 16 (eight 8 (eight 0 (pack x))))

theorem unpack_pack (x : Quad State) : unpack (pack x) = x := rfl

theorem map_map (f g : State → State) (x : Quad State) :
    (x.map f).map g = x.map (fun a => g (f a)) := rfl

theorem pair_pack (r s : UInt64) (x : Quad State) :
    pair r s (pack x) = pack (x.map (fun a => State.round s (State.round r a))) := by
  simp only [pair, step, unpack_pack, map_map]

theorem permute_eq (x : Quad State) : permute x = x.map State.keccakF := by
  simp only [permute, eight, pair_pack, unpack_pack, map_map]
  rfl

@[inline] def block (s : ℕ) (pk : LaneNode) (a : Adrs) (x : LaneNode) : State :=
  let f := blockLane s s pk a (fun i => x.lane i)
  ⟨f 0, f 1, f 2, f 3, f 4, f 5,
    f 6, f 7, f 8, f 9, f 10, f 11,
    f 12, f 13, f 14, f 15, f 16,
    0, 0, 0, 0, 0, 0, 0, 0⟩

@[noinline] def input (s : ℕ) (pk : LaneNode) (a : Adrs) (x : LaneNode) : State :=
  match s with
  | 2 => block 2 pk a x
  | 3 => block 3 pk a x
  | 4 => block 4 pk a x
  | _ => block s pk a x

theorem input_eq (s : ℕ) (pk : LaneNode) (a : Adrs) (x : LaneNode) :
    input s pk a x = block s pk a x := by
  unfold input
  split <;> rfl

@[noinline] def hash (s : ℕ) (pk : LaneNode) (a : Quad Adrs) (x : Quad LaneNode) :
    Quad LaneNode :=
  let block := input s pk
  (permute ⟨block a.a x.a, block a.b x.b, block a.c x.c, block a.d x.d⟩).map
    (LaneNode.ofState s)

theorem hash_eq (s : ℕ) (pk : LaneNode) (a : Quad Adrs) (x : Quad LaneNode) :
    hash s pk a x =
      let f := fun a (x : LaneNode) => LaneNode.ofState s (input s pk a x).keccakF
      ⟨f a.a x.a, f a.b x.b, f a.c x.c, f a.d x.d⟩ := by
  simp only [hash, permute_eq, Quad.map]

def single (s : ℕ) (pk : LaneNode) (a : Adrs) (x : LaneNode) : LaneNode :=
  LaneNode.ofState s (input s pk a x).keccakF

def chain (s : ℕ) (pk sk : LaneNode) (a : Adrs) (i : ℕ) : ℕ → LaneNode
  | 0 => single s pk (wotsSkAdrs a i) sk
  | n + 1 => single s pk ((wotsChainAdrs a i).setHashAddress n) (chain s pk sk a i n)

def chains (s : ℕ) (pk sk : LaneNode) (a : Adrs) (is : Quad ℕ) : ℕ → Quad LaneNode
  | 0 => hash s pk (is.map (wotsSkAdrs a)) ⟨sk, sk, sk, sk⟩
  | n + 1 => hash s pk (is.map fun i => (wotsChainAdrs a i).setHashAddress n)
      (chains s pk sk a is n)

theorem chains_eq (s : ℕ) (pk sk : LaneNode) (a : Adrs) (is : Quad ℕ) (n : ℕ) :
    chains s pk sk a is n = is.map (fun i => chain s pk sk a i n) := by
  induction n with
  | zero => rw [chains, hash_eq]; rfl
  | succ n ih => rw [chains, ih, hash_eq]; rfl

def tops (s : ℕ) (pk sk : LaneNode) (a : Adrs) (n : ℕ) : List ℕ → List LaneNode
  | i :: j :: k :: l :: rest =>
    let q := chains s pk sk a ⟨i, j, k, l⟩ n
    q.a :: q.b :: q.c :: q.d :: tops s pk sk a n rest
  | rest => rest.map (fun i => chain s pk sk a i n)

theorem tops_eq (s : ℕ) (pk sk : LaneNode) (a : Adrs) (n : ℕ) (is : List ℕ) :
    tops s pk sk a n is = is.map (fun i => chain s pk sk a i n) := by
  match is with
  | i :: j :: k :: l :: rest =>
    rw [tops, chains_eq, tops_eq s pk sk a n rest]
    rfl
  | [] | [_] | [_, _] | [_, _, _] => rfl

def wots (p : Params) (s : ℕ) (pk sk : LaneNode) (a : Adrs) : LaneNode :=
  laneThash p pk (wotsPkAdrs a) (tops s pk sk a (p.w - 1) (List.ofFn fun i : Fin p.len => i.val))

def scalar (p : Params) (pk sk : LaneNode) (a : Adrs) : LaneNode :=
  wotsPkGenWith (m := Id) (lanePrimitives p).core ((lanePrimitives p).F pk)
    ((lanePrimitives p).Tl pk) sk pk a

theorem chain_eq (p : Params) (s : ℕ) (hp : p.n = 8 * s) (hs : s ≤ 4)
    (pk sk : LaneNode) (a : Adrs) (i n : ℕ) :
    chain s pk sk a i n = chainWith (m := Id) (fun a x => laneThash p pk a [x])
      (wotsChainAdrs a i) (laneThash p pk (wotsSkAdrs a i) [sk]) 0 n := by
  have step (a : Adrs) (x : LaneNode) : single s pk a x = laneThash p pk a [x] := by
    rw [single, input_eq, laneThash_eq_laneThashBlock hp hs]
    rfl
  induction n with
  | zero => rw [chain, step]; rfl
  | succ n ih => rw [chain, step, ih, chainWith_succ, Nat.zero_add]; rfl

theorem ofFn_id {n : ℕ} {α : Type} (f : Fin n → α) :
    Vector.ofFnM (m := Id) f = Vector.ofFn f :=
  Vector.ofFnM_pure (m := Id) (f := f)

theorem wots_eq (p : Params) (s : ℕ) (hp : p.n = 8 * s) (hs : s ≤ 4)
    (pk sk : LaneNode) (a : Adrs) : wots p s pk sk a = scalar p pk sk a := by
  have h (A : Primitives p) (pk : A.PkSeed) (sk : A.SkSeed) :
      wotsPkGenWith (m := Id) A.core (A.F pk) (A.Tl pk) sk pk a =
        A.Tl pk (wotsPkAdrs a) (List.ofFn fun i : Fin p.len =>
          chainWith (m := Id) (A.F pk) (wotsChainAdrs a i.val)
            (A.PRF pk sk (wotsSkAdrs a i.val)) 0 (p.w - 1)) := by
    rw [wotsPkGenWith_eq, wotsPkGenTopsWith_eq, ofFn_id]
    exact congrArg (A.Tl pk (wotsPkAdrs a)) Vector.toList_ofFn
  refine Eq.trans ?_ (h (lanePrimitives p) pk sk).symm
  rw [wots, tops_eq]
  simp only [chain_eq p s hp hs, List.map_ofFn]
  rfl

/-! ## Complete algorithms -/

open GeneralScheme GeneralHypertree

/-- Plug a WOTS+ public key into the two places that compute complete XMSS leaves.
Signing and verification of partial chains use the usual scalar routines. -/
@[inline] def usingWots (vp : ValidatedParams) (A : Primitives vp.params)
    [DecidableEq A.Y] (make : A.PkSeed → A.SkSeed → Adrs → A.Y) :
    InternalAlgorithms vp A where
  keygen sk prf pk :=
    let a := layerAdrs (vp.params.d - 1) 0
    let top := PerfectMerkleTree.merkleRootM (m := Id)
      (fun i => make pk sk (wotsLeafAdrs a i))
      (xmssNodeHashWith (A.H pk) a) vp.params.hp 0
    (⟨pk, top⟩, ⟨sk, prf, pk, top⟩)
  sign msg sk rnd :=
    letI := (PublicHash.impl A).toHasQuery
    let r := A.PRFmsg sk.skPrf rnd msg
    let pk := sk.pkSeed
    let parts := splitDigest vp.params (A.Hmsg r pk sk.pkRoot msg)
    let fs := forsSignM A.core (m := Id) parts.md.toList sk.skSeed pk parts.forsAdrs
    let y := forsPkFromSigM A.core (m := Id) fs parts.md.toList pk parts.forsAdrs
    let pos := LayerPosition.initial vp parts
    let ht := Hypertree.Program.signLayers (m := Id) (Sig := XmssSig vp.params A.core)
      (nextRemainingPosition vp)
      (fun _ current value =>
        let a := current.val.toAdrs
        let idx := current.val.leaf.val
        let path := PerfectMerkleTree.intrinsicAuthPathM (m := Id)
          (fun i => make pk sk.skSeed (wotsLeafAdrs a i))
          (xmssNodeHashWith (A.H pk) a) idx vp.params.hp
        ⟨wotsSignWith (m := Id) A.core (A.F pk) value sk.skSeed pk (wotsLeafAdrs a idx), path⟩)
      (fun _ current sig value =>
        xmssPkFromSigWith (m := Id) A.core (A.F pk) (A.Tl pk) (A.H pk)
          current.val.leaf.val sig value current.val.toAdrs)
      (vp.params.d == 1) vp.params.d ⟨pos, by simp [pos]⟩ y
    ⟨r, fs, ht⟩
  verify := verifyInternal vp A

def wide (vp : ValidatedParams) (s : ℕ) (parallel : Bool) :
    InternalAlgorithms vp (lanePrimitives vp.params) :=
  if parallel then
    Parallel.withWots vp (lanePrimitives vp.params) (wots vp.params s)
  else usingWots vp (lanePrimitives vp.params) (wots vp.params s)

theorem wide_eq (vp : ValidatedParams) (s : ℕ) (hp : vp.params.n = 8 * s) (hs : s ≤ 4)
    (parallel : Bool) :
    wide vp s parallel = internalAlgorithms vp (lanePrimitives vp.params) := by
  have h : wots vp.params s = scalar vp.params := by
    funext pk sk a
    exact wots_eq vp.params s hp hs pk sk a
  unfold wide
  rw [h]
  split
  · exact Parallel.algorithms_eq vp (lanePrimitives vp.params)
  · unfold internalAlgorithms
    rw [keygenInternal_eq_keygenInternalId, signInternal_eq_signInternalId]
    rfl

def shake (vp : ValidatedParams) (hp : vp.params.n ≤ 32) (parallel : Bool) :
    InternalAlgorithms vp (shakePrimitives vp.params) :=
  Parallel.transport (laneHom hp) (LaneNode.bytes vp.params.n)
    (wide vp (vp.params.n / 8) parallel)

theorem shake_eq (vp : ValidatedParams) (hp : vp.params.n ≤ 32)
    (hn : vp.params.n % 8 = 0) (parallel : Bool) :
    shake vp hp parallel = internalAlgorithms vp (shakePrimitives vp.params) := by
  rw [shake, wide_eq vp _ (by omega) (by omega)]
  exact laneAlgorithms_eq vp hp

theorem fallback (set : FipsParameterSet) (parallel : Bool) :
    (if parallel then parallelAlgorithms set else approvedAlgorithms set) =
      approvedAlgorithms set := by rw [parallelAlgorithms_eq, ite_self]

end Wide

/-- Compute approved SHAKE leaves in groups of four. Set `parallel` to schedule
independent subtrees and authentication paths on Lean's worker pool. SHA2 uses
the prepared public seed implementation in either mode. -/
public def wideAlgorithms (parallel : Bool) : (set : FipsParameterSet) →
    GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set)
  | .SLHDSA_SHAKE_128s | .SLHDSA_SHAKE_128f | .SLHDSA_SHAKE_192s | .SLHDSA_SHAKE_192f
  | .SLHDSA_SHAKE_256s | .SLHDSA_SHAKE_256f => Wide.shake _ (by decide) parallel
  | set => if parallel then parallelAlgorithms set else approvedAlgorithms set

/-- Batching full chains, with or without concurrency, preserves the approved algorithms. -/
public theorem wideAlgorithms_eq (parallel : Bool) :
    wideAlgorithms parallel = approvedAlgorithms := by
  funext set
  cases set with
  | SLHDSA_SHAKE_128s | SLHDSA_SHAKE_128f | SLHDSA_SHAKE_192s | SLHDSA_SHAKE_192f
  | SLHDSA_SHAKE_256s | SLHDSA_SHAKE_256f => exact Wide.shake_eq _ _ (by decide) parallel
  | _ => exact Wide.fallback _ parallel

end SLHDSA.Concrete
