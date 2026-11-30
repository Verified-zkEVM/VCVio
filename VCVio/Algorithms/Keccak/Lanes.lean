/-
Copyright (c) 2026 Thomas Coratger, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Coratger, Quang Dao
-/

module

public import Mathlib.Data.UInt

/-!
# Keccak-f[1600] on 25 named lanes

The Keccak-f[1600] permutation of FIPS 202 on a structure of 25 `UInt64` lanes. Each step
mapping is written out lane by lane, so compiled code keeps the lanes in machine words, and
`State.keccakF` runs eight rounds per call of `State.rounds8`.

The `@[csimp]` lemma `VCVio.Algorithms.Keccak.f1600_eq_f1600Lanes` proves the array permutation
`VCVio.Algorithms.Keccak.f1600` equal to `f1600Lanes`, so the compiler rewrites calls of `f1600`
into calls of `f1600Lanes`.

## References

- FIPS 202, §3.1–§3.4
- `State` and the step mappings `theta`, `rho`, `pi` and `chi` are copied from
  `EthLib/Cryptography/Hash/Keccak.lean` of EthLib (github.com/ethereum/EthLib, CC0-1.0), at commit
  `5d48beec1d3a`, without its per-lane comments. `rounds8` takes EthLib's grouping of eight
  rounds per call.
-/

public section

namespace VCVio.Algorithms.Keccak

/-- Keccak-f[1600] round constants. -/
@[expose] def roundConstants : Array UInt64 :=
  #[0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The Keccak-f[1600] state as 25 lanes of 64 bits. Field `a(x + 5 * y)` holds lane `(x, y)`,
and bit `z` of a lane is bit `z` of its word (FIPS 202 §3.1.2). -/
structure State where
  /-- Lanes `(0, 0)` to `(4, 4)`, row by row. -/
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 :
    UInt64)

namespace State

/-- The state whose lane `i` is entry `i` of `s`, or `0` when `s` has no entry `i`. A missing
entry reads as `0` without a bounds diagnostic at run time, unlike `s[i]!`. -/
def ofArray (s : Array UInt64) : State :=
  ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0, s.getD 6 0,
   s.getD 7 0, s.getD 8 0, s.getD 9 0, s.getD 10 0, s.getD 11 0, s.getD 12 0, s.getD 13 0,
   s.getD 14 0, s.getD 15 0, s.getD 16 0, s.getD 17 0, s.getD 18 0, s.getD 19 0, s.getD 20 0,
   s.getD 21 0, s.getD 22 0, s.getD 23 0, s.getD 24 0⟩

/-- The 25 lanes of a state, lane `(x, y)` at index `x + 5 * y`. -/
def toArray (A : State) : Array UInt64 :=
  #[A.a0, A.a1, A.a2, A.a3, A.a4, A.a5, A.a6, A.a7, A.a8, A.a9, A.a10, A.a11, A.a12, A.a13,
    A.a14, A.a15, A.a16, A.a17, A.a18, A.a19, A.a20, A.a21, A.a22, A.a23, A.a24]

/-- Rotate a lane towards its high bits by `n < 64` positions. -/
@[inline] def rotl (v n : UInt64) : UInt64 :=
  (v <<< n) ||| (v >>> (64 - n))

/-- θ (FIPS 202 §3.2.1): XOR each lane with the parities of two neighbouring columns,
`A'[x, y] = A[x, y] ^ C[x - 1] ^ rotl(C[x + 1], 1)`. -/
@[inline] def theta (A : State) : State :=
  let c0 := A.a0 ^^^ A.a5 ^^^ A.a10 ^^^ A.a15 ^^^ A.a20
  let c1 := A.a1 ^^^ A.a6 ^^^ A.a11 ^^^ A.a16 ^^^ A.a21
  let c2 := A.a2 ^^^ A.a7 ^^^ A.a12 ^^^ A.a17 ^^^ A.a22
  let c3 := A.a3 ^^^ A.a8 ^^^ A.a13 ^^^ A.a18 ^^^ A.a23
  let c4 := A.a4 ^^^ A.a9 ^^^ A.a14 ^^^ A.a19 ^^^ A.a24
  let d0 := c4 ^^^ rotl c1 1
  let d1 := c0 ^^^ rotl c2 1
  let d2 := c1 ^^^ rotl c3 1
  let d3 := c2 ^^^ rotl c4 1
  let d4 := c3 ^^^ rotl c0 1
  ⟨A.a0 ^^^ d0, A.a1 ^^^ d1, A.a2 ^^^ d2, A.a3 ^^^ d3, A.a4 ^^^ d4,
   A.a5 ^^^ d0, A.a6 ^^^ d1, A.a7 ^^^ d2, A.a8 ^^^ d3, A.a9 ^^^ d4,
   A.a10 ^^^ d0, A.a11 ^^^ d1, A.a12 ^^^ d2, A.a13 ^^^ d3, A.a14 ^^^ d4,
   A.a15 ^^^ d0, A.a16 ^^^ d1, A.a17 ^^^ d2, A.a18 ^^^ d3, A.a19 ^^^ d4,
   A.a20 ^^^ d0, A.a21 ^^^ d1, A.a22 ^^^ d2, A.a23 ^^^ d3, A.a24 ^^^ d4⟩

/-- ρ (FIPS 202 §3.2.2): rotate each lane by its fixed offset. -/
@[inline] def rho (A : State) : State :=
  ⟨rotl A.a0 0, rotl A.a1 1, rotl A.a2 62, rotl A.a3 28, rotl A.a4 27,
   rotl A.a5 36, rotl A.a6 44, rotl A.a7 6, rotl A.a8 55, rotl A.a9 20,
   rotl A.a10 3, rotl A.a11 10, rotl A.a12 43, rotl A.a13 25, rotl A.a14 39,
   rotl A.a15 41, rotl A.a16 45, rotl A.a17 15, rotl A.a18 21, rotl A.a19 8,
   rotl A.a20 18, rotl A.a21 2, rotl A.a22 61, rotl A.a23 56, rotl A.a24 14⟩

/-- π (FIPS 202 §3.2.3): move lanes, `A'[x, y] = A[(x + 3y) mod 5, x]`. -/
@[inline] def pi (A : State) : State :=
  ⟨A.a0, A.a6, A.a12, A.a18, A.a24,
   A.a3, A.a9, A.a10, A.a16, A.a22,
   A.a1, A.a7, A.a13, A.a19, A.a20,
   A.a4, A.a5, A.a11, A.a17, A.a23,
   A.a2, A.a8, A.a14, A.a15, A.a21⟩

/-- χ (FIPS 202 §3.2.4): within each row,
`A'[x, y] = A[x, y] ^ (~A[x + 1, y] & A[x + 2, y])`. -/
@[inline] def chi (A : State) : State :=
  ⟨A.a0 ^^^ (~~~A.a1 &&& A.a2), A.a1 ^^^ (~~~A.a2 &&& A.a3), A.a2 ^^^ (~~~A.a3 &&& A.a4),
   A.a3 ^^^ (~~~A.a4 &&& A.a0), A.a4 ^^^ (~~~A.a0 &&& A.a1),
   A.a5 ^^^ (~~~A.a6 &&& A.a7), A.a6 ^^^ (~~~A.a7 &&& A.a8), A.a7 ^^^ (~~~A.a8 &&& A.a9),
   A.a8 ^^^ (~~~A.a9 &&& A.a5), A.a9 ^^^ (~~~A.a5 &&& A.a6),
   A.a10 ^^^ (~~~A.a11 &&& A.a12), A.a11 ^^^ (~~~A.a12 &&& A.a13),
   A.a12 ^^^ (~~~A.a13 &&& A.a14), A.a13 ^^^ (~~~A.a14 &&& A.a10),
   A.a14 ^^^ (~~~A.a10 &&& A.a11),
   A.a15 ^^^ (~~~A.a16 &&& A.a17), A.a16 ^^^ (~~~A.a17 &&& A.a18),
   A.a17 ^^^ (~~~A.a18 &&& A.a19), A.a18 ^^^ (~~~A.a19 &&& A.a15),
   A.a19 ^^^ (~~~A.a15 &&& A.a16),
   A.a20 ^^^ (~~~A.a21 &&& A.a22), A.a21 ^^^ (~~~A.a22 &&& A.a23),
   A.a22 ^^^ (~~~A.a23 &&& A.a24), A.a23 ^^^ (~~~A.a24 &&& A.a20),
   A.a24 ^^^ (~~~A.a20 &&& A.a21)⟩

/-- ι (FIPS 202 §3.2.5): XOR the round constant `rc` into lane `(0, 0)`. -/
@[inline] def iota (rc : UInt64) (A : State) : State :=
  { A with a0 := A.a0 ^^^ rc }

/-- One round with constant `rc` (FIPS 202 §3.3): `ι(χ(π(ρ(θ(A)))))`. -/
@[inline] def round (rc : UInt64) (A : State) : State :=
  iota rc (chi (pi (rho (theta A))))

/-- Rounds `i` to `i + 7`, the first one innermost. -/
def rounds8 (i : ℕ) (A : State) : State :=
  round roundConstants[i + 7]! <| round roundConstants[i + 6]! <|
    round roundConstants[i + 5]! <| round roundConstants[i + 4]! <|
    round roundConstants[i + 3]! <| round roundConstants[i + 2]! <|
    round roundConstants[i + 1]! <| round roundConstants[i]! A

/-- Keccak-f[1600] (FIPS 202 §3.4): rounds 0 to 23 in order. -/
def keccakF (A : State) : State :=
  rounds8 16 (rounds8 8 (rounds8 0 A))

end State

/-- Keccak-f[1600] on an array of lanes, through `State`: lane `i` is entry `i`, or `0` when the
array has no entry `i`, and the result has the 25 lanes of the permuted state. -/
def f1600Lanes (s : Array UInt64) : Array UInt64 :=
  (State.ofArray s).keccakF.toArray

end VCVio.Algorithms.Keccak
