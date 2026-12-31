/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.Concrete.Encoding

/-!
# Coefficient-level decryption-failure model

This file defines the counting model behind the ML-KEM K-PKE decryption-failure certificate. It
is pure `ℕ` arithmetic: no probability and no `ℝ≥0∞`.

For one coefficient `i`, the decryption noise of `NoiseIdentity` is

`N_i = (eᵀy)_i + e₂,i + ε_v,i − (sᵀe₁)_i − (sᵀε_u)_i`,

which the model treats as a sum over `Z_q` of `2·k·n + 1` independent terms, where `n = 256`:

* `k·n` scalar products of two CBD samples, from `eᵀy`. This is a sum of `k` negacyclic polynomial
  products, and each contributes `n` scalar products to coefficient `i`.
* `k·n` scalar products of a CBD sample with a sample of `−(e₁ + ε_u)`, from `−sᵀe₁ − sᵀε_u`. The
  second factor carries the minus sign.
* One term `e₂ + ε_v`.

The model omits the signs that negacyclic reduction gives to the scalar products, because the CBD
factor of each product is symmetric.

Each term is a distribution on `Z_q`, stored as a sparse list of `(residue, count)` pairs. Two
operations combine independent samples. `mulDist` gives the distribution of a product of two samples
by multiplying residues. A sum of samples has the additive convolution of their distributions. The
count of `N_i = r` is therefore the coefficient of `X^r` in the product, modulo `X^q − 1`, of the
generating polynomials of the terms. This count is computed by packing a distribution into one
natural number, `P = Σ_r c_r · B^r` with `B = 2^w` for a digit width `w`. Multiplication of packed
numbers modulo `B^q − 1` represents additive convolution on `Z_q`.

The packed result has the convolution counts as its digits when their total is below `B − 1` (see
`cycMul`). `rangeMass` returns the sum of a range of digits modulo `B − 1`, which is the ordinary
digit sum only when that sum is below `B − 1`.

The parameter-set certificates (`FailureCertificate/MLKEM*.lean`) check three facts about the
computed packed value `P` by `decide +kernel`. The total mass `D` is below `B − 1`,
`P % (B − 1) = D`, and the failing mass computed by `rangeMass` is at most `D`. The first is the
no-carry condition. Every term has mass at least `1`, so every partial product that `P` depends on
has mass at most `D`, and the exponents `k·n` are below `2^64`. Every `cycMul` and `cycPow` step is
then exact, and the digits of `P` are the convolution counts of the model. Every range of digits
sums to at most `D`, so `rangeMass` returns it exactly. This induction is not formalized in Lean.
The other two facts are consistency checks that follow from the first.

The packed definitions are checked against naive list convolution on toy sizes in this file.
The full-size packed counts are computed by kernel evaluation, not proved equal to the naive
convolution.

Compression and decompression are the ℕ functions `compressNat` and `decompressNat`, written to
agree with `MLKEM.Concrete.compress` and `decompress` on `ℕ`-valued inputs. That agreement is
checked by hand, not proved in Lean.
-/

public section

namespace MLKEM
namespace Correctness
namespace CoefficientModel

open MLKEM.Concrete

/-! ## Sparse distributions on `Z_q` -/

/-- A sparse distribution on residues: a list of `(residue, count)` pairs. The list may repeat a
residue; the count of a residue is the sum over its entries. -/
abbrev SparseDist := List (Nat × Nat)

/-- The total count (mass) of a sparse distribution. -/
@[expose] def SparseDist.mass (A : SparseDist) : Nat :=
  A.foldl (fun s p => s + p.2) 0

/-- The centred binomial distribution CBD_η, for `η ≤ q`: the value `v ∈ [-η, η]` has count
`C(2η, η + v)`, stored at residue `v mod q`. The condition `η ≤ q` keeps the natural-number
subtraction in `j + q - η` from truncating, where `j = η + v`. The approved parameter sets satisfy
it, with `η ≤ 3` and `q = 3329`. -/
@[expose] def cbdDist (q η : Nat) : SparseDist :=
  (List.range (2 * η + 1)).map fun j => ((j + q - η) % q, Nat.choose (2 * η) j)

/-- Negation on residues: `r ↦ -r mod q`, counts unchanged. -/
@[expose] def negDist (q : Nat) (A : SparseDist) : SparseDist :=
  A.map fun p => ((q - p.1) % q, p.2)

/-- Distribution of a sum of independent `Z_q` terms: convolution under addition. -/
@[expose] def addDist (q : Nat) (A B : SparseDist) : SparseDist :=
  A.flatMap fun a => B.map fun b => ((a.1 + b.1) % q, a.2 * b.2)

/-- Distribution of a product of independent `Z_q` terms: convolution under multiplication. -/
@[expose] def mulDist (q : Nat) (A B : SparseDist) : SparseDist :=
  A.flatMap fun a => B.map fun b => ((a.1 * b.1) % q, a.2 * b.2)

/-! ## Compression error -/

/-- Natural-number compression `compress_d(x) = ⌊(x · 2^d + ⌊q/2⌋) / q⌋ mod 2^d` for `x < q`,
the formula of `Concrete.compress` written in `ℕ`. -/
@[expose] def compressNat (d x : Nat) : Nat := ((x * 2 ^ d + modulus / 2) / modulus) % 2 ^ d

/-- Natural-number decompression `decompress_d(y) = ⌊(y · q + 2^(d-1)) / 2^d⌋`, the formula of
`Concrete.decompress` written in `ℕ`. -/
@[expose] def decompressNat (d y : Nat) : Nat := (y * modulus + 2 ^ (d - 1)) / 2 ^ d

/-- The rounding error residue of one coefficient, `Decompress_d(Compress_d(x)) - x` in `ZMod q`,
read as a natural number in `[0, q)`, for `x < q`. -/
@[expose] def roundingResidue (d x : Nat) : Nat :=
  (decompressNat d (compressNat d x) + (modulus - x)) % modulus

/-- Bit width of one digit in the error histogram. Every count is at most `q < 2^13`. -/
@[expose] def histWidth : Nat := 13

/-- The distribution of the rounding error `Decompress_d(Compress_d(x)) - x` for `x` uniform
on `Z_q`, as a sparse distribution. The histogram is first packed into one natural number, with
digit width `histWidth`, and then unpacked to nonzero digits. -/
@[expose] def errorDist (d : Nat) : SparseDist :=
  let H := (List.range modulus).foldl
    (fun acc x => acc + Nat.shiftLeft 1 (histWidth * roundingResidue d x)) 0
  (List.range modulus).filterMap fun r =>
    let c := Nat.shiftRight H (histWidth * r) % Nat.shiftLeft 1 histWidth
    if c = 0 then none else some (r, c)

/-! ## Packing, cyclic convolution and powers -/

/-- Packs a sparse distribution into one natural number with digit width `w`:
`Σ c · 2^{w·r}`. -/
@[expose] def packSparse (w : Nat) (A : SparseDist) : Nat :=
  A.foldl (fun acc p => acc + p.2 * Nat.shiftLeft 1 (w * p.1)) 0

/-- Packs a list of counts, digit `i` at position `i`. Used in the toy-size checks. -/
@[expose] def packList (w : Nat) (l : List Nat) : Nat :=
  l.foldr (fun c acc => c + Nat.shiftLeft acc w) 0

/-- Cyclic convolution of two packed distributions on `Z_q`: multiplication modulo `B^q − 1`, where
`B = 2^w`. The result is the packed convolution, with the convolution counts as its digits, when
every count is below `B` and the counts are not all `B − 1`. If all `q` counts are `B − 1`, their
packing is `B^q − 1`, which reduces to `0`. For `q > 0`, it is sufficient that the total mass of the
convolution, which is the product of the two input masses, is below `B − 1`. -/
@[expose] def cycMul (w q x y : Nat) : Nat :=
  (x * y) % (Nat.shiftLeft 1 (w * q) - 1)

/-- Fuel-bounded binary exponentiation for `cycMul`. The recursion reads one bit of the exponent per
unit of fuel, so the exponent must be below `2^fuel`. -/
@[expose] def cycPowAux (w q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, a, e =>
      if e = 0 then 1
      else
        let h := cycPowAux w q fuel (cycMul w q a a) (e / 2)
        if e % 2 = 1 then cycMul w q a h else h

/-- `a^e` under `cycMul`, that is the `e`-fold cyclic convolution power, for `e < 2^64`. The fuel is
`64`, so the recursion reads only the low 64 bits of `e` and ignores any higher bits. -/
@[expose] def cycPow (w q a e : Nat) : Nat :=
  cycPowAux w q 64 a e

/-- The digit `r` of a packed distribution: `(P >> (w·r)) mod 2^w`. -/
@[expose] def digitAt (w r P : Nat) : Nat :=
  Nat.shiftRight P (w * r) % Nat.shiftLeft 1 w

/-- Naive digit list: the first `q` digits of a packed distribution. Used only by the toy-size
checks; the certificate never builds this list. -/
@[expose] def digitList (w q P : Nat) : List Nat :=
  (List.range q).map fun r => digitAt w r P

/-- The sum of the digits of `P` at positions `[lo, lo + len)`, modulo `B − 1`, where `B = 2^w` is
the digit base. The digit range is read as one number and reduced modulo `B − 1`, where `B ≡ 1`. The
result equals the ordinary digit sum only when that sum is below `B − 1`. This definition does not
check that condition. -/
@[expose] def rangeMass (w lo len P : Nat) : Nat :=
  (Nat.shiftRight P (w * lo) % Nat.shiftLeft 1 (w * len)) % (Nat.shiftLeft 1 w - 1)

example : (List.range 37).all (fun lo => (List.range 38).all fun len =>
    rangeMass 12 lo len (packList 12 (List.range 37))
      == (((digitList 12 37 (packList 12 (List.range 37))).drop lo).take len).sum) = true := by
  decide +kernel

/-- Naive cyclic convolution of two count lists of length `q`. Reference for the toy checks. -/
@[expose] def naiveCyc (q : Nat) (a b : List Nat) : List Nat :=
  (List.range q).map fun r =>
    ((List.range q).map fun i => a.getD i 0 * b.getD ((r + q - i) % q) 0).sum

/-! ## Toy-size checks

The packed operations agree with naive convolution on small inputs. These are `decide +kernel`
checks at `q = 5`; they are checks of the model, not a proof for `q = 3329`. -/

example : digitList 8 5 (cycMul 8 5 (packList 8 [1, 2, 0, 3, 1]) (packList 8 [0, 1, 1, 0, 2]))
    = naiveCyc 5 [1, 2, 0, 3, 1] [0, 1, 1, 0, 2] := by
  decide +kernel

example : digitList 8 5 (cycPow 8 5 (packList 8 [1, 1, 0, 0, 0]) 3)
    = naiveCyc 5 (naiveCyc 5 [1, 1, 0, 0, 0] [1, 1, 0, 0, 0]) [1, 1, 0, 0, 0] := by
  decide +kernel

example : digitList 8 5 (packSparse 8 (mulDist 5 [(1, 2), (3, 1)] [(2, 3), (4, 1)]))
    = [0, 3, 7, 0, 2] := by
  decide +kernel

end CoefficientModel
end Correctness
end MLKEM
