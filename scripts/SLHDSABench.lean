/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module
import HashSigWide
import HashSig.SLHDSA.Concrete.Codec

/-!
# SLH-DSA and SHAKE256 timings

`lake exe slhdsa_bench SET...` times key generation, signing and verification at the named
approved parameter sets, and `lake exe slhdsa_bench` at the three fast SHAKE sets. Both first time
SHAKE256. Times are elapsed means over at least one second and one run. Add `--compare`
before the set names to compare the oracle interpreter, direct execution on bytes and the
approved algorithms on identical inputs. Use `--parallel` to compare the serial and parallel
approved implementations and check that their first keys and signatures agree.
Use `--wide` for four-way WOTS leaves and `--wide-parallel` for both optimizations.
The names are those of `openssl speed`.

```
openssl speed SLH-DSA-SHAKE-128f
```
-/

open SLHDSA SLHDSA.Concrete VCVio.Algorithms.Keccak

/-- Runs `run` on the inputs `0, 1, …` for a second, and at least once. Returns the first result
for a reproducible input to the next stage, and the mean elapsed nanoseconds per run. -/
@[noinline] def meanTime {α : Type} (run : ℕ → IO α) : IO (α × ℕ) := do
  let start ← IO.monoNanosNow
  let result ← run 0
  let mut stop ← IO.monoNanosNow
  let mut i := 1
  while stop - start < 1000000000 do
    discard (run i)
    stop ← IO.monoNanosNow
    i := i + 1
  return (result, (stop - start) / i)

/-- `ns` nanoseconds in milliseconds, to the microsecond. -/
def milliseconds (ns : ℕ) : String :=
  let us := toString (ns / 1000 % 1000)
  s!"{ns / 1000000}.{"".pushn '0' (3 - us.length)}{us} ms"

/-- Times SHAKE256 with 32 bytes of output, on 1000 inputs of `size` bytes per run. -/
def timeShake256 (size : ℕ) : IO Unit := do
  let (_, ns) ← meanTime fun i => do
    let mut input := ByteArray.mk (Array.replicate size i.toUInt8)
    for _ in [0:1000] do
      let output := shake256 input 32
      input := input.set! 0 output[0]!
    return input
  IO.println s!"SHAKE256, {size} bytes to 32: {ns / 1000} ns"

/-- Explicit interpretation keeps the oracle program in this baseline even with the
compiler substitutions for `keygenInternal`, `signInternal` and `verifyInternal` in scope. -/
def interpreted (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y] :
    GeneralScheme.InternalAlgorithms vp prims where
  keygen seed prf pk := simulateQ (PublicHash.impl prims)
    (GeneralScheme.keygenInternalM vp prims.core seed prf pk)
  sign msg sk rnd := simulateQ (PublicHash.impl prims)
    (GeneralScheme.signInternalM vp prims.core msg sk rnd)
  verify msg sig pk := simulateQ (PublicHash.impl prims)
    (GeneralScheme.verifyInternalM vp prims.core msg sig pk)

example (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y] :
    interpreted vp prims = GeneralScheme.internalAlgorithms vp prims := rfl

/-- Return the first key pair and signature in wire format for out-of-timer comparisons. -/
def timeScheme (set : FipsParameterSet) (label : String)
    (algorithms : GeneralScheme.InternalAlgorithms set.validatedParams (approvedPrimitives set)) :
    IO (List Byte × List Byte × List Byte) := do
  let codec := approvedWireCodec set
  let bytes (i : ℕ) : Bytes set.params.n := Vector.ofFn fun j => (i + j).toUInt8
  let ((pk, sk), keygen) ← meanTime fun i =>
    return algorithms.keygen (codec.skSeed.equiv.symm (bytes i))
      (codec.skPrf.equiv.symm (bytes (i + 1))) (codec.pkSeed.equiv.symm (bytes (i + 2)))
  let message (i : ℕ) := List.replicate 32 i.toUInt8
  let ((signed, signature), sign) ← meanTime fun i =>
    return (message i,
      algorithms.sign (message i) sk (approvedRandomizerOfPkSeed set sk.pkSeed))
  let (accepted, verify) ← meanTime fun _ => do
    return algorithms.verify signed signature pk
  unless accepted do throw (IO.userError s!"{set.name}: the signature does not verify")
  IO.println s!"{set.name} {label}: keygen {milliseconds keygen}, sign {milliseconds sign}, \
    verify {milliseconds verify}"
  return (encodeApprovedPublicKey set pk, encodeApprovedSecretKey set sk,
    encodeApprovedSignature set signature)

public def main (args : List String) : IO Unit := do
  let comparePaths := args.head? == some "--compare"
  let both := args.head? == some "--wide-parallel"
  let parallel := args.head? == some "--parallel" || both
  let wide := args.head? == some "--wide" || both
  let args := if comparePaths || parallel || wide then args.drop 1 else args
  let names := if args.isEmpty then
    ["SLH-DSA-SHAKE-128f", "SLH-DSA-SHAKE-192f", "SLH-DSA-SHAKE-256f"] else args
  let sets ← names.mapM fun name =>
    match FipsParameterSet.all.find? (·.name = name) with
    | some set => pure set
    | none => throw (IO.userError s!"unknown parameter set {name}")
  timeShake256 64
  timeShake256 1024
  for set in sets do
    let reference ← timeScheme set "approved" (approvedAlgorithms set)
    if parallel || wide then
      let label := if both then "wide-parallel" else if wide then "wide" else "parallel"
      let alg := if wide then wideAlgorithms parallel set else parallelAlgorithms set
      let result ← timeScheme set label alg
      unless reference == result do
        throw (IO.userError s!"{set.name} approved and {label} keys or signatures disagree")
    if comparePaths then
      let direct ← timeScheme set "bytes" (GeneralScheme.internalAlgorithms _ _)
      let oracle ← timeScheme set "simulateQ" (interpreted _ _)
      unless reference == direct && direct == oracle do
        throw (IO.userError s!"{set.name} implementations disagree on keys or signature")
