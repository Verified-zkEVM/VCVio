/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module
import HashSig.SLHDSA.Concrete.Approved
import HashSig.SLHDSA.Concrete.Codec

/-!
# SLH-DSA and SHAKE256 timings

Run `lake exe slhdsa_bench` to time SHAKE256 and the internal key generation,
signing and verification algorithms for the three fast SHAKE sets. To select
parameter sets, pass their names on the command line.

```
lake exe slhdsa_bench SLH-DSA-SHAKE-128f
openssl speed SLH-DSA-SHAKE-128f
```

The Lean benchmark runs each operation at least once and repeats it until at
least one second has elapsed. It reports the shortest time. Each SHAKE256 run
hashes 1,000 inputs, and the reported time is the average per input in that run.
-/

open SLHDSA SLHDSA.Concrete VCVio.Algorithms.Keccak

/-- Runs `run` on the inputs `0, 1, …` for a second, and at least once. Returns the last result
and the least time of a run, in nanoseconds. -/
@[noinline] def leastTime {α : Type} (run : ℕ → IO α) : IO (α × ℕ) := do
  let start ← IO.monoNanosNow
  let mut result ← run 0
  let mut stop ← IO.monoNanosNow
  let mut least := stop - start
  let mut i := 1
  while stop - start < 1000000000 do
    let before ← IO.monoNanosNow
    result ← run i
    stop ← IO.monoNanosNow
    least := min least (stop - before)
    i := i + 1
  return (result, least)

/-- `ns` nanoseconds in milliseconds, to the microsecond. -/
def milliseconds (ns : ℕ) : String :=
  let us := toString (ns / 1000 % 1000)
  s!"{ns / 1000000}.{"".pushn '0' (3 - us.length)}{us} ms"

/-- Times SHAKE256 with 32 bytes of output, on 1000 inputs of `size` bytes per run. -/
def timeShake256 (size : ℕ) : IO Unit := do
  let (_, ns) ← leastTime fun i => do
    let mut input := ByteArray.mk (Array.replicate size i.toUInt8)
    for _ in [0:1000] do
      let output := shake256 input 32
      input := input.set! 0 output[0]!
    return input
  IO.println s!"SHAKE256, {size} bytes to 32: {ns / 1000} ns"

/-- Vary the seeds for key generation, sign 32-byte messages with the last key pair
and verify the last signature. -/
def timeScheme (set : FipsParameterSet) : IO Unit := do
  let codec := approvedWireCodec set
  let algorithms := approvedAlgorithms set
  let bytes (i : ℕ) : Bytes set.params.n := Vector.ofFn fun j => (i + j).toUInt8
  let ((pk, sk), keygen) ← leastTime fun i =>
    return algorithms.keygen (codec.skSeed.equiv.symm (bytes i))
      (codec.skPrf.equiv.symm (bytes (i + 1))) (codec.pkSeed.equiv.symm (bytes (i + 2)))
  let message (i : ℕ) := List.replicate 32 i.toUInt8
  let ((signed, signature), sign) ← leastTime fun i =>
    return (message i,
      algorithms.sign (message i) sk (approvedRandomizerOfPkSeed set sk.pkSeed))
  let (accepted, verify) ← leastTime fun _ => do
    return algorithms.verify signed signature pk
  unless accepted do throw (IO.userError s!"{set.name}: the signature does not verify")
  IO.println s!"{set.name}: keygen {milliseconds keygen}, sign {milliseconds sign}, \
    verify {milliseconds verify}"

/-- Benchmark SHAKE256 and the selected SLH-DSA parameter sets. -/
public def main (args : List String) : IO Unit := do
  let names := if args.isEmpty then
    ["SLH-DSA-SHAKE-128f", "SLH-DSA-SHAKE-192f", "SLH-DSA-SHAKE-256f"] else args
  let sets ← names.mapM fun name =>
    match FipsParameterSet.all.find? (·.name = name) with
    | some set => pure set
    | none => throw (IO.userError s!"unknown parameter set {name}")
  timeShake256 64
  timeShake256 1024
  sets.forM timeScheme
