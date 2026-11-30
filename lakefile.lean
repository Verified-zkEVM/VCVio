import Lake
open Lake DSL

package VCVio where
  description := "Machine-checked cryptographic proofs in Lean, built on Mathlib: oracle \
computations, probability semantics, program logic, and lattice- and hash-based schemes."
  license := "Apache-2.0"
  -- Settings applied to both builds and interactive editing
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`pp.proofs.withType, false⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    -- Mathlib's standard linter set (it already includes `linter.style.whitespace`).
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    -- Flag `public`/`private` modifiers that repeat the enclosing section's visibility.
    ⟨`weak.linter.redundantVisibility, true⟩,
    -- Use Mathlib's 1500-line limit downstream too; split files before exceeding it.
    ⟨`weak.linter.style.longFile, .ofNat 1500⟩,
    -- Acknowledge the experimental core VC generator used by the program logic.
    ⟨`experimental.vcgen, true⟩,
    -- Disable the unicode allowlist linter: VCVio docstrings legitimately use
    -- FIPS-204 math notation (combining tilde `c̃`) and cited author names with
    -- diacritics (e.g. `Cătălin Hriţcu`).
    ⟨`weak.linter.unicodeLinter, false⟩,
    -- Disable core's `constructorNameAsVariable` linter. It puts the type of every named binder,
    -- hypotheses included, in weak head normal form at default transparency, so a hypothesis such
    -- as `hmem : x ∈ support (simulateQ impl game)` makes it unfold the whole game. In the SLH-DSA
    -- proofs that is most of the elaboration time of the slowest modules.
    ⟨`weak.linter.constructorNameAsVariable, false⟩
  ]

/-- Whether `uv`, which runs the repository's Python checks, is on `PATH`. -/
def uvAvailable : IO Bool := do
  try
    let out ← IO.Process.output { cmd := "uv", args := #["--version"] }
    return out.exitCode == 0
  catch _ =>
    return false

/-- The message printed when `uv` is missing. -/
def uvMissingMessage : String :=
  "uv is required to run the repository's Python checks. Install it from " ++
  "https://docs.astral.sh/uv/getting-started/installation/ and see the Python tooling " ++
  "section of CONTRIBUTING.md."

/-- Run Mathlib's source-style checks and Batteries' environment linters, with an exact
exception baseline. The Python coordinator invokes the upstream executables through Lake;
each library is imported in a separate process and no native FFI executable is linked. -/
@[lint_driver]
script lint (args) do
  unless ← uvAvailable do
    IO.eprintln s!"lake lint: {uvMissingMessage}"
    return 1
  let root ← getRootPackage
  let libraries := root.defaultTargets.filterMap fun library =>
    (root.findLeanLib? library).map fun _ => library.toString
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["env", "uv", "run", "--no-project", "--python", "3.12", "python",
      "scripts/lint.py", "--libraries",
      String.intercalate "," libraries.toList] ++ args.toArray
  }
  child.wait

/-
The sub-projects under `Interop/` require outside tools (hax and Aeneas in `Interop/Aeneas`), and
every dependent of this package would resolve any `require` written here. Each sub-project is built
by its own package, `Interop/<Sub>/lakefile.toml`, which requires this one by path.
-/

/-
List PolyFun and QuantumFoundations before the root Mathlib pin. Lake resolves
dependencies in reverse declaration order, so this keeps the direct Mathlib
requirement authoritative over their inherited pins and makes
`lake update --keep-toolchain` idempotent.
-/
require PolyFun from git
  "https://github.com/Verified-zkEVM/PolyFun" @
  "7f64d8b21a0e52d5f84b1a9477e9e65e44edf429"

/-
The Mathlib-only quantum foundation (matrix maps, instruments, registers,
observation, pure states and oracle unitaries), shared with CatCrypt-core.
-/
require QuantumFoundations from git
  "https://github.com/lean-crypto-foundations/QuantumFoundations" @
  "5ecbeec205ce3e9e4a5b7cb900c181884856ba19"

require "leanprover-community" / "mathlib" @ git "v4.36.0"

/-- Main library. -/
@[default_target] lean_lib VCVio

/-- Native FFI surface: `@[extern]` bindings (SHA-3/SHAKE, ML-KEM, ML-DSA,
Falcon) and every module whose transitive imports reach them. Isolated here so
`VCVio`/`LatticeCrypto` stay link-safe when the `third_party/` native backends
are not checked out. May import `VCVio`/`LatticeCrypto`/`ToMathlib`; nothing in
those libraries may import `Extern`. -/
@[default_target] lean_lib Extern

/-- Lattice-based cryptography: ring arithmetic, hardness assumptions, and scheme definitions. -/
@[default_target] lean_lib LatticeCrypto

/-- Hash-based signatures: SLH-DSA (SPHINCS+, FIPS 205) proof-level specs and security.
Peer of `LatticeCrypto`; may depend on `VCVio`/`ToMathlib` (and Mathlib), but nothing in
`VCVio`/`ToMathlib`/`Extern`/`Interop` may import it. -/
@[default_target] lean_lib HashSig

/-- Example constructions of cryptographic primitives, with the proof widgets they display
(`Examples/Widgets/`). -/
@[default_target] lean_lib Examples
/-- Separate section of the project for things that should be ported. -/
@[default_target] lean_lib ToMathlib

/-
The four `extern_lib` targets below compile C sources that live in git
submodules under `third_party/`. Fresh clones do not have those submodules
checked out, and Lake never checks them out for dependencies, yet it links
every `extern_lib` of every transitive dependency into any `lean_exe` it
builds. Each `extern_lib` therefore probes for a source file of its backend
first and falls back to an empty stub archive when the submodule is absent;
linking still succeeds as long as the executable does not reference the
native FFI symbols. Run `git submodule update --init --recursive` to enable
the real backends.
-/

/-- `true` if `marker` — a file that one of the native-backend `.o` targets
reads from a `third_party/` submodule — exists in this checkout. -/
private def nativeSrcPresent (pkg : NPackage __name__)
    (marker : System.FilePath) : FetchM Bool := do
  (pkg.dir / marker).pathExists

/-- Build an empty stub archive for `libName`, logging that the native backend
from `submodule` is disabled. A missing submodule is the expected state when
VCVio is built as a dependency (`logInfo`) but usually an oversight when
building in-repo (`logWarning`). -/
private def buildNativeStub (pkg : NPackage __name__)
    (libName submodule : String) : FetchM (Job System.FilePath) := do
  let msg := s!"{libName}: native backend disabled because '{submodule}' is \
not checked out; building an empty stub archive instead. Executables still \
link unless they reference VCVio's native FFI symbols. To enable the \
backend, run `git submodule update --init --recursive` in '{pkg.dir}' and \
rebuild."
  if pkg.isRoot then logWarning msg else logInfo msg
  buildStaticLib (pkg.staticLibDir / nameToStaticLib libName) #[]

/-- `third_party/mlkem-native` marker for `leanhashing`: the FIPS 202 header
included by `csrc/hashing/lean_hashing_ffi.c`. -/
private def mlkemFips202Header : System.FilePath :=
  "third_party" / "mlkem-native" / "mlkem" / "src" / "fips202" / "fips202.h"

/-- `third_party/mlkem-native` marker for `leanmlkem`: the amalgamated source
compiled by the `mlkem_native*.o` targets. -/
private def mlkemNativeSrc : System.FilePath :=
  "third_party" / "mlkem-native" / "mlkem" / "mlkem_native.c"

/-- `third_party/mldsa-native` marker for `leanmldsa`: the amalgamated source
compiled by the `mldsa_native*.o` targets. -/
private def mldsaNativeSrc : System.FilePath :=
  "third_party" / "mldsa-native" / "mldsa" / "mldsa_native.c"

/-- `third_party/c-fn-dsa` marker for `leanfalcon`: the API header included by
`csrc/falcon/lean_falcon_ffi.c`. -/
private def fndsaHeader : System.FilePath :=
  "third_party" / "c-fn-dsa" / "fndsa.h"

-- Compile the shared FIPS 202 (SHA-3/SHAKE) FFI wrapper.
-- Uses mlkem-native's FIPS 202 headers for the underlying implementation.
target hashing_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "hashing_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "hashing" / "lean_hashing_ffi.c"
  let mlkemDir := pkg.dir / "third_party" / "mlkem-native" / "mlkem"
  let weakArgs := #[
    "-I", (← getLeanIncludeDir).toString,
    "-I", mlkemDir.toString,
    "-I", (mlkemDir / "src").toString,
    "-std=c99", "-O2"]
  buildO oFile srcJob weakArgs #["-fPIC"] "cc" getLeanTrace

extern_lib leanhashing pkg := do
  if ← nativeSrcPresent pkg mlkemFips202Header then
    let hashO ← hashing_ffi.o.fetch
    let name := nameToStaticLib "leanhashing"
    buildStaticLib (pkg.staticLibDir / name) #[hashO]
  else
    buildNativeStub pkg "leanhashing" "third_party/mlkem-native"

-- Compile mlkem-native core and Lean FFI wrappers.
-- Supports multiple parameter sets (512, 768, 1024) via separate TUs.
private def mlkemCFlagsForSet (pkg : NPackage __name__) (paramSet : Nat) :
    FetchM (Array String × Array String) := do
  let mlkemDir := pkg.dir / "third_party" / "mlkem-native" / "mlkem"
  let weakArgs := #[
    "-I", (← getLeanIncludeDir).toString,
    "-I", mlkemDir.toString,
    "-I", (mlkemDir / "src").toString,
    "-DMLK_CONFIG_NO_RANDOMIZED_API",
    s!"-DMLK_CONFIG_PARAMETER_SET={paramSet}",
    "-std=c99", "-O2"]
  return (weakArgs, #["-fPIC"])

target mlkem_native.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mlkem_native.o"
  let mlkemDir := pkg.dir / "third_party" / "mlkem-native" / "mlkem"
  let srcJob ← inputTextFile <| mlkemDir / "mlkem_native.c"
  let (weakArgs, traceArgs) ← mlkemCFlagsForSet pkg 768
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mlkem_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mlkem_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "mlkem" / "lean_mlkem_ffi.c"
  let (weakArgs, traceArgs) ← mlkemCFlagsForSet pkg 768
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mlkem_native_512.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mlkem_native_512.o"
  let mlkemDir := pkg.dir / "third_party" / "mlkem-native" / "mlkem"
  let srcJob ← inputTextFile <| mlkemDir / "mlkem_native.c"
  let (weakArgs, traceArgs) ← mlkemCFlagsForSet pkg 512
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mlkem512_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mlkem512_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "mlkem" / "lean_mlkem512_ffi.c"
  let (weakArgs, traceArgs) ← mlkemCFlagsForSet pkg 512
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mlkem_native_1024.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mlkem_native_1024.o"
  let mlkemDir := pkg.dir / "third_party" / "mlkem-native" / "mlkem"
  let srcJob ← inputTextFile <| mlkemDir / "mlkem_native.c"
  let (weakArgs, traceArgs) ← mlkemCFlagsForSet pkg 1024
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mlkem1024_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mlkem1024_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "mlkem" / "lean_mlkem1024_ffi.c"
  let (weakArgs, traceArgs) ← mlkemCFlagsForSet pkg 1024
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

extern_lib leanmlkem pkg := do
  if ← nativeSrcPresent pkg mlkemNativeSrc then
    let nativeO ← mlkem_native.o.fetch
    let ffiO ← mlkem_ffi.o.fetch
    let native512 ← mlkem_native_512.o.fetch
    let ffi512 ← mlkem512_ffi.o.fetch
    let native1024 ← mlkem_native_1024.o.fetch
    let ffi1024 ← mlkem1024_ffi.o.fetch
    let name := nameToStaticLib "leanmlkem"
    buildStaticLib (pkg.staticLibDir / name)
      #[nativeO, ffiO, native512, ffi512, native1024, ffi1024]
  else
    buildNativeStub pkg "leanmlkem" "third_party/mlkem-native"

-- Compile mldsa-native core and Lean FFI wrappers.
-- Supports multiple parameter sets (44, 65, 87) via separate TUs.
private def mldsaCFlagsForSet (pkg : NPackage __name__) (paramSet : Nat) :
    FetchM (Array String × Array String) := do
  let mldsaDir := pkg.dir / "third_party" / "mldsa-native" / "mldsa"
  let weakArgs := #[
    "-I", (← getLeanIncludeDir).toString,
    "-I", mldsaDir.toString,
    "-I", (mldsaDir / "src").toString,
    s!"-DMLD_CONFIG_PARAMETER_SET={paramSet}",
    -- Exclude the randomized signing API (mirrors mlkem's `MLK_CONFIG_NO_RANDOMIZED_API`):
    -- it pulls in an undefined `randombytes` symbol that fails to link on Linux, and the
    -- FFI tests only exercise the internal deterministic API.
    "-DMLD_CONFIG_NO_RANDOMIZED_API",
    "-std=c99", "-O2"]
  return (weakArgs, #["-fPIC"])

target mldsa_native.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mldsa_native.o"
  let mldsaDir := pkg.dir / "third_party" / "mldsa-native" / "mldsa"
  let srcJob ← inputTextFile <| mldsaDir / "mldsa_native.c"
  let (weakArgs, traceArgs) ← mldsaCFlagsForSet pkg 65
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mldsa_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mldsa_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "mldsa" / "lean_mldsa_ffi.c"
  let (weakArgs, traceArgs) ← mldsaCFlagsForSet pkg 65
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mldsa_native_44.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mldsa_native_44.o"
  let mldsaDir := pkg.dir / "third_party" / "mldsa-native" / "mldsa"
  let srcJob ← inputTextFile <| mldsaDir / "mldsa_native.c"
  let (weakArgs, traceArgs) ← mldsaCFlagsForSet pkg 44
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mldsa44_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mldsa44_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "mldsa" / "lean_mldsa44_ffi.c"
  let (weakArgs, traceArgs) ← mldsaCFlagsForSet pkg 44
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mldsa_native_87.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mldsa_native_87.o"
  let mldsaDir := pkg.dir / "third_party" / "mldsa-native" / "mldsa"
  let srcJob ← inputTextFile <| mldsaDir / "mldsa_native.c"
  let (weakArgs, traceArgs) ← mldsaCFlagsForSet pkg 87
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target mldsa87_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "mldsa87_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "mldsa" / "lean_mldsa87_ffi.c"
  let (weakArgs, traceArgs) ← mldsaCFlagsForSet pkg 87
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

extern_lib leanmldsa pkg := do
  if ← nativeSrcPresent pkg mldsaNativeSrc then
    let nativeO ← mldsa_native.o.fetch
    let ffiO ← mldsa_ffi.o.fetch
    let native44 ← mldsa_native_44.o.fetch
    let ffi44 ← mldsa44_ffi.o.fetch
    let native87 ← mldsa_native_87.o.fetch
    let ffi87 ← mldsa87_ffi.o.fetch
    let name := nameToStaticLib "leanmldsa"
    buildStaticLib (pkg.staticLibDir / name)
      #[nativeO, ffiO, native44, ffi44, native87, ffi87]
  else
    buildNativeStub pkg "leanmldsa" "third_party/mldsa-native"

-- Compile c-fn-dsa (Falcon / FN-DSA) core and Lean FFI wrapper.
private def falconCFlags (pkg : NPackage __name__) :
    FetchM (Array String × Array String) := do
  let fndsaDir := pkg.dir / "third_party" / "c-fn-dsa"
  let weakArgs := #[
    "-I", (← getLeanIncludeDir).toString,
    "-I", fndsaDir.toString,
    -- `_GNU_SOURCE` is required on glibc: under `-std=c99` it otherwise hides
    -- `getentropy` / `O_CLOEXEC`, which `third_party/c-fn-dsa/sysrng.c` uses, so
    -- the Falcon RNG fails to compile on Linux (macOS exposes them regardless).
    "-D_GNU_SOURCE", "-std=c99", "-O2"]
  return (weakArgs, #["-fPIC"])

target fndsa.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "fndsa.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "falcon" / "fndsa.c"
  let (weakArgs, traceArgs) ← falconCFlags pkg
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target fndsa_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "fndsa_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "csrc" / "falcon" / "lean_falcon_ffi.c"
  let (weakArgs, traceArgs) ← falconCFlags pkg
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

extern_lib leanfalcon pkg := do
  if ← nativeSrcPresent pkg fndsaHeader then
    let nativeO ← fndsa.o.fetch
    let ffiO ← fndsa_ffi.o.fetch
    let name := nameToStaticLib "leanfalcon"
    buildStaticLib (pkg.staticLibDir / name) #[nativeO, ffiO]
  else
    buildNativeStub pkg "leanfalcon" "third_party/c-fn-dsa"

/-- Test support modules (helpers, vectors). -/
lean_lib VCVioTest

/-- Lattice crypto test support modules (helpers, ACVP vectors). -/
lean_lib LatticeCryptoTest

/-- SLH-DSA known-answer test executables (differential tests vs external reference signers).
Test-only and deliberately kept out of the `HashSig` library aggregate: each KAT module carries a
root-level `main`, and a `submodules` glob builds them independently so the entry points never
collide. -/
lean_lib HashSigTest where
  globs := #[.submodules `HashSigTest]

/-- Pure hash regressions and the leanSeal known-answer tests, without native backends. -/
lean_exe algorithm_tests where
  srcDir := "scripts"
  root := `AlgorithmTests

/-- Ordered source, cost, reply-log and cache checks for the generic signing experiment. -/
lean_exe signing_view_tests where
  srcDir := "scripts"
  root := `SigningViewTests

/-- Executable oracle-cost substitution and vector-counter regressions. -/
lean_exe oracle_cost_tests where
  srcDir := "scripts"
  root := `OracleCostTests

/-- Smoke test: imports VCVio and prints OK. -/
lean_exe smoke_test where
  root := `VCVioTest.Smoke

/-- `lake test`: build the three test libraries, then run the smoke, oracle-cost, pure algorithm and
SLH-DSA test executables and independently check the regenerated exact bound table against its
artifact.
`lake test -- --ffi` additionally builds and runs the native-backed ML-KEM / ML-DSA /
Falcon executables, which compile the vendored C backends under `third_party/`; that path is what
the nightly FFI workflow runs and is never part of the per-PR CI. -/
@[test_driver]
script test (args) do
  unless ← uvAvailable do
    IO.eprintln s!"lake test: {uvMissingMessage}"
    return 1
  let ffi := args.contains "--ffi"
  let mut exes : Array String := #[
    "smoke_test",
    "oracle_cost_tests",
    "algorithm_tests",
    "signing_view_tests",
    "slhdsa_kat",
    "slhdsa_c13_kat",
    "slhdsa_data_codec_tests",
    "slhdsa_primitive_tests",
    "slhdsa_wots_tests",
    "slhdsa_wots_integration_tests",
    "slhdsa_xmss_tests",
    "slhdsa_xmss_program_tests",
    "slhdsa_fors_tests",
    "slhdsa_fors_secret_order_tests",
    "slhdsa_fors_provider_tests",
    "slhdsa_fors_node_tests",
    "slhdsa_fors_graph_tests",
    "slhdsa_hypertree_tests",
    "slhdsa_hypertree_program_tests",
    "slhdsa_external_tests",
    "slhdsa_target_ledger_tests",
    "slhdsa_encoded_ledger_tests",
    "slhdsa_trace_target_tests",
    "slhdsa_component_trace_tests",
    "slhdsa_canonical_game_tests",
    "slhdsa_wots_witness_tests",
    "slhdsa_fors_witness_tests",
    "slhdsa_xmss_witness_tests",
    "slhdsa_hypertree_witness_tests",
    "slhdsa_scheme_witness_tests",
    "slhdsa_hmsg_witness_tests",
    "slhdsa_suf_residual_tests",
    "slhdsa_scheme_game_tests",
    "slhdsa_composition_tests",
    "slhdsa_suf_bound_tests",
    "slhdsa_limited_profile_tests",
    "slhdsa_byte_model_tests",
    "slhdsa_wire_tests",
    "slhdsa_signing_view_tests",
    "slhdsa_shake128s_compiler_tests",
    "slhdsa_shake128s_game_tests",
    "slhdsa_shake128s_wire_bridge_tests"]
  if ffi then
    exes := exes ++ #["mlkem_test", "mldsa_test", "falcon_test"]
  -- One build for the test libraries and every executable, so Lake compiles and links them in
  -- parallel and checks the build graph once instead of once per `lake exe`.
  let buildArgs := #["build", "VCVioTest", "LatticeCryptoTest", "HashSigTest"] ++ exes ++
    #["slhdsa_bound_table"]
  IO.println s!"# lake {" ".intercalate buildArgs.toList}"
  let rc ← (← IO.Process.spawn { cmd := "lake", args := buildArgs }).wait
  if rc != 0 then
    IO.eprintln s!"lake test: `lake {" ".intercalate buildArgs.toList}` exited with code {rc}"
    return rc
  let root ← getRootPackage
  for exe in exes do
    let bin := (root.binDir / exe).addExtension System.FilePath.exeExtension
    IO.println s!"# {exe}"
    let rc ← (← IO.Process.spawn { cmd := bin.toString }).wait
    if rc != 0 then
      IO.eprintln s!"lake test: `{exe}` exited with code {rc}"
      return rc
  let generator := (root.binDir / "slhdsa_bound_table").addExtension System.FilePath.exeExtension
  let checkArgs := #["scripts/check-slh-dsa-bound-table.py",
    "docs/design/slh-dsa-security-bounds.csv", "--generator",
    generator.toString]
  let pythonArgs := #["run", "--no-project", "--python", "3.12", "python"] ++ checkArgs
  IO.println s!"# uv {" ".intercalate pythonArgs.toList}"
  let check ← IO.Process.spawn { cmd := "uv", args := pythonArgs }
  let rc ← check.wait
  if rc != 0 then
    IO.eprintln s!"lake test: independent SLH-DSA bound-table check exited with code {rc}"
    return rc
  let r0Args := #["scripts/check-slh-dsa-r0b.py"]
  let r0PythonArgs := #["run", "--no-project", "--python", "3.12", "python"] ++ r0Args
  IO.println s!"# uv {" ".intercalate r0PythonArgs.toList}"
  let r0Check ← IO.Process.spawn { cmd := "uv", args := r0PythonArgs }
  let r0Result ← r0Check.wait
  if r0Result != 0 then
    IO.eprintln s!"lake test: SLH-DSA frozen semantic contracts exited with code {r0Result}"
  return r0Result

/-- ML-KEM test executable (links against mlkem-native FFI). -/
lean_exe mlkem_test where
  root := `LatticeCryptoTest.MLKEM.Main

/-- ML-DSA test executable (links against mldsa-native FFI). -/
lean_exe mldsa_test where
  root := `LatticeCryptoTest.MLDSA.Main

/-- Falcon test executable (links against c-fn-dsa FFI). -/
lean_exe falcon_test where
  root := `LatticeCryptoTest.Falcon.Main

/-- SLH-DSA-SHA2-128-24 known-answer test: pure-Lean concrete verify vs the C reference vector. -/
lean_exe slhdsa_kat where
  root := `HashSigTest.SLHDSA.Sha2KAT

/-- C13 known-answer test: pure-Lean keccak256 concrete verify vs the reference signer vector. -/
lean_exe slhdsa_c13_kat where
  root := `HashSigTest.SLHDSA.C13KAT

/-- Exact parameter-width and structured key/signature wire-codec regression suite. -/
lean_exe slhdsa_data_codec_tests where
  root := `HashSigTest.SLHDSA.DataCodecTests

/-- SHA2/SHAKE vectors, address rejection, and all-profile primitive grammars. -/
lean_exe slhdsa_primitive_tests where
  root := `HashSigTest.SLHDSA.PrimitiveTests

/-- WOTS+ checksum/construction exercise across all approved SHA2/SHAKE profiles. -/
lean_exe slhdsa_wots_tests where
  root := `HashSigTest.SLHDSA.WotsConstructionTests

/-- Actual WOTS provider, ordered payload, cache, output and callback-count checks. -/
lean_exe slhdsa_wots_integration_tests where
  srcDir := "scripts"
  root := `SLHDSAWotsIntegrationTests

/-- Bounded XMSS construction, address-domain, and selected concrete-profile exercise. -/
lean_exe slhdsa_xmss_tests where
  root := `HashSigTest.SLHDSA.XmssConstructionTests

/-- Paper XMSS traversal, recovery, authentication and retained-effect checks. -/
lean_exe slhdsa_xmss_program_tests where
  srcDir := "scripts"
  root := `SLHDSAXmssProgramTests

/-- S07 FORS extraction, address-domain, tiny exhaustion, and selected concrete-profile exercise. -/
lean_exe slhdsa_fors_tests where
  root := `HashSigTest.SLHDSA.ForsConstructionTests

/-- FORS provider callbacks follow the selected-secret-first schedule. -/
lean_exe slhdsa_fors_secret_order_tests where
  root := `HashSigTest.SLHDSA.ForsSecretOrder

/-- Actual oracle-provider, ordered cost and retained cache checks for canonical FORS. -/
lean_exe slhdsa_fors_provider_tests where
  root := `HashSigTest.SLHDSA.Refactor.ForsObservation

/-- Paper FORS traversal, recovery, authentication and retained-effect checks. -/
lean_exe slhdsa_fors_node_tests where
  srcDir := "scripts"
  root := `SLHDSAForsNodeTests

/-- Canonical effectful FORS and its structural traversal retain full cached observations. -/
lean_exe slhdsa_fors_graph_tests where
  root := `HashSigTest.SLHDSA.Refactor.ForsGraph

/-- General-hypertree trajectories, checked addresses, and selected concrete construction. -/
lean_exe slhdsa_hypertree_tests where
  root := `HashSigTest.SLHDSA.HypertreeConformanceTests

/-- Effectful hypertree singleton policy, nonfinal recovery and retained-failure checks. -/
lean_exe slhdsa_hypertree_program_tests where
  srcDir := "scripts"
  root := `SLHDSAHypertreeProgramTests

/-- Algorithms 21--25 message boundary and all twelve ACVP pre-hash digest/OID canaries. -/
lean_exe slhdsa_external_tests where
  root := `HashSigTest.SLHDSA.External

/-- SLH-DSA over a single SHAKE256 oracle: SHAKE256 at the FIPS 205 §11.1 layouts of `F`,
`H_msg` and `PRF_msg` against the landed SHAKE functions, `PRF` as the tweakable hash at a `PRF`
address, layout-order negative controls, SHAKE256 prefix consistency, and the FIPS 205 SHAKE
internal algorithms against pinned NIST ACVP vectors at SLH-DSA-SHAKE-128f. -/
lean_exe slhdsa_byte_model_tests where
  root := `HashSigTest.SLHDSA.ByteModel

/-- Exact rational evaluations of the proved structured and averaged single-SHAKE bounds. -/
lean_exe slhdsa_bound_table where
  root := `HashSigTest.SLHDSA.BoundEval

/-- Strict parsing, pure-mode messages, and returned-pair freshness of the wire adapter. -/
lean_exe slhdsa_wire_tests where
  root := `HashSigTest.SLHDSA.Wire

/-- Patterned canonical signature, key and framing checks through the internal signing view. -/
lean_exe slhdsa_signing_view_tests where
  root := `HashSigTest.SLHDSA.Refactor.SigningViewEncoding

/-- Finite-index compiler controls through the explicit owner and sequence client. -/
lean_exe slhdsa_shake128s_compiler_tests where
  root := `HashSigTest.SLHDSA.SHAKE128s.Compiler

/-- Actual source-counted game controls, with separate full-call and cache-miss counters. -/
lean_exe slhdsa_shake128s_game_tests where
  root := `HashSigTest.SLHDSA.SHAKE128s.Game

/-- Fixed-context wire query translation through the actual SHAKE-128s adversary adapter. -/
lean_exe slhdsa_shake128s_wire_bridge_tests where
  srcDir := "scripts"
  root := `SLHDSAWireBridgeTests

/-- Sizes, distinctness, cross-role disjointness, and pinned membership of the reachable security
target ledgers, on small validated profiles. -/
lean_exe slhdsa_target_ledger_tests where
  root := `HashSigTest.SLHDSA.ReachableTargets

/-- Encoded distinctness of those ledgers under both approved address encoders, together with the
encoder field boundaries and the out-of-domain aliasing that makes the obligation real. -/
lean_exe slhdsa_encoded_ledger_tests where
  root := `HashSigTest.SLHDSA.EncodedTargets

/-- WOTS+ trace provenance: the union ledger's size and distinctness, and every public-hash query
logged by the WOTS+ programs under both approved primitive bundles lands in the encoded ledger. -/
lean_exe slhdsa_trace_target_tests where
  root := `HashSigTest.SLHDSA.TraceTargets

/-- FORS, XMSS, hypertree, and internal scheme trace provenance: every `thash` query those programs
log under both approved primitive bundles lands in the encoded ledger, and the FORS, XMSS, and
hypertree programs and key generation hit exactly the tweak set the FIPS 205 algorithm visits. -/
lean_exe slhdsa_component_trace_tests where
  root := `HashSigTest.SLHDSA.ComponentTraces

/-- Canonical component games: the target caps of every instantiated game on a small profile and
the FIPS sets, and the `H_msg` ITSR index map and keyed hash. -/
lean_exe slhdsa_canonical_game_tests where
  root := `HashSigTest.SLHDSA.CanonicalGames

/-- WOTS+ forgery-to-witness extraction: over a toy bundle whose `Thash` collapses its input, the
extractor returns the chain `F`-collision, the chain `F`-preimage, and the `T_len` second preimage,
each satisfying its equation by evaluation, plus the empty and malformed-input canaries. -/
lean_exe slhdsa_wots_witness_tests where
  root := `HashSigTest.SLHDSA.WotsWitnesses

/-- FORS forgery-to-witness extraction: over a toy bundle whose `Thash` collapses its input and is
order and address sensitive, the extractor returns the `H`-collision at the exact FORS node
address — at height one and again at the tree height — the `F`-preimage at the exact FORS leaf
address, and the `T_k` second preimage, each satisfying its equation by evaluation, plus the
honest-signature and malformed-input canaries and nine fabricated witnesses, two accepted and
seven rejected. -/
lean_exe slhdsa_fors_witness_tests where
  root := `HashSigTest.SLHDSA.ForsWitnesses

/-- XMSS forgery-to-witness extraction: over a toy bundle whose `Thash` collapses its input and is
order and address sensitive, the extractor returns the `H`-collision at the exact `TREE` node
address — at height one and again at the tree height — and the three WOTS+ witnesses at the exact
address of the leaf the signature opens, each satisfying its equation by evaluation, plus the
honest-signature and malformed-input canaries and eighteen fabricated witnesses, four accepted and
fourteen rejected. -/
lean_exe slhdsa_xmss_witness_tests where
  root := `HashSigTest.SLHDSA.XmssWitnesses

/-- Hypertree layer-walk extraction: over a three-layer toy profile whose trajectory changes tree,
leaf and honest running message at every layer, the extractor reports the layer at which the
forgery meets the honest hypertree and returns an XMSS witness there.  For the three WOTS+
extractions each re-evaluation at a neighbouring layer's address, leaf and honest running message
is required to fail; a fourth extraction returns an `H`-collision, whose branch reads the leaf only
as a node index that layers zero and one share and never reads the honest running message at all,
so it makes four re-evaluations rather than six — two on the address and two on the leaf, one of
which is required to hold instead of to fail.  Plus the no-match, early-match and nine
fabricated-witness canaries, three accepted and six rejected. -/
lean_exe slhdsa_hypertree_witness_tests where
  root := `HashSigTest.SLHDSA.HypertreeWitnesses

/-- Scheme-level witness dispatch: over a two-layer toy profile with two FORS trees, a
message-sensitive `H_msg` and a randomizer-sensitive `PRF_msg`, a verifying signature whose
recovered FORS public key is the honest one routes to a FORS witness — at all three of that arm's
constructors — and one whose recovered key differs routes to a hypertree witness; each arm's witness
is required to fail at the other forgery *site*, and the arm selection is pinned by a pair of
signatures that share a digest and take different arms. -/
lean_exe slhdsa_scheme_witness_tests where
  root := `HashSigTest.SLHDSA.SchemeWitnesses

/-- `H_msg` interleaved-target-subset-resilience bridge: over the scheme-dispatch fixture's own
two-layer profile, with two FORS trees and an `H_msg` that reads all four of its FIPS arguments, the
two coordinate maps an ITSR index supplies are matched against hand-written `Adrs` tables and shown
jointly injective over all sixty-four indices of the profile while neither is injective alone; the
two conjuncts of the winning condition are falsified separately and one candidate wins; the
first-uncovered-index extractor is run against four target sets that leave the first index
uncovered, the second, both and neither; and the widening of the hashed input is exhibited in both
directions — equivalent to the source's shape inside one key pair, and broken by one target query
for a bundle whose `H_msg` ignores the key pair, which the fixture's own bundle refuses. -/
lean_exe slhdsa_hmsg_witness_tests where
  root := `HashSigTest.SLHDSA.HmsgWitnesses

/-- Deterministic strong-unforgeability residual: over the scheme-dispatch fixture's own two-layer
profile, a three-entry signing log whose twice-signed message carries two different hedged
randomizers is read at each of its messages, the two log predicates of the generic SUF surface are
exhibited at all four of their combinations with the fourth asserted unreachable, and four forgeries
are sent through the residual's dichotomy: one whose randomizer is new at its message and so leaves
the recorded pair fresh, one whose randomizer was logged at a *different* message and so also leaves
it fresh, and two carrying a logged randomizer at that message, which are asserted to read as one
and the same ITSR candidate, for which the pair is a recorded target, the winning condition fails on
freshness while coverage is asserted still to hold over an index list asserted non-empty, and the
first-uncovered-index extractor returns nothing.  The same three queries under FIPS 205's
deterministic variant are run alongside, and leave one randomizer where the hedged default leaves
two; a third, longer log pins all four lists the fixture reads a log into — the signatures at a
message, their randomizers, the pair transcript and its embedding at the honest key pair — at sizes
neither of the other two reaches, and is where the two `Bool` log predicates of that generic surface
are read at four entries. -/
lean_exe slhdsa_suf_residual_tests where
  root := `HashSigTest.SLHDSA.SufResidual

/-- Scheme games and the two experiment splits: over the scheme-dispatch fixture's own two-layer
profile, with an `H_msg` whose message fold — unlike the one the earlier fixtures in this lane use,
which is blind to it at every message, as this fixture asserts at two of them — is asserted to see
FIPS 205's empty-context encoding at each of the three messages this fixture carries, a one-byte
fold having collisions and no universal separation being claimed; over that bundle the dispatch
selector is run against two mutant readers of itself, one with that encoding dropped and one reading
its public seed off the secret key rather than the public key, and asserted to disagree with each at
fixture data; two forgeries differing only in the FORS half, with the whole hypertree signature held
fixed and one digest between them, are shown to take opposite arms, and a third differing only in
the hypertree half to take the same arm as the signature it came from, which is the selector's
structural blindness exhibited rather than hidden; a signing log is internalised to the messages the
signer actually hashed and its four readings are pinned by value across three logs — a hedged log,
the deterministic variant's, and a four-entry one — against a third mutant that prefixes one zero
byte rather than two and is separated from the real map by the transcript alone; and both branches
of the strong-unforgeability residual are run at the embedded transcript, with each of the five
conjuncts the logged branch yields asserted on its own and three of them falsified alone.  Nothing
probabilistic is run: every advantage and both instrumented experiments are `noncomputable`, so the
two splits, the eight theorems bounding each half by the advantage it splits and by its own branch,
and the two equations saying what each experiment records at a constant selector, are pinned by
elaboration only. -/
lean_exe slhdsa_scheme_game_tests where
  root := `HashSigTest.SLHDSA.SchemeGames

/-- The composition certificate and the conditional bound: nothing about the bound itself is
runnable, because `Summands.bound` is `ℝ≥0∞`-valued and every advantage it sums is
`noncomputable`, so what runs is the `Params`-level data the bound is parameterised by — the
Winternitz coefficient `w - 2` at the scheme-dispatch fixture's two-layer profile and at the
SP 800-230 reduced set, together with two parameter sets where the coefficient is zero and the
whole undetectability summand leaves the bound — one with `lgw = 1`, which is *valid*, and one
with `lgw = 0`, which is not valid and at which the `ℕ` subtraction truncates; the eight
formula-derived target caps at both profiles; and a twelve-row routing table naming, per summand
of the source expression, the cap role of the game it is the advantage of and whether one of this
lane's witness families lands in that game, asserted to have three roleless rows, nine
witness-backed ones and eight distinct backing branches, the FORS open-preimage branch backing two
summands.  The two `T_l` compressions' caps are asserted to differ at the two-layer profile and to
*coincide* at the reduced set; the fixture proves both generally, the coincidence at every
one-layer set and the separation at every deeper one, and exhibits a *valid* profile with
`k = len` at which the two games are the same term and nothing can separate them, so the arity
separation the routing relies on is asserted where it is true — over the whole shipped parameter
table.  Everything about the bound's own shape — both coefficients, the summand-to-game routing,
each certificate field's game, the ten games' declared caps and the two open-preimage transports —
is pinned by elaboration, at least one `example` per exported declaration, in a file no
library-side edit can reach.  So is the strength of the bound's hypotheses: a vacuity canary
builds a closed `Certificate` at an arbitrary validated parameter set from an address key and a
public seed, and proves that the bound it names is at least one.  It builds a second one from
those two and a counting interface at an open-preimage adversary of advantage one, whose three
`ℝ≥0∞` fields are the experiment's own quantities — so tying those fields to the experiment
refuses the first certificate and not the second — and proves that over a node type with at least
two elements such an interface exists exactly when that adversary's two induced reductions satisfy
`DSPR + 3 · TCR ≥ 1`. -/
lean_exe slhdsa_composition_tests where
  root := `HashSigTest.SLHDSA.Composition

/-- The strong-unforgeability residual bound: nothing about the bound itself is runnable, because
every statement the module exports is about a probability and every probability in it is
`noncomputable`, so what runs is the decidable shadow of the residual — which branch of the
same-message selector a forgery lands in, read at three signing logs over the scheme-games
fixture's own two-layer profile.  Five forgeries are sent through it: one under randomness no log
carries, one carrying the randomizer the log recorded at a *different* message, and three that are
second signatures under a randomizer the log did carry at this message, one at each of the hedged
log's two entries and one at the deterministic variant's single one.  Each is asserted to satisfy
the same-message experiment's own freshness conjunct first, and the logged signature itself is
asserted to fail it.  The two FIPS 205 §9.2 variants are compared at the same three queries: the
hedged default leaves two randomizers at the twice-signed message and the deterministic alternative
one, which is asserted to move a forgery between the two branches in both directions — and the
deterministic log's own second signature is asserted to be on the *logged* branch, so that branch is
inhabited under either variant.  A third reader, sweeping the whole log rather than the entries at
one message, is asserted to disagree with the real one at the cross-message forgery and to agree
with it at a forgery under randomness no log carries and at the deterministic log's second
signature.  Everything about the bound's own shape — the three-part
expression, the unit coefficient on each residual, the two equivalences saying the residual cancels,
and each of the fifteen exported statements — is pinned by elaboration, at least one `example` per
declaration, in a file no library-side edit can reach.  So is the strength of its hypotheses: the
vacuity canary rebuilds the composition fixture's free certificate and proves that at it the
strong-unforgeability headline bounds the advantage by something at least one. -/
lean_exe slhdsa_suf_bound_tests where
  root := `HashSigTest.SLHDSA.SufBound

/-- The bound at the SP 800-230 reduced profile: nothing about the corollaries is runnable,
because each instantiates a statement about a probability and every probability in them is
`noncomputable`, so what runs is the `Params`-level arithmetic they are stated at — the profile's
seven parameters and the width, chain count, digest and signature sizes they derive; the
undetectability coefficient the profile turns from `w - 2` into the numeral two, asserted beside
the fourteen every FIPS 205 set gives instead; the eight target caps as numerals, together with
the two structural counts at `d = 1` and four arithmetic relations between the caps that a
mis-transcribed formula breaks; and a twelve-row summand table carrying, per summand of the source
expression, its game's cap role, that cap at this profile, and the arity of the hash the game
attacks — no column of which is only written down, the twelve names being checked in the source's
order, the caps against `targetCount`, each role against the name its own row carries, and all
nine arities against literals.  Two cells of that table go dark at this profile and both are
asserted rather than hidden: the two `T_l` compressions have the same cap at every one-layer
parameter set and are separated only by their arity, six against sixty-eight, and the WOTS+-`F`
undetectability and preimage roles have the same cap at *every* parameter set and the same arity
too, so only their games' types separate them — which the pins read off the two certificate
fields.  Everything about the corollaries' own shape — the nine carrier instances none of which
instance search finds at this bundle, the five carriers they are stated at, both coefficients as
numerals, the ten games' caps read at the concrete bundle, the ten attacked-member statements
that carry the table's nine arities, and each of the five exported corollaries — is pinned by
elaboration, at least one `example` per exported declaration, in a file no library-side edit can
reach.  So is their strength: the vacuity canary rebuilds the composition fixture's free
certificate at this bundle and proves that at it both headlines bound the advantage by something
at least one. -/
lean_exe slhdsa_limited_profile_tests where
  root := `HashSigTest.SLHDSA.LimitedProfile

/-- Kernel-level axiom / `sorry` accounting across the non-test libraries, gated at zero debt
against the empty committed baseline (`scripts/axiom_baseline.json`). Complements the Interop
TCB-isolation gate: that gate bounds imports, this one accounts for the axioms every
declaration ultimately rests on. Runtime-imports built oleans, so run it after
`lake build`. See `scripts/AxiomSweep.lean`. -/
lean_exe axiomsweep where
  srcDir := "scripts"
  root := `AxiomSweep
  supportInterpreter := true

/-- Whole-library accounting of eagerly-initialised compiled code: the constants the Lean
backend evaluates when their module is loaded, before any `main` runs, and the
compiler-generated declarations it initialises beside them, when what runs builds an
enumeration of a type. Gated against a list of accepted constant names scoped by library
(`scripts/init_sweep_baseline.json`).
Complements the axiom sweep: that one accounts for what the kernel accepted, this one for
what the *binary* does at start-up. Runtime-imports built oleans, so run it after
`lake build`. See `scripts/InitSweep.lean`. -/
lean_exe initsweep where
  srcDir := "scripts"
  root := `InitSweep
  supportInterpreter := true

/-- Resolution of the declaration names the agent documentation cites against the compiled
environment of the proof libraries: the second half of `scripts/check-doc-names.py`, which
extracts the tokens and applies `scripts/doc_names_allowlist.txt`. Runtime-imports built
oleans, so run it after `lake build`. See `scripts/DocNames.lean`. -/
lean_exe docnames where
  srcDir := "scripts"
  root := `DocNames
  supportInterpreter := true

/-- Isolated fixtures for the init-sweep ratchet, exercised by `scripts/test-initsweep.sh`.
Not a default target, and deliberately carrying the spellings of the instance that motivated
the gate: the plain one, the `noncomputable` one that looks like a fix and is not, the named
instance that a pure entry-point test accepts, the `decide` over a bounded quantifier that
writes no instance at all, the `opaque` value the kernel hides, the specialisation that has
no environment constant to read, and the `Fintype.ofFinite` one that really is a fix. Every
carrier type is tiny because the gate is a shape check and a large carrier would only cost
build time. -/
lean_lib VCVioInitSweepTestFixtures where
  srcDir := "scripts"
  globs := #[.submodules `VCVioInitSweepTestFixtures]

/-- Isolated fixtures for the axiom-sweep mutation matrix, exercised by
`scripts/test-axiomsweep.sh`. Not a default target, and deliberately carrying synthetic
kernel taint: `sorryAx` reached directly and transitively, an axiom occurring only in a
type, a mutual-inductive family whose taint crosses the cycle, and names that imitate the
generated `._native.` suffix. Kept out of every aggregate so the taint stays quarantined
from the swept libraries. -/
lean_lib VCVioAxiomSweepTestFixtures where
  srcDir := "scripts"
  globs := #[.submodules `VCVioAxiomSweepTestFixtures]
