# Validation of the Category 1 evidence

This record lists the checks behind the files in this directory and the scripts that the
[scope document](../slh-dsa-qrom-runtime-scope.md) links. The toy checks for the batch FORS live
score have their own record in [gate-g1/README.md](gate-g1/README.md).

## Calculator and depth map

These commands ran from the repository root on 2026-12-10, on main at commit 2539fad44 with the
evidence files of this directory added. Python was 3.12.3, and the scripts use only the standard library.

| Command | Result |
| --- | --- |
| `python3 -I scripts/slh-dsa/category1-cost.py` | Output byte-identical to `category1-comparison.txt`, in 7 s |
| `python3 -I scripts/slh-dsa/category1-shallow-depth.py --attacks` | Output byte-identical to `category1-shallow-depth.txt`, in 5 s |
| `python3 -I -B docs/design/parallel-qrom-evidence/serial-joint-envelope.py` | Prints the table below, in under 1 s |

```text
Depth 2^96, modeled half-success AES gates 6458115787070335784871420, signing cap 2^64
Per-call charge is half the phase-step gates. Tight Grover in call units: c = 8/pi^2.
gates/call  FORS envelope  root c limit  separate FORS c limit  root(c=4)  root(c=8)
    554766      0.1802254       0.20050                0.80296    2.84484    4.88171
    785166      0.0899731       0.83380                2.06235    1.42022    2.43708
   1245966      0.0357292       3.39971                5.88046    0.56398    0.96779
```

`category1-shallow-depth.py` loads `category1-cost.py` from its own directory. Without
`--attacks` it prints Tables 1 to 4 and omits the attack table (Table 5). Table 4 reports the
coefficient and work headroom of the projected bound. At the Song price, $D=2^{64}$ and the
`AES_half` budget, the coefficient headroom is 0.1685 bits and the work headroom is 0.1674 bits.
The projected half-success threshold is approximately $2^{92.591}$ gates: the bound is
0.49972519 at $2^{92.59}$ and 0.50007273 at $2^{92.591}$.

## Lean probes

The `.lean.txt` files are standalone Lean probes. Each ends with `#print axioms` lines for its
results. On 2026-12-09 all seven were compiled against main at commit 28871c55b (Lean 4.36.0)
with

```bash
lake env lean -DautoImplicit=false -DwarningAsError=true PROBE.lean
```

The checkout also held the three files that #1508 adds, none of which a probe imports. Before
the runs, `lake build --no-build` on every module that the probes import reported all targets up
to date, so the compiled modules matched the sources. Each probe finished with exit status 0 in
under 3 s, with no errors, no warnings and no `sorry`.

The serial PR stack defines `availableParentTarget` and two of its lemmas in the library, so
`slh-dsa-serial-hybrid.lean.txt` names its own selector `availableParentTargetProbe`, with the
lemmas `availableParentTargetProbe_redraw`, `reference_availableParentTargetProbe_redraw` and
`availableParentTargetProbe_eq_of_canonicalTarget_some`. The 2026-12-09 run above predates
this rename, which changes no statement or proof. On 2026-12-10 all seven probes were compiled
with the same command against the serial stack head b07c3a0d6 (#1499), after `lake build` of
every module they import. Each finished with exit status 0, with no errors, no warnings and no
`sorry`, and printed the axioms in the table below.

| Probe | Printed declarations | Axioms |
| --- | --- | --- |
| `runtime-budget-probe.lean.txt` | 2 | `propext`, `Classical.choice`, `Quot.sound` |
| `fors-batch-occupancy.lean.txt` | 4 | `propext`, `Classical.choice`, `Quot.sound` |
| `fors-batch-signing.lean.txt` | 4 | `propext`, `Classical.choice`, `Quot.sound` |
| `fors-phase-read.lean.txt` | 4 | `propext`, `Classical.choice`, `Quot.sound` |
| `fors-signing-variance.lean.txt` | 4 | `propext`, `Classical.choice`, `Quot.sound` |
| `serial-joint-row.lean.txt` | 3 | `propext`, `Classical.choice`, `Quot.sound` |
| `slh-dsa-serial-hybrid.lean.txt` | 7 | `propext`, `Classical.choice`, `Quot.sound`; `SerialHybridProbe.recover_hidden_of_avoiding` uses `propext` only |

## Gate-cost corollaries

The classical corollary `slhDsa_sufCma_lt_half_of_gate_budget` is in
`HashSig/SLHDSA/SHAKE128s/Statement/Theorems/ClassicalGateCost.lean` (#1454), with hypotheses
`131073 ≤ g`, `g * q ≤ G` and `G ≤ 2 ^ 143`. The quantum corollaries `slhDsa_qrom_sufCma_lt_half`
and `slhDsa_qrom_sufCma_lt_half_of_gate_budget`, with their threshold regression, are #1508. The
first assumes `q ≤ qromHalfSuccessQueryCap`; the second assumes `2035014 ≤ g`, `g * q ≤ G` and
`G ≤ 6458115787070335784871420`, the modeled half-success AES-128 budget at depth `2 ^ 96`. The
serial corollaries `slhDsa_qrom_sufCma_serial_lt_half` and
`slhDsa_qrom_sufCma_serial_lt_half_of_gate_budget` are in the serial PR stack #1489–#1499, with
`q ≤ serialHalfSuccessQueryCap` and with `1245966 ≤ g` and the same budget. CI builds the library
and runs the repository's axiom sweep, which rejects `sorryAx` and non-standard axioms.
