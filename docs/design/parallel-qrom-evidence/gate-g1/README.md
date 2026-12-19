# Batch FORS live score: toy checks

These scripts check, on small compressed-oracle FORS models, the batch law for the FORS live score
that [result.md](result.md) states and [review.md](review.md) reviews. The scope document quotes
four groups of rows from them:

- the sharp ratios 0.977, 0.932 and 0.890 at widths 1, 2 and 3 (family `proj`, M = 64);
- the per-cell capacity and disjointification checks;
- the control-register check (superposed controls, repeated addresses, workspace);
- the honest signing read and occupancy check.

The results are toy computations that support a paper argument. They are not Lean proofs.

## Files

| File | Content |
| --- | --- |
| `g1lib.py` | Model: phase cells, batches, FORS toy score, κ-score, projector mixture, root-gain optimizer |
| `exp0_validate.py` | Unitarity, projector capacities, gain equals capacity, κ-score equals the projector mixture, single-call gain against the Lean charge |
| `exp1_capacity.py` | Per-cell capacity at most 6β and the disjointification inequality |
| `exp2_batch.py` | Worst-case batch gain by width for one family of toys |
| `exp3_controls.py` | Full control register against the worst fixed-control block |
| `exp4_read.py` | Batch followed by an honest signing read: read reserve, occupancy, composite gain |
| `exp4b_read_block_check.py` | Per-block read-lemma check for the FORS I1T2L3 case |
| `*.out.txt`, `exp2_proj.jsonl` | Outputs stored on 2026-12-09 by the runs that `result.md` reports |

The repository ignores `*.out` files, so the stored output of a script `X.py` is `X.out.txt`
here; `result.md` and `review.md` call it `X.out`. `exp4_read.out.txt` is the original stopped
run of `exp4_read.py`, with the note about its tolerance artifact appended after the run.

The reports also name files that are not stored here: the other `exp2_*` families
(`flat`, `spiky`, `fors`, `ctx`, `sat`) and their partial runs, `exp5_states.py`, `analyze.py`
and `analysis.out`, the earlier capacity probe whose printed values `exp0_validate.py` quotes,
and the reviewer's `rv_*` scripts and outputs. The scope document does not quote rows that
depend only on these files.

## Environment

The reruns below used the following software:

- Python 3.13.7
- numpy 2.5.5
- scipy 1.18.1
- uv 0.8.17, which supplied the three packages above

The machine was shared, with a load average between 1 and 11 from other jobs. Each run had two BLAS
threads and `nice -n 10`. Set `G` from inside the repository, then run the scripts from an empty
scratch directory: `exp2_batch.py` appends its JSON lines to `exp2_<family>.jsonl` in the current
directory. The `-B` flag is required: without it, importing `g1lib` writes a `__pycache__`
directory next to the scripts. `PYTHONDONTWRITEBYTECODE` has no effect here, because `-I`
makes Python ignore `PYTHON*` environment variables.

```bash
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2
G="$(git rev-parse --show-toplevel)/docs/design/parallel-qrom-evidence/gate-g1"
cd "$(mktemp -d)"
run() { nice -n 10 uv run --no-project --with numpy --with scipy python -I -B "$@"; }
```

## Reruns and results

The rows below, except the full `exp4_read.py` run, are reruns of the scripts in this folder on
2026-12-09. The full `exp4_read.py` run used an earlier version of the scripts that differs only in
formatting and local names; `exp4_read.py fors 2` runs the same code path with these scripts.

| Command | Wall time | Result against the stored output |
| --- | ---: | --- |
| `run $G/exp0_validate.py` | 4 s | Byte-identical |
| `run $G/exp1_capacity.py` | 16 s | Byte-identical |
| `run $G/exp3_controls.py` | 4.5 min | All 70 rows agree in every numeric column except the roundoff column G_full − max_s G, which is at most 6.7×10⁻¹⁶ in absolute value. Two rows print a different worst-character label with the same value: (2, 0, 2) instead of (1, 0, 2). The per-row seconds differ. |
| `run $G/exp2_batch.py proj 300000 "proj M=64"` | 6.6 min | Same worst characters (32), (32, 32) and (32, 32, 32). G², rL, rS and rO agree to 12 significant digits: rL = 0.9766, 0.9319, 0.8899 at widths 1, 2, 3. The printed lines agree except for the seconds. |
| `run $G/exp4_read.py fors 2` | 6 s | Byte-identical to `exp4_read_fors.out.txt` |
| `timeout 900 nice -n 10 uv run --no-project --with numpy --with scipy python -I -B $G/exp4_read.py` | stopped at 15 min | The first 24 rows of `exp4_read.out.txt` were reached. Every column except r*_max agrees. The script now uses the tolerance 10⁻⁹ that the note in that file describes, so r*_max moves by about 0.01 in eight rows at κ = 2⁻¹⁰, and the stored `inf` row becomes 1024.711. Every r*_max stays below the Lean reserve 1027. |
| `run $G/exp4b_read_block_check.py` | under 1 s | Byte-identical |

The third argument of `exp2_batch.py` selects one series of the family. The script still draws
the random candidate tuples of the skipped series, so the selected series sees the same candidates
as the original run of the whole family. The original run used
`exp2_batch.py proj 300000` for all four series (M = 8, 16, 32, 64) and took about 64 minutes on a
heavily loaded machine. Its longest steps were M = 64 at width 3 (25 minutes), M = 16 at width 4
(16 minutes) and M = 8 at width 5 (9 minutes).

The scope document does not quote rows from the remaining original runs, and they were not
rerun here. Their commands were `exp2_batch.py FAMILY MAXDIM` with `flat 100000`,
`spiky 100000`, `fors 7000`, `ctx 6000` and `sat 200000`. Some of them stopped at a time limit
(`result.md`, §10).
