"""Compare the SHAKE-128s query bounds with AES-128 work–depth references.

The comparison uses a fixed success probability of one half. Hash prices are
assumptions on the adversary model. Two prices are kept apart. A phase step
prices one Grover step on a concrete circuit: compute the hash, mark, and
reverse. The proof model counts calls to the game's XOR oracle, and a phase
step makes two of them, one to write the hash and one to erase it. The
sensitivity rows assume half that circuit price per query. A lower charge
for all permitted adversaries is an independent hypothesis. The Grover comparison distinguishes a unique marked point from WOTS
chain slices with an excluded input, searched one at a time or together.
"""

from argparse import ArgumentParser
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction
from math import asin, exp, expm1, isqrt, log1p, log2, pi, sin, sqrt
from pathlib import Path
from runpy import run_path

N = 2**128
SUCCESS = Fraction(1, 2)
SIGNING_LIMIT = 2**64
VERIFIER_CAP = 3929
PI = Decimal("3.1415926535897932384626433832795028841971693993751058209749445923")

NIST = "https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/call-for-proposals-dig-sig-sept-2022.pdf#page=17"
JAQUES = "https://arxiv.org/pdf/1910.01700"
AMY = "https://arxiv.org/pdf/1603.09383#page=13"
SONG = "https://doi.org/10.3390/app13063558"
MASLOV = "https://doi.org/10.1103/PhysRevA.93.022311"
FIPS205 = "https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf"
FIPS202 = "https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf"

# Jaques et al., Table 8. Two plaintext–ciphertext pairs, with IP and Maximov MixColumns.
# Sum CNOT, one-qubit Clifford, T and measurement. The depth column is full logical depth.
AES_ORACLES = (
    (585051 + 169184 + 109820 + 27455, 2815),
    (589643 + 168288 + 109820 + 27455, 2096),
)
# Table 13(a) uses near-certain success. Keep these figures separate from the half-success estimate.
PUBLISHED_AES = {
    40: Fraction("1.07") * 2**117,
    64: Fraction("1.07") * 2**93,
    96: Fraction("1.34") * 2**83,
}
# Keccak-f[1600] round constants from FIPS 202 §3.2.5.
ROUND_CONSTANTS = (
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
)
IOTA_GATES = sum(rc.bit_count() for rc in ROUND_CONSTANTS)
# Literal Boolean round in a unit XOR, AND and NOT basis, with wire permutations free.
CLASSICAL_CALIBRATION = 24 * (1280 + 320 + 1600 + 3 * 1600) + IOTA_GATES


# Lean's sufficient cap `qromHalfSuccessQueryCap`, a rounded-down version of the numerical cap.
LEAN_QUERY_CAP = 3_173_500_000_000_000_000
# Number of WOTS chain values searched together, as powers of two. One signature
# exposes 35 chains in each of 7 layers, so every listed count is available.
TARGET_COUNTS = tuple(2**t for t in range(8))


def clean_query(gates, depth):
    """Load a fixed-length padded block, compute, copy 240 output bits, and reverse."""
    return 2 * (gates + 1600) + 240, 2 * (depth + 1) + 1


def query_charge(step_gates, step_depth):
    """Choose integer per-query charges for the circuit sensitivity rows.

    A phase step makes two calls to the game's XOR oracle. A charge above half the
    step price would be contradicted by the generic search the step implements.
    """
    return step_gates // 2, step_depth // 2


def circuit_prices():
    """Return full-depth phase-step estimates for clean single-block evaluations."""
    # Out of place, keep a fresh target for each XOR or output operation. Theta uses
    # 320 five-input parities, 320 two-input offsets, and two XORs per state bit.
    # Chi writes x ^ z ^ (y & z) to a fresh bit. Color the five adjacent control pairs
    # in each row with three colors to run the Toffolis in three disjoint groups.
    # Maslov Fig. 3 gives a nine-gate relative-phase Toffoli. Phases cancel when the
    # forward computation is reversed after copying out the answer.
    xor_per_round = 5 * 320 + 2 * 320 + 2 * 1600 + 2 * 1600
    xor_and_iota_depth = 5 + 2 + 1 + 5 + 2 + 1
    relative_phase = (24 * (xor_per_round + 9 * 1600) + IOTA_GATES,
                      24 * (xor_and_iota_depth + 3 * 9))
    exact = (24 * (xor_per_round + 15 * 1600) + IOTA_GATES,
             24 * (xor_and_iota_depth + 3 * 15))
    # Song et al., Algorithm 2 and Table 3. Expand each Toffoli into 15 elementary
    # gates. Use a per-round depth budget of 79 for theta, then two parallel copy
    # layers and five serial X/Toffoli/X stages for chi, then one layer for iota.
    song = (591360 + 24 * 3200 + IOTA_GATES + 15 * 38400,
            24 * (79 + 2 + 5 * (2 + 15) + 1))
    # Amy et al., Table 2, unoptimized Clifford+T forward circuit. The clean
    # estimate also reverses it. Keep the published pair as a historical reference.
    amy = (85 + 591360 + 168960 + 33269760, 10128)
    return {
        "Out of place, relative phase": clean_query(*relative_phase),
        "Out of place, exact Toffoli": clean_query(*exact),
        "Song, expanded and cleaned": clean_query(*song),
        "Amy, compute and uncompute": clean_query(*amy),
    }


def first_budget_at_half(bound):
    """Find the first cap where a monotone upper bound permits half success."""
    if bound(0) >= SUCCESS:
        return 0
    lower, upper = 0, 1
    while bound(upper) < SUCCESS:
        upper *= 2
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if bound(middle) < SUCCESS:
            lower = middle
        else:
            upper = middle
    return upper


def classical_bound(joint_work):
    """Evaluate StrongUnforgeability.jointWorkBound on VCVio main at 64dc3e827."""
    if joint_work < 569:
        return Fraction(0)
    if joint_work >= 2**127:
        return Fraction(1)
    weak_keys = Fraction(34 * 1591788895347057694892543, 2**256)
    return Fraction(32 * joint_work - 1, 16 * N) + weak_keys


def unique_mark_work(depth, gates, oracle_depth):
    """Estimate work to find a unique marked point using power-of-two partitions."""
    # Jaques et al. §3.4 (iteration count) and §2.3 (inner parallelization). Round the
    # small-angle iteration count up to a whole step.
    with localcontext() as ctx:
        ctx.prec = 80
        for partition_bits in range(128):
            partitions = 2**partition_bits
            angle_term = PI / 4 * Decimal(N // partitions).sqrt()
            iterations = max(1, int(((angle_term - 1) / 2).to_integral_value(
                rounding=ROUND_CEILING)))
            if iterations * oracle_depth <= depth:
                return gates * iterations * partitions
    return None


def unique_mark_work_any(depth, gates, oracle_depth):
    """Estimate unique-mark work when any whole number of partitions is allowed."""
    # Work grows with the partition count, so use the fewest partitions that fit
    # the iteration cap. Partition sizes are taken as N/P, as in the small-angle
    # calibration.
    cap = depth // oracle_depth
    if cap < 1:
        return None
    with localcontext() as ctx:
        ctx.prec = 80
        partitions = int((PI**2 * N / (16 * (2 * cap + 1)**2)).to_integral_value(
            rounding=ROUND_CEILING))
        partitions = max(1, partitions)

        def iterations(count):
            angle_term = PI / 4 * (Decimal(N) / count).sqrt()
            return max(1, int(((angle_term - 1) / 2).to_integral_value(rounding=ROUND_CEILING)))

        while iterations(partitions) > cap:
            partitions += 1
        return gates * iterations(partitions) * partitions


def aes_half_success(depth):
    """Estimate half-success phase-oracle work under the unique-key Grover model."""
    return min(unique_mark_work(depth, gates, oracle_depth) for gates, oracle_depth in AES_ORACLES)


def aes_half_success_any(depth):
    """Estimate the same AES work with any whole number of partitions."""
    return min(unique_mark_work_any(depth, gates, oracle_depth)
               for gates, oracle_depth in AES_ORACLES)


def wots_success(iterations, partitions, targets=1):
    """Estimate success for random slices, including runs with no alternative."""
    # Each of `targets` chain values has about Poisson(1) alternative preimages at its
    # own address. Each partition of the joint space has about Poisson(targets/P)
    # marks. Sum its conditional Grover probabilities and then take the union across
    # independent partitions. The count range keeps the omitted tail below 1e-15.
    size = targets * N // partitions
    mean = targets / partitions
    chance = exp(-mean)
    one_partition = 0.0
    for k in range(1, int(mean + 12 * sqrt(mean)) + 20):
        chance *= mean / k
        angle = asin(sqrt(k / size))
        one_partition += chance * sin((2 * iterations + 1) * angle)**2
    return -expm1(partitions * log1p(-one_partition))


def target_lookup(targets):
    """Price loading and unloading an indexed address and chain value for one step."""
    # Decode the index into one-hot flags with relative-phase Toffolis in log2(T)
    # layers, then XOR the 256-bit address and 128-bit chain value of each entry
    # from its flag, about half of the 384 bits per entry. Fan-out trees keep the
    # write at depth log2(T) + 9. Reverse it after the step. One target is a constant.
    if targets == 1:
        return 0, 0
    layers = targets.bit_length() - 1
    return 2 * targets * (9 + 384 // 2), 2 * (9 * layers + layers + 9)


def first_half_iteration(partitions, targets, room):
    """Return the first iteration count with success at least one half, or None.

    The success curve mixes Grover rotations for different mark counts and need not be
    monotone. Since |sin((2i+1)t)| <= (2i+1)|sin t| and the union bound gives
    success <= P(2i+1)^2/N, no count below `low` can succeed. Scan upward on a
    geometric grid with ratio 2^(1/16), then bisect inside the first successful
    grid interval. The scan stops where a single mark first returns to zero.
    """
    size = targets * N // partitions
    low = max(1, -(-(isqrt(N // (2 * partitions)) - 1) // 2))
    high = min(room, int(pi / 2 * isqrt(size)) + 1)
    if low > high:
        return None
    if wots_success(low, partitions, targets) >= 0.5:
        return low
    previous = low
    while previous < high:
        current = min(high, max(previous + 1, int(previous * 2**(1 / 16))))
        if wots_success(current, partitions, targets) >= 0.5:
            lower, upper = previous, current
            while upper - lower > 1:
                middle = (lower + upper) // 2
                if wots_success(middle, partitions, targets) < 0.5:
                    lower = middle
                else:
                    upper = middle
            return upper
        previous = current
    return None


def wots_forgery_work(depth, gates, oracle_depth, include_overheads, targets=1):
    """Price one WOTS replacement search over `targets` chain values."""
    # Each iteration evaluates the phase predicate with two equality tests. The full
    # variant adds a diffusion, a verification trace plus one extra hash in setup,
    # and a final hash check on each partition.
    # A balanced 128-bit AND tree uses 127 relative-phase Toffolis and seven layers.
    # Count it forward and backward, allow 4 X/H layers, then combine the flags.
    tree_gates = 2 * 127 * 9 + 4 * 128
    tree_depth = 2 * 7 * 9 + 4
    lookup_gates, lookup_depth = target_lookup(targets)
    # Budget 16 extra elementary gates and layers to mark the conjunction.
    trees = 3 if include_overheads else 2
    step_gates = gates + trees * tree_gates + lookup_gates + 16
    step_depth = oracle_depth + trees * tree_depth + lookup_depth + 16
    setup_calls = VERIFIER_CAP + 1 if include_overheads else 0
    check_calls = int(include_overheads)
    room = (depth - (setup_calls + check_calls) * oracle_depth) // step_depth
    if room < 1:
        return None
    best = None
    for partition_bits in range(123):
        partitions = 2**partition_bits
        # Ignore partitions under 64 inputs, which are immaterial for the depth range.
        upper = first_half_iteration(partitions, targets, room)
        if upper is None:
            continue
        work = setup_calls * gates + partitions * (upper * step_gates + check_calls * gates)
        best = work if best is None else min(best, work)
    return best


def best_multi_target(depth, gates, oracle_depth, include_overheads):
    """Return the cheapest WOTS search over the listed target counts and its count."""
    options = [(work, targets) for targets in TARGET_COUNTS
               if (work := wots_forgery_work(depth, gates, oracle_depth,
                                             include_overheads, targets)) is not None]
    return min(options) if options else (None, None)


def lg(value):
    return f"{log2(value):.3f}" if value else "–"


def show_quantum(coverage, signatures, allowance, steps, depths, coefficient):
    bound = coverage["closed_bound"]
    charges = {label: query_charge(*step) for label, step in steps.items()}
    q_half = first_budget_at_half(lambda q: Fraction(bound(q, signatures)[1]))
    print(f"First total-query cap allowing half success: {q_half:,} (log2 {lg(q_half)})")
    print(f"Lean's sufficient cap qromHalfSuccessQueryCap: {LEAN_QUERY_CAP:,}")
    print(f"At Q=0, log2 of the proved envelope: {lg(bound(0, signatures)[1])}")
    print("Compare strictly below half success at each full reference budget.")
    print("The joint target uses the larger of the literal NIST and modeled half-success AES budgets.")
    print("The published Table 13 column uses high success and is shown separately.")
    print("Minimum charges are per call to the game's XOR oracle. A phase step makes two calls.")
    print("g_min_both uses the numerical cap. g_min_lean uses Lean's rounded cap.")
    print("AES_half uses power-of-two partition counts. AES_any allows any whole number of")
    print("partitions and matches the continuous calibration c = 8/pi^2 in call units.")
    print("Depth and budget columns use base-2 logarithms. Minimum charge columns count gates.")
    print("log2(D)  NIST_literal  AES_half  AES_any  AES_Table13    g_min_NIST     g_min_AES"
          "    g_min_both    g_min_lean")
    targets = {}
    aes_budgets = {}
    aes_any_budgets = {}
    for depth_bits in depths:
        nist = 2**(157 - depth_bits)
        aes = aes_half_success(2**depth_bits)
        targets[depth_bits] = max(nist, aes)
        aes_budgets[depth_bits] = aes
        aes_any_budgets[depth_bits] = aes_half_success_any(2**depth_bits)
        print(f"{depth_bits:7d}  {lg(nist):>12}  {lg(aes):>8}  {lg(aes_any_budgets[depth_bits]):>7}"
              f"  {lg(PUBLISHED_AES.get(depth_bits)):>11}"
              f"  {nist // q_half + 1:>12,}  {aes // q_half + 1:>12,}"
              f"  {targets[depth_bits] // q_half + 1:>12,}"
              f"  {targets[depth_bits] // (LEAN_QUERY_CAP + 1) + 1:>12,}")

    print(f"\nProjected envelope: {allowance} + c*R*Q/2^128 with separate occupancy diagnostic.")
    print("Q counts calls to the game's XOR oracle and R counts nonempty batches of them.")
    print("Each call is charged half the phase-step gates and depth.")
    print("c must be strictly below the ceiling, which leaves no room beyond the stated allowance.")
    print("FORS and occupancy columns use base-2 logarithms.")
    print("c_ceiling uses the joint target. c_any uses AES_any alone, for comparison with 8/pi^2.")
    print(f"Coefficient under test: {coefficient}. Positive coefficient gap means the coefficient exceeds the ceiling.")
    print("Scenario                     g_query  d_query  log2(D)  c_ceiling   gap_bits      c_any  FORS_at_Q  occupancy")

    def ceiling_at(budget, gates, round_depth, depth_bits):
        points = budget // gates
        rounds = min(points, 2**depth_bits // round_depth)
        ceiling = (SUCCESS - allowance) * N / (rounds * points) if rounds else None
        return points, rounds, ceiling

    def fmt(value):
        return f"{float(value):.4g}" if value is not None else "–"

    for label, (gates, round_depth) in charges.items():
        for depth_bits, budget in targets.items():
            points, rounds, ceiling = ceiling_at(budget, gates, round_depth, depth_bits)
            _, _, ceiling_any = ceiling_at(aes_any_budgets[depth_bits], gates, round_depth, depth_bits)
            gap_bits = lg(coefficient / ceiling) if ceiling is not None else "–"
            # This summand survives replacing only sqrt(12)*Q by sqrt(12*R*Q).
            occupancy = Fraction(60 * rounds * points**2, 2**219)
            print(f"{label:28} {gates:>8,} {round_depth:>8,} {depth_bits:8d}"
                  f" {fmt(ceiling):>10} {gap_bits:>10} {fmt(ceiling_any):>10}"
                  f" {lg(bound(points, signatures)[0]):>10} {lg(occupancy):>10}")

    print(f"\nGrover work at half success for a 128-bit search space ({FIPS205}, Algorithms 5 and 8).")
    print("Attack rows price one phase step per Grover iteration. The proof row uses the per-query charge.")
    print("Unique mark prices the phase step alone, like the AES phase oracle it is compared with.")
    print("WOTS phase columns price the predicate. WOTS full adds diffusion, setup and")
    print("candidate checks, which the AES estimate omits; read it as an upper reference.")
    print("WOTS_1 searches one chain value. WOTS_T searches T chain values of one signature together.")
    print("Deltas are log2(work/AES_half). Negative means cheaper than the modeled AES search.")
    print("unique_any compares the any-partition unique-mark search with AES_any. Power-of-two")
    print("partition counts can move the other columns by up to about half a bit.")
    print("Scenario                     log2(D)  proof_delta  unique_delta  unique_any  WOTS_1_phase"
          "  WOTS_T_phase    T  WOTS_T_full")
    for label, (gates, round_depth) in steps.items():
        for depth_bits, aes in aes_budgets.items():
            depth = 2**depth_bits
            unique = unique_mark_work(depth, gates, round_depth)
            unique_any_work = unique_mark_work_any(depth, gates, round_depth)
            unique_any = (lg(Fraction(unique_any_work, aes_any_budgets[depth_bits]))
                          if unique_any_work else "–")
            single = wots_forgery_work(depth, gates, round_depth, False) if signatures else None
            multi, count = best_multi_target(depth, gates, round_depth, False) if signatures else (None, None)
            full, _ = best_multi_target(depth, gates, round_depth, True) if signatures else (None, None)

            def delta(work):
                return lg(Fraction(work, aes)) if work else "–"

            proof_delta = lg(Fraction(charges[label][0] * q_half, aes))
            print(f"{label:28} {depth_bits:7d} {proof_delta:>12} {delta(unique):>13}"
                  f" {unique_any:>11} {delta(single):>13} {delta(multi):>13} {count or '–':>4} {delta(full):>12}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--signatures", type=int, default=SIGNING_LIMIT)
    parser.add_argument("--hash-gates", type=int,
                        help="gate charge per call to the game's XOR oracle")
    parser.add_argument("--hash-depth", type=int,
                        help="depth charge per call; a nonempty round pays it once")
    parser.add_argument("--classical-hash-gates", type=int, default=CLASSICAL_CALIBRATION)
    parser.add_argument("--depth-log2", type=int, action="append", help="depth exponent from 40 to 96")
    parser.add_argument("--allowance", type=Fraction, default=Fraction(0),
                        help="non-batch contribution assumed in the projected envelope")
    parser.add_argument("--coefficient", type=Fraction, default=Fraction("16.89"),
                        help="hypothetical round-point coefficient to compare with the ceiling")
    args = parser.parse_args()
    depths = args.depth_log2 or [40, 64, 96]
    if (args.hash_gates is None) != (args.hash_depth is None):
        parser.error("provide both quantum prices together")
    # Explicit charges are per oracle call. The attack rows then use the cheapest
    # phase step consistent with them, two calls' worth of gates and depth.
    prices = circuit_prices() if args.hash_gates is None else {
        "Explicit charges": (2 * args.hash_gates, 2 * args.hash_depth),
    }
    if not (0 <= args.signatures <= SIGNING_LIMIT and 0 <= args.allowance < SUCCESS
            and args.classical_hash_gates > 0 and args.coefficient > 0
            and all(min(pair) > 0 for pair in prices.values())
            and all(40 <= d <= 96 for d in depths)):
        parser.error("require positive charges and coefficient, 40 <= log2(D) <= 96, 0 <= s <= 2^64, and 0 <= allowance < 1/2")

    print(f"NIST classical reference: 2^143 gates ({NIST})")
    joint = first_budget_at_half(classical_bound)
    direct = joint - args.signatures - VERIFIER_CAP
    required = 2**143 // direct + 1
    print(f"Classical at p=1/2: at least {direct:,} direct hashes after allowing s+3929 units of joint work.")
    print(f"To reach the literal classical reference: g_classical >= {required:,} (log2 {lg(required)}).")
    print(f"At the supplied g_classical, lower bound log2(work) = {lg(direct * args.classical_hash_gates)}.")
    print(f"Default classical calibration: single Keccak permutation from {FIPS202} §3.")
    if args.hash_gates is None:
        print(f"Quantum scenarios: {FIPS202} §3, {MASLOV} Fig. 3, {SONG} Table 3, {AMY} Table 2.")
        print("Each scenario prices one phase step: a fixed-length padded block computed, used and reversed.")
        print("All circuit rows are implementation estimates. Lower prices require a model hypothesis.")
    else:
        print("Explicit charges apply to the proof. Circuit comparison rows assume a step costs twice those charges; this is an additional modeling assumption.")
    print(f"AES comparison: {JAQUES}, §2.3, §3.4 and Tables 8 and 13(a).")
    print()
    coverage = run_path(str(Path(__file__).with_name("quantum-coverage.py")))
    show_quantum(coverage, args.signatures, args.allowance, prices, depths, args.coefficient)


if __name__ == "__main__":
    main()
