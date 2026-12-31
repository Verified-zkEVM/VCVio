"""Evaluate a proposed single serial comparison at the modeled AES half-success budget.

Queries are calls to the game's XOR oracle. Each call is charged half a phase step,
because one Grover phase step writes and then erases the hash with two calls.
"""

from decimal import Decimal, localcontext
from pathlib import Path
from runpy import run_path


def main():
    scripts = Path(__file__).resolve().parents[3] / "scripts/slh-dsa"
    costs = run_path(str(scripts / "category1-cost.py"))
    coverage = run_path(str(scripts / "quantum-coverage.py"))
    gates = costs["aes_half_success"](2**96)
    signatures = costs["SIGNING_LIMIT"]
    with localcontext() as ctx:
        ctx.prec = 60
        n = Decimal(costs["N"])
        terminal = (2 * costs["VERIFIER_CAP"] + signatures + 1) / n
        setup = 1 / n + Decimal(1) / 2**165
        half = Decimal("0.5")
        print(f"Depth 2^96, modeled half-success AES gates {gates}, signing cap 2^64")
        print("Per-call charge is half the phase-step gates. Tight Grover in call units: c = 8/pi^2.")
        print("gates/call  FORS envelope  root c limit  separate FORS c limit  root(c=4)  root(c=8)")
        for label, step in costs["circuit_prices"]().items():
            if label.startswith("Amy"):
                continue
            price, _ = costs["query_charge"](*step)
            q = gates // price
            x = Decimal(q * q) / n
            fors, _ = coverage["closed_bound"](q, signatures)
            residual = fors + terminal
            root_room = (half - setup).sqrt() - residual.sqrt()
            root_limit = max(Decimal(0), root_room) ** 2 / x
            separate_room = (half - setup - fors).sqrt() - terminal.sqrt()
            separate_limit = max(Decimal(0), separate_room) ** 2 / x

            def root_envelope(c):
                return (residual.sqrt() + (c * x).sqrt()) ** 2 + setup

            print(f"{price:10d}  {fors:13.7f}  {root_limit:12.5f}  {separate_limit:21.5f}"
                  f"  {root_envelope(4):9.5f}  {root_envelope(8):9.5f}")


if __name__ == "__main__":
    main()
