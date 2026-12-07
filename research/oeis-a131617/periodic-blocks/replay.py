"""Replay one of the archived exact finite searches and compare every shard with its report."""
import argparse
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=["periodic", "rows", "runs", "thresholds"])
    parser.add_argument("executable", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    report = json.loads((ROOT / "report.json").read_text())
    tests = []
    if args.kind in ("periodic", "rows"):
        section = "periodic" if args.kind == "periodic" else "leading_remainders"
        labels = (["width_pairs", "finite_counts", "largest_cutoff", "largest_root_five"]
                  if args.kind == "periodic" else
                  ["extensions", "full_products", "max_base", "max_full_witness"])
        for lo, hi, *counts in report[section]["shards"]:
            expected = ["PASS", lo, hi]
            for name, count in zip(labels, counts):
                expected.extend([name, count])
            tests.append(([lo, hi], expected))
    elif args.kind == "runs":
        for group in report["constant_runs"]:
            for index, *counts in group["shards"]:
                arguments = [group["runs"], index, group["parts"]]
                tests.append((arguments, ["PASS", *arguments, *counts]))
    else:
        cap = report["periodic"]["shards"][-1][1]
        for width, hi, count, witness, position in report["suffix_thresholds"]:
            tests.append(([width, cap], ["PASS", width, hi, "repeat_count", count,
                                        "witness", witness, "position", position]))

    def run(test):
        arguments, expected = test
        command = [str(args.executable.resolve()), *map(str, arguments)]
        lines = subprocess.check_output(command, text=True).splitlines()
        if not lines or lines[-1].split() != list(map(str, expected)):
            raise RuntimeError(f"Result differs for arguments {arguments}")
        return 1

    with ThreadPoolExecutor(args.jobs) as pool:
        checked = sum(pool.map(run, tests))
    print(f"Matched {checked} {args.kind} reports")


if __name__ == "__main__":
    main()
