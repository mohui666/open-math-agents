"""Compare two exact decimal scans, including the full rightmost-position histograms."""
import argparse
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def read_result(output, lower, upper):
    lines = output.splitlines()
    fields = lines[0].split()
    if fields[:3] != ["PASS", str(lower), str(upper)] or lines[1].split()[0] != "hist":
        raise ValueError(f"Unexpected result for {lower} through {upper}")
    position, exponent = int(fields[4]), int(fields[6])
    hist = list(map(int, lines[1].split()[1:]))
    if len(hist) != position + 1 or hist[-1] <= 0 or sum(hist) != upper - lower + 1:
        raise ValueError(f"Inconsistent histogram for {lower} through {upper}")
    if not lower <= exponent <= upper:
        raise ValueError(f"Witness outside interval: {exponent}")
    suffix = str(pow(3, exponent, 10 ** (position + 1))).zfill(position + 1)
    if suffix[0] != "5" or "5" in suffix[1:]:
        raise ValueError(f"Invalid rightmost-five witness: {exponent}")
    return position, exponent, hist


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan8", type=Path)
    parser.add_argument("scan9", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--chunk", type=int, default=1_000_000_000)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not 0 <= args.first <= args.last < 2**64 - 1 or min(args.chunk, args.jobs) <= 0:
        parser.error("Use an ordered pair of nonnegative endpoints and positive chunk and job counts")
    executables = [str(args.scan8.resolve()), str(args.scan9.resolve())]

    def compare(lower):
        upper = min(args.last, lower + args.chunk - 1)
        answers = []
        for exe in executables:
            data = subprocess.check_output([exe, str(lower), str(upper)], text=True)
            answers.append(read_result(data, lower, upper))
        if answers[0] != answers[1]:
            raise ValueError(f"The two scans differ in {lower} through {upper}")
        position, exponent, histogram = answers[0]
        return [lower, upper, exponent, position], histogram

    records, histogram = [], []
    with ThreadPoolExecutor(args.jobs) as pool:
        for record, values in pool.map(compare, range(args.first, args.last + 1, args.chunk)):
            records.append(record)
            histogram.extend([0] * (len(values) - len(histogram)))
            for i, count in enumerate(values):
                histogram[i] += count
    report = {"first": args.first, "last": args.last, "records": records, "histogram": histogram}
    args.output.write_text(json.dumps(report, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"Matched {sum(histogram):,} exponents across {len(records)} shards")


if __name__ == "__main__":
    main()
