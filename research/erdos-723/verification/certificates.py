"""Check the deposited A1/A2 formula extensions, symmetry data for A1, and DRAT proofs."""
import argparse
import itertools
import subprocess
from pathlib import Path


def canonical_a1(record, lab):
    words = record.split()
    if len(words) != 32 or words[0] != b"a" or words[-1] != b"0":
        raise ValueError("invalid six-row A1 assignment")
    permutation = list(map(int, lab.split()))
    if (len(permutation) != 25 or sorted(permutation[:6]) != list(range(6)) or
            sorted(permutation[6:]) != list(range(6, 25))):
        raise ValueError("labelling does not permute rows and columns")
    rows = [set() for _ in range(6)]
    for word in words[1:-1]:
        i, j = divmod(int(word) - 1, 100)
        if not (1 <= i <= 6 and 0 <= j < 19):
            raise ValueError("invalid incidence")
        rows[i - 1].add(j)
    if any(len(row) != 5 for row in rows):
        raise ValueError("wrong five-secant sizes")
    return tuple(tuple(p - 6 in rows[i] for p in permutation[6:]) for i in permutation[:6])


def check_a1_labels(root):
    representatives = set()
    for kind, expected in (("recorded", 66), ("rejected", 3300)):
        path = root / ("a1." + kind)
        with path.open("rb") as data, Path(str(path) + ".lab").open("rb") as labels:
            count = 0
            for record, lab in itertools.zip_longest(data, labels):
                if record is None or lab is None:
                    raise ValueError("missing assignment or labelling")
                matrix = canonical_a1(record, lab)
                if kind == "recorded":
                    representatives.add(matrix)
                elif matrix not in representatives:
                    raise ValueError("unmatched rejected matrix")
                count += 1
        if count != expected or len(representatives) != 66:
            raise ValueError("unexpected A1 catalogue")


def check_blocks(formulas, records, stem, a1):
    """Compare the suffix of the checked CNF with every full/rejected assignment, in order."""
    checked = formulas / (stem + ".check.cnf")
    with checked.open("rb") as target, (formulas / (stem + ".cnf")).open("rb") as base:
        target_header, base_header = target.readline().split(), base.readline().split()
        if len(target_header) != 4 or target_header[:2] != [b"p", b"cnf"] or target_header[:3] != base_header[:3]:
            raise ValueError(f"incompatible headers in {stem}")
        count = 0
        for clause in base:
            if clause != target.readline():
                raise ValueError(f"base formula mismatch in {stem}")
            count += 1
        if count != int(base_header[3]):
            raise ValueError(f"incorrect base clause count in {stem}")
        for kind in ("recorded", "rejected"):
            with (records / (stem + "." + kind)).open("rb") as handle:
                for line in handle:
                    if not a1 and kind == "recorded" and line.count(b" ") != 142:
                        continue
                    if not line.startswith(b"a ") or not line.endswith(b" 0\n"):
                        raise ValueError(f"invalid assignment in {stem}")
                    # The published files list the positive incidence variables in order.
                    block = b"-" + line[2:-3].replace(b" ", b" -") + b" 0\n"
                    if target.readline() != block:
                        raise ValueError(f"wrong blocking clause in {stem}")
                    count += 1
        if target.read(1) or count != int(target_header[3]):
            raise ValueError(f"wrong number of blocking clauses in {stem}")
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a1", type=Path)
    parser.add_argument("a2", type=Path)
    parser.add_argument("--drat-trim", type=Path, help="also replay all 67 refutations")
    args = parser.parse_args()
    check_a1_labels(args.a1)
    for n in range(67):
        formulas, records, stem = ((args.a2 / "cnf", args.a2 / "out", f"a2.{n}") if n
                                   else (args.a1, args.a1, "a1"))
        formula = check_blocks(formulas, records, stem, n == 0)
        if args.drat_trim:
            run = subprocess.run([args.drat_trim.resolve(), formula, records / (stem + ".proof")],
                                 capture_output=True)
            if run.returncode or b"s VERIFIED" not in run.stdout.splitlines():
                raise RuntimeError(f"unverified DRAT proof for {stem}")
        print(stem, flush=True)


if __name__ == "__main__":
    main()
