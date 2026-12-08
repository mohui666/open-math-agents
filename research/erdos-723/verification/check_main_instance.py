"""Reconstruct and check a published main-search CNF for one specified A2."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def write_formula(root, case, blocks, ident, output, recorded):
    stem = f"{case}.{blocks}"
    name = f"{stem}.{ident}"
    aux = (root / "a2clauses" / str(case) / (name + ".a2clauses")).read_bytes().splitlines(keepends=True)
    comment = aux[-1].split()
    if len(comment) < 7 or comment[0] != b"c" or comment[6].rstrip(b";") != b"vars":
        raise ValueError("missing published variable count")
    if any(line.strip() == b"0" for line in aux[:-1]):
        raise ValueError("this input was eliminated by the authors' separate partial-isomorphism rule")
    if any(not line.rstrip().endswith(b" 0") for line in aux[:-1]):
        raise ValueError("invalid additional clause")
    extra = []
    if recorded:
        if recorded.name != name + ".recorded":
            raise ValueError("recorded solutions must have the same case, blocks, and A2 index")
        with recorded.open("rb") as solutions:
            for solution in solutions:
                fields = solution.split()
                if len(fields) < 3 or fields[0] != b"a" or fields[-1] != b"0":
                    raise ValueError("invalid partial solution")
                negated = [-int(v) for v in fields[1:-1]]
                if any(not 0 < abs(v) <= int(comment[5]) for v in negated):
                    raise ValueError("invalid assumption variable")
                extra.append((" ".join(map(str, negated)) + " 0\n").encode())
    base = root / "base-cnf" / str(case) / (stem + ".base-cnf")
    with base.open("rb") as source, output.open("wb") as target:
        header = source.readline().split()
        if len(header) != 4 or header[:2] != [b"p", b"cnf"]:
            raise ValueError("invalid base formula header")
        count = int(header[3]) + len(aux) - 1 + len(extra)
        target.write(b"p cnf %d %d\n" % (int(comment[5]), count))
        shutil.copyfileobj(source, target)
        target.writelines(aux)
        target.writelines(extra)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("paper", type=int)
    parser.add_argument("blocks", help="published block pattern and column count, e.g. 1011110-52")
    parser.add_argument("a2", type=int, help="zero-based A2 record index")
    parser.add_argument("cadical", type=Path)
    parser.add_argument("drat_trim", type=Path)
    parser.add_argument("--recorded", type=Path, help="block the solutions in this matching .recorded file")
    parser.add_argument("--seconds", type=int, help="CaDiCaL wall-clock limit")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        formula = Path(tmp) / "input.cnf"
        proof = Path(tmp) / "proof.drat"
        write_formula(args.directory, args.paper, args.blocks, args.a2, formula, args.recorded)
        limits = ["-t", str(args.seconds)] if args.seconds is not None else []
        solver = subprocess.run([args.cadical.resolve(), "-q", *limits, formula, proof],
                                stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        if solver.returncode == 20:
            checks = subprocess.run([args.drat_trim.resolve(), formula, proof], capture_output=True)
            if checks.returncode or b"s VERIFIED" not in checks.stdout.splitlines():
                raise RuntimeError("DRAT refutation did not verify")
            status = "verified"
        elif solver.returncode in (0, 10):
            status = "undecided" if solver.returncode == 0 else "satisfiable"
        else:
            raise RuntimeError(solver.stderr.decode()[-500:])
        print(json.dumps(dict(paper=args.paper, blocks=args.blocks, a2=args.a2, status=status,
                              cnf_sha256=hashlib.sha256(formula.read_bytes()).hexdigest())))


if __name__ == "__main__":
    main()
