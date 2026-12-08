"""Verify every recorded final-stage assumption set in Bright's Zenodo 4310317 archive."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def check_case(case_dir, solver, checker, temp_root):
    case = int(case_dir.name)
    formula, = case_dir.glob("*.final-cnf")
    assumptions = case_dir / f"{case}.assums"
    with tempfile.TemporaryDirectory(dir=temp_root) as scratch:
        proof = Path(scratch) / "incremental.drat"
        run = subprocess.run([solver, "-no-pre", f"-assumptions={assumptions}", formula, proof],
                             stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        if run.returncode != 20 or not proof.is_file():
            raise RuntimeError(f"MapleSAT failed for paper case {case}: {run.stderr[-300:]!r}")
        total = 0
        with proof.open("ab") as output, assumptions.open("rb") as source:
            for line in source:
                fields = line.split()
                if len(fields) < 3 or fields[0] != b"a" or fields[-1] != b"0":
                    raise ValueError(f"invalid assumptions at case {case}, row {total + 1}")
                clause = [-int(v) for v in fields[1:-1]]
                if 0 in clause:
                    raise ValueError("zero inside a set of assumptions")
                output.write((" ".join(map(str, clause)) + " 0\n").encode())
                total += 1
        if not total:
            raise ValueError(f"no assumptions in case {case}")
        log = Path(scratch) / "verify.log"
        with log.open("wb") as handle:
            verify = subprocess.run([checker, formula, proof, "-f"], stdout=handle, stderr=subprocess.STDOUT)
        # In forward mode this DRAT-trim version reports a checked sequence
        # without an empty clause with exit code 1. Each appended clause is the
        # negation of one assumption set. With no RAT steps every added clause
        # follows logically from the input, even after deletions.
        with log.open("rb") as handle:
            handle.seek(max(0, log.stat().st_size - 32768))
            last = handle.read()
        rup_only = re.search(rb"(?:^|[\r\n])c 0 RAT lemmas in core;", last) is not None
        incremental = (verify.returncode == 1 and rup_only and
                       b"all lemmas verified, but no conflict" in last)
        contradiction = (verify.returncode == 0 and b"s VERIFIED" in last)
        if not (incremental or contradiction) or b"failed at proof line" in last:
            raise RuntimeError(f"DRAT proof failed for paper case {case}: {last[-1200:]!r}")
        return dict(paper=case, assumption_sets=total, formula_sha256=sha256(formula),
                    assumptions_sha256=sha256(assumptions), verified=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="final-cnf directory from w19-main.7z")
    parser.add_argument("solver", type=Path, help="MapleSAT from the projplane_w19_main branch")
    parser.add_argument("checker", type=Path, help="drat-trim from the accompanying archive")
    parser.add_argument("output", type=Path, help="output JSON, written after all requested cases pass")
    parser.add_argument("--case", type=int, help="run one paper case")
    parser.add_argument("--temp", type=Path, help="directory for temporary proof files")
    args = parser.parse_args()
    folders = sorted((p for p in args.directory.iterdir() if p.is_dir()), key=lambda p: int(p.name))
    if args.case is not None:
        folders = [p for p in folders if int(p.name) == args.case]
    if not folders or (args.case is None and len(folders) != 18):
        raise ValueError("missing final-stage inputs")
    results = []
    for folder in folders:
        row = check_case(folder, args.solver.resolve(), args.checker.resolve(), args.temp)
        results.append(row)
        print(f"{row['paper']} {row['assumption_sets']} verified", flush=True)
    args.output.write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
