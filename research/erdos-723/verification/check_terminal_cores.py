"""Translate a clause core and its RUP hints to propositional Lean proof terms."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path


def dimacs(path):
    with path.open() as f:
        header = f.readline().split()
        if len(header) != 4 or header[:2] != ["p", "cnf"]:
            raise ValueError("missing DIMACS header")
        data = []
        for line in f:
            fields = list(map(int, line.split()))
            if fields[-1] != 0 or any(not 0 < abs(x) <= int(header[2]) for x in fields[:-1]):
                raise ValueError("invalid literal")
            data.append(fields[:-1])
        if len(data) != int(header[3]):
            raise ValueError("incorrect clause count")
        return data


def proposition(literal):
    return ("P " if literal > 0 else "¬ P ") + str(abs(literal))


def clause_type(clause):
    return " → ".join([*(f"({proposition(-lit)})" for lit in clause), "False"])


def generate(core, trace, outfile, namespace):
    clauses = dict(enumerate(dimacs(core), 1))
    initial = len(clauses)
    with outfile.open("w") as lean, trace.open() as lrat:
        def emit(text):
            print(text, file=lean)
        emit(f"import Init.Classical\nset_option maxRecDepth 8192\nset_option linter.unusedVariables false\nnamespace {namespace}")
        emit("structure Constraints (P : Nat → Prop) : Prop where")
        for i, clause in clauses.items():
            emit(f"  c{i} : {clause_type(clause)}")
        done = False
        for line in lrat:
            fields = line.split()
            if fields[1] == "d":
                for num in fields[2:-1]:
                    del clauses[int(num)]
                continue
            step = int(fields[0])
            split = fields.index("0")
            target = list(map(int, fields[1:split]))
            hints = list(map(int, fields[split + 1:-1]))
            if done or fields[-1] != "0" or step in clauses:
                raise ValueError("malformed proof")
            name = "impossible" if not target else f"r{step}"
            bind = " ".join(f"(h{i} : {proposition(-v)})" for i, v in enumerate(target))
            emit(f"{'private ' if target else ''}theorem {name} (P : Nat → Prop) (f : Constraints P) {bind} : False :=")
            known = {-v: f"h{i}" for i, v in enumerate(target)}
            conflict = False
            for m, hint in enumerate(hints):
                clause = clauses[hint]
                if any(lit in known for lit in clause):
                    continue
                missing = [lit for lit in clause if -lit not in known]
                if len(missing) > 1:
                    raise ValueError(f"nonunit hint {hint} at step {step}")
                head = f"f.c{hint}" if hint <= initial else f"r{hint} P f"
                args = [known.get(-lit, "t") for lit in clause]
                apply = " ".join([head, *args])
                if not missing:
                    emit("  " + apply)
                    conflict = True
                    break
                lit = missing[0]
                proof = (f"Classical.byContradiction (fun t => {apply})" if lit > 0
                         else f"fun t => {apply}")
                emit(f"  let u{m} : {proposition(lit)} := {proof}")
                known[lit] = f"u{m}"
            if not conflict:
                raise ValueError(f"missing conflict at step {step}")
            clauses[step] = target
            done = not target
        if not done:
            raise ValueError("no final empty clause")
        emit(f"#print axioms impossible\nend {namespace}")


def verify_inputs(folder, source):
    # DRAT-trim may reorder literals, but each core clause must come from the
    # deposited formula or from this exact row of the deposited assumption file.
    cores = []
    for i in range(4):
        cores.append({tuple(sorted(c)) for c in dimacs(folder / f"{i}.cnf")})
    want = set.union(*cores)
    formula, = source.glob("*.final-cnf")
    def digest(path):
        h = hashlib.sha256()
        with path.open("rb") as f:
            for b in iter(lambda: f.read(1 << 20), b""):
                h.update(b)
        return h.hexdigest()
    record, = [v for v in json.loads((folder.parent / "final.json").read_text()) if v["paper"] == 49]
    assumptions = source / "49.assums"
    if digest(formula) != record["formula_sha256"] or digest(assumptions) != record["assumptions_sha256"]:
        raise ValueError("terminal input fingerprint mismatch")
    with formula.open() as f:
        next(f)
        for line in f:
            clause = tuple(sorted(map(int, line.split()[:-1])))
            want.discard(clause)
    rows = assumptions.read_text().splitlines()
    if len(rows) != len(cores):
        raise ValueError("expected four final assumptions")
    for i, line in enumerate(rows):
        fields = line.split()
        if fields[0] != "a" or fields[-1] != "0":
            raise ValueError("invalid assumptions")
        units = {(int(v),) for v in fields[1:-1]}
        if (cores[i] & want) - units:
            raise ValueError(f"core {i} uses a clause outside its formula and its own assumptions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="final-cnf/49 from the authors' archive")
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    parser.add_argument("--case", type=int, choices=range(4))
    parser.add_argument("--keep", type=Path, help="save the generated .lean files in this directory")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent / "terminal49"
    verify_inputs(folder, args.source)
    with tempfile.TemporaryDirectory() as tmp:
        out = args.keep or Path(tmp)
        out.mkdir(parents=True, exist_ok=True)
        for i in range(4) if args.case is None else [args.case]:
            name = f"OrderTenTerminal49_{i}"
            target = out / (name + ".lean")
            generate(folder / f"{i}.cnf", folder / f"{i}.lrat", target, name)
            run = subprocess.run([args.lean, target], capture_output=True, text=True)
            if run.returncode:
                raise RuntimeError(run.stdout[-1600:] + run.stderr[-500:])
            axioms = re.search(r"depends on axioms:\s*\[([^]]*)\]", run.stdout)
            if (not axioms or not set(axioms[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}):
                raise RuntimeError("missing or unexpected axiom report")
            print(f"paper 49, assumption {i}: Lean kernel checked", flush=True)


if __name__ == "__main__":
    main()
