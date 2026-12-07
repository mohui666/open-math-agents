"""Build a native checker and replay the two 7 by 7 strategy certificates."""
import argparse
import gzip
import os
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.33.1"


def check_lean(build, policies):
    source = HERE / "Replay.lean"
    generated = build / "Replay.c"
    binary = build / ("Replay.exe" if os.name == "nt" else "Replay")
    elan = ["elan", "run", TOOLCHAIN]
    subprocess.run([*elan, "lean", f"--root={HERE}", "-c", generated, source], check=True)
    subprocess.run([*elan, "leanc", "-O3", "-o", binary, generated], check=True)
    runtime = os.environ.copy()
    if os.name == "nt":
        prefix = subprocess.check_output([*elan, "lean", "--print-prefix"], text=True).strip()
        runtime["PATH"] = str(Path(prefix) / "bin") + os.pathsep + runtime["PATH"]
    for side, policy in policies.items():
        subprocess.run([binary, side, policy], env=runtime, check=True)


def check_cpp(build, policies):
    compiler = os.environ.get("CXX") or next(
        (name for name in ("c++", "clang++", "g++", "cl") if shutil.which(name)), None
    )
    if not compiler:
        raise SystemExit("Set CXX to a C++17 compiler or run with --engine lean.")
    binary = build / ("verify.exe" if os.name == "nt" else "verify")
    source = HERE / "verify.cpp"
    if Path(compiler).stem.lower() in ("cl", "clang-cl"):
        command = [compiler, "/std:c++17", "/EHsc", "/O2", f"/Fe{binary}", source]
    else:
        command = [compiler, "-std=c++17", "-O3", "-o", binary, source]
    subprocess.run(command, cwd=build, check=True)
    for side, policy in policies.items():
        subprocess.run([binary, side, policy], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", choices=("lean", "cpp", "both"), default="lean")
    args = parser.parse_args()
    with TemporaryDirectory() as temporary:
        build = Path(temporary)
        policies = {}
        for side in ("lower", "upper"):
            raw = build / f"{side}.policy"
            with gzip.open(HERE / f"{raw.name}.gz", "rb") as src, raw.open("wb") as dst:
                shutil.copyfileobj(src, dst)
            policies[side] = raw
        if args.engine in ("lean", "both"):
            check_lean(build, policies)
        if args.engine in ("cpp", "both"):
            check_cpp(build, policies)
    print("Verified A394517(7) = 38 edges.", flush=True)


if __name__ == "__main__":
    main()
