"""Build the archived weight-19 terminal solver and proof checker on macOS or Linux."""
import argparse
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

MAPLESAT_REV = "ac31c285676c650b4aa8dbbea3d7d0a8c28cb25f"
MAC_STATS = """#include <sys/resource.h>
namespace Minisat {
double memUsedPeak() {
    struct rusage usage;
    getrusage(RUSAGE_SELF, &usage);
    return usage.ru_maxrss / (1024.0 * 1024.0);
}
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weight19", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    base = args.weight19.resolve() / "main"
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        temp = Path(td)
        # Extract the solver tree from the archived Git object without switching its checkout.
        archive = temp / "maplesat.tar"
        subprocess.run(["git", "-C", base / "maplesat", "archive", "-o", archive,
                        MAPLESAT_REV, "maplesat"], check=True)
        subprocess.run(["tar", "-xf", archive, "-C", temp], check=True)
        sources = ["simp/Main.cc", "simp/SimpSolver.cc", "core/Solver.cc",
                   "utils/Options.cc", "utils/System.cc"]
        if platform.system() == "Darwin":
            stats = temp / "macos_stats.cc"
            stats.write_text(MAC_STATS)
            sources.append(str(stats))
        subprocess.run([os.environ.get("CXX", "c++"), "-std=gnu++98", "-O3", "-DNDEBUG",
                        "-D__STDC_LIMIT_MACROS", "-D__STDC_FORMAT_MACROS", "-I.",
                        *sources, "-lz", "-o", temp / "terminal-solver"], cwd=temp / "maplesat", check=True)
        subprocess.run([os.environ.get("CC", "cc"), "-O2", base / "drat-trim-dir/drat-trim.c",
                        "-o", temp / "drat-trim"], check=True)
        shutil.copy2(temp / "terminal-solver", output / "maplesat")
        shutil.copy2(temp / "drat-trim", output / "drat-trim")


if __name__ == "__main__":
    main()
