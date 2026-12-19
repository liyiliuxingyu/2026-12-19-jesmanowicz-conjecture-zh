"""Reproduce the exact computations in Proof of Jeśmanowicz's conjecture.

Use Python 3.10 or later. No installation or network access is needed.
  python3 verify.py                 Main computation (Theorem 1.1)
  python3 verify.py --extended      Include Section 7 (Theorem 1.2)
  python3 verify.py --all --jobs 4  Include independent checks on four cores
The optional discovery script is separate and lists its own dependencies.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import difflib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CORE = ["constants.py", "verify_finite.py", "verify_certificates.py"]
SEARCH = ["extended_finite.py 9 26", "extended_finite.py 10 29",
          "extended_finite.py 11 29", "extended_finite.py 12 31"]
CHECKS = ["crosscheck_series.py", "crosscheck_finite.py", "check_z8.py"]


def run(job, expected, workers=1):
    name, *args = job.split()
    if name == "extended_finite.py":
        args.extend(["--jobs", str(workers)])
    cmd = [sys.executable, "-B", str(ROOT / name), *args]
    proc = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    actual = proc.stdout.strip().splitlines()
    if actual != expected[job]:
        diff = difflib.unified_diff(expected[job], actual, fromfile="expected",
                                    tofile="observed", lineterm="")
        raise ArithmeticError(f"Output mismatch for {job}\n" + "\n".join(diff))
    print(f"PASS  {job}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--extended", action="store_true", help="include the Runge extension")
    parser.add_argument("--cross-checks", action="store_true", help="include the independent checks")
    parser.add_argument("--all", action="store_true", help="run both additional groups")
    parser.add_argument("--jobs", type=int, default=1, help="maximum number of concurrent workers")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    parallel = CORE.copy()
    searches = []
    if args.extended or args.all:
        parallel.append("verify_extended.py")
        searches.extend(SEARCH)
    if args.cross_checks or args.all:
        parallel.extend(CHECKS)
    expected = json.loads((ROOT / "expected.json").read_text(encoding="utf-8"))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        work = [pool.submit(run, job, expected) for job in parallel]
        for future in work:
            future.result()
    # The longer finite searches partition the range of X among subprocesses.
    for job in searches:
        run(job, expected, args.jobs)
    print(f"All {len(parallel)+len(searches)} requested computations matched the recorded output.")


if __name__ == "__main__":
    main()
