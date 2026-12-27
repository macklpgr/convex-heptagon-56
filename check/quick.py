"""A quick test of this folder. It takes some minutes, about 1 GB of memory and 1 GB of temporary disk space.

usage: python3 quick.py

It does the following and stops with an error if anything is not as expected.
  1. Do the rows of the ledger cover all cases? Nothing is solved.
  2. Write the uncut formula of three parts and compare the hashes of all their rows.
  3. Solve and replay one short row of each part that was not refuted whole.
This is a test and not a check of the proof. For the full check see README.md.
Needed: Python 3.9 or later, a C++17 compiler, CaDiCaL. Nothing is written into this folder.
"""
import pathlib, subprocess, sys, tempfile, time

here = pathlib.Path(__file__).resolve().parent
STEPS = [
    ("the cover", ["cover"]),
    ("the hashes of three parts", ["--hash", "weight-42", "two-18-15", "one-32"]),
    ("one row of most parts", ["quick"]),
]
start, bad = time.time(), 0
with tempfile.TemporaryDirectory() as d:
    for i, (what, words) in enumerate(STEPS, 1):
        print(f"\n--- {i}. {what}", flush=True)
        code = subprocess.run([sys.executable, "-B", here / "bound40/replay40.py", *words], cwd=d).returncode
        bad += code != 0
        print("ok" if code == 0 else "NOT OK", flush=True)
print(f"\n{len(STEPS) - bad} of {len(STEPS)} steps are ok, {time.time() - start:.0f} seconds.")
sys.exit(bad > 0)
