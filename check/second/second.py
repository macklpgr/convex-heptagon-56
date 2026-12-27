"""The second encoding of a part of weight 41, by AI systems of James Robert Brisbourne.

usage: python3 second.py          which positions of weight 41 do the rows close? Nothing is solved
       python3 second.py --hash   writes the uncut formula with w46.cpp and compares its hash (460 MB of temporary disk)
"""
import hashlib, pathlib, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(here.parent / "bound40"))
import replay40 as r

HASH = "09d6269f08a4a12d80937204066e756bad16d2cadcc10e83d95333b191388068"
HEADERS = "algorithm array cstdint cstdio cstdlib cstring iostream map set sstream string vector".split()

if "--hash" in sys.argv:
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        (d / "bits").mkdir()  # the program includes bits/stdc++.h, which not every compiler has
        (d / "bits/stdc++.h").write_text("".join(f"#include <{h}>\n" for h in HEADERS))
        subprocess.run(["c++", "-std=c++17", "-O2", "-w", "-I", d, here / "w46.cpp", "-o", d / "w46"], check=True)
        subprocess.run([d / "w46", d / "b41.cnf", "-", "41", "23", "25", "0", "0", "14"], check=True)
        good = r.sha(d / "b41.cnf") == HASH
    print("equal hash" if good else "THE HASH DIFFERS")
    sys.exit(not good)

table = r.table(here / "rows.tsv")
seen = r.marks([r.labels(x, False) for x in table])
every = sum(1 << s for s in range(1 << 18) if bin(s).count("1") >= 6)  # all sets with at least six unused diagrams
need = 0
for u in range(3, 15):
    need |= r.small_cases(u)
for name, sets in ("all positions of weight 41", every), ("those that the lemma on small diagrams leaves", need):
    p = r.positions(sets, 6)
    print(f"{name}: {len(p - r.positions(sets & ~seen, 6))} of {len(p)} closed by {len(table)} rows")
print(sum(int(x["steps"]) for x in table), "steps")
