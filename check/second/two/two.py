"""Second encodings of three types with two sides, by AI systems of James Robert Brisbourne and Josh McStay.

usage: python3 two.py          do the rows cover all cases? Nothing is solved
       python3 two.py --hash   writes the uncut formula for (16,16;0,0) with cell3.cpp and compares its hash (250 MB of temporary disk)

The count is written from the definition of a case in the paper and uses no other program of this folder.
"""
import hashlib, itertools, pathlib, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
HASH = "bbb9e270120a0978ddbcc6226348708596b77cc7f9643245a0dafa664dd42db0"
HEADERS = "algorithm array cstdint cstdio cstdlib cstring iostream map set sstream string vector".split()
# type, table, numbers of points of the two sides, is the exchange of the two sides used
TYPES = [("(16,16;0,0)", "rows-16-16.tsv", 16, 16, True), ("(18,15;3,0)", "rows-18-15.tsv", 18, 15, False), ("(17,15;5,4)", "rows-17-15.tsv", 17, 15, False)]
# the 18 diagrams that can be unused. 000 and 100 are always used
NAMES = [d for d in map("".join, itertools.product("0123", repeat=3)) if d[0] >= d[1] >= d[2] and d not in ("000", "100")]


def choices(points):
    """The sets of unused names of one side if exactly this number of points is chosen."""
    return [frozenset(s) for s in itertools.combinations(NAMES, 20 - points)]


def agree(labels, side, sets):
    """The sets that agree with the labels of one side, as a number with one bit for each set."""
    out = (1 << len(sets)) - 1
    for x in labels:
        if x[1] == side:
            out &= HAS[len(sets)][x[2:]] if x[0] == "-" else ~HAS[len(sets)][x[2:]]
    return out


def bits(m):
    while m:
        yield (m & -m).bit_length() - 1
        m &= m - 1


if "--hash" in sys.argv:
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        (d / "bits").mkdir()  # the program includes bits/stdc++.h, which not every compiler has
        (d / "bits/stdc++.h").write_text("".join(f"#include <{h}>\n" for h in HEADERS))
        subprocess.run(["c++", "-std=c++17", "-O2", "-w", "-I", d, here / "cell3.cpp", "-o", d / "cell3"], check=True)
        subprocess.run([d / "cell3", d / "f.cnf", "16", "16", "0"], check=True, stdout=subprocess.DEVNULL)
        h = hashlib.sha256()
        with open(d / "f.cnf", "rb") as f:
            while b := f.read(1 << 22):
                h.update(b)
    print("equal hash" if h.hexdigest() == HASH else "THE HASH DIFFERS")
    sys.exit(h.hexdigest() != HASH)

bad = 0
for name, table, p, z, exchange in TYPES:
    first, second = choices(p), choices(z)
    HAS = {len(s): {d: sum(1 << i for i, x in enumerate(s) if d in x) for d in NAMES} for s in (first, second)}
    rows = [l.split("\t") for l in (here / table).read_text().splitlines()[1:]]
    seen = [0] * len(first)
    for r in rows:
        labels = r[1].split(",")
        assert len({x[1:] for x in labels}) == len(labels) and all(x[0] in "+-" and x[1] in "UZ" and x[2:] in NAMES for x in labels)
        for u, v in [("U", "Z"), ("Z", "U")][:1 + exchange]:
            m = agree(labels, v, second)
            for i in bits(agree(labels, u, first)):
                seen[i] |= m
    # by (4) and (B3) the third point of each side has the diagram 110 or 200. With middle points the other cases are left out, as in the paper
    good = [[i for i, s in enumerate(side) if exchange or not {"110", "200"} <= s] for side in (first, second)]
    mask = sum(1 << i for i in good[1])
    cases, hit = len(good[0]) * len(good[1]), sum(bin(seen[i] & mask).count("1") for i in good[0])
    bad += hit != cases
    print(f"{name}: {hit} of {cases} cases, {len(rows)} rows, {sum(int(r[2]) for r in rows)} steps{'' if hit == cases else ', NOT CLOSED'}")
sys.exit(bad > 0)
