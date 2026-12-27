"""The formulas behind the bound 40 that are new in this paper: write them, compare hashes, solve them with CaDiCaL,
replay the certificates, and check that they cover all cases.

usage: python3 replay40.py [-j WORKERS] [--hash] [--whole] [--again] [--limit SECONDS] WHAT ...

WHAT is any of
  weight-41  two-18-15  ...  a part, by its name in parts.tsv
  weight-41:7  two-16-16:1-5 single formulas of a part or a range, by the number in rows/PART.tsv
  all                      all parts
  quick                    one formula of most parts, chosen because it was quick
  cover                    do the rows cover all cases of the proof? Nothing is solved
  state                    the same for the formulas that have been replayed so far, from the file replay40_done.tsv

A formula is an uncut formula, written by ../bound42/term44, twosided or onesided, together with unit clauses. The unit
clauses say which diagrams are used and which are not. rows/PART.tsv has the label -U330 for "the diagram 330 of the kind U
is not used" and +U330 for "is used", and in the parts with one side -3300 and +3300.
The labels are the only thing that the cover reads. So every row is checked: its labels must have one of these forms, with
diagrams that occur as names in the formula, and none may appear twice.

--hash compares the hash of the uncut formula and of every formula "uncut formula and unit clauses". Nothing is solved.
Without --whole the solver gets only the clauses that the list of the part names, and the unit clauses. If fewer clauses are
refuted, the whole formula is too, so the list need not be trusted. The column list of the table says which list it is. The
rows of one side that are marked "plus" or "long" get the clauses of a second or third list, and "whole" needs --whole. A satisfiable answer
with a list says nothing. --whole needs up to 5 GB of memory and more time. In both cases the hash of the whole formula is
computed again and compared with the table before anything is solved.
A row is good if the hash of its whole formula is the one in the table, the solver says that the formula is unsatisfiable, and
the checker accepts the certificate. Numbers of steps are printed and never compared: with the same formula, the same version
of the solver and the same seed another platform gives another certificate.
--sample N takes N random rows of each part that is named, or all if there are fewer, and --seed S another choice of them.
--chk replays the certificates with chk.cpp instead of ../es7.py. This is much faster.
-j is the number of formulas at a time (default 1), --limit the seconds for one run of the solver (default: no limit).
Results go to replay40_done.tsv in the current folder, with the hash of the whole formula and a hash of this script and of
the two checkers. What is in it is skipped, so the same command goes on where it was stopped. A result counts only if both hashes are
the present ones. --again does not skip anything.
"""
import argparse, base64, hashlib, itertools, json, lzma, pathlib, random, re, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).resolve().parent
DONE = pathlib.Path("replay40_done.tsv")
lock = threading.Lock()


def table(path):
    if not path.exists():
        return []
    head, *lines = [l.split("\t") for l in path.read_text().splitlines()]
    return [dict(zip(head, l)) for l in lines]


PARTS = {r["part"]: r for r in table(here / "parts.tsv")}


def rows(part):
    out = table(here / "rows" / f"{part}.tsv")
    if [r["number"] for r in out] != [str(i + 1) for i in range(len(out))] or len({r["sha256"] for r in out}) != len(out):
        sys.exit(f"rows/{part}.tsv: the numbers are not 1, 2, 3, ... or two rows have the same hash")
    return out


def labels(r, two):
    """The labels of a row. Anything that the cover could misread stops the program."""
    labs = [] if r["labels"] == "-" else r["labels"].split(",")
    good = len({x[1:] for x in labs}) == len(labs)
    for x in labs:
        m = re.fullmatch(r"[+-][UZ](\d{3})" if two else r"\+[01]000|[+-](\d{4})", x)
        good = good and bool(m) and all(d is None or d in PLACE or not two and (d in LARGE or d[3] == "0" and d[:3] in PLACE) for d in m.groups())
    if not good:
        sys.exit(f"row {r['number']} has labels that make no sense: {r['labels']}")
    return labs


# ---------------------------------------------------------------- the cover

# The 18 small diagrams that may be unused, without the last digit 0. 000 and 100 are always used.
SMALL = ["".join(map(str, d)) for d in sorted(((a, b, c) for a in range(4) for b in range(a + 1) for c in range(b + 1)),
                                              key=lambda d: (sum(d), d))][2:]
PLACE = {d: i for i, d in enumerate(SMALL)}
# The 30 names of one side that are not small. They end a five-cup (first digit 4) or a five-cap (last digit positive), not both.
LARGE = {f"{a}{b}{c}{d}" for a in range(5) for b in range(a + 1) for c in range(b + 1) for d in range(c + 1) if (a == 4) != (d > 0)}
assert len(SMALL) == 18 and len(LARGE) == 30


def transposed(d):
    """The exchange of all signs exchanges the two coordinates of a diagram."""
    return "".join(str(sum(int(x) >= k for x in d)) for k in (1, 2, 3))


def cover_two(kind, lists):
    """kind = (p, z, c1, c2). Cases: the 20-p unused diagrams of the kind U and the 20-z of the kind Z. (covered, all)"""
    p, z, c1, c2 = kind
    # The third point has the diagram 110 or 200. This is used only if there are middle points.
    third = c1 or c2
    sides = [[s for s in itertools.combinations(range(18), 20 - k) if not (third and {PLACE["110"], PLACE["200"]} <= set(s))]
             for k in (p, z)]
    has = [[sum(1 << i for i, s in enumerate(side) if d in s) for d in range(18)] for side in sides]
    full = [(1 << len(side)) - 1 for side in sides]
    matrix = [0] * len(sides[0])
    for labs in lists:
        labs = [(x[0], x[1], x[2:]) for x in labs]
        images = [labs]
        if c1 == c2:  # the exchange of all signs, which also exchanges the middle points of the two signs
            images += [[(a, b, transposed(d)) for a, b, d in l] for l in images]
        if p == z:  # the reversal
            images += [[(a, "Z" if b == "U" else "U", d) for a, b, d in l] for l in images]
        for l in images:
            m = list(full)
            for a, b, d in l:
                k = "UZ".index(b)
                m[k] &= has[k][PLACE[d]] if a == "-" else full[k] & ~has[k][PLACE[d]]
            i = 0
            while m[0]:
                if m[0] & 1:
                    matrix[i] |= m[1]
                m[0] >>= 1
                i += 1
    return sum(bin(x).count("1") for x in matrix), len(sides[0]) * len(sides[1])


EVERY = (1 << (1 << 18)) - 1
HAS = []  # HAS[d]: the sets of small diagrams, as numbers of 18 bits, that contain d. One bit for each set
for _d in range(18):
    _block, _width = ((1 << (1 << _d)) - 1) << (1 << _d), 2 << _d
    while _width < 1 << 18:
        _block |= _block << _width
        _width *= 2
    HAS.append(_block)


def marks(lists):
    """The sets of unused small diagrams for which every choice of the used large diagrams agrees with one of the lists of
    labels. Lists without large diagrams: the sets that agree with one of them."""
    groups = {}  # {labels with large diagrams: the sets that agree with the other labels}
    for labs in lists:
        m, large = EVERY, []
        for x in labs:
            if x[1:] in LARGE:
                large.append(x)
            elif x[1:] not in ("0000", "1000"):  # these two are used in every case
                m &= HAS[PLACE[x[1:4]]] if x[0] == "-" else EVERY & ~HAS[PLACE[x[1:4]]]
        large = frozenset(large)
        groups[large] = groups[large] | m if large in groups else m
    return both(groups)


def both(groups):
    """Choose a large diagram. A set counts if it does when the diagram is used and when it is not used."""
    if set(groups) <= {frozenset()}:
        return groups.get(frozenset(), 0)
    seen = groups.get(frozenset(), 0)
    d = min(max(groups, key=len), key=lambda x: x[1:])[1:]
    out = EVERY
    for sign, other in ("+-", "-+"):
        part = {}
        for large, m in groups.items():
            if other + d not in large:
                large = large - {sign + d}
                part[large] = part[large] | m if large in part else m  # no copy, to save memory
        out &= both(part)
        if not out & ~seen:
            break
    return seen | out


def holes_of(names):
    """The sets of unused small diagrams that contain all these names."""
    m = EVERY
    for d in names.split():
        m &= HAS[PLACE[d]]
    return m


def mirror(names):
    return " ".join(transposed(d) for d in names.split())


def impossible():
    """The sets of unused small diagrams that cannot occur, by the lemma "small diagrams that exclude each other"."""
    bad = holes_of("110 200")                                              # (H1) the third point
    none = holes_of("220 210")                                             # (H2) the fourth and the fifth point
    bad |= none & holes_of("200 111") | none & holes_of("110 300")
    bad |= none & holes_of("300 111") & ~holes_of("320 310") & ~holes_of("221 211")
    for unused, used in (("300 210 111", "310 211"), ("210 111 200", "211"),
                         ("310 211 300 210 111 110", "311"), ("320 310 211 300 111 110", "311")):  # (H3)
        for a, b in ((unused, used), (mirror(unused), mirror(used))):
            m = holes_of(a)
            for d in b.split():
                m &= EVERY & ~HAS[PLACE[d]]
            bad |= m
    return bad


def small_cases(u):
    """The sets of unused small diagrams if exactly u are used. 000 and 100 are used."""
    return sum(1 << s for s in range(1 << 18) if bin(s).count("1") == 20 - u) & ~BAD


BAD = impossible()


def members(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def first(s, k):
    """The first k unused diagrams of the set s in the order of the paper, as a set."""
    out = 0
    for i in ORDER:
        if s >> i & 1:
            out |= 1 << i
            k -= 1
            if not k:
                return out


ORDER = [PLACE[x] for x in "333 332 331 322 330 321 222 320 311 221 310 220 211 300 210 111 200 110".split()]
LISTS = {"41": (6, range(3, 15)), "42": (5, [15])}  # weight: named unused diagrams of a position, numbers of small points


def positions(sets, k):
    return {first(s, k) for s in members(sets)}


def least_points(text):
    """"one 32- 0-10" in the column about: at least 32 points, at most 10 of them small."""
    return int(text.split()[1].rstrip("-"))


def splits():
    """All cases (p, z, a, b) of the proof for 41 points: p points up to y that end no five-chain, z points outside Y, and
    a + b middle points, a of one sign and b of the other one. After a reversal p >= z, and after an exchange of signs a >= b."""
    for p in range(4, 21):
        for z in range(4, p + 1):
            m = 41 - p - z
            for a in range((m + 1) // 2, m + 1):
                yield p, z, a, m - a


def open_splits(closed_two, one_side):
    """The cases that are not covered. one_side: is |Y| >= 27 excluded? A type (p,z;a,b) closes every case that
    contains it, also after the reversal."""
    bad = []
    for p, z, a, b in splits():
        if one_side and 41 - z >= 27:
            continue
        if not any(P <= x and Z <= y and A <= a and B <= b or P <= x and Z <= y and A <= b and B <= a
                   for P, Z, A, B in closed_two for x, y in ((p, z), (z, p))):
            bad.append((p, z, a, b))
    return bad


def coverage(done=None):
    """done = None: all rows of the ledger, otherwise the rows in this set. Return
    {part: (cases, covered)} for the two lists of one side, where a case is a position,
    {(p, z, c, d): (cases, covered, parts)} for the types, and {part: (sets, covered)} for the other encoding of one side."""
    one, two, other = {}, {}, {}
    for name, r in PARTS.items():
        kind, *what = r["about"].split()
        if kind in ("two", "weight"):
            t44 = {"41": "W 41 U 0 14", "42": "W 42 U 0 15"}.get(what[0])
            right = ("twosided", "OUT " + " ".join(what)) if kind == "two" else ("term44", f"4 4 7 20 OUT CUP SIG2 NOBOTH {t44} RC 23 RA 25")
            if (r["program"], r["parameters"]) != right:
                sys.exit(f"parts.tsv: the parameters of {name} do not belong to {r['about']}")
        lists = [labels(x, kind == "two") for x in rows(name) if done is None or (name, x["number"], x["sha256"]) in done]
        if kind == "two":
            parts, all_ = two.setdefault(tuple(int(x) for x in what), ([], []))
            parts.append(name)
            all_ += lists
        elif kind == "weight":
            k, small = LISTS[what[0]]
            want = 0
            for u in small:
                want |= small_cases(u)
            need = positions(want, k)
            one[name] = len(need), len(need - positions(want & ~marks(lists), k))
        else:
            n, seen, want = least_points(r["about"]), marks(lists), 0
            for u in range(3, 42 - n + 1):
                want |= small_cases(u)
            other[name] = bin(want).count("1"), bin(want & seen).count("1")
    return one, {k: (*cover_two(k, l)[::-1], p) for k, (p, l) in two.items()}, other


def one_side_closed(one):
    """Both lists are needed, and all their positions."""
    return {"weight-41", "weight-42"} <= set(one) and all(a == b for a, b in one.values())


def cover(done=None):
    one, two, other = coverage(done)
    print("One side, |Y| >= 27. A case is a position that the lemma on small diagrams does not exclude.")
    for name, (cases, hit) in one.items():
        print(f"  {name}: {hit} of {cases} positions{'' if hit == cases else ', NOT CLOSED'}")
    for name, (cases, hit) in other.items():
        print(f"  another encoding, {name}: {hit} of {cases} sets of unused diagrams, not needed for the proof")
    print("Two sides.")
    for kind, (cases, hit, parts) in two.items():
        print(f"  type {kind}: {hit} of {cases} cases{'' if hit == cases else ', NOT CLOSED'}. " + ", ".join(parts), flush=True)
    bad = open_splits([k for k, v in two.items() if v[0] == v[1]], one_side_closed(one))
    print(f"Cases of the proof that are left open: {len(bad)}")
    for p, z, a, b in bad[:12]:
        print(f"  {p} + {z} points and {a} + {b} middle points, |Y| = {41 - z}")
    if len(bad) > 12:
        print("  ...")
    print("The rows cover all cases." if not bad else "THE BOUND 40 DOES NOT FOLLOW FROM THESE ROWS.")
    return not bad


# ---------------------------------------------------------------- the formulas

def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22):
            h.update(b)
    return h.hexdigest()


def names_of(path):
    """The variable of each label. The files have "3300 21" from onesided and twosided and "occ 21 19 3 3 0 0" from term44."""
    names = {}
    for l in open(path):
        l = l.split()
        if len(l) == 2:
            names[l[0]] = int(l[1])
        elif l[0] == "occ":
            names["".join(l[3:])] = int(l[1])
    return names


def source(program):
    """term44 is the program for the older formulas."""
    return here.parent / "bound42/term44.cpp" if program == "term44" else here / f"{program}.cpp"


class Uncut:
    """The uncut formula of a part, written once and compared with parts.tsv."""

    def __init__(self, name, d, some, short):
        """some: the rows that will be needed. The hash of the whole formula of each is computed and kept in self.found.
        short: keep only the clauses of the list."""
        r = PARTS[name]
        self.path = d / f"{name}.cnf"
        exe = d / r["program"]
        if not exe.exists():
            subprocess.run(["c++", "-std=c++17", "-O2", "-w", source(r["program"]), "-o", exe], check=True)
        subprocess.run([exe, *[self.path if x == "OUT" else x for x in r["parameters"].split()]], check=True)
        with open(self.path, "rb") as f:
            self.head = f.readline()
        self.variables, count = self.head.split()[2:]
        self.count = int(count)
        if [self.variables.decode(), count.decode()] != [r["variables"], r["clauses"]] or sha(self.path) != r["sha256"]:
            sys.exit(f"the uncut formula of {name} is not the one in parts.tsv")
        print(f"{name}: the uncut formula has the hash of parts.tsv", flush=True)
        self.two = r["about"].startswith("two")
        self.names = names_of(f"{self.path}.map")
        self.found = {x["number"]: h for x, h in self.hashes(some)}
        numbers = clause_list(r["list"], self.count) if short else None
        self.short = numbers is not None
        if numbers is not None:
            want, lists = {x.get("list") for x in some}, {"short": set(numbers)}
            if want & {"plus", "long"}:
                lists["plus"] = lists["short"] | set(clause_list("plus.txt", 0))
                lists["long"] = lists["plus"] | set(clause_list("long.txt", 0))
            if "fixed" in want:
                lists["fixed"] = set(clause_list(f"{name}-fixed.txt", 0))
            keep, lines = set().union(*lists.values()), {}
            with open(self.path, "rb") as f:
                f.readline()
                for i, l in enumerate(f):
                    if i in keep:
                        lines[i] = l
            assert len(lines) == len(keep)
            self.files = {}
            for k, keep in lists.items():
                path = self.path.with_suffix(f".{k}")
                path.write_bytes(self.head + b"".join(lines[i] for i in sorted(keep)))
                self.files[k] = path, len(keep)
            self.files["grown"] = self.files["short"]
            self.path.unlink()

    def units(self, r):
        return [(-1 if x[0] == "-" else 1) * self.names[x[1:]] for x in labels(r, self.two)]

    def header(self, units, count=None):
        # without unit clauses the header stays as the program has written it
        return b"p cnf %s %d\n" % (self.variables, (count or self.count) + len(units)) if units else self.head

    def write(self, r, out):
        units = self.units(r)
        path, count = self.files[r["list"]] if self.short else (self.path, self.count)
        with open(path, "rb") as f, open(out, "wb") as o:
            f.readline()
            o.write(self.header(units, count))
            shutil.copyfileobj(f, o, 1 << 22)
            o.write(b"".join(b"%d 0\n" % x for x in units))

    def hashes(self, some):
        """The hash of the whole formula for each row. The common part is read once for each number of unit clauses."""
        common = {}
        for r in some:
            u = self.units(r)
            if len(u) not in common:
                h = hashlib.sha256(self.header(u))
                with open(self.path, "rb") as f:
                    f.readline()
                    while b := f.read(1 << 22):
                        h.update(b)
                common[len(u)] = h
            h = common[len(u)].copy()
            h.update(b"".join(b"%d 0\n" % x for x in u))
            yield r, h.hexdigest()


def clause_list(entry, count):
    """The numbers of the clauses, counted from 0 without the header. The file has a word, its name, and base85 of xz of the
    gaps between the numbers, seven bits in a byte, the lowest first. A byte of 128 or more is not the last of its gap.
    The entry "term.txt+100" in parts.tsv means: the clauses in the file and all clauses from number 100 on."""
    if entry == "-":
        return None
    entry, _, rest = entry.partition("+")
    word, part, *text = (here / "lists" / entry).read_text().split()
    if (word, part + ".txt") != ("LIST40", entry):
        sys.exit(f"{entry} is not a list")
    numbers, n, gap, shift = [], -1, 0, 0
    for b in lzma.decompress(base64.b85decode("".join(text))):
        gap |= (b & 127) << shift
        shift += 7
        if b < 128:
            n += gap
            numbers.append(n)
            gap = shift = 0
    return numbers + list(range(int(rest), count)) if rest else numbers


def check(r, uncut, d, limit):
    """Return a pair (good, text)."""
    if uncut.found[r["number"]] != r["sha256"]:
        return False, "the hash of the whole formula differs from the table"
    if uncut.short and r.get("list") == "whole":
        return False, "this row was solved with all clauses, use --whole"
    with tempfile.TemporaryDirectory(dir=d) as t:
        cnf, lrat = pathlib.Path(t, "f.cnf"), pathlib.Path(t, "f.lrat")
        uncut.write(r, cnf)
        p = subprocess.run(["cadical", "--seed=0", "-q", "-n", *(["-t", str(limit)] if limit else []), "--lrat", "--no-binary",
                            cnf, lrat], capture_output=True, text=True)
        if p.returncode != 20:
            return False, {10: "satisfiable with the list, use --whole" if uncut.short else "SATISFIABLE",
                           0: "no answer in the time limit"}.get(p.returncode, f"the solver returned {p.returncode}")
        solved = sha(cnf)
        if (d / "chk").exists():
            p = subprocess.run([d / "chk", cnf, lrat], capture_output=True, text=True)
            word = p.stdout.split()
            if p.returncode or word[0] != "OK" or word[2] != solved:
                return False, "certificate rejected"
            steps = int(word[1])
        else:
            p = subprocess.run([sys.executable, "-I", here.parent / "es7.py", "replay", cnf, lrat], capture_output=True, text=True)
            p = json.loads(p.stdout) if p.returncode == 0 else {}
            if p.get("unsat_verified") is not True or p.get("cnf_sha256") != solved:
                return False, "certificate rejected"
            steps = p["derived_clauses"]
        same = " as in the ledger" if solved == r["solved"] else ""
        return True, f"unsatisfiable, certificate accepted, {steps} steps, solved formula {solved}{same}"


def select(what):
    jobs = {}
    for w in what:
        if w in ("all", "quick"):
            new = {k: [r for r in rows(k) if w == "all" or r["quick"] == "yes"] for k in PARTS}
        else:
            name, _, part = w.partition(":")
            a, _, b = part.partition("-")
            if name not in PARTS or part and not (a.isdigit() and (b or a).isdigit()):
                sys.exit(f"nothing is called {w}, see --help")
            new = {name: [r for r in rows(name) if not part or int(a) <= int(r["number"]) <= int(b or a)]}
        for k, some in new.items():
            old = jobs.setdefault(k, [])
            old += [r for r in some if r not in old]
    return {k: v for k, v in jobs.items() if v}


CHECKER = hashlib.sha256(b"".join(x.read_bytes() for x in (pathlib.Path(__file__), here.parent / "es7.py", here / "chk.cpp"))).hexdigest()[:16]


def finished(kind):
    lines = [l.split("\t") for l in DONE.read_text().splitlines()] if DONE.exists() else []
    return {tuple(l[1:4]) for l in lines if len(l) == 6 and l[0] == kind and l[4] == CHECKER}


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("-j", type=int, default=1)
    a.add_argument("--limit", type=int, default=0)
    a.add_argument("--sample", type=int, default=0)
    a.add_argument("--seed", type=int, default=0)
    for x in ("hash", "whole", "again", "chk"):
        a.add_argument("--" + x, action="store_true")
    a.add_argument("what", nargs="+")
    a = a.parse_args()
    good_cover = True
    for w in [w for w in a.what if w in ("cover", "state")]:
        good_cover &= cover(None if w == "cover" else finished("replay"))
    kind = "hash" if a.hash else "replay"
    total = bad = 0
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        if a.chk:
            subprocess.run(["c++", "-std=c++17", "-O2", "-w", here / "chk.cpp", "-o", d / "chk"], check=True)
        for name, some in select([w for w in a.what if w not in ("cover", "state")]).items():
            if a.sample:
                some = [r for r in some if a.whole or r["list"] != "whole" or PARTS[name]["list"] == "-"]
                some = random.Random(f"{a.seed} {name}").sample(some, min(a.sample, len(some)))
            done = set() if a.again else finished(kind)
            left = [r for r in some if (name, r["number"], r["sha256"]) not in done]
            if len(left) < len(some):
                print(f"{name}: {len(some) - len(left)} of {len(some)} are in {DONE} and are skipped")
            if not left:
                continue
            total += len(left)
            uncut = Uncut(name, d, left, not (a.hash or a.whole))

            def note(r, text):
                with lock, open(DONE, "a") as o:
                    o.write("\t".join([kind, name, r["number"], uncut.found[r["number"]], CHECKER, text]) + "\n")

            if a.hash:
                for r in left:
                    if uncut.found[r["number"]] == r["sha256"]:
                        note(r, "equal hash")
                    else:
                        bad += 1
                        print(f"{name}:{r['number']}: the hash differs from the table")
                print(f"{name}: {len(left)} hashes compared", flush=True)
            else:
                def one(r):
                    good, text = check(r, uncut, d, a.limit)
                    if good:
                        note(r, text)
                    with lock:
                        print(f"{name}:{r['number']}: {'' if good else 'NOT REFUTED, '}{text}", flush=True)
                    return good
                with ThreadPoolExecutor(a.j) as pool:
                    bad += list(pool.map(one, left)).count(False)
            for x in d.glob(f"{name}.*"):
                x.unlink()
    if total:
        print(f"{total - bad} of {total} checks are good.")
    sys.exit(bad > 0 or not good_cover)


if __name__ == "__main__":
    main()
