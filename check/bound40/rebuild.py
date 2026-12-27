"""Write the formula again that was solved for a row, for the rows whose formula had its own choice of clauses.

usage: python3 rebuild.py CLAUSE_NUMBERS [--solve] [--sample N] [--seed S] WHAT ...

CLAUSE_NUMBERS is the file clause_numbers.xz of the release of this repository. Its SHA-256 is in release_files.tsv and is
compared first. WHAT is a part (two-16-15-5-5) or a row or a range of rows of it (two-16-15-5-5:7, two-16-15-5-5:1-20).
For each row the script takes the clauses with these numbers from the uncut formula, adds the unit clauses, and compares the
hash with the column solved of the table. With --solve it also solves this formula and replays the certificate with es7.py.
--sample N takes N random rows of each part that is named.

The file is one xz stream of records. A record is a line "part hash list count bytes" and then so many bytes: the gaps between
the numbers as in the lists, see clause_list in replay40.py. If list is "-" the numbers are all clauses of the formula, otherwise
they come in addition to those of the list. Clauses are counted from 0, without the header.
"""
import argparse, hashlib, json, lzma, pathlib, random, subprocess, sys, tempfile

sys.dont_write_bytecode = True
import replay40 as r


def records(path, want):
    """{hash: (list, numbers)} for the hashes in want"""
    out = {}
    with lzma.open(path) as f:
        while line := f.readline():
            part, solved, base, count, size = line.decode().split()
            data = f.read(int(size))
            if (part, solved) in want:
                q, n, gap, shift = [], -1, 0, 0
                for b in data:
                    gap |= (b & 127) << shift
                    shift += 7
                    if b < 128:
                        n += gap
                        q.append(n)
                        gap = shift = 0
                assert len(q) == int(count)
                out[part, solved] = base, q
    return out


def base_list(name, part, count):
    if name == "-":
        return []
    main = r.clause_list(r.PARTS[part]["list"], count)
    return {"short": lambda: main, "plus": lambda: main + r.clause_list("plus.txt", 0),
            "fixed": lambda: r.clause_list(f"{part}-fixed.txt", 0)}[name]()


a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
a.add_argument("file")
a.add_argument("--solve", action="store_true")
a.add_argument("--sample", type=int, default=0)
a.add_argument("--seed", type=int, default=0)
a.add_argument("what", nargs="+")
a = a.parse_args()
known = {x["file"]: x["sha256"] for x in r.table(r.here / "release_files.tsv")}
if r.sha(a.file) != known["clause_numbers.xz"]:
    sys.exit("this file is not the one in release_files.tsv")
jobs = r.select(a.what)
found = records(a.file, {(p, x["solved"]) for p, some in jobs.items() for x in some})
bad = total = 0
for part, some in jobs.items():
    have = [x for x in some if (part, x["solved"]) in found]
    print(f"{part}: {len(have)} of {len(some)} rows have clause numbers", flush=True)
    if a.sample:
        have = random.Random(f"{a.seed} {part}").sample(have, min(a.sample, len(have)))
    if not have:
        continue
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        uncut = r.Uncut(part, d, have, False)
        lists = {}
        for x in have:
            base, new = found[part, x["solved"]]
            if base not in lists:
                lists[base] = base_list(base, part, uncut.count)
            lists[x["number"]] = sorted({*lists[base], *new})
        want, lines = set().union(*(lists[x["number"]] for x in have)), {}
        with open(uncut.path, "rb") as f:
            f.readline()
            for i, l in enumerate(f):
                if i in want:
                    lines[i] = l
        for x in have:
            total += 1
            q, u = lists[x["number"]], uncut.units(x)
            cnf = d / "row.cnf"
            cnf.write_bytes(b"p cnf %s %d\n" % (uncut.variables, len(q) + len(u)) + b"".join(lines[i] for i in q) + b"".join(b"%d 0\n" % l for l in u))
            good = r.sha(cnf) == x["solved"]
            text = "the formula has the hash of the table" if good else "THE HASH DIFFERS"
            if good and a.solve:
                p = subprocess.run(["cadical", "--seed=0", "-q", "-n", "--lrat", "--no-binary", cnf, d / "row.lrat"], stdout=subprocess.DEVNULL)
                p = subprocess.run([sys.executable, "-I", r.here.parent / "es7.py", "replay", cnf, d / "row.lrat"], capture_output=True, text=True)
                p = json.loads(p.stdout) if p.returncode == 0 else {}
                good = p.get("unsat_verified") is True and p.get("cnf_sha256") == x["solved"]
                text += f", refuted, certificate accepted, {p['derived_clauses']} steps" if good else ", NOT REFUTED"
            bad += not good
            print(f"{part}:{x['number']}: {len(q)} clauses, {text}", flush=True)
print(f"{total - bad} of {total} rows are good.")
sys.exit(bad > 0)
