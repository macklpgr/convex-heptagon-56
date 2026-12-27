"""usage: python3 count.py first_run.tsv.xz"""
import collections, hashlib, itertools, lzma, pathlib, sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "bound40"))
import replay40 as r

text = lzma.open(sys.argv[1]).read()
if hashlib.sha256(text).hexdigest() != "151042472892c132ff4bc0495db46bb0bb12242968270e8ccc66801dd3af628f":
    sys.exit("another file")
rows = [l.split("\t") for l in text.decode().splitlines()]
for f in dict.fromkeys(x[0] for x in rows):
    some = [x for x in rows if x[0] == f]
    print(f"family {f}: {len({x[1] for x in some}):6} pieces, {len(some):6} rows, {sum(int(x[4]) for x in some):14} steps")
print(f"together {len(rows)} rows, {sum(int(x[4]) for x in rows)} steps")

# The variables of the names in term44, small diagrams first in the order of the paper, then the others that occur.
NAMES = {
    2: "0000", 3: "1000", 4: "1100", 5: "2000", 6: "1110", 7: "2100", 8: "3000", 10: "2110",
    11: "2200", 12: "3100", 15: "2210", 16: "3110", 17: "3200", 20: "2220", 22: "3210", 23: "3300",
    28: "3220", 29: "3310", 30: "4210", 31: "4300", 32: "2222", 33: "3221", 34: "3311", 35: "3320",
    36: "4220", 37: "4310", 38: "4400", 39: "3222", 40: "3321", 41: "3330",
}
for f, k in ("41", 6), ("42", 5):
    lists = [[("-" if int(u) < 0 else "+") + NAMES[abs(int(u))] for u in x[2].split(",")] for x in rows if x[0] == f]
    sets = sum(1 << s for s in range(1 << 18) if (bin(s).count("1") >= k if f == "41" else bin(s).count("1") == k))
    all_ = r.positions(sets, k)
    print(f"weight {f}: {len(all_ - r.positions(sets & ~r.marks(lists), k))} of {len(all_)} positions are covered")
