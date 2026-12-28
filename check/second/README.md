# A second encoding of a part of weight 41

These are the programs and rows of AI systems of James Robert Brisbourne. **The proof does not need them.** They exclude positions of weight 41 with another formula than [bound40](../bound40/README.md), so they are a check of a part of it. The names of the points and the reduction are the same.

| file | what it is |
|---|---|
| [w46.cpp](w46.cpp) | writes the uncut formula: `g++ -O2 -std=c++17 w46.cpp -o w46 && ./w46 b41.cnf - 41 23 25 0 0 14`. It has 106,146 variables and 13,221,563 clauses, SHA-256 `09d6269f08a4a12d80937204066e756bad16d2cadcc10e83d95333b191388068` |
| [one.cpp](one.cpp) | the driver of the solver. It starts with a part of the clauses, adds clauses that a trial solution violates, and writes only the clauses, units and steps that the refutation needs |
| [tree3.py](tree3.py) | goes through the positions and replays every trimmed certificate with `es7.py` |
| [rows.tsv](rows.tsv) | the 1,064 rows: labels as in `bound40`, the number of steps, and the SHA-256 of the trimmed formula |
| [second.py](second.py) | `python3 second.py` counts the positions that the rows close, `python3 second.py --hash` writes the uncut formula and compares its hash |

In `w46.cpp` one comment was changed for this folder. The other two programs are as they were. They expect the source of CaDiCaL and `es7.py` in other places, so the paths must be adapted. The first rows were made with an earlier version of `tree3.py` that chose the positions in another order.

The folder [two](two/README.md) has second encodings of three types with two sides.

The trimmed formulas were not kept, and a new run gives others. So the last column is a record and cannot be compared. Compare the positions: a row says that no order agrees with its labels.
