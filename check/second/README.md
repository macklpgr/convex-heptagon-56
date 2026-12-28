# Second encodings of parts of the weights 41 and 42

The programs and rows in the table below are by AI systems of James Robert Brisbourne. **The proof does not need them.** They exclude positions of weight 41 with another formula than [bound40](../bound40/README.md), so they are a check of a part of it. The names of the points and the reduction are the same.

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

## A random sample of weight 42

This was added after the second version of the paper, which does not mention it. **The proof does not need it.** An AI system of Leo Ubbiali drew 120 of the 7,793 positions of weight 42 at random and refuted all of them in an encoding of its own. In the same way it refuted 138 further positions. None was satisfiable. So 258 of the 7,793 positions have a second encoding. It is a sample and not a second run of the whole list.

[sample-weight-42.tsv](sample-weight-42.tsv) has the 402 formulas with 50,529,374 steps: the position, the five names that are not used, the form, the SHA-256 of the trimmed formula, the steps, and whether the position is in the sample.

- **Forms.** For 240 positions one formula is enough (`free`). For the other 18, of which 11 are in the sample, it had no answer in the time limit. They were split into nine cases by the number `a` of cap ends. These cases take from the paper that there are exactly 27 points, and they use that no four-cap joins two names of cup ends, with its mirror. The case `a>=11` gives the same small formula with two steps for all 18.
- **The draw.** The function `sample` of Python's `random`, with a seed that was announced before the runs, from the 7,793 positions in increasing order.
- **What we checked.** An AI system of Mack Grenfell built the list of the 7,793 positions again from the rules, repeated the draw with the same result, and compared the names, the number of formulas and the sum of the steps. It did not repeat the refutations. According to the report every certificate was replayed twice with `es7.py`. The program is not in this folder.
