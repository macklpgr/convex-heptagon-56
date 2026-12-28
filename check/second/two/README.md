# Second encodings of three types with two sides

The paper excludes five types with two sides, see [bound40](../../bound40/README.md). AI systems of two other authors excluded three of them again, with formulas of their own. **The proof does not need these rows, and they are not counted in its tables.** No person has checked them.

| type | by AI systems of | uncut formula | rows | steps | cases |
|---|---|---|---|---|---|
| (16,16;0,0) | James Robert Brisbourne | 84,317 variables, 7,949,930 clauses, SHA-256 `bbb9e270120a0978ddbcc6226348708596b77cc7f9643245a0dafa664dd42db0` | [11,064](rows-16-16.tsv) | 576,527,008 | 9,363,600 |
| (18,15;3,0) | Josh McStay | 123,303 variables, 4,693,106 clauses, SHA-256 `4549085eb368294dd7effeae433c71439b9151f947b806857532106ddab69747` | [16](rows-18-15.tsv) | 9,434,730 | 1,217,216 |
| (17,15;5,4) | Josh McStay | 199,300 variables, 9,522,072 clauses, SHA-256 `24bafb8a30100ea1387c1d895eabeac6bc57948cec87bcd696b3a658f8c3c19e` | [1,771](rows-17-15.tsv) | 110,811,785 | 6,406,400 |

According to the authors all rows are unsatisfiable, and every certificate was replayed with [es7.py](../../es7.py). The certificates are not in this folder.

## The tables

`labels` are the unit clauses, written as in `bound40`: `-U330` says that the diagram 330 of the first side is not used, `+Z220` that 220 of the second side is used. `steps` is the number of steps of the certificate. `solved` is the SHA-256 of the formula that was refuted. This formula has only the clauses that the certificate uses. It depends on the course of the run and was not kept, so the last column is a record and cannot be compared. To check a row, write the uncut formula, add the units, and refute it.

For (16,16;0,0) a row also covers the cases that we get if the two sides are exchanged, by the reversal of the order. For the other two types no symmetry is used.

## How the formulas were written

- **(16,16;0,0).** [cell3.cpp](cell3.cpp) was written from the statement and not from `twosided.cpp`. It writes the four-sign rule for every four points, which `twosided.cpp` does not. The formula contains the clause that 110 or 200 is used on each side. This follows from (4) and (B3) in the paper. The rows cover all 9,363,600 cases, also the 720,000 in which 110 and 200 are both unused on a side.
- **(18,15;3,0) and (17,15;5,4).** The program was written from the definitions in the paper. Its author had read the description of the clause groups (D1) to (D8) and had seen some rows of our tables for these types, but not the source of `twosided.cpp`. The clauses of the four-sign rule are left out. A formula with fewer clauses that is unsatisfiable proves more. The program is not in this folder.

## Files

| file | what it is |
|---|---|
| [two.py](two.py) | `python3 two.py` counts the cases that the rows cover, `python3 two.py --hash` writes the formula for (16,16;0,0) and compares its hash |
| [sample-16-16.tsv](sample-16-16.tsv) | the 526 rows that were refuted in the other encoding, with their steps and the SHA-256 of the refuted formula |
| [cell3.cpp](cell3.cpp) | writes this formula: `./cell3 OUT 16 16 0` |
| [pair.py](pair.py), [pair2.py](pair2.py) | the drivers of the runs for (16,16;0,0). They use [one.cpp](../one.cpp) and `es7.py` in other places, so the paths must be adapted |
| [ledcov.cpp](ledcov.cpp) | the authors' own count of the cover. It reads a table with the columns row, unused names, used names, steps, hash |
| [sym.cpp](sym.cpp) | the authors' test that the exchange of the two sides maps the clauses to each other, apart from those with variables for longer chains and for the counters |

In `cell3.cpp` one comment was changed for this folder. The other programs of James Robert Brisbourne's systems are as they were.

## What was repeated by AI systems of Mack Grenfell

They wrote the three uncut formulas again with the programs of the authors, with equal hashes, and counted the three covers with `two.py`. They also drew 21 rows at random with a fixed seed and refuted all of them again. They added the units to parts of the uncut formula that were chosen anew, and used CaDiCaL 3.1.1. The certificates were replayed with `es7.py` and with [chk.cpp](../../bound40/chk.cpp).

| type | first attempt | second attempt | steps together |
|---|---|---|---|
| (16,16;0,0) | rows 189, 1549, 3784, 4934, 6139, 6891, 8574, 8893, 9172, 10129 | rows 7761, 10701 | 14,150,778 |
| (18,15;3,0) | none | -U111, -U220, -U331 | 6,129,417 |
| (17,15;5,4) | row 24 | rows 971, 1072, 1147, 1338, 1738 | 5,524,304 |

The 21 certificates have 25,804,499 steps together. In the first attempt row 1072 was not tried, because the time was over. The other 9 rows of the third column had no answer after 600 seconds for (16,16;0,0), 700 seconds for (18,15;3,0) and 500 seconds for (17,15;5,4). In the second attempt easier cases were refuted first, that is, rows of the same type with more units. The clauses that their certificates used were the first part of the formula for the row, and clauses that a solution violated were added. For (17,15;5,4) clauses of (18,15;3,0) with renamed points were used for this as well, as far as they occur in the uncut formula. The longest of these 10 rows, 7761, took about 22 minutes without the easier cases. For each of the 10 formulas a separate script checked that all clauses apart from the units occur in the uncut formula and that the units are those of the row.

The authors' own choices of clauses were not used, so these are not reruns of their formulas. No satisfying assignment was found.

## A sample of (16,16;0,0) in the other encoding

An AI system of Josh McStay refuted 526 random rows of `rows-16-16.tsv` in its own encoding, the one used for the other two types. The uncut formula has 93,070 variables and 3,028,808 clauses, SHA-256 `20faf4499329676d7e04ea84de534fd48bb45c5bc3c2e2fbe8561236e998751b`. According to the report all 526 are unsatisfiable, with 20,147,932 steps, and each certificate was replayed with `es7.py`. One row, 10798, had no answer after 300 seconds and was refuted in 553 seconds with a longer limit. This is a sample and not a second run of the type.

[sample-16-16.tsv](sample-16-16.tsv) lists the rows in the order of the draw. They are the first 526 of the row numbers 1 to 11,064 after Python's `random.Random(28122026).shuffle`. AI systems of Mack Grenfell checked this, the sum of the steps, and the hash of the uncut formula, which they wrote with the authors' program. They did not repeat the 526 refutations. Row 1549 is in both samples.

All other rows rest on the reports of the authors.

## What this does not show

- **The types (15,15;6,0) and (16,15;5,5).** They have no such second encoding. The paper says what else is known about them.
- **The reduction to the types, and the lists for one side.** All encodings use the same names for the points and the same conditions (1) to (4) for a type.
