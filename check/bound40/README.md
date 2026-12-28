# The bound 40

> Every signed order without a six-cup has at most 40 points.

This belongs to the paper *Every 56 points contain a convex heptagon*. **No person has checked it.** AI systems of Wilhelm Klopp found the bound 40 first and computed it. The paper says what this proof has in common with theirs.

The bound rests on

- 4,060 formulas that are already behind the bound 42, see [bound42](../bound42/README.md),
- the formulas of this folder:

| formulas | program | program by AI systems of | what they exclude |
|---|---|---|---|
| `weight-41` | [term44.cpp](../bound42/term44.cpp) | Wilhelm Klopp | one side with weight at least 41 and at most 14 small points |
| `weight-42` | [term44.cpp](../bound42/term44.cpp) | Wilhelm Klopp | one side with weight at least 42 and at most 15 small points |
| `two-16-16` | [twosided.cpp](twosided.cpp) | Mack Grenfell | 16 points that end no five-chain together with 16 others that begin none |
| `two-18-15` | [twosided.cpp](twosided.cpp) | Mack Grenfell | the same for 18 and 15 points, and 3 middle cup points |
| `two-15-15` | [twosided.cpp](twosided.cpp) | Mack Grenfell | the same for 15 and 15 points, and 6 middle cup points |
| `two-16-15-5-5` | [twosided.cpp](twosided.cpp) | Mack Grenfell | the same for 16 and 15 points, 5 middle cup points and 5 middle cap points |
| `two-17-15-5-4` | [twosided.cpp](twosided.cpp) | Mack Grenfell | the same for 17 and 15 points, 5 middle cup points and 4 middle cap points |
| `one-33`, `one-32` | [onesided.cpp](onesided.cpp) | Mack Grenfell | at least 33 or 32 points on one side with weight at least 41. **The proof does not need them.** They are a second encoding of a part of `weight-41` and `weight-42` |

- **One side.** Y is a set of points of a signed order without six-cups. Its last point begins a five-cup, and no point of Y ends both a five-cup and a five-cap of Y. The points of Y that end no five-chain are called small. The weight is the number of points and the number of small points together. The proof needs that Y has at most 26 points if its weight is at least 41.
- **Two sides.** The points of the first kind end no five-chain, those of the second kind begin none, no five-cap ends or begins at a middle cup point, and no five-cup at a middle cap point. No four-cap goes from a middle cup point or a point of the second kind to a middle cup point, and none from a middle cup point to a point of the first kind. For middle cap points the same holds with cups and caps exchanged. The first three points are of the first kind and the last three of the second.

The clause groups (T1) to (T9) and (D1) to (D8) of the papers are marked in the sources.

## Uncut formulas and rows

[parts.tsv](parts.tsv) has one line for each uncut formula: the program with its parameters, the size, the SHA-256 and its list of clauses. `one-33` was refuted whole. For the other parts [rows](rows) has a table with one line for each refuted formula:

| column | meaning |
|---|---|
| number | the number of the row in this part |
| labels | the unit clauses. `-U330` says that the diagram 330 of the first side is not used, `+Z220` that 220 of the second side is used, and `-3300` is for the parts with one side. There a row can also name diagrams that are not small, such as `+3321` or `-4310`. `-` means no unit clause |
| sha256 | the hash of the whole formula: all clauses of the uncut formula, then the unit clauses in this order |
| steps | the number of steps of the certificate in the first run, for the first author in `run`. For `onesided` and `twosided` it is the shortened certificate, except for the rows of `two-15-15` that were run on `Linux Arm`. There it is the whole certificate. It is a record and not a value to compare, see below |
| clauses | how many clauses of the uncut formula this certificate uses, if it is known. This is not the size of the formula that the solver got |
| solved | the hash of the formula that the certificate refutes, for the first author in `run`. Mostly it has only a part of the clauses. If it is equal to `sha256`, the certificate was replayed for the whole formula: 23 rows of `weight-41`, 7 of `two-16-16`, 9 of `two-15-15`, 15 of `one-32`, and `one-33` |
| quick | `yes` for a row that was refuted quickly |
| run | the authors whose AI systems solved the formula and replayed the certificate |
| platform | where it was run: `macOS Arm`, `Linux Arm` or `not recorded`, one entry for each author in `run` |
| list | which clauses the solver got |
| | One side. `short`: the fixed list [term.txt](lists/term.txt) and the counters, `plus`: a longer fixed list with [plus.txt](lists/plus.txt), `long`: one of these lists and further clauses that were chosen for this row, `whole`: all clauses |
| | Two sides and `one-32`. `grown`: a list of its own for this row, `fixed`: the fixed list [two-15-15-fixed.txt](lists/two-15-15-fixed.txt) |

The columns `steps`, `clauses`, `solved` and `run` are the record of the runs. For the rows with `short`, `plus`, `fixed` or `whole` the solved formula can be written again from this folder, and `replay40.py` says if the hash is the one of the ledger. The rows with `long` or `grown` had their own choice of clauses, apart from the 31 rows with `grown` where `solved` is equal to `sha256`. There `replay40.py` solves another part of the same whole formula.

**Rebuild the solved formula of a single row.** For all rows with `long`, and for the rows with `grown` that were run on `Linux Arm`, the numbers of the clauses are in the file `clause_numbers.xz`. It is too large for the repository and is attached to the release. [release_files.tsv](release_files.tsv) has its size and SHA-256. [rebuild.py](rebuild.py) takes the clauses from the uncut formula and compares the hash with the column `solved`:

```sh
python3 rebuild.py clause_numbers.xz two-16-15-5-5            # all rows of this part that have clause numbers
python3 rebuild.py clause_numbers.xz --solve two-16-15-5-5:1  # solve the formula and replay the certificate, too
```

For the rows with `grown` that were run on `macOS Arm` the clause numbers were not kept. If `solved` is not equal to `sha256`, they can be repeated only with the list of the part or with all clauses.

**What to compare, and what not.** A repetition is good if three things hold: the formula has the SHA-256 of the table, the solver finds it unsatisfiable, and a checker accepts the certificate. The number of steps and the hash of a certificate are **not** a test. With the same formula, the same version of CaDiCaL and the same seed, a Mac and a Linux machine with Arm processors gave different certificates, and all of them were accepted. The scripts print the number of steps and never compare it. The same holds for [bound42](../bound42/README.md).

**The positions.** For one side a row is a position or a part of one. Order the 18 small diagrams other than 0000 and 1000 like this: 3330 3320 3310 3220 3300 3210 2220 3200 3110 2210 3100 2200 2110 3000 2100 1110 2000 1100. A position of weight 41 names the first six that are not used, and one of weight 42 the first five. The others before the last named one are used. So there are 18,564 and 8,568 positions. The lemma of the paper on small diagrams that exclude each other leaves 15,960 and 7,793 of them.

If a row is refuted, no case agrees with its labels. `replay40.py cover` goes through all cases and all rows. It does not use the names of the positions but goes through all sets of unused diagrams. If rows also name diagrams that are not small, a set counts only if every choice for these diagrams agrees with a row. After that it checks that all possible numbers of points of the different kinds in an order with 41 points are excluded.

## Fewer clauses

If a part of the clauses is refuted, the whole formula is refuted too. [lists](lists) has the lists. For `onesided` and `twosided` they are those at the end of the run. They contain every clause that the certificate of any row used. For the two weights the list is `term.txt`, and all clauses from number 12565015 on are taken too. These are the counters. `plus.txt` is the longer fixed list, and `long.txt` has all clauses that were added for any row. The rows can be refuted with the lists, mostly in minutes. The lists need not be trusted.

## Check it yourself

You need Python 3.9 or later, a C++17 compiler and [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.1.

```sh
python3 replay40.py cover                 # the rows cover all cases, no solving
python3 replay40.py --hash all            # writes all formulas and compares the hashes, no solving
python3 replay40.py quick                 # one short row of most parts
python3 replay40.py weight-41:1-20        # some rows of one part
python3 replay40.py --sample 3 --seed 1 all  # three random rows of each part
python3 replay40.py state                 # what the replays so far cover
```

**Everything** takes two commands, in this order and in the same working directory:

```sh
python3 replay40.py --chk --whole $(awk -F'\t' '$10 == "whole" {print "weight-41:" $1}' rows/weight-41.tsv)
python3 replay40.py -j 4 --chk all        # the rest, four at a time, with the fast checker
```

The first command is for the 23 rows of `weight-41` with `whole` in the column `list`. They were solved with all clauses, and without `--whole` the script does not try them and reports them as NOT REFUTED. It writes each good row into `replay40_done.tsv` in the working directory, and the second command skips the rows that are in this file. If only the second command is run, it ends with an error because of these 23 rows, even if all others are good. Each of the 23 formulas has more than 12 million clauses, so they need much more memory than the others. Run them one at a time. Row 4393, the one with the fewest steps, took 12 minutes and 3 GB of memory on a laptop.

For each row the script writes the formula, solves it, and replays the certificate with [es7.py](../es7.py), or with [chk.cpp](chk.cpp) if `--chk` is given. It goes on where it was stopped. Before a row is solved, the hash of its whole formula is computed again and compared with the table. An uncut formula has up to 300 MB.

## Which checker was used

| checker | rows |
|---|---|
| [chk.cpp](chk.cpp) | all rows from the rented machines. These are the rows with `Linux Arm` |
| [es7.py](../es7.py) | the rows of Mack Grenfell's systems with `macOS Arm`, apart from the 53 rows of `lratc.cpp`, and the rows of Wilhelm Klopp's systems |
| [es7.py](../es7.py) | eight rows of `weight-41` of Dave Askey's systems: 2805 13809 18115 18609 18812 20952 24445 27223 |
| [lratc.cpp](lratc.cpp), also by AI systems of Mack Grenfell | 53 rows of `weight-41`. Also replayed with `es7.py`: 896 897 898 899 900 901 13574 13575 17958 20507 21826 22064 22304 22707 23453. Only with `lratc.cpp`: 895 5898 5899 5902 5907 5909 8679 12652 12662 12668 12671 12676 12677 12678 12679 12680 13573 23574 23575 23588 25249 25250 25358 25392 26141 26404 26405 26418 27027 27028 27041 27229 27243 27257 27270 27366 27582 27583 |
| a checker in C++ by AI systems of Dave Askey, not in this folder, SHA-256 `a2b83839e22d85895dfd1a288d14e8868d4e1154f65a4ae6c8eca86b9cd072a0` | 594 of their 601 rows: all but the last seven of the eight rows above |

What the other authors used is taken from their reports. If a row names several authors, each replayed the certificate of its own run, and their formulas can differ in the choice of clauses.

## Rows that are not needed

The tables are the record of the runs and not a smallest cover. In `two-16-16` there are 12 pairs of rows that the exchange of all signs maps to each other, for example 1202 and 1203. In `two-15-15` there are 108 rows that agree with no case, for example 5394, because their units force 110 and 200 to be unused on the same side.

## What this does not show

- **That the clauses are true.** The reasons are in the paper. They have not been formalized.
- **That the first run took place as recorded.** This folder does not contain the certificates.
- **Independence.** For two sides there is a complete second encoding, the first computation by AI systems of Wilhelm Klopp, together with a lemma of the paper. Its programs are not in this folder. Three of the five types, (16,16;0,0), (18,15;3,0) and (17,15;5,4), were also excluded directly in encodings of two other authors, see [second/two](../second/two/README.md). For one side the second encoding in this folder is complete only for 32 and more points, and [second](../second/README.md) covers a part of the positions of weight 41. All encodings use the same names for the points and the same reduction.
- **What `cover` does not check.** It reads only the labels and takes each row as refuted. `--hash all` checks that the hashes belong to the labels. Only solving shows that a formula is unsatisfiable.
