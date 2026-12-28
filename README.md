# 56 points force a convex heptagon

**No person has checked the proof, and it has not been peer reviewed.** AI systems found it, wrote it and checked it. If you find a mistake, please open an issue.

> **Theorem.** Every set of 56 points in the plane, no three on a line, contains the vertices of a convex heptagon.

The conjectured answer is 33. This improves the bound of [58](https://github.com/macklpgr/convex-heptagon-58).

The written proof is in the paper *Every 56 points contain a convex heptagon* ([hexagon:2612.09518](https://hexagonmath.org/2612.09518), [PDF](paper/main.pdf), [source](paper/main.tex)). It has two parts.

1. If every signed order without six-cups has at most b points, then every b + 16 points, no three on a line, contain the vertices of a convex heptagon. This is Theorem 2 of the paper *Every 58 points contain a convex heptagon* ([hexagon:2612.09275](https://hexagonmath.org/2612.09275)). Its 29 formulas are in the folder [convex-heptagon-58](https://github.com/macklpgr/convex-heptagon-58) and not here.
2. b = 40 has this property. This is the new part, and this folder has its programs, its ledger and scripts that check them.

## What to trust

The theorem rests on

- the written proof in the paper. Only its reduction to the computations is checked in Lean, see [lean](lean/README.md).
- the paper for 58 points with its 29 formulas.
- the formulas for the bound 40 in [check/bound40](check/bound40), and the argument in the paper that a counterexample would satisfy every clause of one of them.
- 4,060 formulas that are already behind the bound 42 of the paper for 60, in [check/bound42](check/bound42). Eleven of them are older: T24 of [Ali Uyar](https://github.com/aliuyar1234/verified-math-bounds) and the ten formulas that [Carlos Rey González](https://github.com/3A-MES/convex-heptagon-69) uses for the bound 22. See [NOTICE](check/bound42/older/NOTICE).
- the replay programs [es7.py](check/es7.py) and [chk.cpp](check/bound40/chk.cpp). The solver does not have to be trusted.

With the older bound b = 42 the first part alone gives 58 points.

## A quick test

You need Python 3.9 or later, a C++17 compiler and [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.1.

```sh
python3 check/quick.py
```

This takes some minutes. It checks that the rows cover all cases, compares hashes, and refutes one short row of most parts. It is a test of the folder and not a check of the proof.

## The bound 40

See [check/bound40](check/bound40/README.md) for the new formulas and [check/bound42](check/bound42/README.md) for the older ones.

## A second encoding and a proof in Lean

- [check/second](check/second/README.md) has programs and rows by James Robert Brisbourne's systems that close a part of the positions of weight 41 in another encoding, and a random sample of weight 42 by Leo Ubbiali's system.
- [check/second/two](check/second/two/README.md) has second encodings of three of the five types with two sides, by James Robert Brisbourne's and Josh McStay's systems.
- [lean](lean/README.md) has a proof in Lean of the reduction to the listed computations. The computations themselves are hypotheses there. The bounds 40 and 56 are not verified in Lean.

## Files of the release

Some files are too large for the repository and are attached to its release. [release_files.tsv](check/bound40/release_files.tsv) lists them with their size and SHA-256. `clause_numbers.xz` is needed to write the solved formulas of single rows again, see [check/bound40](check/bound40/README.md). The scripts that check the cover, compare hashes and refute rows do not need any of these files.

## What was run

On another platform the solver finds other certificates for the same formulas, with other numbers of steps. That is no error. What counts is the hash of the formula, the answer, and that a checker accepts the certificate.

| what | result |
|---|---|
| the rows | 49,626 rows with 47,531,475,220 steps, all unsatisfiable, all certificates accepted. For two sides the runs used the program before it was cleaned for this folder. The uncut formulas are the same, byte for byte |
| written with this folder | all hashes in `parts.tsv` and in the tables of rows were computed with it |
| solved and replayed with this folder, on macOS with an Arm processor | one short row of each of the eight parts that were cut, with `es7.py` and again with `chk.cpp`, 27 December 2026, CaDiCaL 3.1.1. |
| the 4,060 older formulas | not repeated for this folder. See the folder for [60](https://github.com/macklpgr/convex-heptagon-60) |

## What this does not show

- **That the clauses are true.** The programs show that the files are unsatisfiable. That a counterexample would satisfy every clause is an argument on paper.
- **That the runs took place.** No certificate is stored here. The tables are records of the runs.
- **The rest of the proof.** The count has no slack. If only 41 or 42 held in place of 40, the result would be 57 or 58.

## Contributions

The mathematics and the text were produced by AI systems run by the authors: Mack Grenfell, Wilhelm Klopp, James Robert Brisbourne, Dave Askey, Leo Ubbiali, Josh McStay, Johann Klopp, Lorenz Köbis and Lukas Koebis. The paper says who did what. AI systems of Wilhelm Klopp found the bound 40 first, and the bound 42 on which it is built. The program and the lists for one side in `check/bound40` are theirs. The formulas for two sides are by AI systems of Mack Grenfell. The tables of rows say who solved and replayed which formula.

The authors are grateful to Carlos Rey González and Ali Uyar, whose public work the bounds 44, 42 and 40 depend on, and to Michael Schroeder, who first proved the bound 25 for points in the plane. The idea to name points by diagrams is from a description by Jiho Lee ([erdos-szekeres-lean](https://github.com/CuteSurtr/erdos-szekeres-lean)), after Michael Schroeder ([Theorem 5.2](https://doi.org/10.5281/zenodo.22842891)).

## Licence

The code is under the [MIT licence](LICENSE). See [NOTICE](check/bound42/older/NOTICE) for the origin of the files in `check/bound42/older`.
