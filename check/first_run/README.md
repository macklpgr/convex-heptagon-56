# The first computation of the bound 40

This is the ledger of the first computation, by AI systems of Wilhelm Klopp. **The proof in the paper does not use it.** All of it is the work of AI systems, and no person has checked it. It is published here with the agreement of the authors of the computation. It is in the file `first_run.tsv.xz`, which is attached to the release of this repository. [release_files.tsv](../bound40/release_files.tsv) has its size and SHA-256.

It has 44,107 lines with the columns family, number of the piece in the family, unit clauses, SHA-256 of the solved formula, and number of steps. The SHA-256 of the unpacked file is `151042472892c132ff4bc0495db46bb0bb12242968270e8ccc66801dd3af628f`.

| family | what |
|---|---|
| 41, 42 | the positions of weight 41 and 42, all of them, with the uncut formulas and the labels of `check/bound40`. The number counts from 0 within the weight |
| 15, 16, 17, 18 | the types (15,15;6), (16,15;5), (17,15;4), (18,15;3) of the first computation, which have more hypotheses than the types of the paper |
| 32, 19, 20 | the pairs (16,16), (19,15), (20,14) without further points |

`python3 count.py first_run.tsv.xz` checks the SHA-256, counts the rows and steps, and checks that the rows of families 41 and 42 cover all positions. The other families are only counted. All but 98 of the solved formulas had only a part of the clauses, and these lists are not published. So the SHA-256 of these formulas cannot be computed again from here. The options of the solver were not the same in all runs, and for 1,110 rows they are not recorded. The certificates were not kept.
