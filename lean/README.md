# A proof of the reduction in Lean

[Reduction56.lean](Reduction56.lean) and [SignExchange.lean](SignExchange.lean) check the reduction, **not the computations**. They prove in Lean 4 that 56 follows from two hypotheses. Neither the bound 40 nor the bound 56 is verified in Lean. AI systems wrote the files, and one that had not written the first file compared its hypotheses with the text of the paper. No person has done this.

## Run it

```sh
sh check.sh
```

This needs [elan](https://github.com/leanprover/elan) and Lean 4.37.1, without Mathlib, and takes some seconds. The script compiles the first file, compiles the second one with the result, and checks that the only axioms are `propext`, `Classical.choice` and `Quot.sound`. For the second file Lean prints `choice` for `Classical.choice`. It also prints two warnings about variable names, which do no harm.

## What it says

The last theorem is `noAvoider56_of_cup`. It has two hypotheses.

- `CupRows41`: in every signed order with 41 points and without six-cups the following holds: (B5), the exclusion of all displays in the positions of weight 41 and 42, and the exclusion of the five types of two sides. It speaks only about the sign that the formulas use: the five-chain after the last point of Y is a five-cup. `rows_of_cup` proves the same for both signs, by the exchange of all signs.
- `Transfer`: the result of the paper for 58 points for a set of 56 points without a convex heptagon: at most three deleted points, a hull vertex, and a signed order on the other points in which at most eleven points meet all six-cups. In the files the predicate `special` stands for these at most eleven points. It is not the set of points that is called "paid" in that paper.

The conclusion is a contradiction. `balancedLimit` is the bound 40 under the hypothesis for both signs.

The files prove the lemma on small diagrams, the bound 20 for small points, and the step from 41 points to the two statements. The numbers 15,960 and 7,793 of positions are evaluated by Lean and printed. They are not proved as theorems.

## What it does not say

- It does not contain the propositional formulas, the proof that a display or an order of one of the types satisfies them, (B4), the certificates, or any statement about points in the plane.
- `CupRows41` and `Rows41` are not finite checks. As one proposition `Rows41` is equivalent to the bound 40 (`rows_iff_no41`). What the computers check are the statements inside.
- The statement about a single position for both signs does not follow from the refutation of this position alone, since the exchange of signs can lead to another position. It follows when all positions are refuted. So no such statement may be called proved before the tables in `check/bound40` are complete.
