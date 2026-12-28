# Symmetric pencils in Lean

[Project](../../README.md) · [Build and check](../../BUILD.md) · [Mathematical statements](STATEMENTS.md) · [Proof guide](../../lean/README.md)

A pencil of independent symmetric forms on $n$ generators gives an
algebra with Hilbert function $(1,n,2)$. An isomorphism can change both
the generators and the basis of the two outputs. An arrow records an
immediate specialization among all algebra classes with that Hilbert
function.

## Run a rank query

From the [Lean directory](../../lean/) after building, run

```sh
lake env lean --run Checks/Hasse.lean --rank-diagram 8 5 6
```

This fixes the size at eight, the largest rank of a pencil member at
five and the dimension after removing the common radical at six.
The [result](../../lean/README.md#hasse-diagrams-at-fixed-normal-rank)
has seven vertices and seven covers. Its two maxima have the same
successors. The [marked listings](../../lean/FiniteHilbert/MarkedRankListings.lean)
distinguish them by their singular indices. The list is $0,0,1$ for
`O1` and $0,0,2$ for `raised`.

The [diagram command](STATEMENTS.md#named-diagrams) returns a table
exactly when the specified stratum is finite. The active dimension is
optional. Every nonempty finite stratum of this kind has at most seven
classes. Prescribing a residual size gives a different
[counting problem](../../lean/README.md#pencil-counts-by-rank-and-residual-size).
For example, `--residual-count 22 16 2` gives 42 classes. Adding the
active dimension with `--residual-count 22 16 2 18` leaves nine.
The [partition formula](STATEMENTS.md#counts-by-residual-size) explains
both counts. Of the 14 partitions of seven into at most six parts, three
have exactly two parts. Each partition contributes three classes.

## Find a calculation

| Question | Mathematical description | Implementation |
|---|---|---|
| Which class does a rational pencil in four variables represent? | [Minor tests](STATEMENTS.md#classification-by-minors) | [Classify and compare](../../lean/README.md#classify-and-compare-rational-quaternary-pencils) |
| Which labels have integral models? | [Integral models](STATEMENTS.md#integral-models) | [Multiplication tables](../../lean/README.md#integer-tables-for-quaternary-pencils) |
| How small can a finite test be? | [Depth and dimension](STATEMENTS.md#finite-tests-in-four-variables) | [Sample commands](../../lean/README.md#smallest-finite-tests-for-quaternary-pencils) |
| Which regular classes lie below a simple or cyclic source? | [Regular targets](STATEMENTS.md#regular-targets-of-cyclic-and-simple-pencils) | [Diagrams and counts](../../lean/README.md#regular-diagrams-below-simple-pencils-and-cyclic-pairs) |
| How do the singular blocks affect comparison? | [Classification](STATEMENTS.md#classification-of-singular-pencils) and [cancellation](STATEMENTS.md#cancellation-at-fixed-singular-indices) | [Class criterion](../../lean/FiniteHilbert/KroneckerClassCriterion.lean) and [order](../../lean/FiniteHilbert/ExtensionOrder.lean) |
| How do rank bounds behave as the size increases? | [Stabilization and limits](STATEMENTS.md#normal-rank-active-dimension-and-limits) | [Sharp bound](../../lean/FiniteHilbert/SharpRankStability.lean) |

## Four variables

For $(1,4,2)$ and its polar partner $(1,4,8)$, the
[fixed lower set](STATEMENTS.md#quaternary-covers) has 21 vertices and
33 covers. It contains nine singular classes and [twelve regular classes](STATEMENTS.md#segre-labels-in-four-variables)
with a repeated root. Each $t\in\mathbb P^1(\mathbb C)\setminus\{-27/64\}$
gives one additional class $G_t$ with a single outgoing arrow to $R_1$.
See the [full orders](../../lean/FiniteHilbert/QuaternaryOrder.lean)
and [splitting fields](STATEMENTS.md#normalized-slopes-and-splitting-fields).

For a simple source $G_t$, restricting to its regular specializations,
including the source, gives eight vertices and nine covers. The
[regular count](STATEMENTS.md#counting-regular-covers) excludes singular
targets. The [command tests](../../checks/README.md#symmetric-pencils)
check the printed output separately from the Lean proofs.
