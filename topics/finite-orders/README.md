# 2. Isomorphism classes and fixed-function degenerations

[All topics](../../README.md) · [Literature and priorities](../../PUBLICATION.md) · [Reproduction](../../BUILD.md)

**Proof and literature review** · [Theorem review](AUDIT.md)

**Primary research topic.** The focus is the uniform order, the F9 component intersection and numerical reconstruction. The finite list and several class counts already appear in the earlier project. A cover is an immediate proper specialization. The finite paper gives the representatives, and the atlas lets you inspect their products.

| Part of the [main paper](../../paper/main.pdf) | Sources and checks |
|---|---|
| Table 1 and the order | [List](sec01-intro.tex), [orbit models](sec02-prelim.tex), [Lean classification](../../lean/FiniteHilbert/Classification.lean) |
| §§3–4 | [Ranks and pencils](sec03-basic.tex), [binary cases](sec04-binary.tex), [F7](f7.tex) |
| §§5–6 | [Layers of size two](sec05-twos.tex), [F9 tails](twos-row9.tex), [higher rows](sec06-higher.tex), [dimensions](dimensions.tex) |
| §7 | [Enumeration and reconstruction](sec07-counting.tex), [Lean counting](../../lean/FiniteHilbert/Counting.lean), [recognition](../../lean/FiniteHilbert/RecognitionTest.lean) |
| Independent checks | [Hasse diagrams](../../checks/check_hasse.py), [orbit dimensions](../../checks/check_orbits.py), [recognition](../../checks/check_recognition.py) |

## Reading the tables

For a finite-dimensional commutative local complex algebra with maximal ideal
$\mathfrak m$, write $H=(1,h_1,\ldots,h_e)$ with
$h_i=\dim_\mathbb{C}\mathfrak m^i/\mathfrak m^{i+1}$.
The paper counts unmarked isomorphism classes for each finite-type $H$ and
determines the Hasse diagram of orbit closures in every finite case.
Arrows run from a class to an immediate proper specialization at fixed $H$.

For instance, $(1,3,2)$ has eight classes and one dense orbit. Appending any
positive number of ones gives eighteen classes, 31 covers and two irreducible
components. They intersect in the irreducible orbit closure of $B_2$, with
eight classes. Every finite case has a unique closed orbit. Table 1 gives
the counts and maximal chain lengths. Theorem 7.1 counts functions, classes
and covers by length. The functions with the most classes and the most
covers can be chosen equal at every positive length except 19, 21 and
86. At each exception, maximizing covers costs exactly two classes.
The command `--maxima` lists all maximizers, including both functions
with 505 covers at length 88.

Theorem 7.2 shows that **at fixed algebra length, vertex and cover
counts determine the finite Hasse order**. Across lengths only the pair
$(9,11)$ is ambiguous. Its two orders have four and five maximal chains.
The Lean commands `--same-order` and `--order-count` compare orders and
count distinct ones by length. At length 88 there are 112.
See the [exact formula](../../lean/STATEMENTS.md#recognizing-and-counting-unlabelled-orders).

The inverse command `--inverse 9 3 2` returns the four Hilbert
functions giving a three-vertex chain at algebra length nine. By
Corollary 7.3, the proportion of finite-type functions determined by
length and the two counts tends to one. The `--recovery` command
counts them exactly. At length 88 it gives 109 out of 115.

[Theorem 7.4](../../lean/STATEMENTS.md#recognition-from-one-count-and-two-dimensions)
identifies every finite-type function from one count and two of the
three numbers given by length, the smallest law-orbit dimension and
the largest automorphism dimension. Try `--recognize classes both 3 26 10`
and `--recognize classes both 5 26 10`.

The [symmetry calculation](../../lean/STATEMENTS.md#automorphisms-of-the-hasse-order)
finds one, two or eight automorphisms of each finite order. The Lean
commands `--symmetries` and `--isomorphisms` give generators and
count all order isomorphisms, including those preserving dimensions.
From length 13 onward exactly four finite-type Hilbert functions per
length have a nonrigid order. The command `--symmetry-count 9 13 120`
returns [the totals](../../lean/STATEMENTS.md#counting-all-order-isomorphisms-at-a-given-length).

The command `--chain-profile` gives the number of maximal chains of
each length. For example, $(1,3,2,1)$ has ten chains of length five and
twenty of length six. The triangular F4 diagrams have Catalan numbers
of maximal chains. In F10 the count is $2\binom{k+3}{4}-\binom{k+2}{2}+4$.
The [supplementary table](../../lean/STATEMENTS.md#multiplicities-of-maximal-chains)
gives the distribution for every finite row.

For large finite diagrams, `--summary` computes the counts and the two
extreme classes without constructing the graph. The largest orbit gives
the dimension of the whole locus. Every individual orbit boundary is
equidimensional exactly when the diagram admits a grading. Only the two
pencil diagrams fail this test.

## Explore the diagrams

Open [the atlas](../../paper/atlas.html) locally in a browser. Its 27 examples
include every row and illustrate the variable-size diagrams at selected
indices. Choose a dimension to display on every vertex. Select a class
to see all three dimensions, its generalizations and its specializations.
Arrows with a drop greater than one carry that number. Select
**Multiplication table** to inspect the products at any of the 265
vertices and download the corresponding JSON. Toggle a symmetry below
the diagram to exchange classes without changing the arrows or dimensions.
Keep `main.pdf` beside the HTML file to follow section links.

To get a diagram for **any** finite-type function use Python 3.9 or later.
Include the initial one and omit trailing zeros.

```sh
python3 -B checks/hasse.py 1 3 2 1
python3 -B checks/hasse.py --dimensions --format json 1 2 3 2 1 1
python3 -B checks/hasse.py --dimensions --format dot 1 3 2 2 | dot -Tsvg -o diagram.svg
```

The first two commands use only the standard library. The last uses
Graphviz to draw the graph. The calculator rejects inadmissible sequences
and reports continuum many classes outside the finite list.
See [checks/README.md](../../checks/README.md) for the tests and their scope.
