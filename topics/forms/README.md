# 4. Binary forms, scalar tails and descent

[All topics](../../README.md) · [Theorem review](AUDIT.md) · [Detailed software statements](STATEMENTS.md) · [Build](../../BUILD.md)

[Paper II](../../paper/geometry.pdf) passes from [polynomials under affine changes](scalar-tails.tex) to [divisors on the projective line](binary.tex) and then studies [fields of definition](descent.tex). Choosing a point up to automorphism can require a larger extension than defining the unmarked class. The main comparisons are the common-source counts, the cost of a marking and the sharp descent test for weighted divisors. Classical binary orbit boundaries are background.

The accompanying library covers [additional linear systems](STATEMENTS.md#full-prefixes-and-orbit-dimensions). Its scope is wider than the two papers.

## Binary forms and descent

Theorem 5.1 gives the [two binary diagrams](../../lean/FiniteHilbert/BinaryDiagramAll.lean)
in every degree $d\ge2$. For a single relation in degree $d$, or a
single output in that degree, the presentation orbit dimension is
the number of distinct factors capped at three. The modality is
$\max(0,d-3)$. The [cover test](../../lean/FiniteHilbert/BinaryChildren.lean)
takes just the multiplicities. For example, in degree seven the
partition $(3,2,1,1)$ gives arrows to all three two-point classes.
The [number of arrows into $B_k$](../../lean/FiniteHilbert/BinaryIncoming.lean)
is zero, one or continuum for $d-k=1,2$ or $\ge 3$, respectively.

For split inputs, list the rational $u_i$ in $\prod(X+u_iY)$.
The [calculator](../../lean/FiniteHilbert/BinaryAnswer.lean) compares
classes of both Hilbert functions at once and lists all projective
identifications of their supports respecting multiplicities.

~~~sh
(cd lean && lake env lean --run Checks/Hasse.lean --binary 0 0 1 2)
(cd lean && lake env lean --run Checks/Hasse.lean --binary 1 2 3 4 --to 1/2 1 1/3 1/4)
~~~

The first input covers $B_1$ and $B_2$. The second command gives
four identifications between isomorphic classes. The
[matching criterion](../../lean/FiniteHilbert/RootCorrespondence.lean)
fixes one source triple and tests ordered triples of distinct
target points, with at most $s(s-1)(s-2)$ comparisons for $s$
distinct target points.

One can also [mark a single factor](../../lean/FiniteHilbert/MarkedDiagram.lean)
and normalize the remaining points by affine changes. A multiplicity
attained at only one point gives [descent to the field of moduli](../../lean/FiniteHilbert/MarkedDescent.lean)
for both terminal diagrams. For any occurring multiplicity $m$,
adjoining a root of [one separable polynomial](../../lean/FiniteHilbert/MarkedEquation.lean)
of degree at most $\lfloor d/m\rfloor$ suffices.

Both classes have [integral multiplication tables](../../lean/FiniteHilbert/BinaryFormTables.lean)
for every nonzero rational input, including nonsplit forms.
In degree $d$, give the $d+1$ binomial coordinates $b_i$ with
$f=\sum_i\binom di b_i X^{d-i}Y^i$. For example, the cubic
$Y(Y-X)(Y-2X)$ gives two tables after the shear $Y\mapsto Y+3X$.

~~~sh
(cd lean && lake env lean --run Checks/Hasse.lean --form-tables 0 2/3 -1 1)
~~~

The [coefficient test](../../lean/README.md#computing-the-terminal-diagrams-from-coefficients)
uses the same input for both Hasse diagrams, with no factorization.
For instance $X^4+Y^4$ covers $4XY^3$ in either diagram.
The [complete invariant](../../lean/FiniteHilbert/MomentFields.lean)
is a finite list of scalars generating the field of moduli.

~~~sh
(cd lean && lake env lean --run Checks/Hasse.lean --form 1 0 0 0 1 --to 0 0 0 1 0)
(cd lean && lake env lean --run Checks/Hasse.lean --form-key-json 1 0 0 0 1)
~~~

The [model commands](../../lean/README.md#marked-models-from-the-coefficients)
compute a separable equation with one root per marking up to
isomorphism. A rational root recovers both integral multiplication
tables. For example `--form-model 1 -1/3 0 0` returns $T^2-6T+8$.
Appending `--at 2` or `--at 4` picks either marked class.
The factors for multiplicities 1 and 2 are $T-4$ and $T-2$.
Use `--mark 2` to select the double point. The first linear factor
is used by default. One always exists for a support of at most four
points, in arbitrary degree. In that case the invariant tests descent
to any subfield.

Proposition 6.1 gives the [sharp degree for choosing a mark](../../lean/README.md#degree-of-a-marking).
For at least five points it is bounded by the smallest positive
number of points having the same multiplicity. Over $\mathbb Q$, rational forms attain this bound for every pattern. Requiring a particular
multiplicity can change the answer. For weights $(2,1,1,1)$ a
simple mark can cost degree three and the double mark costs one.
For every $d\ge5$ there are [simple rational forms](../../lean/FiniteHilbert/RationalProfile.lean)
with both integral tables and all markings of degree $d$.

Theorem 6.2 bounds the degree for [unmarked models](../../lean/README.md#unmarked-descent-in-every-degree)
by two over the field of moduli in every degree. Both models exist
over the field of moduli if the divisor has odd degree, has an odd
number of points of some multiplicity or the separating equation has
an odd-degree factor. These tests allow several points to give the
same marked class.

Corollary 6.3 characterizes the [patterns guaranteeing descent](../../lean/README.md#when-the-quadratic-bound-is-sharp).
If there are at least five points and every multiplicity occurs an
even number of times, a divisor of this pattern can have field of
moduli $\mathbb R$ and no real model. For six simple points
algebraically independent over $\mathbb Q$, the least degrees
over the field of moduli for zero, one and all marks are $2,6,720$.

The [odd-degree theorem](../../lean/README.md#degrees-over-arbitrary-bases)
in the existing library works for arbitrary support. For a field
orbit of size $m$, the two binary algebras have the same minimum
degree of definition over the base, either $m$ or $2m$. It divides
every degree of definition.

The [guide](../../lean/README.md#integral-models-in-both-binary-diagrams)
also describes the monic and split input formats. The [completeness theorem](../../lean/FiniteHilbert/BinaryIntegralCriterion.lean)
shows that rational monic inputs reach all classes admitting integral
forms in both diagrams.

## Long tails and neighbourhoods

For $H=(1,2,\ldots,d,1^{[e-d+1]})$ with $e>d$, Theorem 4.1 gives
[the whole order](../../lean/FiniteHilbert/LongScalarHasse.lean) from
affine polynomials of degree at most $d-2$. The [calculator](../../lean/README.md#descent-and-the-long-tail-calculator)
uses ordinary coefficients in ascending order, or lists of roots.
For instance $z^3(z^2+1)^2$ covers $z^2,z^3,z^7$.

~~~sh
(cd lean && lake env lean --run Checks/Hasse.lean --tail 9 11 0 0 0 1 0 2 0 1 --to 0 0 1)
(cd lean && lake env lean --run Checks/Hasse.lean --tail-roots-tables 5 7 1 1 -2)
~~~

The [canonical list](../../lean/FiniteHilbert/LongScalarCoordinates.lean)
determines the class and generates its field of moduli. Every class
[descends](../../lean/FiniteHilbert/LongScalarDescent.lean) to that field.

In a terminal binary diagram or a long scalar tail, the
[exact set of lower covers](STATEMENTS.md#exact-lower-neighbourhoods)
can be prescribed. Try `--binary-exact 13 2 4` and `--binary-exact 13 2 3`.
The first gives one class and the second a three-dimensional family.
[Every order isomorphism](STATEMENTS.md#all-isomorphisms-of-terminal-binary-orders)
preserves the two-root labels except for a possible exchange of 2 and 3
in degree 7 or of 3 and 4 in degree 8. In each degree both permutations
lift, and in each exact neighbourhood the maximal vertices may be
permuted independently.

## Quartics

Proposition 6.4 gives the entire infinite diagram of $(1,2,3,4,1)$.
For each $t\in\mathbb P^1$ there is a chain
$R_t\to T\to P$. The single additional chain is
$R_{-27/64}\to D\to P$. See the [order isomorphism](../../lean/FiniteHilbert/QuarticOrder.lean)
and the [cover test](../../lean/FiniteHilbert/QuarticHasse.lean).
The [same diagram](../../lean/FiniteHilbert/RelationDiagram.lean)
applies to $(1,2,3,4,4)$ with the quartic as a single relation.

The quartic calculator reads the five rational coefficients in the
convention $aX^4+4bX^3Y+6cX^2Y^2+4dXY^3+eY^4$. It returns the
complex class, all outgoing covers, both valencies, dimensions and
a multiplication table over the integers. Choose `--quartic` for
$(1,2,3,4,1)$ or [`--quartic-relation`](../../lean/FiniteHilbert/RelationCalculator.lean)
for $(1,2,3,4,4)$. The labels and covers agree.

~~~sh
(cd lean && lake env lean --run Checks/Hasse.lean --quartic 1 0 1 0 0)
(cd lean && lake env lean --run Checks/Hasse.lean --quartic-relation 1 0 1 0 0)
~~~

The answer is `R(-27/64)` with two targets `T` and `D`. Changing
the last entry to `9` gives `D`. In the single-relation case the first
table uses $x^4=-6x^2y^2$. See the [formal test](../../lean/FiniteHilbert/QuarticCalculator.lean).
