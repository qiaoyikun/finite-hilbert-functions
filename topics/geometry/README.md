# 3. Closed orbits, parameters and fields

[All topics](../../README.md) · [Literature and priorities](../../PUBLICATION.md) · [Reproduction](../../BUILD.md) · [Detailed statements](STATEMENTS.md)

**Proof and literature review** · [Theorem review](AUDIT.md)

**Research focus.** Prioritize the equality cases of the dimension bound, common lower sets in infinite diagrams and the parameter loss in chains. Treat constructible coding, the field of moduli formalism and constructibility of the cover relation as background.

Read [paper II](../../paper/geometry.pdf), [§1 on the two orbit spaces](intro.tex), [§2 on closed orbits](closed.tex) and [§3 on parameters](parameters.tex). See the Lean proofs of the [closed-class bijection](../../lean/FiniteHilbert/ShiftedClassification.lean), [continuum of incoming arrows](../../lean/FiniteHilbert/InfiniteDiagrams.lean), [field of moduli](../../lean/FiniteHilbert/ClassField.lean) and [density criterion](../../lean/FiniteHilbert/TerminalOpenCounts.lean). Test small cases with [check_closed.py](../../checks/check_closed.py) and [check_sharp.py](../../checks/check_sharp.py).

## Infinite diagrams

An infinite diagram has continuum many maximal chains in total. At
each length there are either finitely many or continuum many. A path
of $d$ covers with fixed source and orbit-dimension drop $d$ has
only finitely many possibilities, even when the target varies.
See [the joint parameter argument](../../lean/FiniteHilbert/FinitePaths.lean).

For arbitrary admissible functions the closed orbits correspond to
shifted sets of standard monomials. For example $(1,3,3)$ has continuum
many classes and covers, with just two closed classes. The Lean
calculator lists the closed representatives on infinite loci and computes
the dimensions of their presentation orbits, law orbits and derivation
spaces. For $(1,3,3,1)$ the two closed classes have triples $(2,30,19)$ and
$(4,32,17)$. In every finite diagram, `--dimensions` computes those
three dimensions at **every vertex** and the dimension drop on each arrow.
The drops greater than one occur without gaps or repetitions. In F2
and F3 they are $2,\ldots,n-1$. Each pencil diagram, F11b and F12 has
one drop of two. All remaining covers have drop one.

The Lean calculator constructs **integer multiplication tables** for
all the vertices of a finite diagram (`--tables`) and for the closed
classes of any function (`--closed-tables`). Adjoining the unit gives
a finite free integral form. For **any proper subfield** of $\mathbb C$,
every class descends to that field exactly when the diagram is finite.
For example, in every infinite diagram continuum many classes differ
from their complex conjugates.

## Parameter counts

Theorem 3.1 constructs a complete invariant by encoding finitely
many representative tables in the coefficients of one polynomial.
Its image is constructible and has dimension equal to the modality
for each nonempty fixed-function locus. It also interprets **modality** as the maximum number of
algebraically independent parameters required to define a class.
Fix a countable subfield $k\subset\mathbb C$ and allow algebraic
extensions. In a nonempty stratum of dimension $j+s$ with orbits of
dimension $j$, the possible minima are exactly $0,\ldots,s$.
If $s>0$, countably infinitely many classes need zero parameters and
continuum many need each positive number up to $s$. Corollary 3.2
finds continuum many one-parameter classes with the same finite
nonempty set of strict specializations. One finite extension of $k$
defines the whole set.

Lean proves a version for every subfield $k$. A parameter count $r$
occurs on the stratum precisely when $r\le s$ and
$r\le\operatorname{trdeg}_k\mathbb C$. In an infinite diagram the
classes of count zero have cardinality $|k|$. Over $\mathbb R$ every
class has count zero, even though continuum many classes have no real
form. See the [statements](STATEMENTS.md) for the distinction.

For a nonempty locus of modality $m$, exactly $m$ rational linear
combinations of the coefficients are necessary and sufficient for
uniformly finite fibres. With $2m+1$ the values can distinguish all
classes. In modality one a single scalar with finite fibres takes all
but finitely many complex values. The [generic fibre](../../lean/FiniteHilbert/GenericFibre.lean)
over any value transcendental over $k$ meets every one-parameter orbit.
If the final linear form may depend constructibly on the first $m$
values, $m+1$ values distinguish the classes. The last is [a simple
root](../../lean/FiniteHilbert/ParameterEquation.lean) of a polynomial
over the parameter field with one root for each class in the fibre.

The same minimum $m$ applies to [families of multiplication
tables](../../lean/FiniteHilbert/NormalForms.lean). A second equation has
one root per selected table. Its coefficients and the coefficients
of the polynomial decoding each table entry are rational on finitely
many pieces of the parameter space. The [two lists](../../lean/FiniteHilbert/NormalFormLists.lean)
give the cases requiring zero and one free parameter.

A single level detects **modality one**. If
$\operatorname{trdeg}_k\mathbb C\ge1$, take the classes requiring
exactly one parameter and group them under field automorphisms over
$k$. There are finitely many such orbits and at least one precisely
in modality one. Higher modality gives $|k|$ such orbits, each with
continuum many isomorphism classes. The
[general criterion](../../lean/FiniteHilbert/FamilyOrbits.lean) holds at
every available rank and also applies to maximal chains.

Even on an infinite diagram each vertex has either finitely many or
continuum many neighbours in each direction. Theorem 3.3 proves
that **only finitely many pairs of valencies** occur for any fixed
$H$. Each pair defines a constructible set of laws. This is an
existence result for the finite bound. The calculators give the
actual arrow lists in the finite cases.

For a countable base $k$, Corollary 3.4 identifies the field generated by the coefficients
over $k$ with the field of moduli. A bounded finite extension gives
a field of definition. Its algebraic closure in $\mathbb C$ is the
least algebraically closed field of definition $K_A$ over $k$. In any chain from $A$
to $B$ with $m$ strict steps, the **entire chain** requires at most
$\dim O_A-\dim O_B-m$ new parameters over $K_A$. Also, $A$ has
finite outgoing valency exactly when every target is defined over
$K_A$. The same criterion applies to the sources of incoming arrows.

For any subfield $L\subseteq\mathbb C$ an individual class admits
an $L$-form exactly when a [single minimal presentation](../../lean/FiniteHilbert/IdealToForm.lean)
is fixed over $L$. This is stronger than invariance of the orbit.
The [annihilator correspondence](../../lean/FiniteHilbert/TerminalDescent.lean)
preserves this property. A [rational form](../../lean/FiniteHilbert/RationalForm.lean)
exists exactly when an integral radical table represents the class,
even on an infinite locus.

For countable $k$, the corollary also gives a **countable elementary subdiagram** over
$\bar k$. For any fixed number of vertices, one finite extension of
$k$ realizes all patterns of comparisons, covers, orbit dimensions
and ambient valencies.

## Sharp bounds

Outside the field and full truncations the presentation dimension is at
least $n-1$, where $n=h_1$. Theorem 2.2 classifies equality. At most
two classes can attain this bound at a fixed $H$. The query
`--sharp-count` counts them without constructing the orbits. For
$(1,3,3)$, $(1,3,3,1)$ and $(1,3,3,1,1)$ the answers are 2, 1 and 0.

For a dimension distribution use `--closed-profile`. For $(1,24,150)$
there are 187,692 closed classes across 96 dimensions. The quadratic
algorithm computes by weight and run lengths of binary words, without
listing the monomial bases.
