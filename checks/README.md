# Computing classes and covers

Run these commands in this directory with Python 3.9+ and assertions enabled.

~~~sh
python3 -B hasse.py 1 3 2 1
python3 -B hasse.py --dimensions 1 3 2
python3 -B hasse.py --dimensions --format json 1 2 3 2 1 1 1 1
python3 -B hasse.py --dimensions --format dot 1 3 2 2 | dot -Tpdf -o diagram.pdf
python3 -B atlas.py ../paper/atlas.html
python3 -B check_hasse.py
python3 -B check_tangent.py
~~~

[hasse.py](hasse.py) uses the classifier in [finite_type.py](finite_type.py).
The vertices are the labels from the [paper](../paper/main.pdf), with subscripts
written inline. In F10, `p:label` includes the layer. The arrows are exactly
the covers, oriented from a general class to a special class. In Python the
function `diagram(h)` returns the row and a dictionary from each vertex to
its immediate specializations. Empty lists indicate closed orbits.
For an admissible infinite case it returns `(None, {})`. The calculator takes
a Hilbert function as input and does not identify a class from a multiplication law.

With `--dimensions` the text and JSON outputs also give the presentation
dimension, law dimension and dimension of the derivation space at each vertex
and the drop on every cover. In DOT the vertices show the presentation
dimension and the arrows show the drops. The Python function
`dimensions(h, row, adj)` recovers the triples from the bottom dimension
and the cover drops and checks that the result is independent of path.

Graphviz is only needed to render DOT files or regenerate the [atlas](../paper/atlas.html).
Rebuilding the atlas also requires `lake build` in [lean](../lean/).
The generator reads the integer multiplication tables from Lean and
matches the exported labels with the Python graph. The HTML contains
27 sample diagrams. Choose a dimension to display,
then select any vertex to highlight all comparable classes. Arrows are
labelled when the drop exceeds one. Each vertex also has a multiplication
table and a JSON download. All diagrams work offline.

## Scope of the checks

- [check_hasse.py](check_hasse.py) tests 4,380 finite-type functions of length
  at most 80 from the independent list generator. It verifies graph sizes,
  acyclicity, absence of redundant arrows, extrema, the F4 grid order and
  the F4 sums in Theorem 7.1. It compares finite membership on all admissible
  functions through length 20. The sums of local class counts for lengths
  one to six agree with [Poonen, Table 2](https://math.mit.edu/~poonen/papers/dimension6.pdf).
- [check_tangent.py](check_tangent.py) checks 225 representative algebras
  across eleven functions in F7, F9 and F10. It checks associativity,
  dimensions of actual powers and the rank of the Leibniz system over the
  rationals. For each of 390 sampled arrows the ideal-orbit dimension drops by
  one. With $D=\dim\mathfrak m$ and $n=h_1$, the dimension is
  $nD-\dim\operatorname{Der}(A)$ because generating tuples form an open
  subset of $\mathfrak m^n$ and the fibres over ideals are automorphism torsors.
  Law-orbit dimensions differ by the constant $D(D-n)$ at fixed $H$.
  The rank check cannot prove closure containment or exclude missing classes.

## Comparison with the Lean proofs

After running `lake build` in [lean](../lean/), run `python3 -B check_lean.py`
in this directory. The script runs Lean's [CLI](../lean/Checks/Hasse.lean)
and checks all 4,380 finite diagrams through length 80, including the printed
vertex names and all 157,332 covers. It derives the chain lengths from the
Python graph and checks the ranks of its vertices by testing whether all
paths from each vertex to the minimum have equal length. It also compares
3,618 admissible infinite cases and nine invalid inputs. The length query
is checked against the graph sums through 80 and against the pinned
companion's function counts for lengths 1 to 1,024, 3,003, $10^6$ and $10^{12}$.

Run `python3 -B check_closed.py` after the same build. It compares
the 9,755 closed representatives on all 3,933 admissible functions
through length 20, plus nine invalid lists. [check_closed.py](check_closed.py)
scans the words in descending lexicographic order, using the least
divisor and adjacent replacements. Lean grows shifted sets one word
at a time. The test compares the full standard monomial lists and
checks every divisor, every upward replacement and every layer size.

[check_quadratic.py](check_quadratic.py) compares 6,149 closed counts
with coefficients of $\prod_{i=1}^n(1+X^i)$ computed by integer
multiplication in base $2^{n+1}$. It includes every quadratic size
through 32 variables, the central coefficient at 100 variables,
the two ends for $10^6$ and $10^{12}$ variables, and invalid inputs.

[check_dimensions.py](check_dimensions.py) compares all 9,755 closed
representatives in the same range through length 20 with the three
dimensions returned by `--closed-dimensions-jsonl`. It constructs the
radical multiplication tables and solves the full Leibniz equations by
exact rational elimination. The Lean calculator counts forbidden
substitutions on words. In this range 2,238 functions have closed
classes of different dimensions. The same calculation checks
`--sharp-count-jsonl`. Among these 3,933 functions, 3,830 have no class
of presentation dimension $n-1$, 102 have one and only $(1,3,3)$ has
two. Subtraction is truncated to zero for the field.

[check_sharp.py](check_sharp.py) generates all equality profiles through
degree 10 for $2\le n\le8$ by varying the cutoffs. It counts monomials
block by block and checks the inverse count on 18,379 inputs, including
neighbouring coefficients, long full prefixes and dimensions up to
$10^{30}$. Among them 68 have two equality classes.

[check_profiles.py](check_profiles.py) builds triangular diagrams
from strict partitions and compares their actual partner sets with
`--closed-profile-jsonl`. The 561 queries cover every quadratic size
through 13 variables, central sizes in 16, 20 and 24 variables, both
ends of layers up to $10^{30}$ variables and invalid inputs. At
$(1,24,150)$ it verifies all 96 multiplicities, totalling 187,692.
[check_dimensions.py](check_dimensions.py) also compares the profiles
with the rational ranks at every length through 20.

[check_maxima.py](check_maxima.py) checks both maximum sizes and every
maximizing function against all 16,788 adjacency lists through length
160. It separately tests compressed answers at seven large lengths,
up to $10^{30}+3$. The two sets of maximizers differ at 19, 21, 86
and 88. At 88 they still have a common member.

[check_orbits.py](check_orbits.py) compares all 129,300 labelled
triples and 157,332 cover drops in the same 4,380 finite diagrams
through length 80 with `--dimensions-jsonl`. Of these covers, 76,193
have drop greater than one. The script checks their distribution
in each diagram, the 3,618 infinite cases and the nine invalid inputs.
As a separate test, [orbit_models.py](orbit_models.py) builds
representatives of all 2,375 classes for the 315 finite functions
through length 20. Exact rational elimination on their Leibniz equations
gives an independent dimension calculation at every vertex.

[check_summary.py](check_summary.py) checks the short query against the
same 4,380 diagrams, 3,618 infinite cases and nine invalid inputs. It
also compares F2 and F3 with direct chain formulas in nine cases with
$10^6$, $10^{12}$ and $10^{30}$ classes.

[check_chains.py](check_chains.py) computes path counts by length on the
independent diagrams. It checks the complete `--chain-profile-jsonl`
answer for the 4,380 finite cases, 3,618 infinite cases and nine invalid
inputs above. Six further tests include a chain with $10^{30}$ vertices
and a triangular diagram with $\operatorname{Cat}_{1024}$ maximal chains.

[check_plane_cubic.py](check_plane_cubic.py) verifies the plane cubic
reports using exact calculations in a monomial basis. It differentiates
the coefficients, takes the Hessian determinant and checks its full
pencil identity. The inputs include rational changes of coordinates
and scalar multiples of each singular type, large fractions,
binomials, smooth forms, zero and malformed rows. The test checks 433 inputs covering
111 classes, with eight additional malformed rows. For each
of the 844 exported integral tables it checks every coefficient,
associativity, the Hilbert function and all derivation equations. Run
`python3 -B check_plane_cubic.py` after building Lean.

[check_cubic_pencil.py](check_cubic_pencil.py) checks rational two-row
matrices via the Jacobian of the two binomial cubics. It compares
labels, the opposite sign, the unsigned quartic and every neighbour.
It reads the cubic products back from the integral representative
and independently checks associativity, radical powers and the
Leibniz equations over the rationals. The tests cover 1,335 matrices
including 141 of rank below two, 176 distinct tables and seven
malformed inputs. Run `python3 -B check_cubic_pencil.py` after
building Lean.

[check_quartic.py](check_quartic.py) tests both `--quartic-jsonl` and
`--quartic-relation-jsonl` on 292
binomial tuples. It determines root multiplicities independently
by successive polynomial gcds, allowing for infinity, and checks
the labels, targets, valencies and dimensions. It recovers two
generators modulo the radical square from the exported tables,
reads back all five quartic coefficients in the functional case and
computes the one-dimensional kernel of the five products in the
relation case. Dividing by the binomial coefficients recovers the
second tuple. Both give the same class label.
Run `python3 -B check_quartic.py` after building Lean.

[check_common_sources.py](check_common_sources.py) independently enumerates
root multiplicity partitions, their outgoing labels and all subsets
of those labels. It checks every subset of possible positive labels
through binary degree 28 and scalar degree bound 14. The comparison
includes empty, finite and positive-dimensional families, duplicate
labels, invalid inputs and recovery. Run
`python3 -B check_common_sources.py` after building Lean. The test
uses 49,160 binary and 32,776 scalar input lines for common sources.
The exact-neighbourhood tests compare complete sets of outgoing labels
through degree 20 in the binary case and bound 14 in the scalar case.
They use 3,165 and 33,308 input lines respectively, including reordered
lists with duplicates and invalid requests.

[check_binary.py](check_binary.py) tests `--binary-jsonl` on
274 split inputs through degree 64. It enumerates bijections of
distinct points preserving their multiplicities. For a candidate
bijection $x\mapsto y$ with at least three distinct points, a
projectivity exists exactly when the rows $(1,x,y,xy)$ have rank
less than four. A singular nonzero bilinear form can vanish on at
most two pairs with both coordinates distinct. The test uses
exact rational elimination. It checks the returned tuples, both
order and cover directions, all local labels and valencies, and
recovery after eight malformed inputs. Run `python3 -B check_binary.py`
after building Lean.

[check_binary_tables.py](check_binary_tables.py) tests two output
tables per binary form. It computes elementary symmetric functions
by subset enumeration for `--binary-tables-jsonl`. It uses a second
formula for Taylor coefficients for `--form-tables-jsonl`, including
forms where the last trial is the first successful one. Both are
compared with `--monic-tables-jsonl`. For every case it recovers the
two generators and all basis monomials from the product, then checks
every product against the relation and its dual. After building Lean
run `python3 -B check_binary_tables.py`. The fixed test set covers
700 tables and 86,522 products. It includes 98 homogeneous inputs
compared with their monic representatives, 63 comparisons with split
inputs and 19 invalid requests.

[check_tables.py](check_tables.py) reads the sparse output of
`--tables-jsonl` and `--closed-tables-jsonl`. Through length 20 it
checks associativity, radical powers and exact rational Leibniz ranks
for all 2,375 vertices of 315 finite diagrams. For the 9,755 closed
classes on arbitrary loci it compares every product with direct
multiplication of standard monomials.

These comparisons test the Python and command-line implementations.
The [Lean theorems](../lean/README.md) apply for arbitrary lengths and
inputs and do not depend on these tests.

[check_tails.py](check_tails.py) tests the affine order for $2\le d<e$.
It compares 504 pairs of root lists by enumerating affine maps and
941 pairs of polynomials by testing weighted identities. The cases
include irreducible quadratics with known repetitions, changes of
coordinates and a degree-40 input. It also verifies the
projective parameter in degree five. It checks 18 malformed requests
and reconstructs the word basis in 238 canonical integral tables,
verifying 83,570 products. Run `python3 -B check_tails.py` after
building Lean.

[check_forms.py](check_forms.py) compares arbitrary binary forms
by exact cross ratios in $\mathbb Q(i)$, allowing points at infinity
and repeated factors. It checks all 298 queries and 38 invalid inputs
across the four coefficient modes. It computes 766 signature rows
independently by centering the marked points and multiplying linear
factors. Run `python3 -B check_forms.py` after building Lean.

[check_models.py](check_models.py) checks 383 model queries and
134 rejections. Direct factorization over $\mathbb Q(i)$ supplies
937 test roots including 54 nonrational ones. The script compares
615 multiplicity factors, tests automatic and explicit choices,
recovers 367 rational representatives and verifies 70,446 products
in 412 integral tables.
Run `python3 -B check_models.py` after building Lean.

## Symmetric pencils

Run these tests from `checks/` after the Lean build.

| Command | Coverage |
|---|---|
| [`python3 -B check_quaternary_models.py`](check_quaternary_models.py) | Rational models, exceptional inputs and integral tables |
| [`python3 -B check_quaternary_input.py`](check_quaternary_input.py) | Rational coordinate changes, minors and class identification |
| [`python3 -B check_pencil_ranks.py`](check_pencil_ranks.py) | Joint ranks, residual-size counts and malformed inputs |
| [`python3 -B check_rank_diagrams.py`](check_rank_diagrams.py) | Named finite diagrams and ambient covers, empty and infinite requests, text and JSON |

The [rank proofs](../lean/FiniteHilbert/NamedRankQuery.lean) identify the classes behind the names. Serialization and process I/O are tested separately. The residual-size command returns counts and dimensions only.

## Checks for the earlier classification

The following tests concern the [earlier paper](../topics/finite-type/original/main.tex)
and its [proof notes](../topics/finite-type/proofs/).

## Testing a Hilbert function

In this directory, use Python 3.9 or newer with only the standard library. Supply the positive entries beginning with one and omit trailing zeros. The two commands below should respectively return continuum and finite.

~~~sh
python3 -B finite_type.py 1 2 2 2 1 1
python3 -B finite_type.py 1 2 2 2 1 1 1 1
python3 -B check_table.py
~~~

The first program tests Macaulay growth and evaluates the classification. The portable version of the second test compares 1,280 Macaulay successors with lex counts. It enumerates all admissible functions through length 20 and independently generates the finite rows by length. The 3,933 admissible functions include 315 finite cases and 3,618 with a continuum of classes. The finite-row generator also tests validity, membership and absence of duplicates through length 80. Its tests beyond 20 do not enumerate all admissible functions. The output by length is in [counts.txt](counts.txt).

## Parameter families

[The 28 examples](witnesses.m2) use Macaulay2. A second implementation [uses BigInt elimination](word_check.js) over the same rational function field. Each should reproduce [the recorded results](witnesses.txt) line by line. The original runs used Macaulay2 1.26.06 and Node 26.8.1. The labels refer to proof parts and section numbers. The first index for B includes the tangent two. For D3 the indices are $(k,p)$.

~~~sh
M2 --no-threads -q --silent --no-prompts --stop --no-debug -e 'pilotOnly=false; load "witnesses.m2"; exit 0'
node word_check.js
~~~

Each line gives the name, the Hilbert function of actual powers, the rank of the infinitesimal change-of-generators map, the augmented rank and the outcome. There are 22 rank increases. The six equal-rank controls are B $(3,4)$, C5 at $e=5$, C7 at $e=5,7$ and D3 at $(4,3),(6,5)$.

In the truncated polynomial space over $K=\mathbb Q(u)$ form all monomial multiples of the relations up to the cutoff. Projecting the span to words of degrees below $j$ computes the defining subspace of $A/\mathfrak m^j$. Subtract the projected dimension from the number of words. Successive differences of the resulting lengths give $H$.

For the displayed relations $f=(f_1,\ldots,f_r)$, both implementations test whether $-\partial_u f$ lies in the image of
$$
J_f\colon\mathfrak m^{\oplus3}\longrightarrow A^r.
$$
The full cutoff is imposed. Its differentiated rows vanish because the allowed corrections have positive order. Binary presentations set the third generator to zero. Macaulay2 projects along the ideal using its annihilating linear functionals. The independent implementation includes a copy of the ideal in each target component and eliminates over $\mathbb Q(u)$ without division.

A rank increase rules out a complex isomorphism between fibers at two algebraically independent parameter values $\lambda,\mu$ over $\mathbb Q$. Indeed, extend the pair to a transcendence basis and choose a derivation of $\mathbb C$ killing $\lambda$ and taking $\mu$ to one. It acts on the coefficients in the first fiber. Transporting the derivation along a hypothetical isomorphism yields positive generator corrections in the second fiber. To see positivity, a nonzero nilpotent $a$ with index $k$ satisfies $ka^{k-1}D(a)=0$, so $D(a)$ cannot be a unit. Differentiation now solves the displayed membership problem at $\mu$, contrary to the rank increase, which persists under the field embedding. Distinct elements of one transcendence basis therefore give continuum many classes.

No conclusion about arbitrary specializations follows from these generic ranks. Solubility of a linearized system alone does not prove finiteness. Use the algebraic normal forms for finite cases.

## Distinct Hasse orders

Run `python3 -B check_orders.py` after building Lean. It groups
9,586 finite diagrams through length 120 by the vertex, arrow and
maximal chain counts read from the directed graphs. Every match
is checked by an edge-preserving bijection. It compares all 249
representatives pairwise using `--same-order-jsonl`, checks the
group memberships, and tests empty, infinite and large inputs.
The `--order-count` test also checks the arithmetic formula at
three large lengths by the period-twelve recurrence.

## Reconstructing Hilbert functions

`python3 -B check_inverse.py` compares the complete inverse lists with
functions grouped by length and the two graph counts. It tests all 9,138
attained triples through length 120 and 50,937 impossible triples.
The test also checks the order of eight binomial pairs at length 3,003
and exercises compressed output with parameters as large as $10^{30}$.
The `--recovery` comparison uses the size of each fibre observed in
the enumeration, followed by five large inputs.

`python3 -B check_recognition.py` supplies each of the six triples
in Theorem 7.4 from the Python diagrams and their closed vertex.
Through length 120 this verifies 57,516 recoveries and 56,839
impossible inputs. Five malformed requests are followed by 66 large
compressed cases to check that the same JSON Lines session recovers.

## Order automorphisms

`python3 -B check_symmetry.py` independently partitions the vertices
by ancestor and descendant counts and refines those parts using
directed adjacency. It enumerates the remaining permutations and
compares the entire group with the printed generators. Through length
120 there are 9,142 rigid orders counted by Hilbert function, 335
with two automorphisms and 109 with eight. The second test checks
49,807 pairs with and without dimension labels. The test of
`--symmetry-count` sums the permutation counts over orders, functions
and pairs at each length through 120. Six large lengths have a
separate check using the multiplicities of the order types. The atlas also
checks all the returned generators against the displayed edges,
class names and dimensions before embedding the diagrams.

## Regular diagrams of cyclic pairs and simple spectra

After the Lean build, run `python3 -B check_regular.py` from this directory.
For each size from 2 through 14 the test uses every valid input.
It adds a simple source and the equal pair in size 16. It forms all
comparisons directly from dominance of partitions and takes the
transitive reduction. It compares the entire adjacency list, including
the source key, the terminal vertices and the absence of duplicates.
For the count command the script uses Euler's pentagonal recurrence
through size 300. Both modes reject malformed lines and continue
processing the next input. These tests exercise the JSON interface.
The proofs for all sizes are in
[WrittenRegularDiagram](../lean/FiniteHilbert/WrittenRegularDiagram.lean)
and [WrittenPolarDiagram](../lean/FiniteHilbert/WrittenPolarDiagram.lean).

## Quaternary pencil samples

Run `python3 -B check_quaternary_samples.py` after `lake build`.
The script starts from the arrows of Theorem 17, checks the six
optimal choices among all 2,048 subsets of levels, and reconstructs
the full and induced orders in the two sample commands through
depth twelve. It plays finite comparison games through depth three
and checks the effects of single deletions. The proofs for arbitrary
subsets of the complex orders are in [QuaternaryDepth](../lean/FiniteHilbert/QuaternaryDepth.lean)
and [QuaternaryLower](../lean/FiniteHilbert/QuaternaryLower.lean).

## Terminal profiles and quartic samples

Run `python3 -B check_terminal.py` to compare both Lean input modes
with independent binomial and orbit computations. The finite
examples also use the diagrams in `hasse.py`. The grid covers all
92,312 terminal profiles with one to ten generators and last degree
two through eight. Extra cases test the compressed format with
inputs up to $10^{30}$ and both parsers after invalid lines.

[check_cubic_samples.py](check_cubic_samples.py) checks the minimum
samples for cubic pencils and plane cubics through depth 12. It
verifies the tables, dimensions and arrows and compares every subset
of finite test diagrams through depth three. The proofs for complex
classes are in [PencilOptimal](../lean/FiniteHilbert/PencilOptimal.lean)
and [PlaneOptimal](../lean/FiniteHilbert/PlaneOptimal.lean).
Run `python3 -B check_cubic_samples.py` after `lake build`.

Run `python3 -B check_quartic_samples.py` to recover the output
or relation quartic from each integral multiplication table and
check the arrows and dimensions. The script compares finite
samples by a back-and-forth game in small depths. The assertion
about the entire complex diagram uses the Lean proofs in
[QuarticNamed](../lean/FiniteHilbert/QuarticNamed.lean).
