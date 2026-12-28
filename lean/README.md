# Finite Hilbert functions in Lean 4

For the current two papers open [Orders.lean](FiniteHilbert/Orders.lean) and
[Geometry.lean](FiniteHilbert/Geometry.lean). The [result index](../VERIFICATION.md)
matches the numbered statements, guide pages and declarations. Both modules are
imported by the library root and included in the axiom audit and kernel replay.

Start with the [mathematical statements](STATEMENTS.md). The entry point is
[FiniteHilbert.lean](FiniteHilbert.lean). The principal results use the
quotient of actual local complex algebras by algebra isomorphism. In particular,
the orbit classifications and their closure orders have been proved for all
the parameters in the table.

[Finite orders](../topics/finite-orders/) · [Geometry](../topics/geometry/STATEMENTS.md) · [Forms](../topics/forms/STATEMENTS.md) · [Pencils](../topics/pencils/STATEMENTS.md) · [Executable declaration list](Checks/Guide.lean)

## Reproduce the checks

Run from this directory with Elan installed. [lean-toolchain](lean-toolchain)
selects Lean 4.21.0. [lakefile.toml](lakefile.toml) pins the
[companion project](https://github.com/qiaoyikun/hilbert-modality-one/tree/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/HilbertModality).
Keep [lake-manifest.json](lake-manifest.json) for the transitive versions.
The first checkout needs access to the dependencies. To use the Mathlib
binary cache, run `lake exe cache get` before building.

~~~sh
lake build
lake env lean Checks/Readers.lean
lake env lean Checks/Examples.lean
lake env lean Checks/Duality.lean
lake env lean Checks/Audit.lean
lake env lean --run Checks/Replay.lean
~~~

On a machine with limited memory, `LEAN_NUM_THREADS=2 lake build` limits
parallelism. The replay is a separate check and can take several minutes.

- [Readers](Checks/Readers.lean) prints the two entries’ compiled theorem types and checks selected proof dependencies.
- [Examples](Checks/Examples.lean) includes concrete and symbolic uses of the theorems.
- [Duality](Checks/Duality.lean) checks the dependencies of both
  proofs for $(1,4,8)$. It requires the bounds for $(1,4,2)$, rules
  out the companion's separate two-relation calculation and our finite
  classification, and checks that each proof avoids the other method.
  It also checks three last-layer reductions and the proof of the
  common binary modality formula in every degree. Further checks
  trace the arithmetic comparison, descent of actual forms and the
  completeness of rational reports back to their separate arguments.
  For positive dependencies the final batch first looks for paths
  within the two projects. Any external or missing name triggers a
  full traversal for that goal. Exclusions and the axiom audit always
  use the full dependency graph.
- [Audit](Checks/Audit.lean) checks the transitive axiom dependencies of all
  safe, non-partial declarations from both projects reached by the root import.
  Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
  A single traversal covers all such declarations. The final
  `#print axioms` lines show individual examples.
- [Replay](Checks/Replay.lean) starts from the external dependencies with
  neither project imported. It submits each project's safe declarations,
  including private theorems, to the kernel in import order. It rejects
  axioms, skipped theorems, conflicting duplicate declarations and missing
  principal results.

## Query the order or the totals

~~~sh
lake env lean --run Checks/Hasse.lean 1 3 2 1
lake env lean --run Checks/Hasse.lean 1 3 2
lake env lean --run Checks/Hasse.lean 1 4 2
lake env lean --run Checks/Hasse.lean --summary 1 1000000000000 1
lake env lean --run Checks/Hasse.lean --chain-profile 1 3 2 1
printf '%s\n' '[1,3,2]' '[1,3,2,1]' | lake env lean --run Checks/Hasse.lean --chain-profile-jsonl
lake env lean --run Checks/Hasse.lean --dimensions 1 3 2 1
lake env lean --run Checks/Hasse.lean --tables 1 3 5
lake env lean --run Checks/Hasse.lean --closed-tables 1 3 3 1
printf '%s\n' '[1,3,2]' '[1,4,8]' | lake env lean --run Checks/Hasse.lean --tables-jsonl
printf '%s\n' '[1,3,3]' '[1,4,8]' | lake env lean --run Checks/Hasse.lean --closed-tables-jsonl
printf '%s\n' '[1,2,1]' '[1,3,6,1,1]' | lake env lean --run Checks/Hasse.lean --dimensions-jsonl
lake env lean --run Checks/Hasse.lean --closed 1 3 3
lake env lean --run Checks/Hasse.lean --closed-count 1 4 2
lake env lean --run Checks/Hasse.lean --sharp-count 1 4 10 10
lake env lean --run Checks/Hasse.lean --closed-profile 1 6 10
printf '%s\n' '[1,3,3,1]' '[1,24,150]' | lake env lean --run Checks/Hasse.lean --closed-profile-jsonl
printf '%s\n' '[1,3,3]' '[1,3,3,1]' '[1,3,3,1,1]' | lake env lean --run Checks/Hasse.lean --sharp-count-jsonl
lake env lean --run Checks/Hasse.lean --closed-dimensions 1 3 3 1
printf '%s\n' '[1,3,3]' '[1,3,3,1]' | lake env lean --run Checks/Hasse.lean --closed-dimensions-jsonl
printf '%s\n' '[1,100,2525]' | lake env lean --run Checks/Hasse.lean --closed-count-jsonl
printf '%s\n' '[1]' '[1,3,3]' | lake env lean --run Checks/Hasse.lean --closed-jsonl
lake env lean --run Checks/Hasse.lean --length 6 7 30 3003
lake env lean --run Checks/Hasse.lean --order-count 0 6 15 16 27 88 1000000000000
lake env lean --run Checks/Hasse.lean --same-order 1 2 2 2 2 1 --to 1 2 2 2 1 1 1 1
printf '%s\n' '[[1,3,2],[1,3,4]]' | lake env lean --run Checks/Hasse.lean --same-order-jsonl
lake env lean --run Checks/Hasse.lean --symmetry-count 9 13 120
lake env lean --run Checks/Hasse.lean --symmetries 1 2 3 2 1 1
lake env lean --run Checks/Hasse.lean --symmetries-json 1 3 6 1 1
lake env lean --run Checks/Hasse.lean --isomorphisms 1 2 2 1 --to 1 2 3 4 1 1
lake env lean --run Checks/Hasse.lean --inverse 9 3 2
lake env lean --run Checks/Hasse.lean --inverse-json 3003 1 0
printf '%s\n' '[10,9,11]' '[11,9,11]' '[12,9,12]' | lake env lean --run Checks/Hasse.lean --inverse-jsonl
lake env lean --run Checks/Hasse.lean --recovery 7 9 17 18 35 88 1000000000000
lake env lean --run Checks/Hasse.lean --recognize classes both 3 26 10
lake env lean --run Checks/Hasse.lean --recognize covers orbit 7 5 26
lake env lean --run Checks/Hasse.lean --recognize-json classes aut 3003 1 15010
printf '%s\n' '["classes","both",3,26,10]' '["covers","both",5,26,10]' | lake env lean --run Checks/Hasse.lean --recognize-jsonl
lake env lean --run Checks/Hasse.lean --maxima 19 21 86 88 89
lake env lean --run Checks/Hasse.lean --maxima-json 3 88 1000000000000
printf '%s\n' '[1,2,2,1]' '[1,4,2]' '[1,2,2,3]' | lake env lean --run Checks/Hasse.lean --jsonl
~~~

Give the coefficient list including the initial one, without trailing zeros.
At `1 3 2 1` there are 18 classes, 31 covers, two components and maximal
chains of lengths 5 and 6. At `1 3 2` there are eight classes, nine covers
and chains of lengths 4 and 5. Only the latter diagram fails to admit a rank
function. At `1 4 2` there are continuum many classes.

The command `--same-order` compares unlabelled specialization orders.
It accepts two lists separated by `--to`. In `--same-order-jsonl`, each
input is a pair of arrays and the result is `true`, `false`, or `null`
when at least one stratum is empty or infinite. For example the two
nine-vertex inputs above give `false`. Both have eleven arrows but they
have four and five maximal chains. The pairs of counts alone suffice at
a common length. For `--order-count` the output is a CSV row per length.
It counts distinct finite orders, ignoring algebra names and orbit
dimensions. At length six, for instance, eight Hilbert functions give
six orders. Neither command constructs the diagrams.

Use `--symmetry-count` for the [totals by length](STATEMENTS.md#counting-all-order-isomorphisms-at-a-given-length).
The columns `rigid,two,eight` count Hilbert functions by the number
of order automorphisms. The columns `onOrders,onFunctions` sum group
sizes once per distinct order and once per function. The final columns
count ordered pairs admitting an order isomorphism, then all such
isomorphisms, including the diagonal.

~~~csv
length,functions,orders,rigid,two,eight,onOrders,onFunctions,matchedPairs,isomorphisms
9,14,9,13,1,0,10,15,30,31
13,20,16,16,3,1,25,30,28,40
120,158,151,154,3,1,160,168,192,204
~~~

The `--symmetries` command displays **automorphisms of the order**.
Each line is one generator, with all pairs on that line exchanged
simultaneously. Select any subset of lines to get one automorphism.
For F7 there is one line of three exchanges. F12 has three separate
lines and eight automorphisms. All three numerical labels are invariant.

Use `--isomorphisms` with two coefficient lists separated by `--to`
to count maps between the orders and maps that also preserve all
dimensions. For $(1,2,2,1)$ and $(1,2,3,4,1,1)$ the counts are two
and zero. Both commands support `-json` and `-jsonl`. The batch input
is one coefficient list or one pair of lists per line, respectively.
A `null` response indicates that a stratum is empty or infinite.
See [Automorphisms of the Hasse order](STATEMENTS.md#automorphisms-of-the-hasse-order).

To solve the inverse problem, give `--inverse` three nonnegative
integers in the order **algebra length, vertices, covers**. For example
`--inverse 9 3 2` gives the four functions
$(1,3,1^5)$, $(1,3,5)$, $(1,2,3,1^3)$ and $(1,2,3,3)$.
With more than one vertex this is the unique triple giving four
solutions. Length seven with the same counts gives three, and all
other such triples give at most two. At $(3003,1,0)$ there are
eight solutions, the full truncations corresponding to all eight
positive ordered representations of 3003 as a binomial coefficient.

Each record from `--inverse-json` is either `{"full":[n,d]}`, the full
truncation on $n$ variables through degree $d$, or `{"start":[...],
"twos":t,"ones":s}`, a fixed start followed by $t$ twos and $s$
ones. In `--inverse-jsonl` each input is an array of three integers.
The response is an array of all matching records. The empty array
means no matching finite stratum. The arithmetic works on compressed
parameters even when the requested length is enormous.

The `--recovery` columns give the length, number of distinct orders,
number of orders with multiple Hilbert functions, and number of
uniquely determined functions. At length 88 these are 88, 112, 3 and
109. This last count only requires arithmetic and one square test.
See [Corollary 7.3](STATEMENTS.md#recovering-the-hilbert-function).

The inverse can also use the dimensions at the **closed class**.
Run `--recognize` with `classes` or `covers`, followed by a label
selector and three nonnegative integers.

|Selector|Inputs in order|
|---|---|
|`aut`|Length, count, automorphism dimension|
|`orbit`|Length, count, law-orbit dimension|
|`both`|Count, law-orbit dimension, automorphism dimension|

The two length-seven examples have the same dimensions 26 and 10.
With `--recognize classes both 3 26 10` the answer is $(1,2,2,2)$.
With `--recognize covers both 5 26 10` it is $(1,2,2,1,1)$.
The `-json` form returns the compressed solution, length, both
counts and both dimensions, or `null` for an impossible triple.
For `--recognize-jsonl`, send an array such as
`["classes","aut",3003,1,15010]` per line. The answer in this case
is the full truncation on five generators through degree ten.
Malformed input returns an error object, and the batch continues.
See [Theorem 7.4](STATEMENTS.md#recognition-from-one-count-and-two-dimensions).

The `--chain-profile` command counts **maximal chains by length**
without constructing the diagram. Length is the number of arrows.
For `1 3 2 1` it gives 10 chains of length 5 and 20 of length 6.
Both pencil diagrams have one of length 4 and two of length 5.
The triangular F4 diagram has the Catalan number
$\binom{2a}a/(a+1)$ of chains. F10 has
$2\binom{k+3}4-\binom{k+2}2+4$.
In JSON Lines, a finite answer has `kind`, `profile` (pairs of length
and count, in strictly increasing order of length) and `chains`
(the total). Other inputs return the `empty` or `continuum` tag.
The proofs count elements of `Flag (Classes H)`, where a flag is
an inclusion-maximal totally ordered subset.

For **every finite row**, `--dimensions` prints one row per class with
the dimensions of its presentation orbit, law orbit and derivation
space. It then prints each arrow with its dimension drop. In the
example `1 3 2 1` the two maximal labels `R2` and `S1` have presentation
dimensions 10 and 9. Their common lower set has maximum `B2` of dimension
8. All 31 arrows have drop one. The JSON mode `--dimensions-jsonl`
returns `kind` and, on a finite row, arrays `vertices` and `arrows`.
The order of both arrays agrees with the adjacency list. Empty and
infinite loci have kinds `empty` and `continuum`, respectively.

To construct the algebras, use `--tables` on a finite diagram or
`--closed-tables` for the closed classes on **any** locus. The tables
use a basis $e_0,\ldots,e_{d-1}$ of the maximal ideal, where $d$ is
the reported `rank`. Each entry `[i,j,k,c]` with $i\le j$ contributes
$c e_k$ to $e_i e_j$. Sum the contributions, use zero for an empty
sum, and extend by commutativity. Adjoin the unit as a separate basis
element. The field has rank zero and no entries.

`--tables-jsonl` uses the same three kinds as `--dimensions-jsonl`.
For a finite locus each vertex has `label`, `rank` and `entries`, in
the order of the adjacency list. `--closed-tables-jsonl` returns a list
with `standardWords` in place of `label`. Delete the unit from the word
list to read the radical basis in order.

For **any** Hilbert function, `--closed` lists the standard monomials
of every closed class. Take the quotient by the ideal of all omitted
monomials. For example, `1 3 3` gives two minima with standard quadrics
$x_0x_2,x_1x_2,x_2^2$ and $x_1^2,x_1x_2,x_2^2$. The infinite locus
`1 4 2` has one. In `--closed-jsonl`, a word is a sorted list of
zero-based variable indices and `[]` is the unit. The count alone
is available with `--closed-count`. It bypasses enumeration on finite
rows and in at most two variables. For $(1,n,r)$, the count is the
coefficient of $X^r$ in $\prod_{i=1}^n(1+X^i)$. The implementation uses
the symmetry about $\binom{n+1}2/2$ and computes only the coefficients
it needs. Listing the actual representatives can still be expensive.

`--closed-dimensions` gives each standard set followed by the dimension
of its presentation orbit, law orbit and derivation space. For
$(1,3,3,1)$ the triples are $(2,30,19)$ and $(4,32,17)$. The JSON
version emits a list of objects per line, with keys `standardWords`,
`presentation`, `law` and `derivations`.

Use `--closed-profile` to group closed classes by dimension. For
$(1,6,10)$, the five classes have presentation dimensions 8, 12, 13,
14, 14. The text output includes law and derivation dimensions.
`--closed-profile-jsonl` returns the pairs
`[[8,1],[12,1],[13,1],[14,2]]`, each giving the presentation dimension
and its multiplicity. The pairs are strictly ordered, have positive
multiplicities and sum in the second coordinate to the closed count.
For finite rows the calculator can take the formula for the minimum.
For a quadratic layer it uses the binary code and combines states with
the same weight, dimension and initial run data. It uses symmetry and
strips off the leading zero bits forced by the weight. Large central
layers can still be expensive. The general case uses shifted sets.

Use `--sharp-count` to count classes with presentation dimension $n-1$
without enumerating any monomials. For $n\ge2$ outside full truncations
this is the smallest possible dimension across all functions of embedding
dimension $n$. A given function can have zero, one, or two such classes.
For example $(1,3,3)$, $(1,3,3,1)$ and $(1,3,3,1,1)$ give 2, 1 and 0.
The last function still has closed classes. The bound uses natural-number
subtraction for the field. Both the field and a one-generator truncation
give 1. The JSON lines mode `--sharp-count-jsonl` returns one integer
per list, with 0 for an invalid function.

A line `R2 -> R1  A2` lists the immediate proper specializations of `R2`.
A line with no arrow is a closed orbit. Labels are local to a fixed
function. In F10 the number before the colon is the layer. The length
query reports the numbers of functions of finite type, modality one and
modality at most one, then the total classes, covers and components over
the finite-type functions. An input function can also be queried without
constructing the graph.

For a fixed length, `--maxima` gives both maxima over the nonempty
finite diagrams and **every** function attaining each. A block such
as `2^[5]` means five twos. At length 86 the binary grid gives 252
vertices and the block following a three gives 493 covers. At length
88 two functions give 505 covers. `--maxima-json` outputs one object
per supplied length. To expand a form, take its `start` list, append
`twos` copies of 2 and then `ones` copies of 1. Even for extremely
large lengths, the abbreviated result needs no expansion. Length 0
returns empty lists and the convention of a zero maximum.

~~~lean
import FiniteHilbert
open FiniteHilbert FiniteHilbert.Calculator

#eval counts? [1,3,2,1]
#eval chains? [1,3,2,1]
#eval chainProfile? [1,3,2,1]
#check Calculator.chainProfile?_correct
#eval byLength 6
#eval closedCount [1,3,3]
#eval sharpCount [1,4,10,10]
#eval closedProfile [1,6,10]
#eval Length.Maxima.answer .covers 88
#check Length.Maxima.winner_iff
#check Length.Maxima.common_iff
#check Monomial.Quadratic.largest_count
#check Calculator.closedProfile_correct
#check Calculator.sharpCount_correct
#check Monomial.Sharp.Terminal.half_count
#eval closedList [1,4,2]
#eval (closedDimensions [1,3,3,1]).map Prod.snd
#check SymSq.dualHomeomorph
#check SymSq.dual_families
#check SymSq.dual_modality
#eval dimensions? [1,2,1]
#check Row.tableZ_correct
#check Calculator.tables?_correct
#check Calculator.closedTables_correct
#check SparseTable.Represents.integral_form
#check Descent.finite_iff_forms
#check Descent.common_boundary
#check Parameters.count_isLeast
#check Parameters.stratum_spectrum
#check Parameters.modality_one
#check Parameters.common_lower
#check Uniform.constructible_closure
#check Moduli.hasse_graph
#check Moduli.valency_locus
#check Moduli.finite_valencies
#check Moduli.valency_bound
#check Parameters.InvariantRelation.modality
#check SymSq.dual_count
#check SymSq.two_relations_by_fields
#check SymSq.twoEight
#check Parameters.Invariant.multisection
#check Parameters.selected_minimum
#check Parameters.code_injective
#check Parameters.mem_moduliField
#check Parameters.bounded_descent
#check Parameters.form_iff_fixed
#check Parameters.modality_over
#check Parameters.modality_atMost_by_orbits
#check Parameters.modality_by_orbits
#check Parameters.orbitsAt_equiv
#check Projection.finite_projection_iff
#check Projection.separating_projection
#check Parameters.modality_bounded_iff
#check Parameters.modality_one_scalar
#check Parameters.modality_by_finite_map
#check Parameters.linearCode_rank
#check Parameters.linearCode_descent
#check Parameters.RespectsTwists.degree_sum
#check Parameters.separating_code
#check Parameters.linearParameters_iff
#check Parameters.LinearParameters.root_unique
#check Parameters.LinearParameters.coefficients_graph
#check Parameters.LinearParameters.primitive
#check Parameters.LinearParameters.modality
#check Parameters.LinearParameters.hasse_graph
#check Parameters.LinearParameters.factor_orbits
#check Parameters.LinearParameters.irreducible_iff
#check Parameters.definedOver_iff
#check Parameters.laws_hasse_defined
#check Parameters.LinearParameters.hasse_defined
#check Parameters.piecewiseRational_iff
#check Parameters.tableCode_rational
#check Parameters.LinearParameters.coefficients_rational
#check Parameters.LinearParameters.decode_rational
#check Codes.polynomial_fibres_iff
#check Parameters.LinearParameters.class_system
#check Parameters.LinearParameters.table_system
#check Parameters.LinearParameters.table_root_form
#check Parameters.modality_tables_iff
#check Parameters.modality_normal_forms_iff
#check Parameters.normal_forms_finite_rows
#check Parameters.normal_forms_one_list
#check Parameters.DefinedOver.generic_system
#check Parameters.LinearParameters.common_open
#check Parameters.LinearParameters.line_diagram
#check Diagrams.Family.defined_stratum
#check Diagrams.Family.finite_strata
#check Diagrams.Family.common_samples
#check Diagrams.Labelled.cross
#check Parameters.LinearParameters.configuration
#check Parameters.LinearParameters.line_anchored
#check Parameters.LinearParameters.pair_rule
#check Parameters.LinearParameters.PairRule.bounded_exception
#check Parameters.LinearParameters.PairRule.arrow
#check Parameters.LinearParameters.PairRule.on_curve
#check Parameters.InvariantRelation.dimension_over
#check Parameters.pairDimension_two_iff
#check Parameters.arrow_dichotomy
#check Parameters.LinearParameters.PairRule.dimension_two
#check Diagrams.Matches.induced
#check Parameters.row_orbits_zero
#check Parameters.dualOrbits
#check Diagrams.patternOrbits_top
#check Flags.flagOrbits_top
#check Parameters.spectrum_over
#check Parameters.zero_over
#check Parameters.table_over
#check Parameters.joint_spectrum_over
#check Moduli.ConstructibleRel.modality_of_fibre_bound
#check Diagrams.testable_codes
#check Diagrams.pattern_over
#check Diagrams.Testable.code_weight
#check Diagrams.path_dimension_bound
#check Flags.level_one_iff
#check Parameters.real_obstruction
#check Parameters.code_rank
#check Parameters.tableCode_graph
#check Parameters.code_modality_exact
#check Parameters.code_hasse
#check Descent.finite_iff_proper
#check Descent.finite_iff_real
#check Descent.nonreal_continuum
#check Parameters.classOrbit_degree
#check Parameters.relativeOrbit_finite_iff
#check Parameters.target_degree
#check SymSq.dual_moduliField
#check Parameters.classField_isLeast
#check Parameters.table_spectrum
#check Parameters.relative_drop
#check Parameters.chain_relative_bound
#check Parameters.finite_targets_iff
#check Parameters.finite_sources_iff
#check Parameters.drop_one
#check Diagrams.elementary
#check Diagrams.transfer
#check Diagrams.embed_finite
#check Diagrams.uniform_patterns
#check Diagrams.uniform_valencies
#check Row.dimensions
#check Row.pure_boundaries
#check Row.locus_dimensions
#check Row.full_dimension_iff
#check Calculator.summary?_correct
#check Row.drop_count
#check Calculator.dimensions?_correct
#check Stretch.comparison_drop
#check Monomial.Table.presentation_dim

example : Nat.card (Classes [1,3,2,1]) = 18 :=
  (Prod.mk.inj ((counts?_correct [1,3,2,1] (18,31)).mp (by decide)).2.2).1
~~~

## Statements and proof locations

Names below lie in the `FiniteHilbert` namespace. If $A$ specializes to $B$,
Lean writes `B ≤ A` and a cover is `Arrow A B`, defined to mean `B ⋖ A`.

|Statement|Principal declarations|Source|
|---|---|---|
|Actual algebras and laws|`Classes`, `ofLaw_eq_iff`, `ofLaw_le_iff`|[Classes](FiniteHilbert/Classes.lean)|
|Finite list (Theorem 1.1) and continuum alternative|`classification_theorem`, `Row.iso`, `Row.counts`|[Classification](FiniteHilbert/Classification.lean), [Cardinality](FiniteHilbert/Cardinality.lean)|
|All paths and covers|`Row.path_iff`, `Row.arrow_iff`, `ofLaw_arrow_iff`|[Classification](FiniteHilbert/Classification.lean), [Immediate](FiniteHilbert/Immediate.lean)|
|All orbit dimensions and labelled drops|`Row.dimension_eq`, `Row.dimensions`, `Calculator.dimensions?_correct`|[Formula](FiniteHilbert/OrbitTable.lean), [Assembly](FiniteHilbert/RowDimensions.lean), [Output](FiniteHilbert/OrbitTableCorrect.lean)|
|Integer multiplication tables for all labels|`Row.tableZ_correct`, `Row.tableZ_iff`, `Calculator.tables?_correct`|[RowTableZ](FiniteHilbert/RowTableZ.lean), [Tables](FiniteHilbert/Tables.lean)|
|Multiplication for every closed orbit|`Monomial.closed_tableZ`, `Calculator.closedTables_correct`|[MonomialTableZ](FiniteHilbert/MonomialTableZ.lean), [ClosedTables](FiniteHilbert/ClosedTables.lean)|
|Reading products and constructing the integral algebra|`SparseTable.Represents.basis`, `SparseTable.Represents.integral_form`|[SparseTable](FiniteHilbert/SparseTable.lean), [IntegralForm](FiniteHilbert/IntegralForm.lean)|
|Finite type by descent|`Descent.countable_forms`, `Descent.finite_iff_forms`, `Descent.closed_integral`|[CountableForms](FiniteHilbert/CountableForms.lean), [Descent](FiniteHilbert/Descent.lean)|
|A common field for strict specializations|`Descent.common_field`, `Descent.common_boundary`|[DefinitionFields](FiniteHilbert/DefinitionFields.lean), [BoundaryFields](FiniteHilbert/BoundaryFields.lean)|
|Minimum parameter count over unmarked forms|`Parameters.count_isLeast`, `Parameters.stratum_spectrum`, `Parameters.exactly_iff`|[Forms](FiniteHilbert/DefinitionCount.lean), [Spectrum](FiniteHilbert/ParameterSpectrum.lean)|
|Cardinality at each parameter count|`Parameters.stratum_continuum`, `Parameters.stratum_algebraic`, `Parameters.modality_one`|[Multiplicity](FiniteHilbert/ParameterMultiplicity.lean), [Counts](FiniteHilbert/ParameterCounts.lean)|
|A common finite extension|`Parameters.common_extension`, `Parameters.common_lower`, `Parameters.common_upper`|[Finite extensions](FiniteHilbert/FiniteExtension.lean), [Boundary](FiniteHilbert/AlgebraicBoundary.lean)|
|Optimal number of finite-fibre coordinates|`Projection.bounded_projection_iff`, `Parameters.modality_bounded_iff`|[Direction](FiniteHilbert/ProjectionDirection.lean), [Projection](FiniteHilbert/FiniteProjection.lean), [Dimension](FiniteHilbert/ProjectionDimension.lean), [Classes](FiniteHilbert/LinearCode.lean)|
|Separating linear invariants|`Projection.separating_projection`, `Parameters.separating_code`|[Secants](FiniteHilbert/SeparatingProjection.lean), [Fields](FiniteHilbert/InvariantCoordinates.lean)|
|One extra algebraic coordinate|`Parameters.LinearParameters.root_unique`, `primitive`, `coefficients_graph`|[Separation](FiniteHilbert/FibreScalar.lean), [Invariant](FiniteHilbert/LinearParameters.lean), [Field](FiniteHilbert/PrimitiveCoordinate.lean), [Equation](FiniteHilbert/ParameterEquation.lean)|
|Constructible families, order and covers in the new coordinates|`Parameters.LinearParameters.image_iff`, `dim_image`, `relation_iff`, `hasse_graph`|[Relations](FiniteHilbert/ParameterRelations.lean)|
|Irreducible factors and conjugacy orbits|`Parameters.LinearParameters.factor_orbits`, `top_factors`|[Simple extensions](FiniteHilbert/AlgebraicConjugates.lean), [Factors](FiniteHilbert/ParameterFactors.lean), [Orbits](FiniteHilbert/FactorOrbits.lean)|
|Descent of algebraic and constructible sets|`Parameters.definedOver_iff`, `laws_hasse_defined`|[Sparse equations](FiniteHilbert/SparseEquation.lean), [Closure](FiniteHilbert/DefinedOver.lean), [Open piece](FiniteHilbert/RelativeOpen.lean), [Descent](FiniteHilbert/ConstructibleDescent.lean), [Relations](FiniteHilbert/RationalRelations.lean)|
|Rational formulas over a fixed base|`Parameters.piecewiseRational_iff`, `Parameters.LinearParameters.decode_rational`|[Constants](FiniteHilbert/DefiningConstants.lean), [Cover](FiniteHilbert/RationalCover.lean), [Partition](FiniteHilbert/PiecewiseRational.lean), [Classes](FiniteHilbert/RationalClasses.lean)|
|Interpolation in the root|`Codes.polynomial_fibres_iff`, `Parameters.LinearParameters.class_system`|[Lagrange interpolation](FiniteHilbert/FibreInterpolation.lean), [Coefficients](FiniteHilbert/InterpolationGraph.lean), [Criterion](FiniteHilbert/PolynomialCriterion.lean), [Classes](FiniteHilbert/ClassSystem.lean)|
|Multiplication tables over the parameters|`Parameters.LinearParameters.table_system`, `table_root_form`|[Selected union](FiniteHilbert/ParameterTables.lean), [Equation](FiniteHilbert/TableSystem.lean), [Forms](FiniteHilbert/TableFields.lean)|
|Least number of parameters for representative families|`Parameters.modality_tables_iff`, `modality_normal_forms_iff`, `normal_forms_one_list`|[Lower bound](FiniteHilbert/RepresentativeBounds.lean), [Normal forms](FiniteHilbert/NormalForms.lean), [The two lists](FiniteHilbert/NormalFormLists.lean)|
|Generic fibre sizes and rational formulas|`Parameters.DefinedOver.generic_system`, `Parameters.LinearParameters.formulas`|[Open sets](FiniteHilbert/GenericFormula.lean), [Sizes](FiniteHilbert/GenericSize.lean), [Lines](FiniteHilbert/GenericLine.lean), [Tables](FiniteHilbert/GenericTables.lean)|
|Generic diagrams with ambient labels|`Diagrams.pattern_defined`, `Parameters.LinearParameters.common_open`, `line_diagram`|[Patterns](FiniteHilbert/FibrePatterns.lean), [Matches](FiniteHilbert/DiagramMatches.lean), [Diagrams](FiniteHilbert/GenericDiagram.lean)|
|Finite partition by labelled diagram type|`Diagrams.Family.defined_stratum`, `finite_strata`, `common_samples`|[Labels](FiniteHilbert/LabelledDiagram.lean), [Tests](FiniteHilbert/DiagramFamily.lean), [Strata](FiniteHilbert/DiagramStrata.lean), [Samples](FiniteHilbert/DiagramSamples.lean)|
|Several fibres and named closed vertices|`Diagrams.Labelled.cross`, `Parameters.LinearParameters.configuration`, `line_anchored`|[Rational labels](FiniteHilbert/RationalClosed.lean), [Fibres](FiniteHilbert/NamedFibres.lean), [Cross comparisons](FiniteHilbert/RestrictLabels.lean), [Targets](FiniteHilbert/ClosedTargets.lean)|
|Pairs of scalar fibres outside a symmetric curve|`Parameters.LinearParameters.pair_rule`, `PairRule.bounded_exception`|[Slices](FiniteHilbert/PlaneSlices.lean), [Symmetry](FiniteHilbert/SymmetricOpen.lean), [Exceptional partners](FiniteHilbert/ExceptionalPairs.lean), [Pairs](FiniteHilbert/PairDiagrams.lean)|
|Dimension drops and infinite valencies of cross-fibre arrows|`Parameters.LinearParameters.PairRule.transfer`, `arrow`, `on_curve`|[Mixed samples](FiniteHilbert/MixedPairs.lean), [Arrows](FiniteHilbert/CrossArrows.lean)|
|Joint rank and dimension of constructible relations|`Parameters.InvariantRelation.dimension_over`, `pairDimension_two_iff`|[Joint rank](FiniteHilbert/PairDimension.lean), [Infinite fibres](FiniteHilbert/InfiniteRows.lean)|
|One finite sample tests arrow dimension|`Parameters.arrow_dichotomy`, `Parameters.LinearParameters.PairRule.dimension_two`|[Arrow dimension](FiniteHilbert/ArrowDimension.lean), [Sample](FiniteHilbert/SampleArrow.lean), [Criterion](FiniteHilbert/ArrowTest.lean)|
|One parameter and top orbits|`Parameters.modality_one_scalar`, `Parameters.RespectsTwists.degree_sum`|[Scalar](FiniteHilbert/SingleParameter.lean), [Generic fibre](FiniteHilbert/GenericFibre.lean), [Degrees](FiniteHilbert/FibrePartition.lean)|
|Orbits at one parameter count|`Parameters.modality_by_orbits`, `Parameters.orbitsAt_equiv`, `Parameters.dualOrbits`|[Projection](FiniteHilbert/OrbitLines.lean), [Levels](FiniteHilbert/OrbitLevels.lean), [Classes](FiniteHilbert/FamilyOrbits.lean), [Duality](FiniteHilbert/OrbitComparison.lean)|
|Joint conjugacy orbits|`Diagrams.patternOrbits_top`, `Flags.flagOrbits_top`|[Patterns](FiniteHilbert/PatternOrbits.lean), [Chains](FiniteHilbert/FlagOrbits.lean)|
|Parameter counts over arbitrary subfields|`Parameters.modality_over`, `Parameters.spectrum_over`, `Parameters.exactly_of_available`|[Ambient bound](FiniteHilbert/TranscendenceLimit.lean), [Point ranks](FiniteHilbert/PointSpectrum.lean), [Dimension](FiniteHilbert/CodeDimension.lean)|
|Sizes of the levels over any base|`Parameters.zero_over`, `Parameters.positive_over`, `Parameters.FixedFamily.zero_equiv`|[Algebraic points](FiniteHilbert/AlgebraicPoints.lean), [Families](FiniteHilbert/ParameterMultiplicity.lean), [Locus](FiniteHilbert/ParameterCounts.lean)|
|Degree and failure of real descent|`Parameters.real_orbit`, `Parameters.real_count`, `Parameters.real_obstruction`|[RealBase](FiniteHilbert/RealBase.lean)|
|Closure after fixing the source|`Uniform.constructible_closure`, `Uniform.degeneration_graph`|[Patches](FiniteHilbert/UniformPatches.lean), [Orbit closures](FiniteHilbert/OrbitClosureGraph.lean)|
|Specializations and Hasse relation on all tables|`Moduli.specialization_graph`, `Moduli.hasse_graph`, `Moduli.neighbours`|[Relations](FiniteHilbert/HasseRelation.lean), [Neighbours](FiniteHilbert/Neighbours.lean)|
|Finiteness and exact fibre sizes|`Moduli.ConstructibleRel.finite_locus`, `Moduli.ConstructibleRel.card_locus`|[Fibre dimensions](FiniteHilbert/RelationFibres.lean), [Witnesses](FiniteHilbert/FibreWitnesses.lean)|
|Uniform finite valencies|`Moduli.valency_locus`, `Moduli.finite_valencies`, `Moduli.valency_bound`|[Uniform valency](FiniteHilbert/UniformValency.lean)|
|Least algebraically closed field of definition|`Parameters.classField_isLeast`, `Parameters.classField_le_iff`|[Base change](FiniteHilbert/ChangeBase.lean), [Field](FiniteHilbert/ClassField.lean)|
|Table ranks and dimension of an invariant set|`Parameters.table_spectrum`, `Parameters.FixedFamily.dim_eq`|[Orbit](FiniteHilbert/TableSpectrum.lean), [Family](FiniteHilbert/FixedDimension.lean)|
|Joint parameters and specialization chains|`Parameters.relative_drop`, `Parameters.jointRank_submod`, `Parameters.chain_relative_bound`|[Boundary](FiniteHilbert/RelativeDrop.lean), [Joint rank](FiniteHilbert/JointInequality.lean), [Chains](FiniteHilbert/ChainParameters.lean)|
|Field criterion for finite valencies|`Parameters.finite_targets_iff`, `Parameters.finite_sources_iff`|[Finite invariant fibres](FiniteHilbert/FiniteFields.lean)|
|Change in parameter count|`Parameters.growing_specialization`, `Parameters.rising_arrow`, `Parameters.falling_arrow`|[Conjugates](FiniteHilbert/MovingClasses.lean), [Arrows](FiniteHilbert/ArrowParameters.lean)|
|Elementary diagram, induced covers and valencies|`Diagrams.elementary`, `Diagrams.transfer`, `Diagrams.arrow_iff`, `Diagrams.valencies_eq`|[Elementary substructure](FiniteHilbert/AlgebraicDiagram.lean), [Order](FiniteHilbert/InducedDiagram.lean)|
|Patterns over a common finite extension|`Diagrams.embed_finite`, `Diagrams.uniform_patterns`, `Diagrams.uniform_valencies`|[Embedding](FiniteHilbert/PatternEmbedding.lean), [Finite codes](FiniteHilbert/PatternCodes.lean), [Uniformity](FiniteHilbert/UniformPatterns.lean)|
|Full locus dimensions and the unique largest orbit|`Presentation.family_max`, `Row.locus_dimensions`, `Row.full_dimension_iff`, `Row.least_derivations`|[Finite families](FiniteHilbert/FamilyMax.lean), [Formulas](FiniteHilbert/LocusFormula.lean), [Loci](FiniteHilbert/LocusDimensions.lean)|
|Summary without enumerating the diagram|`Calculator.summary?_correct`, `Row.closed_iff`, `Row.most_derivations`|[ExtremeLabels](FiniteHilbert/ExtremeLabels.lean), [Summary](FiniteHilbert/Summary.lean), [SummaryCorrect](FiniteHilbert/SummaryCorrect.lean)|
|Multiplicity of each cover dimension drop|`Row.large_bij`, `Row.drop_count`, `Row.unit_iff`|[DropProfile](FiniteHilbert/DropProfile.lean), [DropCounts](FiniteHilbert/DropCounts.lean)|
|Maximal chain counts and their distribution|`Row.chain_iff`, `Row.chain_total`, `Calculator.chainProfile?_correct`|[FlagRows](FiniteHilbert/FlagRows.lean), [FlagCounts](FiniteHilbert/FlagCounts.lean), [ChainProfile](FiniteHilbert/ChainProfile.lean)|
|Ballot numbers and layer counts|`Flags.ballot_formula`, `Flags.triangle_count`, `Flags.layer_paths`, `Flags.layers_count`|[Ballot](FiniteHilbert/Ballot.lean), [Binary](FiniteHilbert/FlagBinary.lean), [Ternary](FiniteHilbert/FlagTernary.lean), [Fixed](FiniteHilbert/FlagFixed.lean)|
|Maximal chains on infinite loci|`Flags.pathEquiv`, `Flags.flags_continuum`, `Flags.length_dichotomy`, `Flags.infinite_iff_level_one`|[Paths](FiniteHilbert/FlagPaths.lean), [Cardinality](FiniteHilbert/FlagCardinality.lean), [Levels](FiniteHilbert/FlagLevels.lean)|
|Finite rational cuts for all classes|`Parameters.Invariant.multisection`, `Parameters.selected_rank`|[GlobalSection](FiniteHilbert/GlobalSection.lean), [SelectedTables](FiniteHilbert/SelectedTables.lean)|
|Complete invariant and parameter count|`Parameters.code_injective`, `Parameters.code_rank`|[Polynomial](FiniteHilbert/ClassPolynomial.lean), [Coefficients](FiniteHilbert/ClassCode.lean), [Rank](FiniteHilbert/BoundedDescent.lean)|
|Constructible quotient, dimension and Hasse graph|`Parameters.code_constructible_iff`, `Parameters.code_modality_exact`, `Parameters.code_hasse`|[Graph](FiniteHilbert/CodeGraph.lean), [Dimension](FiniteHilbert/CodeDimension.lean), [Pairs](FiniteHilbert/CodeRelations.lean)|
|Descent to any proper subfield and real forms|`Descent.finite_iff_proper`, `Descent.finite_iff_real`, `Descent.nonreal_continuum`|[Projection](FiniteHilbert/CofiniteCoordinate.lean), [Forms](FiniteHilbert/ProperSubfield.lean)|
|Field of moduli and descent|`Parameters.mem_moduliField`, `Parameters.bounded_descent`, `Parameters.form_iff_fixed`|[Stabilizers](FiniteHilbert/ModuliField.lean), [Descent](FiniteHilbert/BoundedDescent.lean)|
|Conjugates and degree of a finite fibre|`Parameters.classOrbit_degree`, `Parameters.relativeOrbit_continuum`, `Parameters.InvariantRelation.degree`|[Embeddings](FiniteHilbert/ConjugateDegree.lean), [Orbits](FiniteHilbert/ClassConjugates.lean), [Comparisons](FiniteHilbert/ModuliComparison.lean)|
|Joint ranks of tuples of tables|`Parameters.joint_spectrum`, `Diagrams.tuples_dimension_iff`, `Diagrams.fixed_weight`|[Increments](FiniteHilbert/TableIncrements.lean), [Spectrum](FiniteHilbert/JointSpectrum.lean), [Dimension](FiniteHilbert/TupleRanks.lean)|
|Parameter counts on constructible families of tuples|`Diagrams.pattern_spectrum`, `Diagrams.positive_continuum`, `Diagrams.zero_infinite`|[Tuples](FiniteHilbert/TupleOrbits.lean), [Sections](FiniteHilbert/TupleSections.lean), [Levels](FiniteHilbert/PatternLevels.lean)|
|Codes of tuples, their dimensions and ranks|`Diagrams.testable_codes`, `Diagrams.pattern_over`, `Diagrams.Testable.code_weight`|[Tuples](FiniteHilbert/TupleCodes.lean), [Dimensions](FiniteHilbert/PatternDimension.lean)|
|Saturated paths with a fixed source|`Diagrams.paths_finite_iff_of_ne_top`, `Diagrams.path_dimension_bound`, `Diagrams.unit_drop_paths`, `Diagrams.path_alternative`|[Projections](FiniteHilbert/PatternPairs.lean), [Rank](FiniteHilbert/PathRank.lean), [Path counts](FiniteHilbert/FinitePaths.lean)|
|Maximal chain lengths and ranks|`Row.hasLength_iff`, `Row.gradeMin_iff`, `Row.pure_iff`|[Heights](FiniteHilbert/Heights.lean), [PencilLengths](FiniteHilbert/PencilLengths.lean)|
|Corollary 1.2 in the two models|`law_corollary`, `presentation_corollary`|[Classification](FiniteHilbert/Classification.lean), [Presentations](FiniteHilbert/Presentations.lean)|
|Figure 1, intersection and sizes|`Nine.component_intersection`, `Nine.down_counts`|[NineComponents](FiniteHilbert/NineComponents.lean)|
|Lemma 2.1|`Presentation.ideal_order`, `Moduli.parameter_criterion`|[PresentationClosure](FiniteHilbert/PresentationClosure.lean), [Parameter](FiniteHilbert/Parameter.lean)|
|Quotient topology, dimensions and components|`Moduli.specializes_iff`, `Presentation.correspondence`, `Moduli.lawComponents`, `Moduli.idealComponents`|[ClassTopology](FiniteHilbert/ClassTopology.lean), [Correspondence](FiniteHilbert/Correspondence.lean), [QuotientComponents](FiniteHilbert/QuotientComponents.lean)|
|Finite unions in arbitrary loci|`Moduli.class_irreducible`, `Presentation.closed_iff_lower`|[QuotientComponents](FiniteHilbert/QuotientComponents.lean), [FiniteUnions](FiniteHilbert/FiniteUnions.lean)|
|Strict dimension drop and saturated chains|`Degenerates.dim_lt`, `Presentation.drop_eq`, `saturated`, `paths_all`|[OrbitDimension](FiniteHilbert/OrbitDimension.lean), [Saturated](FiniteHilbert/Saturated.lean)|
|Dimension of a polynomial image in characteristic zero over $\mathbb C$|`Tangent.generic_rank`, `Tangent.image_rank`|[GenericRank](FiniteHilbert/GenericRank.lean), [ImageRank](FiniteHilbert/ImageRank.lean)|
|Dimensions of orbits and derivations|`orbit_derivations`, `intrinsic_dimensions`, `RadicalFrame.equivalence`|[DerivationDimension](FiniteHilbert/DerivationDimension.lean), [LocalDerivations](FiniteHilbert/LocalDerivations.lean)|
|Unital isomorphism loci in arbitrary bases|`RadicalFrame.isoEquiv`, `isomorphism_dimension`, `automorphism_dimension`|[IsomExtension](FiniteHilbert/IsomExtension.lean), [IsomFull](FiniteHilbert/IsomFull.lean), [AutomorphismDimension](FiniteHilbert/AutomorphismDimension.lean)|
|Stabilizers of arbitrary bilinear products and all first-order lifts|`LawIsom.orbit_stabilizer`, `LawIsom.stabilizer_dimension`, `LawIsom.variation_dimension`, `LawIsom.firstOrderEquiv`|[IsomIncidence](FiniteHilbert/IsomIncidence.lean), [IsomDimension](FiniteHilbert/IsomDimension.lean), [IsomVariation](FiniteHilbert/IsomVariation.lean), [IsomLift](FiniteHilbert/IsomLift.lean)|
|Stabilizers of quadratic relations|`SymSq.derivationsEquiv`, `SymSq.presentation_dim`, `SymSq.monomial_dim`|[QuadraticDerivations](FiniteHilbert/QuadraticDerivations.lean), [MonomialDimension](FiniteHilbert/MonomialDimension.lean)|
|Annihilator duality on unmarked classes|`SymSq.dualHomeomorph`, `SymSq.dualOrderIso`, `SymSq.DualPair.drop`|[DualTopology](FiniteHilbert/DualTopology.lean), [DualDimensions](FiniteHilbert/DualDimensions.lean)|
|Local polynomial lifts and dimensions of arbitrary unions|`Moduli.LocallyPolynomial.compare`, `Moduli.family_dimension_eq`|[LawCharts](FiniteHilbert/LawCharts.lean), [ChartDimensions](FiniteHilbert/ChartDimensions.lean), [FamilyDimensions](FiniteHilbert/FamilyDimensions.lean)|
|Duality of families and modality, including $(1,4,8)$|`SymSq.dual_families`, `SymSq.dual_modality`, `SymSq.two_relations_four`|[DualModality](FiniteHilbert/DualModality.lean)|
|Constructible correspondences with bounded fibre dimensions|`Moduli.ConstructibleRel.modality_of_fibre_bound`, `Moduli.modality_of_graph`|[Coefficients](FiniteHilbert/FiniteCoefficients.lean), [Correspondences](FiniteHilbert/CorrespondenceDimension.lean)|
|Comparison by fields of definition|`Parameters.InvariantRelation.modality`, `Parameters.equivariant_modality`|[Finite fibres](FiniteHilbert/FiniteFields.lean), [Comparison](FiniteHilbert/CompareByFields.lean)|
|Equivariance, parameter counts and algebraic diagrams|`SymSq.dual_field`, `SymSq.dual_count`, `SymSq.two_relations_by_fields`, `SymSq.dualAlgebraic`|[Conjugation](FiniteHilbert/ConjugateDual.lean), [Fields](FiniteHilbert/DualFields.lean), [Diagrams](FiniteHilbert/DualDiagram.lean)|
|F2 and F3, including every dimension drop|`Stretch.dimension`, `Stretch.comparison_drop`, `OneQuadric.unique_cover`|[StretchRank](FiniteHilbert/StretchRank.lean), [StretchDimensions](FiniteHilbert/StretchDimensions.lean), [OneQuadricDimensions](FiniteHilbert/OneQuadricDimensions.lean)|
|F4, including both unbounded coordinates|`Binary.Short.dimensions`, `Binary.Middle.dimensions`, `Binary.Long.dimensions`|[StringLeibniz](FiniteHilbert/StringLeibniz.lean), [StringTail](FiniteHilbert/StringTail.lean), [BinaryDimensions](FiniteHilbert/BinaryDimensions.lean)|
|Differentiation of defining relations|`Variation.Chart.derivationEquiv`, `Variation.Chart.rank_eq`, `Variation.Chart.reduce`|[PowerVariation](FiniteHilbert/PowerVariation.lean), [RelationRank](FiniteHilbert/RelationRank.lean), [RelationReduction](FiniteHilbert/RelationReduction.lean)|
|Dimensions in F5, F6, F8 and F11b|`ScalarTail.Three.dimensions`, `ScalarTail.Four.dimensions`, `Eight.ListAt.dimensions`, `Eleven.dimension_list`|[ScalarDimensions](FiniteHilbert/ScalarDimensions.lean), [EightDimensions](FiniteHilbert/EightDimensions.lean), [DefectDimensions](FiniteHilbert/DefectDimensions.lean)|
|Cubic pencils in either length range|`Seven.cubic_test`, `Seven.short_dimensions`, `Seven.long_dimensions`|[SevenVariation](FiniteHilbert/SevenVariation.lean), [SevenDimensions](FiniteHilbert/SevenDimensions.lean)|
|The ternary pair, including its final gap|`Twelve.first_rank`, `Twelve.dimension_list`, `Twelve.exceptional`|[TernaryVariation](FiniteHilbert/TernaryVariation.lean), [TernaryDimensions](FiniteHilbert/TernaryDimensions.lean)|
|Ternary diagrams with two components|`Nine.dimensions`, `Nine.unit`, `Nine.ideal_component_dimensions`, `Nine.law_component_dimensions`|[NineDimensions](FiniteHilbert/NineDimensions.lean), [ClosureDimensions](FiniteHilbert/ClosureDimensions.lean)|
|Two strings with an extra generator|`Ten.side_kernel`, `Ternary.layer_steps`, `Ten.dimensions`|[TenRankUpper](FiniteHilbert/TenRankUpper.lean), [TenDimensions](FiniteHilbert/TenDimensions.lean)|
|Dimensions of both pencils and the unique drop of two|`Pencils.output_dimensions`, `Pencils.relation_dimensions`, `Pencils.arrow_drops`|[PencilDimensions](FiniteHilbert/PencilDimensions.lean)|
|Theorem 7.1, including the density assertion for every power|`Length.counting_by_length`, `Length.sparse_modalities`|[Counting](FiniteHilbert/Counting.lean), [Density](FiniteHilbert/Density.lean)|
|Candidates for the largest finite diagram|`Length.Maxima.realized`, `reduce_row`, `comparison`|[PeakForms](FiniteHilbert/PeakForms.lean), [PeakReduction](FiniteHilbert/PeakReduction.lean), [PeakCompare](FiniteHilbert/PeakCompare.lean)|
|Sharp maxima at every length|`Length.Maxima.winner_iff`, `class_maximum`, `cover_maximum`, `tradeoff`, `common_iff`|[PeakSmall](FiniteHilbert/PeakSmall.lean), [PeakLarge](FiniteHilbert/PeakLarge.lean), [PeakAnswer](FiniteHilbert/PeakAnswer.lean), [PeakExceptions](FiniteHilbert/PeakExceptions.lean)|
|Exact sums by length|`Length.exact_totals`, `Length.exact_components`, `Length.exact_closed`|[LengthTotals](FiniteHilbert/LengthTotals.lean), [LengthComponents](FiniteHilbert/LengthComponents.lean)|
|Executable counts and orders|`Calculator.solve_correct`, `Calculator.counts?_correct`, `Calculator.printed_correct`|[CalculatorCorrect](FiniteHilbert/CalculatorCorrect.lean), [Printed](FiniteHilbert/Printed.lean)|
|Theorem 7.2, intrinsic recognition and sole collision|`OrderShape.criterion`, `exception_iff`, `short_ne_long`, `fixed_length`|[OrderShape](FiniteHilbert/OrderShape.lean), [OrderIdentify](FiniteHilbert/OrderIdentify.lean), [OrderCriterion](FiniteHilbert/OrderCriterion.lean), [OrderException](FiniteHilbert/OrderException.lean)|
|Comparing finite orders without enumeration|`Calculator.sameOrder_isSome`, `sameOrder_correct`, `sameOrder_false`|[CompareOrders](FiniteHilbert/CompareOrders.lean)|
|Theorem 7.2, quotient by order isomorphism|`OrderShape.occurs_iff`, `orders_nodup`, `count_types`, `count_pairs`, `number_of_orders`, `shift`|[OrderLengths](FiniteHilbert/OrderLengths.lean), [OrderList](FiniteHilbert/OrderList.lean), [OrderQuotient](FiniteHilbert/OrderQuotient.lean)|
|Inverse candidates at any length|`Inverse.mem_fullPairs`, `base_fits`, `ordinary_fits`, `ordinary_complete`, `ordinary_nodup`|[OrderFull](FiniteHilbert/OrderFull.lean), [OrderBase](FiniteHilbert/OrderBase.lean), [OrderExtras](FiniteHilbert/OrderExtras.lean), [OrderDistinct](FiniteHilbert/OrderDistinct.lean)|
|Inverse algorithm and multiplicities|`Inverse.solutions_mem`, `solve_order`, `solve_mem`, `solve_nodup`, `fibre_card`, `sharp`|[OrderSolutions](FiniteHilbert/OrderSolutions.lean), [OrderInverse](FiniteHilbert/OrderInverse.lean), [OrderMultiplicity](FiniteHilbert/OrderMultiplicity.lean), [OrderSharp](FiniteHilbert/OrderSharp.lean)|
|Automorphisms of all finite Hasse orders|`Symmetry.canonical`, `by_counts`, `Model.commute`, `Model.involution`|[GridRigid](FiniteHilbert/GridRigid.lean), [LayerSymmetry](FiniteHilbert/LayerSymmetry.lean), [TableSymmetry](FiniteHilbert/TableSymmetry.lean), [SymmetryCounts](FiniteHilbert/SymmetryCounts.lean)|
|Order automorphisms and isomorphisms by length|`Symmetry.stable_histogram`, `stable_totals`, `byLength_correct`|[OrderWeights](FiniteHilbert/OrderWeights.lean), [OrderMoments](FiniteHilbert/OrderMoments.lean), [SymmetrySums](FiniteHilbert/SymmetrySums.lean), [SymmetryTotals](FiniteHilbert/SymmetryTotals.lean), [SymmetryHistogram](FiniteHilbert/SymmetryHistogram.lean), [SymmetryCalculator](FiniteHilbert/SymmetryCalculator.lean)|
|Symmetries on names and dimensions|`Symmetry.report_correct`, `unique_bits`, `labels`, `both_correct`|[SymmetryPrinted](FiniteHilbert/SymmetryPrinted.lean), [SymmetryReport](FiniteHilbert/SymmetryReport.lean), [LabelledSymmetry](FiniteHilbert/LabelledSymmetry.lean), [IsoCounts](FiniteHilbert/IsoCounts.lean)|
|Theorem 7.4, six exact inverses and geometric labels|`Recognition.recover_iff`, `reject_iff`, `by_dimensions`, `from_order`|[ClosedLabels](FiniteHilbert/ClosedLabels.lean), [RecognitionFamilies](FiniteHilbert/RecognitionFamilies.lean), [RecognitionQuery](FiniteHilbert/RecognitionQuery.lean), [RecognitionTheorem](FiniteHilbert/RecognitionTheorem.lean), [RecognitionGeometry](FiniteHilbert/RecognitionGeometry.lean)|
|Theorem 7.4, all determining sets of measurements|`Recognition.determines_iff`, `same_length`, `same_law`, `same_aut`|[RecognitionSubset](FiniteHilbert/RecognitionSubset.lean), [RecognitionSharp](FiniteHilbert/RecognitionSharp.lean), [RecognitionChains](FiniteHilbert/RecognitionChains.lean)|
|Corollary 7.3, recovery from the counts|`Inverse.mem_recoverable`, `count_decomposition`, `ambiguous_formula`, `recoverableCount_eq`, `recovery_density`|[OrderRecovery](FiniteHilbert/OrderRecovery.lean), [OrderExcess](FiniteHilbert/OrderExcess.lean), [OrderAmbiguity](FiniteHilbert/OrderAmbiguity.lean), [OrderDensity](FiniteHilbert/OrderDensity.lean)|
|Corollary 7.3, cancellation and minimal periods|`CountReduction.direct`, `combined`, `cancellation_cutoff`, `period`, `order_period`, `total_period`|[OneDirect](FiniteHilbert/OneDirect.lean), [OrderCancellation](FiniteHilbert/OrderCancellation.lean)|
|Executable chain lengths and length totals|`Calculator.chains?_correct`, `Calculator.byLength_correct`|[Heights](FiniteHilbert/Heights.lean), [ByLength](FiniteHilbert/ByLength.lean)|
|One-dimensional layer|`ScalarTail.chain_of_power`, `ScalarTail.scalar_tail`, `ScalarTail.Chain.pure`|[ScalarTail](FiniteHilbert/ScalarTail.lean), [ScalarProduct](FiniteHilbert/ScalarProduct.lean)|
|Orbits and their boundaries|`Moduli.law_boundary_dim`, `Moduli.ideal_boundary_dim`, `Moduli.finite_maxima_iff`|[LocallyClosed](FiniteHilbert/LocallyClosed.lean), [MaximalComponents](FiniteHilbert/MaximalComponents.lean)|
|Components of the boundary and outgoing arrows|`Moduli.targetLaws`, `Moduli.targetIdeals`, `Moduli.edge_count`, `Moduli.drop_one_both`|[BoundaryComponents](FiniteHilbert/BoundaryComponents.lean), [OpenClasses](FiniteHilbert/OpenClasses.lean)|
|Equidimensional orbit boundaries and gradability|`Moduli.law_target_dim`, `Moduli.ideal_target_dim`, `Row.pure_boundaries`, `Pencils.fourth_components`|[BoundaryRanks](FiniteHilbert/BoundaryRanks.lean), [PureBoundaries](FiniteHilbert/PureBoundaries.lean)|
|Infinite antichains and incoming arrows|`Moduli.common_upper`, `Moduli.common_boundary`, `Moduli.off_list_edges`, `Moduli.finite_iff_countable_incoming`|[ExtremeStrata](FiniteHilbert/ExtremeStrata.lean), [InfiniteDiagrams](FiniteHilbert/InfiniteDiagrams.lean)|
|Cardinalities and dimensions of immediate degenerations|`Moduli.Constructible.continuum`, `Moduli.targets_continuum`, `Moduli.finite_drop_one`, `Moduli.continuum_drop`|[ConstructibleClasses](FiniteHilbert/ConstructibleClasses.lean), [MaximalStrata](FiniteHilbert/MaximalStrata.lean)|
|Existence of a shifted specialization|`Monomial.Table.polynomial_quotient`, `Monomial.shifted_specialization`|[MonomialQuotient](FiniteHilbert/MonomialQuotient.lean), [StronglyStable](FiniteHilbert/StronglyStable.lean)|
|Classification of all closed orbits|`Monomial.closedEquiv`, `Monomial.closed_iff_shifted`, `Monomial.shifted_rigidity`|[ShiftedSeparation](FiniteHilbert/ShiftedSeparation.lean), [ShiftedClassification](FiniteHilbert/ShiftedClassification.lean)|
|Number of closed classes and binary uniqueness|`Monomial.Enumerate.classify`, `Monomial.Enumerate.closed_bound`, `Monomial.binary_minimum`|[ClosedEnumeration](FiniteHilbert/ClosedEnumeration.lean), [BinaryClosed](FiniteHilbert/BinaryClosed.lean)|
|Executable closed representatives and counts|`Calculator.closedList_correct`, `Calculator.closedCount_correct`|[ClosedCalculator](FiniteHilbert/ClosedCalculator.lean)|
|Closed counts for all quadratic layers|`Monomial.Quadratic.closed_formula`, `closed_one_iff`, `sum_closed`|[QuadraticProduct](FiniteHilbert/QuadraticProduct.lean), [QuadraticClosed](FiniteHilbert/QuadraticClosed.lean)|
|Closed quadratic classes by dimension|`Monomial.Quadratic.flagDimension`, `dimension_runs`, `classified`, `largest_count`|[QuadraticRows](FiniteHilbert/QuadraticRows.lean), [QuadraticStep](FiniteHilbert/QuadraticStep.lean), [QuadraticBits](FiniteHilbert/QuadraticBits.lean), [QuadraticRuns](FiniteHilbert/QuadraticRuns.lean), [QuadraticMaximum](FiniteHilbert/QuadraticMaximum.lean)|
|Sparse quadratic computation|`Monomial.Quadratic.states_spec`, `stabilize_dimension`, `profile_correct`|[Multiplicity](FiniteHilbert/Multiplicity.lean), [QuadraticStates](FiniteHilbert/QuadraticStates.lean), [QuadraticReflect](FiniteHilbert/QuadraticReflect.lean), [QuadraticProfile](FiniteHilbert/QuadraticProfile.lean)|
|Dimension distribution on all closed classes|`Calculator.closedProfile_correct`, `closedProfile_total`, `closedProfile_sharp`, `profile_dimensions`|[ClosedProfile](FiniteHilbert/ClosedProfile.lean), [ProfileSharp](FiniteHilbert/ProfileSharp.lean)|
|Arbitrary monomial algebras and closed orbits|`Monomial.Table.freeCoordinates`, `Monomial.Table.presentation_dim`, `Monomial.closed_dimension`|[WordDerivations](FiniteHilbert/WordDerivations.lean), [WordDimension](FiniteHilbert/WordDimension.lean)|
|Sharp lower bound and equality examples|`Presentation.zero_iff`, `Presentation.lower_bound`, `Presentation.sharp`|[DimensionBound](FiniteHilbert/DimensionBound.lean)|
|Equality in the lower bound|`Monomial.Sharp.sharp_rectangle`, `Side.fits_iff`, `Side.rectangle_iff`|[SharpCut](FiniteHilbert/SharpCut.lean), [SharpWeight](FiniteHilbert/SharpWeight.lean), [SharpLayers](FiniteHilbert/SharpLayers.lean), [SharpProfile](FiniteHilbert/SharpProfile.lean), [SharpCriterion](FiniteHilbert/SharpCriterion.lean)|
|Equality classes and executable count|`Monomial.Sharp.classification`, `Calculator.sharpCount_correct`, `Calculator.at_most_two`|[SharpClasses](FiniteHilbert/SharpClasses.lean), [SharpCount](FiniteHilbert/SharpCount.lean)|
|Equality on a partial last layer|`Monomial.Sharp.quadratic_two`, `Terminal.two_iff`, `Terminal.half_count`, `Terminal.half_continuum`|[SharpQuadratic](FiniteHilbert/SharpQuadratic.lean), [SharpTerminal](FiniteHilbert/SharpTerminal.lean), [SharpFamily](FiniteHilbert/SharpFamily.lean)|
|Dimensions with closed representatives|`Calculator.closedDimensions_correct`, `Monomial.unequal_closed`|[ClosedDimensions](FiniteHilbert/ClosedDimensions.lean), [UnequalClosed](FiniteHilbert/UnequalClosed.lean)|
|Principal powers over arbitrary local rings|`PrincipalLayer.ideal_generator`, `PrincipalLayer.one_layer`|[PrincipalLayer](FiniteHilbert/PrincipalLayer.lean), [OneLayer](FiniteHilbert/OneLayer.lean)|
|Intrinsic functional and multiplication on graded pieces|`PrincipalLayer.Generator.generator_iff`, `PrincipalLayer.scalar_tail`, `DoubleDual.tensor_endpoint`|[Intrinsic](FiniteHilbert/Intrinsic.lean), [GradedMultiplication](FiniteHilbert/GradedMultiplication.lean), [TensorEndpoint](FiniteHilbert/TensorEndpoint.lean)|

## Where the order is proved

[Rows](FiniteHilbert/Rows.lean) lists the parameter ranges and numerical
predictions. [Classification](FiniteHilbert/Classification.lean) assembles
the actual order isomorphisms. To inspect an individual row, start at the
file below and follow its imports to the normal forms, degenerations and
obstructions.

|Rows|Entry points|
|---|---|
|Field, F1–F3|[Full](FiniteHilbert/Full.lean), [StretchedOrder](FiniteHilbert/StretchedOrder.lean), [OneQuadric](FiniteHilbert/OneQuadric.lean)|
|F4|[ShortBinary](FiniteHilbert/ShortBinary.lean), [MiddleBinary](FiniteHilbert/MiddleBinary.lean), [LongBinary](FiniteHilbert/LongBinary.lean)|
|F5–F6|[CubicDiagram](FiniteHilbert/CubicDiagram.lean), [QuarticDiagram](FiniteHilbert/QuarticDiagram.lean)|
|F7–F8|[SevenDiagram](FiniteHilbert/SevenDiagram.lean), [EightDiagram](FiniteHilbert/EightDiagram.lean)|
|F9 without tail, F11a|[PencilOutputs](FiniteHilbert/PencilOutputs.lean), [PencilDiagram](FiniteHilbert/PencilDiagram.lean)|
|F9 with a positive tail|[NineDiagram](FiniteHilbert/NineDiagram.lean), [NineCompare](FiniteHilbert/NineCompare.lean)|
|F10|[TenDiagram](FiniteHilbert/TenDiagram.lean), [TenFlags](FiniteHilbert/TenFlags.lean), [TenNormal](FiniteHilbert/TenNormal.lean)|
|F11b, F12|[DefectDiagram](FiniteHilbert/DefectDiagram.lean), [TernaryDiagram](FiniteHilbert/TernaryDiagram.lean)|

The paper's $a$ is $t+1$ in F4. In F10, $k=m+3$ in the row constructor
and there are $m+1$ ordinary layers. In `Nine.F s` the number of trailing
ones is $s+1$. These shifts allow recursion starting at zero.

## How duality supplies two diagrams

For $q+r=\binom{n+1}2$ with $q,r>0$, use the annihilator of the
kernel of the product $\operatorname{Sym}^2 V\to W$. In dual
coordinates the pairing on symmetric squares satisfies
$\langle uv,\lambda^2\rangle=\lambda(u)\lambda(v)$. A principal open
where the chosen minors stay nonzero supplies a polynomial rule for
the dual law. See [DualChart](FiniteHilbert/DualChart.lean).

The homeomorphism on unmarked classes preserves orbit dimensions in
the presentation model. The [stratum comparison](FiniteHilbert/ChartDimensions.lean)
uses quasi-compactness and the companion's parameter bound. Taking
closures extends it to arbitrary sets of classes. This gives equality
of every modality threshold.

A second proof uses [field automorphisms](FiniteHilbert/CompareByFields.lean).
The pairing commutes with scalar conjugation. The companion's
splitting is arbitrary, so [a change of basis](FiniteHilbert/ConjugateProjection.lean)
compares the conjugated laws. An equivariant bijection preserves
both fields of moduli and least algebraically closed fields of
definition. Taking the
maximal parameter count proves equality of the modalities again.
For $(1,4,2)$ and $(1,4,8)$, `SymSq.twoEight` is the order isomorphism
on the algebraic classes over any base subfield of $\mathbb C$.

Duality sends each stretched class at $s=1$ to a relation of rank one
more than its label. See `OneQuadric.diagonal_model`. For plane conics
the two rows of an output pencil span exactly the relation plane of the
dual. Thus the same label works in both diagrams, as proved in
[PencilRelations](FiniteHilbert/PencilRelations.lean) and
[PencilRepresentatives](FiniteHilbert/PencilRepresentatives.lean).

## How closed classes are separated

The argument applies in every modality. A weighted monomial basis gives
a limit with the same dimensions of radical powers. For a choice maximizing
the sum of ranks of the high-weight spans among specializations, an
elementary shear forces the standard monomials to be shifted. See
[ShearIncrease](FiniteHilbert/ShearIncrease.lean).

If one shifted class degenerates to another, a basis of words at the
target is also a basis for a tuple at the source. On each graded piece
this would give an invertible substitution between their two sets of
standard words. The [flag argument](FiniteHilbert/MonomialFlags.lean)
and [obstruction](FiniteHilbert/ShiftedObstruction.lean) show that a
word in the target set missing from the source makes this impossible.
The two sets must agree. Existence and separation together give the
bijection with closed orbits. There is no additional quotient by
permutations of variables.

## How orbit dimensions are proved

For a polynomial map on a nonempty principal open subset of affine
space over $\mathbb C$, the dimension of its image is the generic
Jacobian rank. The proof bounds the rank and the nullity using the
two transcendence bases for the coordinate subalgebra and the ambient
polynomial ring. For a law, differentiating a polynomial
parameterization of the orbit gives the Leibniz equations. The
companion's dual-number stability lemma permits restriction to the
radical, and extension by zero on scalars gives the inverse map.
If $d=\dim\mathfrak m$ and $n=h_1$, the law and presentation
dimensions are $d^2-r$ and $nd-r$, where
$r=\dim_{\mathbb C}\operatorname{Der}_{\mathbb C}(A,A)$.

Given a basis of monomials, first choose the images of the generators.
Their Leibniz expansions on basis words define a linear endomorphism.
It is a derivation exactly when the same formula holds on every word.
The test is linear in the chosen images. It suffices to differentiate
a set of defining relations, since multiplication and linear combination
propagate them and degrees past the cutoff vanish automatically.

Often only the two extreme orbits need to be computed. On any finite
ranked interval, an increasing integer function which is strict on
covers gains at least the difference in rank. If the upper and lower
bounds differ by the height, every inequality is an equality. This
gives unit drops in F4–F8 and F10. Applying the bound separately
below each maximal vertex gives the same conclusion for F9 with
a positive tail. In F11b the final specialization $x^2=y^3$ to
$x^2=0$ has drop two. The last arrow of F12 also has drop two.
In both cases the same argument determines the other dimensions
after accounting for the extra drop.

The multiplicity of a given drop has a short description. Put
$b=n-2$ for F2 and F3, $b=1$ for the two pencils, F11b and F12,
and $b=0$ otherwise. Each of $2,\ldots,b+1$ occurs once. The
remaining covers have drop one. In particular an order can admit
a rank function even when orbit dimension increases by more than
one on some upward covers.

Equidimensionality of the boundary of each individual orbit is equivalent
to existence of a grading in these finite orders. In each of the two
pencil diagrams, the sole exception is $O_4$. Its outgoing arrows give
boundary components of codimension one and two. In F9 with a positive
tail the whole locus has two components of different dimensions even
though every individual orbit boundary is equidimensional. There is
a unique orbit of largest dimension, $R_2$, in the larger component
and the other open orbit is $S_1$.

For monomial quotients, count replacements $x_i\mapsto u$ by nonconstant
standard monomials for which some $x_it$ vanishes and $ut$ survives.
An omitted monomial can only contribute when $u$ lacks the factor
$x_i$. This makes the negative coordinate of the exponent change
unique and rules out cancellation. The proof constructs a derivation
for every assignment to the unrestricted positions.

## Short summaries

Use `--summary` for the counts, maximal chain lengths, grading, cover drops
and the labels and dimensions of the largest and closed orbits. The
largest orbit gives the two locus dimensions and the minimum dimension
of the derivation space. The closed orbit gives the maximum dimension
of the derivation space. For batch input use `--summary-jsonl`. The field
`largeDrops` counts covers with dimension drop greater than one.
The short query uses closed formulas for the unbounded diagrams.
For instance $(1,10^{12},1)$ has $10^{12}$ classes and $10^{12}-1$
covers. The extreme labels are $10^{12}-1$ and $0$.

## From a diagram to algebras over the integers

For each row the normal form supplies an ordered basis and integer
structure constants. In quadratic quotients the proof eliminates pivot
monomials. In the dual pencil the chosen basis absorbs the factors of
two from polarization. The sparse list keeps only nonzero coefficients
in the upper triangle. The theorem `SparseTable.Represents.basis` checks
the result of *reading back* these products on a single basis of the
actual maximal ideal. The span over $\mathbb Z$ of that basis together
with the unit is a subalgebra. Its complexification maps isomorphically
onto the given algebra by multiplication.

Fix any countable commutative ring $K$ with a map to $\mathbb C$.
Every class admits a finite free $K$-form exactly when there are
finitely many classes. In one direction extend the integral form to
$K$. For the converse, finite arrays over $K$ specify at most countably
many classes, whereas any infinite locus has continuum many.
Every closed class has an integral form even on an infinite locus.
The claims concern complexification. No claim about reduction at
primes is needed.

### The number of parameters in a class

Fix a countable subfield $k\subset\mathbb C$. The definition
`Parameters.Uses k a r` asks for a unital form over the algebraic
closure of $k(B)$ in $\mathbb C$ for some set $B$ of at most $r$
numbers. The least such $r$ also equals the least transcendence degree
of a radical table representing `a`. The proof in
[FormLower](FiniteHilbert/FormLower.lean) starts with a unital form
and conjugates its radical. In the other direction
[FormUpper](FiniteHilbert/FormUpper.lean) adjoins the unit to the
radical basis and constructs a form.

The geometric argument uses only the constructible orbit relation
and invariance under field automorphisms fixing $k$. A coordinate
slice over $k$ cuts any specified orbit in a finite nonempty set.
Keep the points in the slice whose own orbits meet it finitely.
Their coordinates have least possible transcendence degree in their
orbits. The comparison with dimension uses
[PointSpectrum](FiniteHilbert/PointSpectrum.lean) and
[MinimalSection](FiniteHilbert/MinimalSection.lean).
On a stratum of dimension $j+s$ with $j$-dimensional orbits, these
minima run from zero to $s$. In particular for $(1,4,8)$ there are
countably infinitely many classes over the algebraic closure of $k$,
and continuum many more that require exactly one parameter. See
[Examples](Checks/Examples.lean) for this application of the
quadratic duality proof.

The Lean statements also cover **any subfield** $k$. Write
$\tau=\operatorname{trdeg}_k\mathbb C$. Then the attainable counts
on a stratum of excess dimension $s$ are the natural numbers $r$
satisfying $r\le s$ and $r\le\tau$. When the stratum has infinitely
many classes, exactly $|k|$ have count zero. Every nonempty positive
level still has size $|\mathbb C|$. These cardinalities apply to any
infinite constructible family preserved over $k$. The full maximum
detects modality exactly $n$ whenever $\tau\ge n+1$.

### Field automorphism orbits of unmarked classes

Write $\Gamma_k=\operatorname{Aut}(\mathbb C/k)$. The set
`Parameters.orbitsAt k H r` consists of the distinct $\Gamma_k$-orbits
of classes requiring exactly $r$ parameters. If $r\le\tau$, this set
is finite precisely when the modality is at most $r$, and finite
nonempty precisely when the modality equals $r$. If the modality
exceeds $r$ there are exactly $|k|$ such orbits. For $r>\tau$ there
are none. Every individual orbit at positive rank contains continuum
many distinct isomorphism classes.

For example over any countable $k$, the one-parameter orbit set is
empty for $(1,3,2)$, finite nonempty for both $(1,4,2)$ and $(1,4,8)$,
and countably infinite for $(1,5,2)$. Quadratic duality matches the
middle two sets by a bijection. The first example has eight rank-zero
orbits, one per class.

[OrbitLevels](FiniteHilbert/OrbitLevels.lean) proves this for points
of a constructible set stable over $k$. The argument uses projection
along a line. A finite fibre gives finitely many possible extensions
of each projected orbit. A cofinite fibre at the top rank contributes
only one transcendental choice up to conjugation over the projected
point. Below the dimension one coordinate takes cofinitely many values
of $k$, distinguishing $|k|$ orbits. A single algebraically closed
field of cardinality $|k|$ meets every orbit of tuples of a fixed
finite size by [PointOrbitBound](FiniteHilbert/PointOrbitBound.lean).

The same criterion recovers the dimension of a constructible family
of classes, of an invariant tuple pattern and of the locus of maximal
chains with a given number of vertices. For a chain the parameter
count is joint, and one automorphism acts on the entire set of vertices.

### How many scalar invariants suffice?

The optimal number of rational linear combinations of `code` with
finite fibres on unmarked classes is the modality $m$ on a nonempty
locus. The fibre sizes have a common finite bound. At $m=1$ the image
of a suitable scalar is cofinite in $\mathbb C$. In general $2m+1$
combinations suffice to separate all classes and generate the field
of moduli over every base. The rows and the bounds in these theorems
are existential.

The proof takes a nonzero equation for a constructible set of less
than full dimension. Choose a positive integer direction where its
top homogeneous part does not vanish. Project along that direction
and repeat. To separate points apply this construction to the scalar
multiples of all differences. A nonzero difference in the kernel
would put a line in a finite fibre.

Write $u=f(A)$ for a tuple of $m$ values with finite fibres that
commutes with conjugation over $k$. Its rank over $k$ is $d_k(A)$.
If $u$ is independent over $k$, then **this one fibre meets every
top orbit**. For each orbit it contains $[M_k(A):k(u)]$ classes,
where $A$ is any representative in that intersection. The proof of
[the degree sum](FiniteHilbert/FibrePartition.lean) works for any
such equivariant map, without assuming constructibility. If the
whole fibre has $b$ classes, a form exists over an extension of
$k(u)$ of degree at most $b$ times the uniform bound on selected
tables. These two degree statements concern different fields.

Allowing the final linear form to depend on $u$ reduces the $2m+1$
separating values to $m+1$. Number the coefficients $c_i$ from zero.
Use the first integer $s\ge0$ for which $t=\sum_i s^i c_i$ separates
the fibre. The [choice of $s$](FiniteHilbert/ScalarSelection.lean)
is constructible with a finite range. The resulting [monic polynomial](FiniteHilbert/ParameterEquation.lean)
in $t$ over $k(u)$ has one simple root per class and equals $1$ over
empty fibres. Each root gives $M_k(A)=k(u,t)$. In these coordinates
[the order and covers](FiniteHilbert/ParameterRelations.lean) are
constructible relations and the dimension of every constructible
family agrees with the dimension of its coefficient image.

Each monic irreducible factor over $k(u)$ corresponds to one
conjugacy orbit meeting the fibre. Its degree is the number of
classes in the intersection. For independent $u$, all orbits of
rank $m$ occur. This gives an [irreducibility criterion](FiniteHilbert/FactorOrbits.lean)
for a unique top orbit.

There is a field-sensitive version of constructibility.
`DefinedOver k` means a finite Boolean combination of polynomial
equations over $k$. For constructible sets it is equivalent to
stability under every automorphism fixing $k$. This gives finite
[tests over the prime field](FiniteHilbert/RationalRelations.lean)
for specialization and covers in all three representations —
radical tables, coefficient tuples and the shorter tuples.
No complexity bound for these tests is asserted.

A graph defined over $k$ with at most one output per input admits
[finite rational formulas](FiniteHilbert/PiecewiseRational.lean)
on disjoint pieces defined over $k$, including explicit
nonvanishing conditions for the denominators. The constants in
the graph description lie in a countable subfield of $k$. Over
that subfield each output is fixed by every automorphism fixing
the input. Thus the output is rational in the input at that point.
The countable cover argument makes the list of formulas finite.

This applies over the prime field to the map from a table to
the invariant, to the coefficients of the class equation, and
to the map from $(u,t)$ back to the original coefficient invariant.

In fact the partition can be chosen in the $u$-space. Interpolate
each coordinate as a polynomial in $t$ of degree below the number
of points in the fibre. The [combined formula](FiniteHilbert/PolynomialFibres.lean)
gives the coefficients of both the equation and the interpolants.
All are rational on each piece in $u$. The [criterion](FiniteHilbert/PolynomialCriterion.lean)
also proves the converse for any finite-valued relation.

For the dual pencil $(1,4,8)$ a linear form on the coefficients
can therefore serve as a single parameter, and three linear forms
suffice to separate the classes. With the adaptive last form the
invariant takes values in the plane. For $(1,5,2)$ even an arbitrary
equivariant map to the line over a countable base cannot have all
fibres finite. Both tests appear in [Examples](Checks/Examples.lean).

### From parameters to multiplication tables

[NormalForms](FiniteHilbert/NormalForms.lean) specifies a monic
separable equation and polynomial output coordinates. All their
coefficients are piecewise rational over the prime field in $m$
parameters. Substituting a root gives a table of the radical.
Each class occurs at exactly one parameter tuple. Within a fibre,
roots enumerate distinct selected tables and several of them can
represent the same class. Adjoin the identity to obtain the algebra.

The two equations answer different questions.

| Equation | One root for each | Field generated over $k(u)$ |
|---|---|---|
| `p.polynomial u` | Isomorphism class | Field of moduli |
| `p.tablePolynomial u` | Selected table | Field of definition for that table |

If $b$ classes lie over $u$, the first degree is $b$. The second
lies between $b$ and $B_D b$, with $B_D$ the uniform bound for
selected tables in radical dimension $D$. The minimum number of
free parameters for a nonempty locus is its modality. The
[lower bound](FiniteHilbert/RepresentativeBounds.lean) works for
arbitrary constructible covers with finite fibres over the parameters.
The other direction gives all the properties in `NormalForms`.
The proof is existential. For finite rows `--tables` gives the
explicit integral representatives.

### A common open set for the equations and diagram

On a nonempty principal open subset of the parameter space both
equations and all interpolation polynomials have fixed rational
formulas. The induced order on each fibre is constant up to isomorphism.
The isomorphism also preserves ambient covers, orbit dimensions and
the two ambient valencies. An induced cover can skip intermediate
classes in other fibres. See [Matches](FiniteHilbert/DiagramMatches.lean)
for the distinction.

There is a positive integer tuple with this diagram. In one variable
the exceptions form a finite set of algebraic numbers. These claims
include the empty fibre when the parameter space has excess dimension.
The result `Parameters.LinearParameters.line_formulas` gives positive
degrees when the modality is exactly one.

### Comparing several fibres

For `p : LinearParameters H m` and a finite index type $J$,
`p.configuration J` includes the fibres specified by a tuple in
$\mathbb C^{J\times\{1,\ldots,m\}}$ together with all the closed
classes. Each fibre is a named subset. Each closed class is a
named singleton indexed by its shifted monomial diagram. A
[match](FiniteHilbert/LabelledDiagram.lean) must preserve these
names as well as all relations on their union. It therefore records
arrows between distinct fibres. The labels also handle repeated
parameters and empty fibres. See the two-fibre example in
[Examples](Checks/Examples.lean).

Each type gives one constructible stratum over the prime field.
The partition is finite for fixed $J$. One number field suffices for
sample parameters and all selected tables of one sample per stratum.
For a single fibre the generic comparison preserves the individual
closed targets of every vertex. With one parameter all exceptional
values are algebraic.

### The exceptional curve in the parameter plane

For a scalar parameter, `p.pair_rule` gives a symmetric nonzero
polynomial $G(X,Y)$ over the prime field and two positive integers
$a\ne b$ with $G(a,b)\ne0$. Wherever $G(x,y)\ne0$, the labelled
diagram of the ordered pair of fibres agrees with that of $(a,b)$.
The degree argument gives one finite bound for the number of entirely
exceptional rows and for the number of exceptional partners in every
other row. The curve can contain pairs that still have the generic
diagram.

Compare with a pair having an integral first parameter and
transcendental second parameter, and then with the reverse pair.
The resulting restrictions on every pair off the curve are

* A cross-fibre specialization drops orbit dimension by at least two.
* A cross-fibre arrow has continuum many targets at its source and
  continuum many sources at its target.

In particular all unit drops are supported on the curve. This does
not imply that either endpoint has infinite valency on both sides.

### Testing arrow dimension on the sample

Compute dimension on the relation of pairs of class invariants.
It counts independent parameters after allowing independent basis
changes at the two endpoints. If the class modality is one, arrow
dimension is either one or two. The following are equivalent.

* There is an ambient arrow from a class at $a$ to a class at $b$
  for the sample in `p.pair_rule`.
* The arrow dimension is two.
* Infinitely many vertices have infinitely many targets.
* Infinitely many vertices have infinitely many sources.

With a sample arrow there are arrows in both directions between
every pair of fibres off the curve, possibly using different vertices.
Without one, all infinite valencies occur in the finitely many entirely
exceptional fibres. The sample is existential. The finite-row calculator
does not compute the parameter map, sample or curve.

### The coefficient invariant and its fields

Fix $D=\dim\mathfrak m$. The bound and planes in `Parameters.lawSection D`
are chosen once for all Hilbert functions with that radical dimension.
For each orbit keep its finite intersections with those rational
coordinate planes and take the union. The result is a finite nonempty
set of tables $S_a$. Every table in it realizes the minimum coordinate
rank simultaneously over all subfields of $\mathbb C$.

Encode a table by the polynomial $f_x(T)=\sum_i x_iT^i$ in the fixed
coordinate order. The coefficients of the monic polynomial
$\prod_{x\in S_a}(Z-f_x(T))$ constitute `Parameters.code a`. Equality
of codes is equality of classes. Over any subfield $k$, the field
$M_k(a)$ generated by these coefficients over $k$ is intrinsic. Its
elements are precisely the scalars fixed by every automorphism over
$k$ preserving the class. Its transcendence degree is the parameter
count and its relative algebraic closure is `Parameters.classField k a`.

Every field of definition containing $k$ contains $M_k(a)$. The
converse holds for algebraically closed fields. Over $M_k(a)$ itself
we prove descent after an extension of degree at most $|S_a|$ by
adjoining one selected table. The degree equals the size of the
table's orbit over $M_k(a)$. The planes and bound are existential.
The executable calculator uses the explicit integral tables of the
classification.

The [graph of the coefficient map](FiniteHilbert/CodeGraph.lean)
is constructible. So are the order and Hasse relations on the code
image. The image has dimension equal to the modality on a nonempty
locus. A stratum of dimension $j+s$ with orbit dimension $j$ gives a
set of codes of dimension $s$. All dimension thresholds also handle
empty sets.

In an infinite constructible set of classes, one coefficient has
cofinite image in $\mathbb C$. For **any proper subfield** $L$ there
are continuum many classes with that coefficient outside $L$. These
classes admit no $L$-form. In particular every class has a real form
if and only if the diagram is finite. In the infinite case continuum
many classes are moved by complex conjugation. Their fields of moduli
over the reals have degree two. Their parameter counts over the reals
are nevertheless zero, as the count allows algebraic extensions.

### Hasse relations on infinite loci

For any fixed family of linear maps $F_t$, the condition
$y\in\overline{\{F_t x:t\in T\}}$ is constructible in $(x,y)$.
Here the closure is taken **at fixed $x$**. The proof works for an
arbitrary indexing type $T$. It uses a finite cover by
[constructible sets](FiniteHilbert/ConstructibleCompact.lean),
[elimination in each degree](FiniteHilbert/EliminationOrder.lean)
and [paired evaluation](FiniteHilbert/PairedEvaluation.lean).
For laws take all changes of radical basis.

`Moduli.ConstructibleRel R` asks for the full set of pairs of
representing tables to be constructible. Composition projects away
a common table. This eliminates the strict intermediate class in the
definition of a cover. For any such relation the sizes of its fibres
take only finitely many values. The value `⊤` denotes an infinite
fibre, which has the cardinality of $\mathbb C$. The two entries of
`Moduli.valencies a` count incoming and outgoing arrows, in that
order. The uniform bound depends on $H$ and the proof does not compute it.

A constructible relation from $X(H)$ to $X(G)$ meeting every source
and with fibres of dimension at most $d$ over the targets transfers
a modality lower bound of $r+d$ to a lower bound of $r$. Here fibre
dimensions are computed on **codes of classes**. A constructible
bijection therefore preserves modality.

### Complementary last degrees

For $d\ge2$, the entries below degree $d$ are the full monomial
counts. If $q,r>0$ and $q+r=\binom{n+d-1}{d}$, the quotients
with final entries $q$ and $r$ have order-isomorphic diagrams.
The Lean proof makes the chart calculation explicit.

* [The profile](FiniteHilbert/TerminalProfile.lean) has
  [presentations in a Grassmannian](FiniteHilbert/TerminalPlanes.lean).
  [Polarization](FiniteHilbert/PowerPolarization.lean) over a field
  of characteristic zero gives a spanning family of pure powers.
  The [pairing](FiniteHilbert/TerminalPairing.lean) is determined
  by the $d$-th power of the dot product.
* [Orthogonal complements](FiniteHilbert/TerminalPerp.lean)
  [pass to classes](FiniteHilbert/TerminalOrbits.lean). On each
  [nonempty quotient chart](FiniteHilbert/TerminalCharts.lean)
  the coordinate change is polynomial in
  [both](FiniteHilbert/TerminalForward.lean)
  [directions](FiniteHilbert/TerminalReverse.lean) on its image.
  This proves a [homeomorphism](FiniteHilbert/TerminalTopology.lean)
  and [equality of dimensions](FiniteHilbert/TerminalDimension.lean)
  for arbitrary subsets of the presentation space.
* [Level sets](FiniteHilbert/FiberThresholds.lean) recover every
  [modality threshold](FiniteHilbert/TerminalModality.lean).
  [Dimension shifts](FiniteHilbert/DimensionShifts.lean) give the
  [absolute dimensions](FiniteHilbert/TerminalShifts.lean) for the
  two profiles in every degree. Either [minimum](FiniteHilbert/TerminalMinima.lean)
  distinguishes them when their last entries differ.
  The [intrinsic rank condition](FiniteHilbert/TerminalNumerics.lean)
  recovers the whole profile. [Normalized matrices](FiniteHilbert/ProjectiveMoves.lean)
  and [polynomial quotient charts](FiniteHilbert/PolynomialQuotients.lean)
  prove the [projective orbit bound](FiniteHilbert/TerminalOrbitBound.lean).
  A [level of full dimension](FiniteHilbert/LevelDimension.lean) then gives
  the [modality lower bound](FiniteHilbert/TerminalDeficit.lean).
  [Three applications](FiniteHilbert/TerminalApplications.lean)
  use only the bounds on one side. `Checks/Duality.lean` inspects
  the transitive proof dependencies of all three deductions.
  The [small products](FiniteHilbert/TerminalArithmeticCases.lean)
  and [three one-sided estimates](FiniteHilbert/TerminalSmall.lean)
  distinguish [modality zero, one and at least two](FiniteHilbert/TerminalThresholds.lean).
  The [direct lookup](FiniteHilbert/TerminalFiniteOrders.lean)
  gives all finite orders from the smaller last entry before using any
  modality-one estimates.
  [Common quotient charts](FiniteHilbert/CommonMarks.lean)
  give [irreducibility](FiniteHilbert/TerminalPrime.lean).
  [Rank conditions](FiniteHilbert/RankConditions.lean) make
  [orbit dimension bounds](FiniteHilbert/OrbitOpen.lean) open.
  The [largest orbits](FiniteHilbert/TopLevel.lean) in an irreducible
  locus give [all generic parameter counts](FiniteHilbert/TopParameters.lean).
  The [density test](FiniteHilbert/FullFamilies.lean) detects
  [greatest classes](FiniteHilbert/TerminalMaximal.lean) and the
  infinite terminal diagrams have continuum many maximal classes.
  For the [largest orbit formula](FiniteHilbert/TerminalPeak.lean)
  the [first variation test](FiniteHilbert/DiagonalTest.lean) uses
  [generator images](FiniteHilbert/LinearDerivations.lean) and
  [the quotient algebra](FiniteHilbert/TerminalQuotient.lean).
  The [construction](FiniteHilbert/TerminalWitness.lean) uses
  [a Fermat relation](FiniteHilbert/FermatPlanes.lean),
  [diagonal forms](FiniteHilbert/DiagonalPlanes.lean) or
  [evaluations with one coordinate omitted](FiniteHilbert/OmissionPlanes.lean).
  This gives the [parameter interval on the dense open set](FiniteHilbert/TerminalGeneric.lean)
  for every full-growth terminal Hilbert function.

* For arbitrary $H$, [conjugating a class](FiniteHilbert/ClassOrbitDimension.lean)
  adds exactly its number of parameters to both orbit dimensions.
  The proof combines [dimension for arbitrary unions](FiniteHilbert/ArbitraryStratum.lean)
  on a stratum with [the calculation for a finite tuple](FiniteHilbert/TupleOrbitDimension.lean).
  [Polynomial tests](FiniteHilbert/TupleConjugacy.lean) give
  [uniqueness of a dense conjugacy orbit](FiniteHilbert/GenericConjugacy.lean).
* [Local counts](FiniteHilbert/LocalTopCounts.lean) apply to every nonempty
  open subset of an irreducible diagram. [NonmaximalCounts](FiniteHilbert/NonmaximalCounts.lean)
  bounds the contribution from smaller orbits. Independently, the
  [dimension argument](FiniteHilbert/SparseLevels.lean) only needs
  [finiteness below the penultimate level](FiniteHilbert/SmallOrbits.lean).
  The [binary witnesses](FiniteHilbert/BinarySubspaces.lean) use a
  [cubic pencil](FiniteHilbert/CubicPairOrbit.lean) when the Fermat
  construction would take too many dimensions. The resulting
  [exact binary formula](FiniteHilbert/TerminalBinaryModality.lean)
  applies to every last-layer size, including a three-dimensional space
  of binary quintics, which has modality six.
* [Restriction to a moving hyperplane](FiniteHilbert/MovingHyperplane.lean)
  bounds the [solution space](FiniteHilbert/FlowSystem.lean) of a linear
  differential system. [Derivations on generators](FiniteHilbert/StabilizerRank.lean)
  and [independent coefficients](FiniteHilbert/GenericFrame.lean) give the
  [parameter estimate](FiniteHilbert/FlowCost.lean). The [class bound](FiniteHilbert/FlowBound.lean)
  and [duality](FiniteHilbert/TerminalHyperplane.lean) imply an
  [exact modality criterion](FiniteHilbert/TerminalRestriction.lean)
  with consequences for [cubics](FiniteHilbert/CubicRestriction.lean)
  and [higher degrees](FiniteHilbert/TerminalHighDegree.lean).
* [Invariant images](FiniteHilbert/InvariantPlaneCost.lean) give a
  second estimate via a [product of shifted operators](FiniteHilbert/OperatorBalance.lean).
  The [parameter count for invariant planes](FiniteHilbert/StablePlaneCost.lean)
  uses only a bound on eigenspaces. Its [application to terminal algebras](FiniteHilbert/TerminalLoss.lean)
  completes [all degrees at least four](FiniteHilbert/AllHigherDegrees.lean)
  and [cubic planes with both dimensions at least two](FiniteHilbert/AllCubicPlanes.lean).
  It also gives [a range for quadrics](FiniteHilbert/ManyQuadrics.lean).
* [The exact terminal formula in every degree at least three](FiniteHilbert/TerminalCubics.lean)
  includes [single cubics](FiniteHilbert/SingleCubic.lean). The
  [matrix estimate](FiniteHilbert/CubicMatrixBound.lean) uses the
  [moving-pair criterion](FiniteHilbert/PairCriterion.lean),
  [cyclic coefficients](FiniteHilbert/CyclicCoefficients.lean) and
  [dual evaluation](FiniteHilbert/CubicEvaluation.lean).
* [Successive invariant images](FiniteHilbert/AllImages.lean) give
  [one bound for every smaller dimension](FiniteHilbert/ClassLayers.lean).
  The [matrix criterion](FiniteHilbert/OperatorCriterion.lean) and the
  [plane-cubic estimate](FiniteHilbert/CubicTest.lean) yield a
  [direct proof in degrees at least three](FiniteHilbert/HigherFormula.lean).
  This proof avoids the companion modality-one bounds. For every infinite
  terminal locus of these degrees it detects dense conjugates by the
  parameter count alone.
* [Signed bilinear forms](FiniteHilbert/MatrixBudget.lean) control
  [quadratic eigenspaces](FiniteHilbert/QuadraticCost.lean). Recording
  [two successive image dimensions](FiniteHilbert/TwoWeights.lean)
  gives the [full terminal formula](FiniteHilbert/TerminalFormula.lean)
  in all degrees. The [open-set spectrum](FiniteHilbert/TerminalSpectrum.lean)
  now includes every class. For a full prefix with $q$ outputs,
  $r$ relations in the last degree, and $n$ letters, the modality is
  $\max(0,qr+1-n^2)$.
* [Uniqueness of the reflection center](FiniteHilbert/TwoCenters.lean)
  and a [one-row determination lemma](FiniteHilbert/PairEvaluation.lean)
  give the [independent terminal proof](FiniteHilbert/DirectTerminal.lean).
  This includes the ternary net and four-letter pencils. The dependency
  check excludes the older modality-one upper bounds.
* The [four-letter pencil](FiniteHilbert/FourPencilBoundary.lean)
  completes the [strict estimate](FiniteHilbert/TerminalBoundary.lean)
  for every positive terminal modality. The
  [maximizing stratum](FiniteHilbert/TerminalStratum.lean) is unique.
  In modality one, all but finitely many classes have the largest
  orbit dimension.
* In terminal modality one the
  [proper closed sets](FiniteHilbert/TerminalOneTopology.lean) are the
  finite lower sets. A [finite marked poset](FiniteHilbert/TerminalOneDiagram.lean)
  determines the [whole diagram](FiniteHilbert/TerminalOneIsos.lean),
  including [infinite valencies](FiniteHilbert/TerminalOneArrows.lean).
  A [single finite extension](FiniteHilbert/TerminalOneField.lean)
  suffices for the dimension-labelled exceptions.
* The [elementary subdiagrams](FiniteHilbert/TerminalElementary.lean)
  are exactly the infinite subsets containing the labelled exceptions.
  [Finite tests](FiniteHilbert/TerminalSample.lean) for quantifier depth
  $m$ need only $m$ additional vertices. This is
  [sharp](FiniteHilbert/SharpSample.lean) when the exceptions are named.
* For both quartics the [four exceptions](FiniteHilbert/QuarticRemainder.lean)
  and the [minimum sample sizes](FiniteHilbert/QuarticNamed.lean) are explicit.
  The calculator prints the [certified rows](FiniteHilbert/QuarticPanel.lean)
  with all targets and, in JSON, integral tables.
* [Compressed terminal inputs](FiniteHilbert/TerminalInput.lean) and
  [reports](FiniteHilbert/TerminalReport.lean) compute the modality,
  number of classes and covers, and three orbit extrema. The
  [intrinsic dimension proof](FiniteHilbert/TerminalReportProof.lean)
  applies in any basis of the unital algebra.
* [Two distinct quadratic weights](FiniteHilbert/TwoQuadrics.lean)
  use a [common spectrum](FiniteHilbert/MirrorLoss.lean) and an
  [image induction](FiniteHilbert/PinnedBudget.lean). The estimate
  is uniform in the number of generators.
* [Repeated quadratic weights](FiniteHilbert/DualKernelBound.lean)
  use [chains in shifted images](FiniteHilbert/JordanLift.lean)
  and the [second-order recurrence](FiniteHilbert/SecondEquation.lean).
  [Two drops](FiniteHilbert/QuadraticPairCost.lean) and
  [reduction to a pencil](FiniteHilbert/LeadingPlane.lean) give
  the [uniform terminal proof](FiniteHilbert/UniformTerminal.lean).
* [Binary cubic pencils](FiniteHilbert/SignedDiagram.lean) for
  `[1,2,3,2]` give the entire complex order, with
  [orbit dimensions](FiniteHilbert/SignedDimensions.lean),
  [valencies](FiniteHilbert/SignedValencies.lean),
  [descent](FiniteHilbert/SignedFields.lean) and
  [integer multiplication tables](FiniteHilbert/SignedIntegral.lean).
  The [calculator](FiniteHilbert/CubicPencilInput.lean) reads the
  quartic coefficients and signed coordinate from a matrix.
* [Complementary duality of cubic pencils](FiniteHilbert/PencilDuality.lean)
  negates the additional coordinate. Forgetting it gives the
  [quartic quotient](FiniteHilbert/CubicPencilDual.lean) on the order
  and on covers. The quotient is [open and closed](FiniteHilbert/SignedTopology.lean).
  The [classifier](FiniteHilbert/CubicPencilClassifier.lean)
  accepts precisely rank-two matrices. The [six exceptional
  classes](FiniteHilbert/SignedElementary.lean) give a sharp test
  when they are named.
* [Plane cubics](FiniteHilbert/PlaneClasses.lean) classify the algebras
  with profiles `[1,3,6,9]` and `[1,3,6,1]`. The
  [flex reduction](FiniteHilbert/TernaryList.lean) and
  [Hessian identity](FiniteHilbert/HessianPencil.lean) give
  [uniqueness](FiniteHilbert/PlaneClassification.lean),
  [eight singular types](FiniteHilbert/WeierSingular.lean) and
  a [polynomial restriction on specialization](FiniteHilbert/PlaneCut.lean).
* [The plane cubic Hasse diagram](FiniteHilbert/PlaneOrder.lean)
  has one smooth family and eight exceptions. The
  [dimension labels](FiniteHilbert/PlaneOrbitRanks.lean) use the
  [derivation decomposition](FiniteHilbert/StabilizerEquality.lean)
  and [monomial formula](FiniteHilbert/TerminalMonomial.lean)
  for arbitrary terminal profiles. [PlanePanel](FiniteHilbert/PlanePanel.lean)
  identifies the smooth classes from the order alone.
* [Fields of definition](FiniteHilbert/PlaneFields.lean) and the
  [rational cubic classifier](FiniteHilbert/PlaneProbe.lean)
  use the same invariant. [Exact elimination](FiniteHilbert/ExactRank.lean)
  recovers the orbit dimension. [Comparison](FiniteHilbert/PlaneComparison.lean)
  decides equality, specialization and adjacency for both profiles.
* [PlaneTables](FiniteHilbert/PlaneTables.lean) constructs two integral
  multiplication tables from the input coefficients. The proofs use a
  [quotient basis criterion](FiniteHilbert/ProjectionTable.lean) and the
  [polar coordinate](FiniteHilbert/DualCoordinate.lean) in arbitrary degree.
* [OptimalDepth](FiniteHilbert/OptimalDepth.lean) gives the exact eventual
  minimum size and characterizes all finite tests for terminal modality one
  without parameters. It counts tops with equal or unequal strict lower sets.
* [PlaneOptimal](FiniteHilbert/PlaneOptimal.lean) proves the sharp minimum
  at every depth for both plane cubic diagrams, with integral witnesses.
* [PencilOptimal](FiniteHilbert/PencilOptimal.lean) treats the cubic pencil.
  Its [two-move test](FiniteHilbert/PencilDepthTwo.lean) needs no ordinary
  classes. At every greater depth the exact minimum is $m+5$.
* [Cubic pencil rows](FiniteHilbert/PencilTestRows.lean) and
  [plane cubic rows](FiniteHilbert/PlaneTestRows.lean) certify every
  integral table, dimension and outgoing arrow in these samples.
* [TensorEquivalence](FiniteHilbert/TensorEquivalence.lean) replaces the two
  independent input maps by one congruence. Even a system consisting entirely
  of singular quadrics is allowed.
* [RegularClasses](FiniteHilbert/RegularClasses.lean) uses any nonsingular
  member to reduce all the other forms to simultaneous similarity.
* [PencilRegularClasses](FiniteHilbert/PencilRegularClasses.lean) classifies
  regular pencils by projective similarity, including repeated roots.
* [LinearExtension](FiniteHilbert/LinearExtension.lean) extends a partial
  isomorphism over a fixed quotient by a rank-one correction.
* [SimilarityRanks](FiniteHilbert/SimilarityRanks.lean) tests similarity
  by ranks, with an induction on the image of a shifted operator.
* [PencilClassRanks](FiniteHilbert/PencilClassRanks.lean) gives a complete
  rank invariant for regular pencils and their complementary profiles.
* [SingularTest](FiniteHilbert/SingularTest.lean) extracts a linear kernel
  vector from radicals of just five members when the common kernel is zero.
* [SingularTable](FiniteHilbert/SingularTable.lean) gives a three-dimensional
  block and an explicit coordinate on its complement.
* [SingularClasses](FiniteHilbert/SingularClasses.lean) proves uniqueness
  in three and four variables, including the shear removing the last scalar.
* [FourSingularClass](FiniteHilbert/FourSingularClass.lean) realizes the
  unique singular class with zero common radical at the two profiles.
* [RestrictionOrder](FiniteHilbert/RestrictionOrder.lean) defines restriction
  across sizes and proves agreement with degeneration at matching sizes.
* [AdjoinImage](FiniteHilbert/AdjoinImage.lean) describes the image of
  adjoining unused variables by the socle dimension.
* [SingularLocus](FiniteHilbert/SingularLocus.lean) proves preservation of
  singularity using polynomial tests for every member.
* [SingularSection](FiniteHilbert/SingularSection.lean) gives the restriction
  to the second ternary class.
* [SingularBoundary](FiniteHilbert/SingularBoundary.lean) rules out the
  first ternary class by its discriminant.
* [SingularDiagram](FiniteHilbert/SingularDiagram.lean) identifies both
  singular lower sets, including all covers in the ambient orders.
* [SegreUnique](FiniteHilbert/SegreUnique.lean) recovers every block
  multiplicity by a second difference of the shifted nullities.
* [SegreClasses](FiniteHilbert/SegreClasses.lean) tests equality by one
  simultaneous projective change on the block list and a permutation.
* [SegrePairing](FiniteHilbert/SegrePairing.lean) checks the anti-diagonal
  pairing for the explicit shift model over any field.
* [SegreRealize](FiniteHilbert/SegreRealize.lean) makes every endomorphism
  over an algebraically closed field self-adjoint for a suitable symmetric form.
* [SegreAlgebras](FiniteHilbert/SegreAlgebras.lean) realizes every
  admissible list by a surjective product with two outputs.
* [SegreClassification](FiniteHilbert/SegreClassification.lean) identifies
  the regular algebra classes with the projective quotient of block lists.
* [SegreScoreChange](FiniteHilbert/SegreScoreChange.lean) proves invariance
  of the sums of squares of block lengths and root multiplicities.
* [SegreTwelve](FiniteHilbert/SegreTwelve.lean) constructs twelve distinct
  regular classes with a repeated root at `[1,4,2]`.
* [SegrePatterns](FiniteHilbert/SegrePatterns.lean) checks exhaustion by
  normalizing the support of each of the five partitions.
* [SegreSimple](FiniteHilbert/SegreSimple.lean) identifies comparison of
  four simple blocks with projective equivalence of the four roots.
* [SegreParameter](FiniteHilbert/SegreParameter.lean) uses quartic valencies
  to remove exactly one parameter from the simple family.
* [SegreLabels](FiniteHilbert/SegreLabels.lean) labels all quaternary
  pencils with 21 fixed vertices and a punctured projective line.
* [PencilEvaluation](FiniteHilbert/PencilEvaluation.lean) computes the
  determinant product of the members of a pencil.
* [ProjectionRatios](FiniteHilbert/ProjectionRatios.lean) gives a test for
  rational functions on a principal chart of the space of quadratic laws.
* [SegreRoots](FiniteHilbert/SegreRoots.lean) describes the roots of the
  determinant after a change of generators.
* [PencilDetLimit](FiniteHilbert/PencilDetLimit.lean) maps comparisons
  between regular pencils to binary-form comparisons in all sizes.
* [PencilOrderTest](FiniteHilbert/PencilOrderTest.lean) reads the four
  repeated-root quartic types and separates all simple parameters.
* [SegreFive](FiniteHilbert/SegreFive.lean) proves that the two integers
  sufficient in size four lose information at size five.
* [PencilFrames](FiniteHilbert/PencilFrames.lean) checks an intertwining
  matrix against the two products, without solving for the ratio.
* [ChainLabels](FiniteHilbert/ChainLabels.lean) normalizes a moving root
  configuration without having to choose the projectivity in an arc.
* [QuadraticArcs](FiniteHilbert/QuadraticArcs.lean) turns a polynomial
  family of symmetric products into a comparison of classes.
* [PencilPiece](FiniteHilbert/PencilPiece.lean) gives self-adjoint matrices
  for a single block and for two simple roots in the same coordinates.
* [TwinBlocks](FiniteHilbert/TwinBlocks.lean) transports two pieces to
  the standard coordinates of a quaternary product.
* [TwinSplit](FiniteHilbert/TwinSplit.lean) proves five specializations
  with unchanged determinant type.
* [TwinMerge](FiniteHilbert/TwinMerge.lean) proves five specializations
  where the number of distinct roots goes down by one.
* [GramArcs](FiniteHilbert/GramArcs.lean) gives the bilinear coordinate
  convention used by the subsequent explicit families.
* [TripleFrames](FiniteHilbert/TripleFrames.lean) gives the bases in a
  three-chain family with an arbitrary fourth root.
* [TripleMerge](FiniteHilbert/TripleMerge.lean) collides a two-block
  and a singleton, tracking the remaining eigenvalue.
* [SimpleCollision](FiniteHilbert/SimpleCollision.lean) clears the
  denominators of a single projectivity varying the four roots.
* [FourMerge](FiniteHilbert/FourMerge.lean) handles the collisions
  of types 31 and 22 on a common polynomial family.
* [SplitTriple](FiniteHilbert/SplitTriple.lean) splits a triple block
  without moving the last eigenvalue.
* [SplitFour](FiniteHilbert/SplitFour.lean) separates one singleton
  by an isotropic rank-one perturbation.
* [SplitThreeOne](FiniteHilbert/SplitThreeOne.lean) changes the lengths
  from 31 to 22 within the one-root locus.
* [EssentialLimit](FiniteHilbert/EssentialLimit.lean) loses regularity
  while retaining four active variables.
* [TernarySectionTest](FiniteHilbert/TernarySectionTest.lean) transports
  tests from ternary restrictions to the quaternary order.
* [OpenSections](FiniteHilbert/OpenSections.lean) exhibits a ternary
  restriction with three distinct roots in each of two pencils.
* [TwoSections](FiniteHilbert/TwoSections.lean) restricts the two smallest
  regular one-root symbols to the second and third ternary classes.
* [PencilCore](FiniteHilbert/PencilCore.lean) checks the transitive
  reduction on the 21 fixed labels.
* [PencilCoreArrows](FiniteHilbert/PencilCoreArrows.lean) checks all
  generating comparisons and hence all paths on the finite part.
* [SimpleOrder](FiniteHilbert/SimpleOrder.lean) proves the common
  proper lower set and the unique outgoing cover for every simple pencil.
* [PencilOrderReduction](FiniteHilbert/PencilOrderReduction.lean)
  combines transitivity, the determinant and the singular lower set to
  reduce the converse to four exclusions.
* [SquareObstruction](FiniteHilbert/SquareObstruction.lean) excludes
  the common-factor pencil below the regular symbol (111)1.
* [TernaryAdjugate](FiniteHilbert/TernaryAdjugate.lean) treats all
  input and output changes, including those of deficient rank.
* [CubicObstruction](FiniteHilbert/CubicObstruction.lean) proves a
  repeated linear factor for the determinant of every ternary restriction.
* [AdjugateSamples](FiniteHilbert/AdjugateSamples.lean) lifts the
  sampled determinants to the space of all multiplication laws.
* [AdjugateRank](FiniteHilbert/AdjugateRank.lean) shows that every
  sample larger than the dimension bound has vanishing determinant.
* [RepeatedSpan](FiniteHilbert/RepeatedSpan.lean) reads the bounds from
  the equal entries of the diagonal representatives.
* [EssentialSample](FiniteHilbert/EssentialSample.lean) and
  [CyclicSample](FiniteHilbert/CyclicSample.lean) give the two sample
  determinants, each equal to two.
* [PencilFixedOrder](FiniteHilbert/PencilFixedOrder.lean) proves order
  reflection and the fixed cover list in the full algebra order.
* [QuaternaryOrder](FiniteHilbert/QuaternaryOrder.lean) gives both
  full orders. Each moving vertex adds one cover to the fixed diagram.
  See the [fixed cover list](../topics/pencils/STATEMENTS.md#quaternary-covers).
* [PencilDeterminantMap](FiniteHilbert/PencilDeterminantMap.lean) defines
  the determinant on classes by its root product.
* [PencilCyclic](FiniteHilbert/PencilCyclic.lean) gives the monotone
  choice of greatest pencil in each determinant fibre.
* [PencilAdjunction](FiniteHilbert/PencilAdjunction.lean) gives the
  Galois insertion on regular classes and the full lower ideals of
  cyclic pencils.
* [AdjoinStabilizer](FiniteHilbert/AdjoinStabilizer.lean) characterizes
  the stabilizer after adjoining unused generators.
* [AdjoinSplitting](FiniteHilbert/AdjoinSplitting.lean) splits
  the infinitesimal orbit into two independent spaces.
* [AdjoinDimensions](FiniteHilbert/AdjoinDimensions.lean) computes the increase in presentation
  dimension as the number of new generators times the active rank.
* [PencilActive](FiniteHilbert/PencilActive.lean) recovers
  all eight ternary active ranks by testing translations.
* [TripleEigenvalue](FiniteHilbert/TripleEigenvalue.lean) bounds the dimension
  at the triple semisimple root by three rotations and two scalings.
* [PencilFixedDimensions](FiniteHilbert/PencilFixedDimensions.lean) gives
  the forced dimensions of the twenty-one fixed classes.
* [QuaternaryDimensions](FiniteHilbert/QuaternaryDimensions.lean) computes
  the radical-law orbit and derivation dimensions on both orders.
* [QuaternaryDrops](FiniteHilbert/QuaternaryDrops.lean) lists all four
  covers of codimension two.
* [IdealScores](FiniteHilbert/IdealScores.lean) tests
  rigidity by weighting each vertex by its principal ideal size.
* [PencilRigidity](FiniteHilbert/PencilRigidity.lean) proves
  rigidity of the whole fixed part without marking the common ideal.
* [QuaternaryCommon](FiniteHilbert/QuaternaryCommon.lean) counts
  the common and exceptional lower sets as 16 and 21.
* [QuaternarySymmetry](FiniteHilbert/QuaternarySymmetry.lean) identifies
  all order automorphisms with permutations of the simple parameters.
* [QuaternaryIdentifications](FiniteHilbert/QuaternaryIdentifications.lean) gives
  the uniform shifts under every identification of the dual orders.
* [IncomparableTests](FiniteHilbert/IncomparableTests.lean) bounds
  the depth of a question about incomparability at given levels.
* [ProfileForcing](FiniteHilbert/ProfileForcing.lean) forces
  every member of a finite layer by separating its profiles.
* [QuaternaryPanel](FiniteHilbert/QuaternaryPanel.lean) determines
  the sample size with the twenty-one fixed classes named.
* [QuaternaryProbes](FiniteHilbert/QuaternaryProbes.lean) distinguishes the fixed
  classes and the moving family by five questions and the dimension.
* [QuaternaryForced](FiniteHilbert/QuaternaryForced.lean) forces
  all fixed classes at depth two.
* [QuaternaryDepth](FiniteHilbert/QuaternaryDepth.lean) characterizes
  every finite test of depth at least two for the two quaternary orders.
* [QuaternaryLevels](FiniteHilbert/QuaternaryLevels.lean) gives
  an optimal eleven-class test at depth one.
* [QuaternaryLower](FiniteHilbert/QuaternaryLower.lean) classifies
  the smallest lower tests at depth one.
* [PencilQuestions](FiniteHilbert/PencilQuestions.lean) shows
  that five questions are necessary and sufficient.
* [QuaternaryRecognition](FiniteHilbert/QuaternaryRecognition.lean) describes
  exactly which lists of levels separate the classes up to symmetry.
* [QuaternaryLabels](FiniteHilbert/QuaternaryLabels.lean) decodes the dimensions,
  principal ideals and immediate specializations of rational labels.
* [QuaternarySamples](FiniteHilbert/QuaternarySamples.lean) constructs
  samples with consecutive nonnegative parameters.
* [QuaternaryOptimal](FiniteHilbert/QuaternaryOptimal.lean) gives
  smallest samples with or without the lower set requirement.
* [QuaternarySuborders](FiniteHilbert/QuaternarySuborders.lean) compares
  inherited arrows and covers of suborders.
* [QuaternaryTestRows](FiniteHilbert/QuaternaryTestRows.lean) certifies
  dimension labels and all three kinds of targets in every sample row.
* [DeterminantQuartic](FiniteHilbert/DeterminantQuartic.lean) identifies
  the product of four linear factors with its quartic presentation.
* [PencilDeterminants](FiniteHilbert/PencilDeterminants.lean) gives
  an order preserving determinant map in every pencil size.
* [PencilQuarticChart](FiniteHilbert/PencilQuarticChart.lean) reads
  the quartic from a regular chart using five evaluations.
* [PencilQuarticValue](FiniteHilbert/PencilQuarticValue.lean) removes
  the invertibility condition on the first pencil member.
* [GramEvaluation](FiniteHilbert/GramEvaluation.lean) compares
  the intrinsic determinant with the usual symmetric matrices.
* [PencilLinearization](FiniteHilbert/PencilLinearization.lean) constructs
  a sparse symmetric linearization over any commutative ring.
* [PencilMovingModel](FiniteHilbert/PencilMovingModel.lean) represents
  each simple parameter without extracting roots.
* [ProjectionDescent](FiniteHilbert/ProjectionDescent.lean) constructs
  a model over the fixed field from a fixed quadratic projection.
* [PencilParameterAction](FiniteHilbert/PencilParameterAction.lean) computes
  the action of field automorphisms on the moving family.
* [FixedProjection](FiniteHilbert/FixedProjection.lean) normalizes
  the output vectors when the kernel is invariant.
* [SelectProducts](FiniteHilbert/SelectProducts.lean) selects
  minimal generators from any radical basis.
* [QuadraticDescent](FiniteHilbert/QuadraticDescent.lean) characterizes
  fields of definition via a single invariant relation space.
* [PolarDescent](FiniteHilbert/PolarDescent.lean) shows
  that polar pairs have exactly the same fields of definition.
* [QuaternaryFields](FiniteHilbert/QuaternaryFields.lean) computes
  the fields of moduli and parameter counts on both diagrams.
* [QuaternaryRational](FiniteHilbert/QuaternaryRational.lean) gives the field
  criterion in the moving family and identifies all rational labels.
* [PolarCoefficients](FiniteHilbert/PolarCoefficients.lean) counts
  nondiagonal monomials twice in the relations.
* [PencilColumns](FiniteHilbert/PencilColumns.lean) derives
  both polar equations from the integer product columns.
* [PencilPivots](FiniteHilbert/PencilPivots.lean) finds
  a nonzero determinant of two weighted columns.
* [PencilPivotSearch](FiniteHilbert/PencilPivotSearch.lean) proves
  the pivot search succeeds on any surjective pencil.
* [EncodeEntry](FiniteHilbert/EncodeEntry.lean) evaluates
  integer coefficients on any enumerated finite index type.
* [PolarElimination](FiniteHilbert/PolarElimination.lean) eliminates
  two pivots over the integers by a single determinant identity.
* [PencilPolarTable](FiniteHilbert/PencilPolarTable.lean) constructs
  the full integral table of the polar class in every size.
* [PencilPivotCriterion](FiniteHilbert/PencilPivotCriterion.lean) shows
  that failure of the table algorithm is equivalent to dependence.
* [QuaternaryMovingDescent](FiniteHilbert/QuaternaryMovingDescent.lean) gives
  models over the moduli field for both simple families.
* [IntegerPencils](FiniteHilbert/IntegerPencils.lean) recovers
  the ten integral product columns from symmetric matrices.
* [IntegerLinearization](FiniteHilbert/IntegerLinearization.lean) clears
  one common denominator in the moving pencil.
* [MovingMatrices](FiniteHilbert/MovingMatrices.lean) realizes
  all rational simple pencils, including zero and infinity.
* [IntegerBlocks](FiniteHilbert/IntegerBlocks.lean) identifies
  the integral two-block representative.
* [RegularMatrices](FiniteHilbert/RegularMatrices.lean) verifies
  twelve integer pairs for the regular fixed classes.
* [SingularPadding](FiniteHilbert/SingularPadding.lean) pads
  a ternary pencil by one radical generator.
* [TernaryMatrices](FiniteHilbert/TernaryMatrices.lean) realizes
  the eight padded ternary classes over the integers.
* [QuaternaryMatrices](FiniteHilbert/QuaternaryMatrices.lean) proves
  every selected integer pair gives a surjective projection.
* [QuaternaryTables](FiniteHilbert/QuaternaryTables.lean) returns
  certified integral tables for both classes at a label.
* [PolarInteger](FiniteHilbert/PolarInteger.lean) transports
  integral representability under polarity in all sizes.
* [QuaternaryDescent](FiniteHilbert/QuaternaryDescent.lean) proves
  descent to the field of moduli throughout both diagrams.
* [QuaternaryIntegralLabels](FiniteHilbert/QuaternaryIntegralLabels.lean) characterizes
  the unique common label for each integral polar pair.
* [QuaternaryElementary](FiniteHilbert/QuaternaryElementary.lean) characterizes
  elementary subsets by infinitude, lower closure and one point.
* [MinorForms](FiniteHilbert/MinorForms.lean) reduces
  arbitrary minors to rows of distinct basis vectors.
* [MinorCovariance](FiniteHilbert/MinorCovariance.lean) proves
  minor dimensions invariant under independent input changes.
* [MinorCoordinates](FiniteHilbert/MinorCoordinates.lean) recovers
  the whole minor system from one order per index set.
* [MinorPolynomial](FiniteHilbert/MinorPolynomial.lean) computes
  the degree bound and the value at infinity of all minors.
* [MinorSamples](FiniteHilbert/MinorSamples.lean) computes
  each binary minor width from a finite sample grid.
* [RankPivot](FiniteHilbert/RankPivot.lean) computes
  the dimension loss of eliminating a pivot.
* [RankColumns](FiniteHilbert/RankColumns.lean) transports
  a pivot through scalar extension.
* [FractionFreeRank](FiniteHilbert/FractionFreeRank.lean) verifies
  division-free rank over any ring embedded in a field.
* [MinorReadout](FiniteHilbert/MinorReadout.lean) computes
  minor dimensions from exact sampled columns.
* [QuaternarySubsets](FiniteHilbert/QuaternarySubsets.lean) checks
  the row and column sets and sample points in size four.
* [GramSubmatrix](FiniteHilbert/GramSubmatrix.lean) identifies
  the submatrix entries with evaluations of the tensor.
* [GramWidths](FiniteHilbert/GramWidths.lean) measures
  both widths on integer or rational input.
* [FixedMinorRanks](FiniteHilbert/FixedMinorRanks.lean) proves
  the pair of widths for every pencil in each fixed orbit.
* [MinorLines](FiniteHilbert/MinorLines.lean) compares
  generators under projective coordinate changes.
* [MinorChoice](FiniteHilbert/MinorChoice.lean) certifies
  selection of a nonzero sampled minor.
* [BinaryMinorTests](FiniteHilbert/BinaryMinorTests.lean) transports
  quadratic rank and the cubic Hessian across base change.
* [MinorQuadratics](FiniteHilbert/MinorQuadratics.lean) distinguishes
  the two quadratic root types in arbitrary coordinates.
* [MinorCubics](FiniteHilbert/MinorCubics.lean) distinguishes
  the three cubic root types by the rank of the Hessian.
* [MinorWitness](FiniteHilbert/MinorWitness.lean) reads
  a generator from the upper left submatrix of each normal form.
* [SingularMinorTypes](FiniteHilbert/SingularMinorTypes.lean) identifies
  the quadratic and cubic lines on every singular orbit.
* [MinorRootReadout](FiniteHilbert/MinorRootReadout.lean) recovers
  the root types of the first nonzero sampled columns.
* [SingularReadout](FiniteHilbert/SingularReadout.lean) decodes
  all nine singular classes directly from two symmetric matrices.
* [QuarticSampling](FiniteHilbert/QuarticSampling.lean) reconstructs
  the five binomial coordinates by evaluation.
* [DeterminantProbe](FiniteHilbert/DeterminantProbe.lean) computes
  the top minor by expansion along one row.
* [DeterminantInput](FiniteHilbert/DeterminantInput.lean) certifies
  the entire determinant polynomial and its leading coefficient.
* [DeterminantLabel](FiniteHilbert/DeterminantLabel.lean) identifies
  the singular branch of the quartic test.
* [RegularReadout](FiniteHilbert/RegularReadout.lean) recovers
  every regular class with rational determinant label.
* [GramIndependence](FiniteHilbert/GramIndependence.lean) checks
  the dimension of the output by exact column rank.
* [QuaternaryDecoder](FiniteHilbert/QuaternaryDecoder.lean) classifies
  arbitrary rational quaternary pencils over the complex field.
* [QuaternaryRoundTrip](FiniteHilbert/QuaternaryRoundTrip.lean) reclassifies
  the two integral matrices of each rational label.
* [ClearColumns](FiniteHilbert/ClearColumns.lean) clears
  a least common denominator on any rational pencil.
* [GramRationalColumns](FiniteHilbert/GramRationalColumns.lean) certifies
  the integral columns in the supplied coordinates.
* [QuaternaryAnswer](FiniteHilbert/QuaternaryAnswer.lean) verifies
  the four multiplication tables returned on valid input.
* [MinorProfile](FiniteHilbert/MinorProfile.lean) aligns
  one-dimensional minor spaces by changing a representative.
* [TopMinorSystem](FiniteHilbert/TopMinorSystem.lean) identifies
  the top minor system with the span of the determinant.
* [TopQuarticClass](FiniteHilbert/TopQuarticClass.lean) proves
  equal nonzero top data determine the same quartic class.
* [RegularMinorCriterion](FiniteHilbert/RegularMinorCriterion.lean) proves completeness
  on all regular pencils, even at transcendental parameters.
* [SharedMinorTest](FiniteHilbert/SharedMinorTest.lean) transfers
  a numerical test via one shared generator.
* [SingularMinorCriterion](FiniteHilbert/SingularMinorCriterion.lean) proves
  completeness on the singular locus.
* [QuaternaryMinorCriterion](FiniteHilbert/QuaternaryMinorCriterion.lean) classifies
  both complex diagrams by three minor dimensions and their lines.
* [QuaternaryComparison](FiniteHilbert/QuaternaryComparison.lean) certifies
  the comparison of two matrix pairs by degeneration and covers.
* [MinorMonomials](FiniteHilbert/MinorMonomials.lean) recovers
  a homogeneous binary minor as a sum of monomials.
* [MinorFullSpace](FiniteHilbert/MinorFullSpace.lean) identifies
  the span from a common zero and monomial witnesses.
* [MinorZeroRows](FiniteHilbert/MinorZeroRows.lean) bounds
  possible nonzero minors by row support.
* [MinorDetLine](FiniteHilbert/MinorDetLine.lean) identifies
  the last system with the span of the determinant.
* [MinorAlignment](FiniteHilbert/MinorAlignment.lean) aligns
  every minor space by the same change of output coordinates.
* [MinorRegular](FiniteHilbert/MinorRegular.lean) detects
  regularity of pencils in any number of variables.
* [MinorSupport](FiniteHilbert/MinorSupport.lean) bounds
  a determinant by row and column supports.
* [MinorCover](FiniteHilbert/MinorCover.lean) proves
  vanishing in all orders exceeding a cover of the support.
* [MinorMatrices](FiniteHilbert/MinorMatrices.lean) recovers
  the selected minors from a symmetric matrix of linear forms.
* [MinorLaplace](FiniteHilbert/MinorLaplace.lean) expands
  determinants of sizes four and five along their first row.
* [FiveMinorPairs](FiniteHilbert/FiveMinorPairs.lean) realizes
  two independent symmetric pencils on five variables.
* [FiveMinorSmall](FiniteHilbert/FiveMinorSmall.lean) proves
  fullness through order three for both size-five pencils.
* [FiveMinorFour](FiniteHilbert/FiveMinorFour.lean) identifies
  the fourth system as the hyperplane vanishing at infinity.
* [FiveMinorTop](FiniteHilbert/FiveMinorTop.lean) computes
  the second determinant line in the shared coordinates.
* [FiveMinorSeparate](FiniteHilbert/FiveMinorSeparate.lean) identifies
  every minor system individually by projective changes.
* [FiveMinorConflict](FiniteHilbert/FiveMinorConflict.lean) rules
  out simultaneous inclusion in orders four and five.
* [FiveMinorClasses](FiniteHilbert/FiveMinorClasses.lean) separates
  classes with matching systems for both polarities in size five.
* [SixMinorPairs](FiniteHilbert/SixMinorPairs.lean) realizes
  two singular pencils on six variables.
* [SixMinorSmall](FiniteHilbert/SixMinorSmall.lean) proves
  fullness through order three for both singular pencils.
* [SixMinorRank](FiniteHilbert/SixMinorRank.lean) bounds
  the order of every nonzero minor by four.
* [SixMinorEqual](FiniteHilbert/SixMinorEqual.lean) identifies
  the whole sequence without changing coordinates.
* [SixMinorKernel](FiniteHilbert/SixMinorKernel.lean) detects
  a difference in common radicals.
* [SixMinorClasses](FiniteHilbert/SixMinorClasses.lean) exhibits
  different singular algebras with identical minor spaces.
* [OperatorEvaluation](FiniteHilbert/OperatorEvaluation.lean) evaluates
  scalar multiples at a linear operator.
* [OperatorRelations](FiniteHilbert/OperatorRelations.lean) sends
  a truncated relation into the image of the corresponding power.
* [OperatorReduction](FiniteHilbert/OperatorReduction.lean) identifies
  the kernel of evaluation modulo an image.
* [OperatorQuotient](FiniteHilbert/OperatorQuotient.lean) identifies
  the dimension of the truncated quotient with a nullity.
* [SmithCutoff](FiniteHilbert/SmithCutoff.lean) bounds
  every Smith coefficient by the cutoff power.
* [SmithIndex](FiniteHilbert/SmithIndex.lean) expresses
  the quotient dimension as the order of a product.
* [SmithSelection](FiniteHilbert/SmithSelection.lean) bounds
  a partial product after completing the omitted factors.
* [SmithAlternating](FiniteHilbert/SmithAlternating.lean) controls
  all alternating forms on the polynomial lattice.
* [SmithAttainment](FiniteHilbert/SmithAttainment.lean) shows
  that the index is attained by a determinant.
* [MultilinearGenerators](FiniteHilbert/MultilinearGenerators.lean) tests
  a multilinear map on any generating set.
* [MixedMinors](FiniteHilbert/MixedMinors.lean) expands
  mixed minors along the cutoff rows.
* [OperatorIndex](FiniteHilbert/OperatorIndex.lean) computes
  nullities from weighted coordinate minors.
* [PolynomialCovectors](FiniteHilbert/PolynomialCovectors.lean) extends
  a linear functional to polynomial vectors.
* [OperatorMinors](FiniteHilbert/OperatorMinors.lean) allows
  arbitrary vectors and covectors in the criterion.
* [LocalMinorTest](FiniteHilbert/LocalMinorTest.lean) reads
  common divisibility in the chart at a finite point.
* [MinorRatio](FiniteHilbert/MinorRatio.lean) expresses
  pencil minors as shifted operator minors.
* [MinorNullity](FiniteHilbert/MinorNullity.lean) recovers
  local kernel inequalities from minor space inclusion.
* [OperatorFrame](FiniteHilbert/OperatorFrame.lean) constructs
  a minor with nonzero constant term from a rank bound.
* [MinorKernelVector](FiniteHilbert/MinorKernelVector.lean) finds
  a kernel vector killed by all chosen covectors.
* [OperatorPadding](FiniteHilbert/OperatorPadding.lean) enlarges
  a minor by exactly one factor of X.
* [OperatorDescent](FiniteHilbert/OperatorDescent.lean) deduces
  one smaller order from the preceding test.
* [OperatorHalf](FiniteHilbert/OperatorHalf.lean) restricts
  the tests to the upper half in any characteristic.
* [UpperMinorIndex](FiniteHilbert/UpperMinorIndex.lean) derives
  nullity inequalities from upper spaces alone.
* [MinorSimilarity](FiniteHilbert/MinorSimilarity.lean) recovers
  similarity from the upper spaces in one chart.
* [MinorMember](FiniteHilbert/MinorMember.lean) detects
  every regular member from the top system.
* [MinorFixedOutput](FiniteHilbert/MinorFixedOutput.lean) recovers
  congruence without a prescribed regular chart.
* [RegularMinorSystems](FiniteHilbert/RegularMinorSystems.lean) characterizes
  regular pencils in every size by one common change.
* [RegularMinorClasses](FiniteHilbert/RegularMinorClasses.lean) transfers
  simultaneous recognition to the polar classes.
* [UpperMinorClasses](FiniteHilbert/UpperMinorClasses.lean) gives
  the upper-half test on classes in both polarities.
* [MinorWeight](FiniteHilbert/MinorWeight.lean) removes
  a known power from a local vanishing condition.
* [CommonMinorOrder](FiniteHilbert/CommonMinorOrder.lean) expresses
  the local test by an extended natural number.
* [MinorMinimum](FiniteHilbert/MinorMinimum.lean) recovers
  each shifted nullity from an explicit minimum.
* [ProfileSupport](FiniteHilbert/ProfileSupport.lean) uses
  the degree to test whether all roots are present.
* [ProfileRootTest](FiniteHilbert/ProfileRootTest.lean) tests
  similarity on just the first spectrum.
* [NumericalMinors](FiniteHilbert/NumericalMinors.lean) uses
  only the common local orders at the first list of roots.
* [MinorRootSet](FiniteHilbert/MinorRootSet.lean) identifies
  the at most n tested determinant roots.
* [RootOrderCriterion](FiniteHilbert/RootOrderCriterion.lean) recovers
  all minor spaces from the upper orders at those roots.
* [RootOrderClasses](FiniteHilbert/RootOrderClasses.lean) transfers
  finite root comparisons to both algebra classifications.
* [OperatorDegree](FiniteHilbert/OperatorDegree.lean) bounds
  the degree of every operator minor.
* [OperatorRowSpace](FiniteHilbert/OperatorRowSpace.lean) detects
  a monic minor on each row frame.
* [InvariantRows](FiniteHilbert/InvariantRows.lean) identifies
  the minor span on an invariant row subspace.
* [OperatorPivot](FiniteHilbert/OperatorPivot.lean) preserves
  every minor in the row reduction.
* [OperatorCofactors](FiniteHilbert/OperatorCofactors.lean) propagates
  common factors by cofactor expansion.
* [RowReduction](FiniteHilbert/RowReduction.lean) reduces
  a noninvariant frame by one row.
* [MinorRemainder](FiniteHilbert/MinorRemainder.lean) removes
  a prescribed top term with a monic minor.
* [RowSpaceCriterion](FiniteHilbert/RowSpaceCriterion.lean) characterizes
  a fixed row span over any field.
* [RowFactors](FiniteHilbert/RowFactors.lean) tests
  common factors one root at a time.
* [MinorRowLinear](FiniteHilbert/MinorRowLinear.lean) expresses
  one variable row as a polynomial-valued linear map.
* [JointAvoidance](FiniteHilbert/JointAvoidance.lean) simultaneously
  avoids finitely many subspaces.
* [OperatorRowTests](FiniteHilbert/OperatorRowTests.lean) selects
  rows detecting each attainable linear test.
* [LeadingFrame](FiniteHilbert/LeadingFrame.lean) recognizes
  independent rows from one leading coefficient.
* [FrameSpectrum](FiniteHilbert/FrameSpectrum.lean) bounds
  possible common factors on a frame.
* [JointFrame](FiniteHilbert/JointFrame.lean) attains
  all common orders on a single frame.
* [OperatorFullSpan](FiniteHilbert/OperatorFullSpan.lean) characterizes
  the whole operator minor space by its orders.
* [MinorRestriction](FiniteHilbert/MinorRestriction.lean) recovers
  a form from the regular affine chart.
* [LocalRestriction](FiniteHilbert/LocalRestriction.lean) translates
  local orders to divisibility on that chart.
* [RatioRestriction](FiniteHilbert/RatioRestriction.lean) identifies
  the restricted system with the operator span.
* [MinorCompleteSeries](FiniteHilbert/MinorCompleteSeries.lean) proves
  completeness of the linear system with its common zeros.
* [MinorOrderInclusion](FiniteHilbert/MinorOrderInclusion.lean) compares
  a single size across pencils of different sizes.
* [CommonOrderSupport](FiniteHilbert/CommonOrderSupport.lean) confines
  every common zero to the determinant support.
* [MinorInclusionTest](FiniteHilbert/MinorInclusionTest.lean) tests
  every inclusion on the roots of the containing pencil.
* [BorderedOperator](FiniteHilbert/BorderedOperator.lean) evaluates
  a column against the signed cofactor vector.
* [ReplacedRow](FiniteHilbert/ReplacedRow.lean) bounds
  a determinant after replacing one row.
* [NestedMinors](FiniteHilbert/NestedMinors.lean) compares
  three sizes on nested row sets.
* [NestedChoice](FiniteHilbert/NestedChoice.lean) realizes
  two extremal orders with nested rows.
* [ProductOrderBound](FiniteHilbert/ProductOrderBound.lean) bounds
  the order of a product from two witnesses.
* [MinorOrderConvex](FiniteHilbert/MinorOrderConvex.lean) proves
  convexity of finite common orders over infinite fields.
* [DiscreteSlopes](FiniteHilbert/DiscreteSlopes.lean) deduces
  a global minimum from its two neighbors.
* [WeightedSlopes](FiniteHilbert/WeightedSlopes.lean) produces
  a supporting integral slope at every index.
* [InverseMinimum](FiniteHilbert/InverseMinimum.lean) inverts
  the weighted minimum of a finite convex sequence.
* [ExactMinorOrder](FiniteHilbert/ExactMinorOrder.lean) constructs
  each finite common order at zero.
* [OperatorMaximum](FiniteHilbert/OperatorMaximum.lean) computes
  that order from kernels over any infinite field.
* [FiniteMinorOrder](FiniteHilbert/FiniteMinorOrder.lean) matches
  the common order with the shifted operator exponent.
* [MinorMaximum](FiniteHilbert/MinorMaximum.lean) recovers
  individual common orders from shifted ranks.
* [OrderedMinorSystems](FiniteHilbert/OrderedMinorSystems.lean) recovers
  all inclusions from the upper half.
* [OrderAtSize](FiniteHilbert/OrderAtSize.lean) checks
  a bound on one size by all shifted powers.
* [SplitOrder](FiniteHilbert/SplitOrder.lean) locates
  the effect of splitting a two-block.
* [SplitBlockLists](FiniteHilbert/SplitBlockLists.lean) constructs
  two admissible block lists of equal size.
* [SplitProfiles](FiniteHilbert/SplitProfiles.lean) isolates
  the first power at the only changed root.
* [SplitSignature](FiniteHilbert/SplitSignature.lean) localizes
  the change to a single order in a single size.
* [CyclicSignature](FiniteHilbert/CyclicSignature.lean) shows
  that cyclic records agree below the determinant.
* [MissingSizeRecords](FiniteHilbert/MissingSizeRecords.lean) gives
  a pair of records for every required index.
* [MissingSizeWitness](FiniteHilbert/MissingSizeWitness.lean) realizes
  each counterexample on two actual regular classes.
* [LinearMinorSpace](FiniteHilbert/LinearMinorSpace.lean) shows
  that the linear entries match under any output change.
* [SelectedMinorSizes](FiniteHilbert/SelectedMinorSizes.lean) proves
  sufficiency of every superset of the required indices.
* [EssentialMinorSizes](FiniteHilbert/EssentialMinorSizes.lean) characterizes
  all recognizing sets of sizes.
* [EssentialPolarSizes](FiniteHilbert/EssentialPolarSizes.lean) transfers
  necessity and sufficiency to polar classes.
* [MinimumMinorSizes](FiniteHilbert/MinimumMinorSizes.lean) proves
  uniqueness and counts the minimum sizes on both sides.
* [MinimumEndpoints](FiniteHilbert/MinimumEndpoints.lean) computes
  the stable endpoint of the nullities.
* [LongPowerRule](FiniteHilbert/LongPowerRule.lean) propagates
  the comparison beyond the local power cutoff.
* [SmallMinorRule](FiniteHilbert/SmallMinorRule.lean) recovers
  lower orders by subtracting one until zero.
* [RootMultiplicityTable](FiniteHilbert/RootMultiplicityTable.lean) sums
  top orders over the determinant support.
* [ShortOrderTable](FiniteHilbert/ShortOrderTable.lean) tests
  inclusion using at most half each local multiplicity.
* [ShortPowerTable](FiniteHilbert/ShortPowerTable.lean) tests
  inclusion by the corresponding short list of powers.
* [ShortSignatures](FiniteHilbert/ShortSignatures.lean) recovers
  the order sequence from a short list of powers.
* [MixedMinorTest](FiniteHilbert/MixedMinorTest.lean) permits
  either list independently at each root.
* [MixedMinorClasses](FiniteHilbert/MixedMinorClasses.lean) uses
  this choice on the output and polar classes.
* [LocalQueryCount](FiniteHilbert/LocalQueryCount.lean) counts
  the extra entries by local multiplicities.
* [FiniteMixedTable](FiniteHilbert/FiniteMixedTable.lean) reads
  precisely that finite set of entries.
* [SimpleMinorTest](FiniteHilbert/SimpleMinorTest.lean) reduces
  the simple-root test to the determinant line.
* [LocalBlockQueries](FiniteHilbert/LocalBlockQueries.lean) detects
  different local partitions by a truncated sum.
* [FirstLocalQuery](FiniteHilbert/FirstLocalQuery.lean) isolates
  the first order or the only low-multiplicity query.
* [SinglePowerQuery](FiniteHilbert/SinglePowerQuery.lean) isolates
  a shifted power by balancing two lengths.
* [SingleOrderQuery](FiniteHilbert/SingleOrderQuery.lean) isolates
  a higher order at the prescribed multiplicity.
* [LocalQueryWitness](FiniteHilbert/LocalQueryWitness.lean) supplies
  two partitions for either query type.
* [RemoveBlockRoot](FiniteHilbert/RemoveBlockRoot.lean) removes
  precisely one root of the given block list.
* [ReplaceBlockRoot](FiniteHilbert/ReplaceBlockRoot.lean) keeps
  the determinant multiplicities under a local replacement.
* [LocalBlockSeparation](FiniteHilbert/LocalBlockSeparation.lean) rules
  out every projective equivalence after replacement.
* [LocalBlockReadout](FiniteHilbert/LocalBlockReadout.lean) keeps
  all other entries fixed.
* [FixedDeterminantFiber](FiniteHilbert/FixedDeterminantFiber.lean) realizes
  each modified record in the determinant fiber.
* [OmittedLocalQuery](FiniteHilbert/OmittedLocalQuery.lean) constructs
  witnesses for any omitted coordinate.
* [DeterminantFiberTable](FiniteHilbert/DeterminantFiberTable.lean) identifies
  the algebra class on the prescribed determinant fiber.
* [EssentialLocalQueries](FiniteHilbert/EssentialLocalQueries.lean) changes
  exactly one numerical entry on that fiber.
* [PolarLocalQueries](FiniteHilbert/PolarLocalQueries.lean) transfers
  the deletion criterion to the polar classes.
* [RegularOnArc](FiniteHilbert/RegularOnArc.lean) keeps
  the first member regular off a finite set.
* [RegularRecordArc](FiniteHilbert/RegularRecordArc.lean) passes
  from a generic record to a closure relation.
* [PresentedRatio](FiniteHilbert/PresentedRatio.lean) reads
  the Jordan record from a presentation.
* [PencilFromForms](FiniteHilbert/PencilFromForms.lean) transports
  the first pairing to the standard space.
* [PencilFamily](FiniteHilbert/PencilFamily.lean) uses
  a polynomial pair with varying presentations.
* [SumPresentations](FiniteHilbert/SumPresentations.lean) adds
  an unchanged orthogonal summand to a presentation.
* [RatioDeformation](FiniteHilbert/RatioDeformation.lean) preserves
  a ratio deformation after taking direct sums.
* [TranslateDeformation](FiniteHilbert/TranslateDeformation.lean) translates
  the two ratios by one scalar.
* [ChainAtoms](FiniteHilbert/ChainAtoms.lean) advances
  a chain, continuing by zero at the end.
* [ChainHankel](FiniteHilbert/ChainHankel.lean) identifies
  the antidiagonal on reversed chain vectors.
* [ChainConvolution](FiniteHilbert/ChainConvolution.lean) evaluates
  convolution with an antidiagonal.
* [FirstCancellation](FiniteHilbert/FirstCancellation.lean) cancels
  the apparent poles in the mixed entries.
* [SecondCancellation](FiniteHilbert/SecondCancellation.lean) cancels
  negative powers in the short block.
* [MovingChains](FiniteHilbert/MovingChains.lean) computes
  the pairing of two moving short vectors.
* [ChainMatrices](FiniteHilbert/ChainMatrices.lean) evaluates
  all four parts of the shifted Gram matrix.
* [PolynomialGram](FiniteHilbert/PolynomialGram.lean) checks
  polynomial dependence in a single basis.
* [TransferFamily](FiniteHilbert/TransferFamily.lean) presents
  the generic pair by the original chains.
* [TransferAtZero](FiniteHilbert/TransferAtZero.lean) splits
  the zero fiber into the two new chains.
* [TransferDeformation](FiniteHilbert/TransferDeformation.lean) transfers
  one unit between blocks at any fixed root.
* [OptionalBlock](FiniteHilbert/OptionalBlock.lean) includes
  length zero in the singleton convention.
* [TransferClasses](FiniteHilbert/TransferClasses.lean) specializes
  the algebra class with arbitrary fixed summands.
* [ProfileDominance](FiniteHilbert/ProfileDominance.lean) recovers
  all root multiplicities at fixed size.
* [ProfileInterval](FiniteHilbert/ProfileInterval.lean) isolates
  an interval of strict inequalities.
* [EndpointBlocks](FiniteHilbert/EndpointBlocks.lean) locates
  both removable lengths by second differences.
* [ExtractEndpoints](FiniteHilbert/ExtractEndpoints.lean) removes
  the two endpoint lengths up to permutation.
* [TransferProfile](FiniteHilbert/TransferProfile.lean) keeps
  the increased profile below the target.
* [TransferMeasure](FiniteHilbert/TransferMeasure.lean) decreases
  the sum of squares at every strict transfer.
* [TransferPaths](FiniteHilbert/TransferPaths.lean) bounds
  the number of strict transfers in a path.
* [TransferFactorization](FiniteHilbert/TransferFactorization.lean) factors
  profile comparison over arbitrary root labels.
* [DominanceSpecialization](FiniteHilbert/DominanceSpecialization.lean) deduces
  algebra specialization from pointwise nullities.
* [StrictSpecialization](FiniteHilbert/StrictSpecialization.lean) detects
  strict specialization after forgetting coordinates.
* [FixedInputOrbit](FiniteHilbert/FixedInputOrbit.lean) proves
  transitivity of the ordered orbit closure.
* [VectorPolynomialTest](FiniteHilbert/VectorPolynomialTest.lean) keeps
  polynomial values in a fixed subspace on the closure.
* [PolynomialValueDet](FiniteHilbert/PolynomialValueDet.lean) takes
  determinants in an arbitrary complex algebra.
* [LawMinorMap](FiniteHilbert/LawMinorMap.lean) reads
  a function-valued minor polynomially on all laws.
* [FixedMinorLimit](FiniteHilbert/FixedMinorLimit.lean) forces
  minor inclusions for any number of outputs.
* [FixedRecord](FiniteHilbert/FixedRecord.lean) identifies
  an ordered orbit from the ratio record.
* [FixedDeformation](FiniteHilbert/FixedDeformation.lean) turns
  a ratio deformation into an ordered limit.
* [FixedTransfer](FiniteHilbert/FixedTransfer.lean) realizes
  every transfer path with fixed outputs.
* [FixedClosureCriterion](FiniteHilbert/FixedClosureCriterion.lean) characterizes
  ordered limits by simultaneous inclusions.
* [FixedOutputChange](FiniteHilbert/FixedOutputChange.lean) changes
  the output basis on both systems.
* [FixedRegularTarget](FiniteHilbert/FixedRegularTarget.lean) needs
  a regular member only on the target.
* [FixedMixedComparison](FiniteHilbert/FixedMixedComparison.lean) chooses
  local inequalities independently at each root.
* [FixedLimitClasses](FiniteHilbert/FixedLimitClasses.lean) passes
  from ordered limits to both algebra orders.
* [FixedStrictClasses](FiniteHilbert/FixedStrictClasses.lean) detects
  strictness by a proper upper minor inclusion.
* [FixedEssentialSizes](FiniteHilbert/FixedEssentialSizes.lean) identifies
  every indispensable minor size for comparison.
* [FixedFiberOrder](FiniteHilbert/FixedFiberOrder.lean) reads
  ordered limits from a finite table on one determinant fiber.
* [FixedRange](FiniteHilbert/FixedRange.lean) proves
  that the range only shrinks in an ordered limit.
* [FixedIntervals](FiniteHilbert/FixedIntervals.lean) confines
  the whole interval to the determinant fiber.
* [FixedLocalJump](FiniteHilbert/FixedLocalJump.lean) isolates
  a single strict coordinate of the local table.
* [FixedLocalCovers](FiniteHilbert/FixedLocalCovers.lean) exhibits
  an ordered Hasse edge for every local coordinate.
* [ProfileMove](FiniteHilbert/ProfileMove.lean) excludes
  reverse dominance for a single transfer.
* [NestedTransfers](FiniteHilbert/NestedTransfers.lean) forces
  any first transition into the same interval.
* [AdjacentTransfer](FiniteHilbert/AdjacentTransfer.lean) precludes
  any strictly intermediate profile in the two adjacent cases.
* [ExtractBlockPair](FiniteHilbert/ExtractBlockPair.lean) puts
  any chosen pair at the front, including length zero.
* [ProperSubmove](FiniteHilbert/ProperSubmove.lean) shows
  a strict gap at a missed endpoint.
* [IntermediateTransfer](FiniteHilbert/IntermediateTransfer.lean) finds
  a proper intermediate list when the cover rule fails.
* [ProfileCovers](FiniteHilbert/ProfileCovers.lean) classifies
  covers in the profile order for arbitrary labels.
* [BlockCoverRule](FiniteHilbert/BlockCoverRule.lean) tests
  a cover by replacing a pair in a common list.
* [FixedHasseRule](FiniteHilbert/FixedHasseRule.lean) characterizes
  Hasse edges of ordered regular pencils.
* [FixedSixCovers](FiniteHilbert/FixedSixCovers.lean) checks
  the two ordered covers from the size-six list (4,2).
* [RelativeSymmetric](FiniteHilbert/RelativeSymmetric.lean) factors a symmetric
  polynomial over a coefficient ring compatibly with specialization.
* [RelativeSeparation](FiniteHilbert/RelativeSeparation.lean) separates
  every ordering of a missing fibre with one polynomial.
* [RelativeRootLift](FiniteHilbert/RelativeRootLift.lean) lifts a
  joint limit of unordered tuples through the elementary symmetric map.
* [JointLawRoots](FiniteHilbert/JointLawRoots.lean) lifts
  the roots while retaining the same limiting multiplication law.
* [JointClear](FiniteHilbert/JointClear.lean) clears the common
  denominator of a polynomial evaluated on the graph of a rational map.
* [JointRatioLimit](FiniteHilbert/JointRatioLimit.lean) lifts an algebra specialization
  to the graph wherever the target denominator is nonzero.
* [RootPositions](FiniteHilbert/RootPositions.lean) chooses
  a position for each distinct root of the source pencil.
* [TrackedRoots](FiniteHilbert/TrackedRoots.lean) tracks
  the root tuple and the block record by the same projectivity.
* [LiftedPencilLimit](FiniteHilbert/LiftedPencilLimit.lean) orders the
  target roots over an actual specialization of regular pencil classes.
* [JointMonicDivision](FiniteHilbert/JointMonicDivision.lean) specializes
  divisibility by a variable monic polynomial on a joint limit.
* [JointOrderSum](FiniteHilbert/JointOrderSum.lean) adds
  vanishing orders at distinct roots that coalesce.
* [JointLawMinor](FiniteHilbert/JointLawMinor.lean) specializes
  the universal framed minor on the line $(X,-1)$.
* [JointMinorOrder](FiniteHilbert/JointMinorOrder.lean) bounds
  every common order at the target by the sum contributed by a cluster.
* [TrackedOrders](FiniteHilbert/TrackedOrders.lean) transports
  common orders under any injective relabelling of the support.
* [CollisionInequalities](FiniteHilbert/CollisionInequalities.lean) proves simultaneous
  collision inequalities for every regular pencil specialization.
* [PackBlocks](FiniteHilbert/PackBlocks.lean) packs equal labels
  into one block and proves that this fixes each row up to permutation.
* [LongestBlocks](FiniteHilbert/LongestBlocks.lean) extracts
  a longest block at each label as a common initial row.
* [RankedBlocks](FiniteHilbert/RankedBlocks.lean) sorts
  an arbitrary valid block list into nonincreasing rows at every root.
* [RankedCut](FiniteHilbert/RankedCut.lean) attains
  the nullity bound at a cut using the largest surviving block.
* [CutMinorOrder](FiniteHilbert/CutMinorOrder.lean) computes
  common minor orders by deleting the longest rows.
* [MergeRows](FiniteHilbert/MergeRows.lean) merges labels
  row by row and recovers the relabelled record in the injective case.
* [MergedLength](FiniteHilbert/MergedLength.lean) sums
  lengths over fibres and preserves componentwise inequalities.
* [RankedMerge](FiniteHilbert/RankedMerge.lean) shows
  that the rowwise sums of local partitions stay sorted.
* [MergedOrders](FiniteHilbert/MergedOrders.lean) identifies the
  cluster order sums with the lengths below a cut of the merged rows.
* [CollisionDominance](FiniteHilbert/CollisionDominance.lean) identifies
  all collision inequalities with dominance from the merged record.
* [RootQuotient](FiniteHilbert/RootQuotient.lean) projects
  one polynomial quotient onto another along a divisor.
* [RootQuotientRank](FiniteHilbert/RootQuotientRank.lean) computes
  nullity from a monic common divisor and a Bézout identity.
* [FactorPowerRank](FiniteHilbert/FactorPowerRank.lean) treats
  all powers of a monic factor with coprime complement.
* [CyclicShiftRank](FiniteHilbert/CyclicShiftRank.lean) computes
  the shifted nullities of multiplication by X.
* [RowPolynomial](FiniteHilbert/RowPolynomial.lean) constructs
  the monic product for a row over an arbitrary coefficient ring.
* [CyclicRecord](FiniteHilbert/CyclicRecord.lean) identifies
  the quotient operator with one block per distinct root.
* [RootFunctional](FiniteHilbert/RootFunctional.lean) detects
  every nonzero residue class by a monomial multiple.
* [RootPairing](FiniteHilbert/RootPairing.lean) proves nondegeneracy
  of the symmetric product pairing, including at repeated roots.
* [PowerCoordinates](FiniteHilbert/PowerCoordinates.lean) computes
  Hankel entries in a uniform power basis.
* [HankelPencil](FiniteHilbert/HankelPencil.lean) realizes
  the cyclic operator by two symmetric Hankel matrices.
* [VariableHankel](FiniteHilbert/VariableHankel.lean) gives
  global polynomial entries even when several roots coincide.
* [CarriedBlocks](FiniteHilbert/CarriedBlocks.lean) transports
  block records on abstract pairs to standard coordinates.
* [HankelRecord](FiniteHilbert/HankelRecord.lean) constructs
  a symmetric pair for a row with arbitrary collisions.
* [PolynomialRootPair](FiniteHilbert/PolynomialRootPair.lean) treats the
  simultaneous variation of two symmetric forms under a change of basis.
* [MergedFamily](FiniteHilbert/MergedFamily.lean) assembles
  the cyclic rows over a single parameter space.
* [MergedProjections](FiniteHilbert/MergedProjections.lean) puts
  the whole family on the fixed input space.
* [TupleLawLimit](FiniteHilbert/TupleLawLimit.lean) sends
  multivariate tuple limits to algebra law limits.
* [TrackedMatch](FiniteHilbert/TrackedMatch.lean) extracts
  the simultaneous fractional linear map on the support.
* [MergedImage](FiniteHilbert/MergedImage.lean) recovers
  the original algebra class on the projective orbit.
* [CollisionSpecialization](FiniteHilbert/CollisionSpecialization.lean) realizes
  an admissible rowwise merge as a specialization.
* [CollisionFactorization](FiniteHilbert/CollisionFactorization.lean) factors
  a specialization through the class of the merged record.
* [RegularCollisionOrder](FiniteHilbert/RegularCollisionOrder.lean) characterizes
  algebra degeneration by a tuple limit and common minor orders.
* [MergedOrder](FiniteHilbert/MergedOrder.lean) compares
  block lists using the source tuple alone.
* [RootContraction](FiniteHilbert/RootContraction.lean) contracts
  a tuple to any constant tuple in its projective orbit closure.
* [ExceptionalRoot](FiniteHilbert/ExceptionalRoot.lean) constructs
  the homography with a single exceptional fibre.
* [OrderedRootClosure](FiniteHilbert/OrderedRootClosure.lean) characterizes
  all ordered projective limits by three explicit configurations.
* [AllowedCollision](FiniteHilbert/AllowedCollision.lean) realizes
  every allowed assignment in the ordered projective closure.
* [AllowedLimit](FiniteHilbert/AllowedLimit.lean) extracts
  an allowed assignment from a projective limit.
* [MergeSupport](FiniteHilbert/MergeSupport.lean) proves
  independence from values off the support.
* [RegularRecordOrder](FiniteHilbert/RegularRecordOrder.lean) decides the entire
  regular algebra order by maps of labels and partition dominance.
* [PolarCollisionOrder](FiniteHilbert/PolarCollisionOrder.lean) gives
  the common minor and partition tests on both sides of polarity.
* [UpperCollision](FiniteHilbert/UpperCollision.lean) reduces
  the collision inequalities to upper-half sizes at source images.
* [CollisionSupport](FiniteHilbert/CollisionSupport.lean) recovers
  all target multiplicities and the exact support image.
* [FiniteCollisionTest](FiniteHilbert/FiniteCollisionTest.lean) decides
  regular specialization on both sides by a finite tuple and minor test.
* [TailLengths](FiniteHilbert/TailLengths.lean) preserves
  the total below each horizontal cut under arbitrary root mergers.
* [TailDominance](FiniteHilbert/TailDominance.lean) tests
  dominance by all lengths left below the cuts.
* [TailEquality](FiniteHilbert/TailEquality.lean) recovers
  every block when the cut totals agree under dominance.
* [MonotoneCuts](FiniteHilbert/MonotoneCuts.lean) proves
  monotonicity of cut totals under regular specialization.
* [InjectiveCollision](FiniteHilbert/InjectiveCollision.lean) realizes
  any injective permitted assignment by a projectivity on the support.
* [StableSupport](FiniteHilbert/StableSupport.lean) identifies
  comparable classes with equal root counts and cut totals.
* [SupportDrop](FiniteHilbert/SupportDrop.lean) bounds
  the target of a proper collision by two distinct roots.
* [AdjacentRootCount](FiniteHilbert/AdjacentRootCount.lean) excludes
  intermediate root counts at an adjacent drop.
* [PureCollisionCovers](FiniteHilbert/PureCollisionCovers.lean) proves
  the cover property at an adjacent drop with unchanged cut totals.
* [CoverTails](FiniteHilbert/CoverTails.lean) factors
  a specialization through its rowwise merger to prove necessity.
* [IsolateLabel](FiniteHilbert/IsolateLabel.lean) isolates
  any one label and merges the rest to a second root.
* [SingleRootTarget](FiniteHilbert/SingleRootTarget.lean) tests
  a one-root target by just the cut totals.
* [IntermediateCollision](FiniteHilbert/IntermediateCollision.lean) factors
  every drop from three or more roots to one through a two-root class.
* [CollisionCoverCriterion](FiniteHilbert/CollisionCoverCriterion.lean) classifies
  covers with a proper support drop by pure adjacent collisions.
* [ReplacePartition](FiniteHilbert/ReplacePartition.lean) replaces
  one local partition while fixing all other profiles.
* [LocalCoverInterval](FiniteHilbert/LocalCoverInterval.lean) excludes
  any realizable intermediate local profile in a fixed-label cover.
* [AlignedProfiles](FiniteHilbert/AlignedProfiles.lean) aligns
  supports and all local profiles under comparison at equal root count.
* [ProfileSums](FiniteHilbert/ProfileSums.lean) detects
  a strict comparison by a strict increase at some aligned root.
* [TransferSum](FiniteHilbert/TransferSum.lean) computes
  the change of any sum of local statistics under one transfer.
* [SeparatingCounts](FiniteHilbert/SeparatingCounts.lean) uses two
  increasing indicators to force containment of intervals in a poset.
* [LocalCoverSeparation](FiniteHilbert/LocalCoverSeparation.lean) forces
  a unit jump on each strict subinterval of a fixed-label cover.
* [OrderedCoverDescent](FiniteHilbert/OrderedCoverDescent.lean) proves
  that a fixed-label cover descends to a cover of algebras.
* [StableCoverCriterion](FiniteHilbert/StableCoverCriterion.lean) classifies
  covers at fixed root count by a single transfer after alignment.
* [RegularHasseRule](FiniteHilbert/RegularHasseRule.lean) gives
  the complete Hasse rule for regular endpoints in both polar orders.
* [SupportSection](FiniteHilbert/SupportSection.lean) chooses
  a projective section on the image of each permitted map.
* [NormalizedSupport](FiniteHilbert/NormalizedSupport.lean) normalizes
  every regular target onto the given source alphabet.
* [RecordWords](FiniteHilbert/RecordWords.lean) encodes
  a positive block list by a word ending in a root letter.
* [AlphabetRecords](FiniteHilbert/AlphabetRecords.lean) enumerates
  all positive records of a fixed size on any finite alphabet.
* [FiniteRegularLower](FiniteHilbert/FiniteRegularLower.lean) bounds regular lower
  sets and proves finiteness of full intervals above a regular target.
* [DistinctRootTest](FiniteHilbert/DistinctRootTest.lean) checks
  allowed assignments on distinct roots without repetitions.
* [RecordInequalities](FiniteHilbert/RecordInequalities.lean) computes
  the upper-half inequalities from the block labels and lengths alone.
* [FiniteRecordTest](FiniteHilbert/FiniteRecordTest.lean) tests
  equality by two finite comparisons of records.
* [RegularCandidates](FiniteHilbert/RegularCandidates.lean) selects
  precisely the words representing regular classes below the source.
* [RegularQuotient](FiniteHilbert/RegularQuotient.lean) identifies
  duplicate words by comparison in both directions.
* [RegularNodeEdges](FiniteHilbert/RegularNodeEdges.lean) identifies
  the full Hasse edges and counts in the finite quotient.
* [PolarRegularNodes](FiniteHilbert/PolarRegularNodes.lean) transports
  the same enumeration, counts and cover test across polarity.
* [RegularPaths](FiniteHilbert/RegularPaths.lean) generates
  all specializations to a regular target by elementary covers.
* [ChangeOrderedCover](FiniteHilbert/ChangeOrderedCover.lean) identifies
  ordered and algebra covers in a common regular chart.
* [OrderedCoverClasses](FiniteHilbert/OrderedCoverClasses.lean) proves
  the same statement for every ordered comparison with a regular target.
* [QueryAlgebraCover](FiniteHilbert/QueryAlgebraCover.lean) realizes every
  indispensable local test coordinate on a cover in both algebra orders.
* [FourSlopes](FiniteHilbert/FourSlopes.lean) tests distinctness
  in the three-point chart over any field of characteristic zero.
* [FourNormalization](FiniteHilbert/FourNormalization.lean) sends
  four points into the finite chart using at most one transposition.
* [NormalizedClass](FiniteHilbert/NormalizedClass.lean) represents
  every simple quaternary class on the diagonal line.
* [ChartQuartic](FiniteHilbert/ChartQuartic.lean) evaluates
  both quartic invariants and rules out a common zero on the line.
* [ChartReadback](FiniteHilbert/ChartReadback.lean) recovers
  the class from the parameter of the determinant.
* [CenteredParameter](FiniteHilbert/CenteredParameter.lean) clears
  the parameter equality even at infinity.
* [ChartFactors](FiniteHilbert/ChartFactors.lean) factors
  the parameter equation into three pairs of opposite roots.
* [ChartSeparation](FiniteHilbert/ChartSeparation.lean) separates
  these pairs away from the exceptional fibres.
* [ChartPairs](FiniteHilbert/ChartPairs.lean) counts
  the distinct solutions over the given characteristic-zero field.
* [ChartFiberCount](FiniteHilbert/ChartFiberCount.lean) gives
  two slopes over zero and infinity and six elsewhere.
* [DiagonalKernels](FiniteHilbert/DiagonalKernels.lean) identifies the kernel
  of each positive shifted diagonal power with a coordinate space.
* [DiagonalRecord](FiniteHilbert/DiagonalRecord.lean) reads
  the Segre record of a diagonal operator with arbitrary multiplicities.
* [DiagonalPencil](FiniteHilbert/DiagonalPencil.lean) constructs
  a symmetric pencil with the prescribed diagonal ratio.
* [DiagonalClasses](FiniteHilbert/DiagonalClasses.lean) tests orbit
  membership of the concrete diagonal product by its list of slopes.
* [DiagonalProducts](FiniteHilbert/DiagonalProducts.lean) gives
  the multiplication table on the generator and output axes.
* [DistinctDiagonal](FiniteHilbert/DistinctDiagonal.lean) excludes
  repeated slopes in every diagonal realization of a simple class.
* [DiagonalChartCount](FiniteHilbert/DiagonalChartCount.lean) counts
  actual orbit fibres on the finite-slope line.
* [RepeatedSlopes](FiniteHilbert/RepeatedSlopes.lean) identifies
  all repeated members with one fixed class.
* [AffinePencilFibers](FiniteHilbert/AffinePencilFibers.lean) classifies
  pairs on the whole affine line, including its three coincidences.
* [CompanionAxes](FiniteHilbert/CompanionAxes.lean) constructs
  an invertible radical basis change from direction scalings.
* [CompanionDirections](FiniteHilbert/CompanionDirections.lean) intertwines
  the two radical products under the direction condition.
* [CompanionOrbit](FiniteHilbert/CompanionOrbit.lean) absorbs
  nonzero multipliers into the inputs over the complex numbers.
* [CompanionChart](FiniteHilbert/CompanionChart.lean) transports
  the companion family to finite slopes, including the pole.
* [CompanionInverse](FiniteHilbert/CompanionInverse.lean) identifies
  the companion parameters giving distinct directions.
* [CompanionFibers](FiniteHilbert/CompanionFibers.lean) adds
  the missing harmonic parameter to the inverse image formula.
* [CompanionFiberCount](FiniteHilbert/CompanionFiberCount.lean) counts
  the harmonic triple, equianharmonic pair and ordinary sextet.
* [SharpPencilFibers](FiniteHilbert/SharpPencilFibers.lean) gives
  a common sharp bound of six for all orbit fibres on both lines.
* [AffinePencilLine](FiniteHilbert/AffinePencilLine.lean) proves
  polynomiality of the radical law on the entire normalized line.
* [SlopeSubfield](FiniteHilbert/SlopeSubfield.lean) shows that one
  rational normalized slope gives all the others over the same subfield.
* [SplitSpectrum](FiniteHilbert/SplitSpectrum.lean) tests
  split spectra over any subfield of the complex numbers.
* [RealSlopeEquation](FiniteHilbert/RealSlopeEquation.lean) solves
  the real root problem by a square identity and a sign change.
* [SlopeEquation](FiniteHilbert/SlopeEquation.lean) clears
  the finite parameter equation without adding denominator roots.
* [SplitPolynomial](FiniteHilbert/SplitPolynomial.lean) separates
  the requirements for a split spectrum and for a field of definition.
* [RealSplitSpectrum](FiniteHilbert/RealSplitSpectrum.lean) characterizes
  all simple classes admitting a split real representative.
* [PolynomialLawLine](FiniteHilbert/PolynomialLawLine.lean) turns any
  polynomial line with finite orbit fibres into a modality lower bound.
* [TwoPencilLines](FiniteHilbert/TwoPencilLines.lean) checks the two
  complete lines using the companion definitions and exact fibre counts.
* [ScalarConjugates](FiniteHilbert/ScalarConjugates.lean) computes
  the degree of a scalar from its finite orbit.
* [StableScalars](FiniteHilbert/StableScalars.lean) partitions
  a finite stable set into orbits of uniform degree.
* [PrimeOrbitPoint](FiniteHilbert/PrimeOrbitPoint.lean) finds a rational
  point when a prime extension degree misses the set cardinality.
* [SlopeField](FiniteHilbert/SlopeField.lean) shows
  that every normalized slope generates the least split field.
* [SlopeDegree](FiniteHilbert/SlopeDegree.lean) proves
  the degree divides six at every rational label.
* [SlopeSquares](FiniteHilbert/SlopeSquares.lean) counts
  the centred squares, including the singleton exceptional sets.
* [SquaredCubic](FiniteHilbert/SquaredCubic.lean) identifies
  the cubic roots with the centred squares.
* [SlopeRadical](FiniteHilbert/SlopeRadical.lean) extracts
  the quadratic radical and reconstructs the centred slope.
* [SplitTwoTests](FiniteHilbert/SplitTwoTests.lean) replaces
  a sextic root test by a quadratic and a cubic test.
* [QuadraticScalarDegree](FiniteHilbert/QuadraticScalarDegree.lean) detects
  an even extension degree from a nonsplit square root.
* [SlopeParity](FiniteHilbert/SlopeParity.lean) determines
  the factor two of the degree from the radical.
* [SlopeCubicDegree](FiniteHilbert/SlopeCubicDegree.lean) characterizes
  degrees one and two by the cubic root test.
* [ExactSlopeDegree](FiniteHilbert/ExactSlopeDegree.lean) computes the
  exact degree for a finite label and handles the exceptional fibres.
* [SquareReconstruction](FiniteHilbert/SquareReconstruction.lean) recovers
  one slope from two squared transforms off the exceptional labels.
* [SlopePolynomials](FiniteHilbert/SlopePolynomials.lean) defines
  the ground-field polynomials and identifies both root sets.
* [SlopeSplittingFields](FiniteHilbert/SlopeSplittingFields.lean) identifies the least
  field as the cubic and sextic splitting fields in the ordinary case.
* [SlopeGalois](FiniteHilbert/SlopeGalois.lean) proves
  the Galois property and counts the automorphisms.
* [ScalarPermutation](FiniteHilbert/ScalarPermutation.lean) gives the
  faithful action on a stable generating set and its surjectivity test.
* [SlopeSymmetricGroup](FiniteHilbert/SlopeSymmetricGroup.lean) identifies
  the degree-six group with S₃ and all smaller groups as cyclic.
* [IntegralSlopeCubic](FiniteHilbert/IntegralSlopeCubic.lean) restricts
  the monic integer slice to two possible rational-root cases.
* [IntegralSlopeLine](FiniteHilbert/IntegralSlopeLine.lean) solves
  the cubic test at every integer multiple of one sixteenth.
* [IntegralSlopeSquare](FiniteHilbert/IntegralSlopeSquare.lean) reduces
  the quadratic test to an integer square test.
* [IntegralSlopeDegree](FiniteHilbert/IntegralSlopeDegree.lean) classifies
  the degree at every integer multiple of one sixteenth.
* [OrderedSlopeMatch](FiniteHilbert/OrderedSlopeMatch.lean) descends
  a simple parameter from an unordered stable configuration.
* [SlopeFieldMatch](FiniteHilbert/SlopeFieldMatch.lean) recovers the
  full field of the points in the absence of a nontrivial ordered match.
* [FourthFixed](FiniteHilbert/FourthFixed.lean) bounds
  the exceptional fourth points of a nonidentity match of triples.
* [FourthPoint](FiniteHilbert/FourthPoint.lean) proves
  that a fixed class permits only finitely many fourth points.
* [FourthRecovery](FiniteHilbert/FourthRecovery.lean) keeps
  the full field of a stable triple outside a finite exceptional set.
* [InfiniteSlopeFields](FiniteHilbert/InfiniteSlopeFields.lean) constructs
  infinitely many isomorphism classes for each stable triple.
* [ThreeSquarePoints](FiniteHilbert/ThreeSquarePoints.lean) realizes
  any field generated by a square root using three points.
* [SlopeFieldCriterion](FiniteHilbert/SlopeFieldCriterion.lean) shows
  that every field that occurs is realized infinitely often.
* [RationalSlopeDegrees](FiniteHilbert/RationalSlopeDegrees.lean) gives
  exactly the four infinite degree strata over the prime field.
* [StableRootSet](FiniteHilbert/StableRootSet.lean) constructs
  the monic separable polynomial of any finite stable set.
* [CubicFieldCriterion](FiniteHilbert/CubicFieldCriterion.lean) characterizes
  the least fields by monic separable cubics.
* [FourthParameterLine](FiniteHilbert/FourthParameterLine.lean) constructs
  a finite-fibre parameter map from the whole base field.
* [SlopeFieldCardinality](FiniteHilbert/SlopeFieldCardinality.lean) counts the
  classes over each field and degree and identifies the outgoing cover.
* [PolarSlopeCounts](FiniteHilbert/PolarSlopeCounts.lean) transfers
  these cardinalities, forms and outgoing arrows to the polar diagram.
* [CyclicDominance](FiniteHilbert/CyclicDominance.lean) tests
  dominance from a cyclic record by totals alone.
* [CyclicRegularOrder](FiniteHilbert/CyclicRegularOrder.lean) reduces
  the entire regular lower set of a cyclic pencil to its determinant.
* [SingletonTotals](FiniteHilbert/SingletonTotals.lean) recovers
  the blocks from a simple determinant.
* [ExceptionTotals](FiniteHilbert/ExceptionTotals.lean) gives
  the two possible labelled masses after a collision.
* [SimpleRegularOrder](FiniteHilbert/SimpleRegularOrder.lean) identifies
  all regular targets below a simple spectrum.
* [CyclicPair](FiniteHilbert/CyclicPair.lean) identifies
  the regular targets from a cyclic two-root pencil.
* [SimpleRegularCover](FiniteHilbert/SimpleRegularCover.lean) identifies
  the unique regular cover below a simple source in size at least three.
* [RootPartitions](FiniteHilbert/RootPartitions.lean) reads
  all block multiplicities by a partition at each root.
* [PartitionBlocks](FiniteHilbert/PartitionBlocks.lean) builds
  the blocks of one partition on an arbitrary label.
* [ColumnPartition](FiniteHilbert/ColumnPartition.lean) excludes
  just the column partition from the one-root stratum.
* [PartitionNodes](FiniteHilbert/PartitionNodes.lean) realizes
  every pair of partitions and every admitted single partition.
* [PartitionCoordinates](FiniteHilbert/PartitionCoordinates.lean) makes
  the two chosen coordinates independent of their positions.
* [TwoRootEquality](FiniteHilbert/TwoRootEquality.lean) proves
  that exchange is the only possible ambiguity for two roots.
* [PartitionPairs](FiniteHilbert/PartitionPairs.lean) passes
  to the symmetric square when the masses agree.
* [RecoverPartitions](FiniteHilbert/RecoverPartitions.lean) recovers
  the partitions of the prescribed masses.
* [CyclicPairRange](FiniteHilbert/CyclicPairRange.lean) splits
  the regular lower set into two disjoint ranges.
* [PartitionLayerCounts](FiniteHilbert/PartitionLayerCounts.lean) counts
  the ranges using the ordinary partition number.
* [CyclicPairCount](FiniteHilbert/CyclicPairCount.lean) counts
  every regular descendant of a cyclic pair, including the source.
* [SimpleRegularCount](FiniteHilbert/SimpleRegularCount.lean) counts the regular lower set of
  a simple pencil and identifies the common part for distinct sources.
* [CountPartitionLists](FiniteHilbert/CountPartitionLists.lean) reuses
  binary-form multiplicity lists to compute partition numbers.
* [SimpleSmallCounts](FiniteHilbert/SimpleSmallCounts.lean) recovers eight regular
  classes below every smooth quaternary parameter and the first arrow.
* [DescendingPartitions](FiniteHilbert/DescendingPartitions.lean) puts
  each part into its own ranked row.
* [LocalProfileCuts](FiniteHilbert/LocalProfileCuts.lean) compares
  the profiles at any two labels by all residual lengths.
* [PartitionProfiles](FiniteHilbert/PartitionProfiles.lean) identifies
  partition dominance in the two coordinate systems.
* [PairResiduals](FiniteHilbert/PairResiduals.lean) adds
  the tails of the two root partitions.
* [OneRootLayer](FiniteHilbert/OneRootLayer.lean) orders
  the one-root layer and compares it with the two-root layer.
* [PairCollisionCover](FiniteHilbert/PairCollisionCover.lean) detects
  a cover between the layers by equality at every cut.
* [PartitionRowSum](FiniteHilbert/PartitionRowSum.lean) adds
  weakly decreasing lists using zero padding.
* [AddPartitions](FiniteHilbert/AddPartitions.lean) computes
  the tails of the sum partition.
* [PartitionCollision](FiniteHilbert/PartitionCollision.lean) gives
  the unique outgoing edge from a pair to the one-root layer.
* [PartitionOrder](FiniteHilbert/PartitionOrder.lean) defines
  the dominance covers with only a scoped order instance.
* [FixedMultiplicityCovers](FiniteHilbert/FixedMultiplicityCovers.lean) reflects covers
  in a family containing every record of the specified multiplicities.
* [OneRootArrows](FiniteHilbert/OneRootArrows.lean) identifies
  the one-root arrows with ordinary dominance covers.
* [PartitionProduct](FiniteHilbert/PartitionProduct.lean) identifies
  aligned covers with covers in the product order.
* [AlignPairPartitions](FiniteHilbert/AlignPairPartitions.lean) finds
  the two possible alignments and detects equal weights.
* [TwoRootLayer](FiniteHilbert/TwoRootLayer.lean) compares
  two-root classes in the product or its exchange quotient.
* [TwoRootArrows](FiniteHilbert/TwoRootArrows.lean) gives
  both directions of the arrow test even under exchange.
* [DirectedCovers](FiniteHilbert/DirectedCovers.lean) counts
  directed edges between actual elements of a range.
* [LayerEdgeCount](FiniteHilbert/LayerEdgeCount.lean) adds
  a layer with a single downward edge from each vertex.
* [ProductEdgeCount](FiniteHilbert/ProductEdgeCount.lean) counts
  arrows in a product of finite posets.
* [UnorderedEdgeCount](FiniteHilbert/UnorderedEdgeCount.lean) determines
  the stationary entry of every edge on unordered pairs.
* [TwoRootEdgeCount](FiniteHilbert/TwoRootEdgeCount.lean) counts
  all internal arrows of the two-root layer.
* [ColumnNeighbor](FiniteHilbert/ColumnNeighbor.lean) finds
  the unique incoming arrow at the bottom column.
* [BottomEdgeCount](FiniteHilbert/BottomEdgeCount.lean) counts
  the loss of an arrow when the least vertex is removed.
* [OneRootEdgeCount](FiniteHilbert/OneRootEdgeCount.lean) shows
  that removing the scalar partition costs one arrow.
* [CyclicPairEdges](FiniteHilbert/CyclicPairEdges.lean) counts
  all regular covers below a two-root cyclic source.
* [SimpleRegularEdges](FiniteHilbert/SimpleRegularEdges.lean) gives vertex
  and arrow totals below every simple source in size at least three.
* [PolarPartitionCounts](FiniteHilbert/PolarPartitionCounts.lean) proves
  the same formulas in the polar lower set.
* [PartitionTransfer](FiniteHilbert/PartitionTransfer.lean) reads
  the two changed part sizes from a partition cover.
* [TransferPartitionTarget](FiniteHilbert/TransferPartitionTarget.lean) constructs
  the unique result of a permitted transfer.
* [TransferByUpperPart](FiniteHilbert/TransferByUpperPart.lean) decides
  which larger parts can move and forces the lower part.
* [MarkedPartitionEdges](FiniteHilbert/MarkedPartitionEdges.lean) indexes
  arrows by the source partition and the larger part.
* [PrescribedParts](FiniteHilbert/PrescribedParts.lean) counts
  partitions containing a prescribed positive multiset.
* [ConsecutiveParts](FiniteHilbert/ConsecutiveParts.lean) counts
  marks of one size or two consecutive sizes.
* [ConsecutiveTriples](FiniteHilbert/ConsecutiveTriples.lean) counts
  three consecutive sizes, allowing zero as the last one.
* [MarkedSizeCount](FiniteHilbert/MarkedSizeCount.lean) cancels
  consecutive pairs and restores the triples.
* [PartitionEdgeSums](FiniteHilbert/PartitionEdgeSums.lean) splits
  the odd and even shifts and indexes the triples.
* [PartitionEdgeFormula](FiniteHilbert/PartitionEdgeFormula.lean) expresses
  dominance edge counts using just the partition numbers.
* [RestrictedPartitions](FiniteHilbert/RestrictedPartitions.lean) gives
  the initial values for counting partitions by least permitted size.
* [RestrictedRecurrence](FiniteHilbert/RestrictedRecurrence.lean) proves
  the recurrence by removing one copy of the least allowed size.
* [PartitionTableRow](FiniteHilbert/PartitionTableRow.lean) verifies
  the update of one array row from left to right.
* [PartitionCountTable](FiniteHilbert/PartitionCountTable.lean) builds
  the full table of partition numbers through any given size.
* [PartitionCountEdges](FiniteHilbert/PartitionCountEdges.lean) evaluates
  all required edge counts by table lookup.
* [CyclicPairCalculator](FiniteHilbert/CyclicPairCalculator.lean) computes
  both diagram counts for a cyclic pair of any positive weights.
* [SimplePencilCalculator](FiniteHilbert/SimplePencilCalculator.lean) evaluates
  the simple diagram counts, including size two.
* [RegularCountExamples](FiniteHilbert/RegularCountExamples.lean) verifies
  the numerical examples for the small regular diagrams.
* [PartitionNames](FiniteHilbert/PartitionNames.lean) lists
  exactly the decreasing partition names.
* [MovePartitionParts](FiniteHilbert/MovePartitionParts.lean) computes
  a destination by two deletions and two ordered insertions.
* [PartitionChildren](FiniteHilbert/PartitionChildren.lean) lists
  exactly the lower dominance covers of a partition.
* [RegularKeys](FiniteHilbert/RegularKeys.lean) identifies
  lexicographically normalized pairs with two-root classes.
* [OneKeyList](FiniteHilbert/OneKeyList.lean) omits
  the column by comparing list length with size.
* [PairKeyList](FiniteHilbert/PairKeyList.lean) removes
  duplicate pairs before emitting any two-root key.
* [CyclicKeyList](FiniteHilbert/CyclicKeyList.lean) matches
  the two parts of the key list with the regular lower set.
* [RegularNeighbors](FiniteHilbert/RegularNeighbors.lean) makes
  the paired outgoing list independent of root order.
* [TwoRootNeighbors](FiniteHilbert/TwoRootNeighbors.lean) passes
  from product moves to the two-root covers.
* [CyclicKeyArrows](FiniteHilbert/CyclicKeyArrows.lean) identifies
  the full outgoing lists on both layers.
* [RegularKeyModel](FiniteHilbert/RegularKeyModel.lean) descends
  the keys to actual classes when equality fibres coincide.
* [CyclicKeyModel](FiniteHilbert/CyclicKeyModel.lean) certifies
  the cyclic table and identifies its top key.
* [SimpleKeyExtension](FiniteHilbert/SimpleKeyExtension.lean) adjoins
  a new source and keeps all old labels.
* [SimpleKeyModel](FiniteHilbert/SimpleKeyModel.lean) certifies
  the simple list starting in size two.
* [RegularKeyRows](FiniteHilbert/RegularKeyRows.lean) reads
  actual covers from the flattened adjacency table.
* [RegularKeyLengths](FiniteHilbert/RegularKeyLengths.lean) counts
  vertices and edges by the lengths of the computed lists.
* [RegularKeyPaths](FiniteHilbert/RegularKeyPaths.lean) recovers
  every specialization by directed paths.
* [RegularDiagramCalculator](FiniteHilbert/RegularDiagramCalculator.lean) proves
  correctness of the diagram and agreement with the fast counts.
* [PolarKeyModel](FiniteHilbert/PolarKeyModel.lean) transfers
  all the labels, edges, paths and counts to the polar side.
* [RegularDiagramExamples](FiniteHilbert/RegularDiagramExamples.lean) checks
  the symmetric size-six example and the small printed rows.
* [RegularCommand](FiniteHilbert/RegularCommand.lean) characterizes
  exactly the accepted numeric commands.
* [RegularCommandSources](FiniteHilbert/RegularCommandSources.lean) constructs
  an actual source for every valid input.
* [RegularCommandResult](FiniteHilbert/RegularCommandResult.lean) identifies
  the list lengths with the fast counts for every input.
* [RegularCommandRows](FiniteHilbert/RegularCommandRows.lean) maps
  each arrow to its pair of nested lists.
* [RegularCommandLengths](FiniteHilbert/RegularCommandLengths.lean) checks
  that encoded lists still have no repetitions.
* [RegularCommandPaths](FiniteHilbert/RegularCommandPaths.lean) lifts
  paths in the encoded diagram.
* [RegularCommandTop](FiniteHilbert/RegularCommandTop.lean) locates
  the source in the output.
* [WrittenRegularDiagram](FiniteHilbert/WrittenRegularDiagram.lean) certifies
  the command outputs on classes, covers and paths.
* [WrittenPolarDiagram](FiniteHilbert/WrittenPolarDiagram.lean) gives
  the polar interpretation of the same printed lists.
* [QuaternaryRegularRows](FiniteHilbert/QuaternaryRegularRows.lean) interprets
  all eight encoded rows at every simple quaternary class.
* [ProductResidue](FiniteHilbert/ProductResidue.lean) preserves
  the residue under multiplication by an extra monic factor.
* [BezoutResidues](FiniteHilbert/BezoutResidues.lean) compares
  low moments via a polynomial Bézout identity.
* [WeightedProduct](FiniteHilbert/WeightedProduct.lean) twists
  the product form by any unit of the quotient.
* [ShortRepresentative](FiniteHilbert/ShortRepresentative.lean) lifts
  reduced representatives across coprime quotients.
* [PolynomialCompression](FiniteHilbert/PolynomialCompression.lean) compresses
  both members using a single input map.
* [FixedRestriction](FiniteHilbert/FixedRestriction.lean) composes
  rectangular restrictions while fixing the outputs.
* [SquareRestriction](FiniteHilbert/SquareRestriction.lean) identifies
  the equal-size restriction closure with ordered degeneration.
* [WeightedPencil](FiniteHilbert/WeightedPencil.lean) realizes
  the companion operator by a weighted symmetric pencil.
* [CyclicCoordinates](FiniteHilbert/CyclicCoordinates.lean) chooses
  the weight of any cyclic pencil in advance.
* [CyclicCompression](FiniteHilbert/CyclicCompression.lean) realizes
  a smaller cyclic pencil of coprime spectrum by exact restriction.
* [SeparateSpectra](FiniteHilbert/SeparateSpectra.lean) deduces
  coprimeness from disjoint supports.
* [RegularAway](FiniteHilbert/RegularAway.lean) tests
  spectral avoidance by regularity at finitely many slopes.
* [SeparatedCompression](FiniteHilbert/SeparatedCompression.lean) covers
  every smaller regular target whose spectrum avoids the source.
* [RegularDirection](FiniteHilbert/RegularDirection.lean) gives
  cofinite regularity along a line of systems.
* [RegularDensity](FiniteHilbert/RegularDensity.lean) reduces
  specialization-stable assertions to targets avoiding a finite set.
* [UniversalCompression](FiniteHilbert/UniversalCompression.lean) proves
  density of restrictions to every smaller size.
* [InactiveBoundary](FiniteHilbert/InactiveBoundary.lean) embeds
  every smaller diagram into a cyclic singular boundary.
* [PaddedFamily](FiniteHilbert/PaddedFamily.lean) gives
  a continuum of singular classes covering a single vertex.
* [SmallPencilIdeals](FiniteHilbert/SmallPencilIdeals.lean) proves
  finiteness of all principal ideals through size four.
* [CyclicIdealSize](FiniteHilbert/CyclicIdealSize.lean) proves
  the sharp size threshold for finite cyclic ideals.
* [AffineRestriction](FiniteHilbert/AffineRestriction.lean) specializes
  a pullback while keeping a fixed summand.
* [ResidualSpecialization](FiniteHilbert/ResidualSpecialization.lean) removes
  finitely many spectral exclusions on a residual block.
* [QuadraticSystemArc](FiniteHilbert/QuadraticSystemArc.lean) extracts
  a constant term from a family of restrictions.
* [LaurentRestriction](FiniteHilbert/LaurentRestriction.lean) handles
  an input map with a pole and zero negative coefficients.
* [ShortOrthogonality](FiniteHilbert/ShortOrthogonality.lean) annihilates
  all cross products with the residual quotient.
* [EvaluationVectors](FiniteHilbert/EvaluationVectors.lean) represents
  polynomial evaluation in both members.
* [SparePoint](FiniteHilbert/SparePoint.lean) evaluates
  the interpolation basis away from its nodes.
* [CrossVectors](FiniteHilbert/CrossVectors.lean) constructs
  all singular cross terms by interpolation.
* [CrossCombinations](FiniteHilbert/CrossCombinations.lean) assembles
  the diagonal columns and the common column.
* [SingularBlockModel](FiniteHilbert/SingularBlockModel.lean) retains
  the singular block with an exact residual model.
* [CrossBlockCompression](FiniteHilbert/CrossBlockCompression.lean) permits
  repeated blocks in the residual pencil.
* [CrossBlockLimit](FiniteHilbert/CrossBlockLimit.lean) allows
  every residual pencil without restrictions on its spectrum.
* [IndependentRelation](FiniteHilbert/IndependentRelation.lean) extracts
  one relation with independent remaining terms.
* [IndependentCoordinates](FiniteHilbert/IndependentCoordinates.lean) realizes
  arbitrary values of independent functionals.
* [KernelRows](FiniteHilbert/KernelRows.lean) separates
  vector values at distinct slopes.
* [KernelRowSelection](FiniteHilbert/KernelRowSelection.lean) extracts
  the singular rows directly from the member kernels.
* [KernelRowIsotropy](FiniteHilbert/KernelRowIsotropy.lean) shows
  the selected kernel vectors are mutually isotropic.
* [KernelRowMap](FiniteHilbert/KernelRowMap.lean) computes
  the pairing of their span with the input space.
* [KernelRowIndependence](FiniteHilbert/KernelRowIndependence.lean) shows
  the selected kernel vectors are independent.
* [NestedDimension](FiniteHilbert/NestedDimension.lean) computes
  the dimension of the complement in the common row kernel.
* [RowComplement](FiniteHilbert/RowComplement.lean) splits
  the span of the kernel vectors inside the common row kernel.
* [KernelExtension](FiniteHilbert/KernelExtension.lean) prescribes
  linear maps on lifts and on the kernel separately.
* [CrossBilinear](FiniteHilbert/CrossBilinear.lean) reduces
  a symmetric bilinear identity to three families of tests.
* [RayResolution](FiniteHilbert/RayResolution.lean) solves
  the product equations also on a repeated direction.
* [CrossMatrix](FiniteHilbert/CrossMatrix.lean) fits
  all entries of a symmetric matrix of pairs.
* [CrossRecognition](FiniteHilbert/CrossRecognition.lean) recognizes
  the block from its products on the kernel and its lifts.
* [MixedProducts](FiniteHilbert/MixedProducts.lean) uses
  the complementary forms to match the mixed entries.
* [KernelResidual](FiniteHilbert/KernelResidual.lean) computes
  what remains after subtracting the complementary pair.
* [RegularComplement](FiniteHilbert/RegularComplement.lean) splits
  the singular block when the complementary members are regular.
* [VaryComplement](FiniteHilbert/VaryComplement.lean) varies
  the residual pair with the kernel rows fixed.
* [CyclicSingularLimit](FiniteHilbert/CyclicSingularLimit.lean) places
  every singular target in the ordered closure of each cyclic pencil.
* [DeterminantChart](FiniteHilbert/DeterminantChart.lean) reads
  the multiplicity alternatives from the last minor space.
* [CyclicDeterminantLimit](FiniteHilbert/CyclicDeterminantLimit.lean) cuts
  out the ordered cyclic closure by proportionality of determinants.
* [CyclicAllCharts](FiniteHilbert/CyclicAllCharts.lean) applies
  the determinant test in any output coordinates.
* [CyclicFullOrder](FiniteHilbert/CyclicFullOrder.lean) describes
  every class below a cyclic pencil.
* [SimpleFullCover](FiniteHilbert/SimpleFullCover.lean) identifies
  the unique lower cover without a regularity assumption.
* [SimpleFullBoundary](FiniteHilbert/SimpleFullBoundary.lean) transports
  the unique first arrow by polarity.
* [CyclicMaximal](FiniteHilbert/CyclicMaximal.lean) proves
  maximality of cyclic classes with three or more roots.
* [CyclicEnvelope](FiniteHilbert/CyclicEnvelope.lean) detects
  exactly when packing gives a strict generalization.
* [SmallSupportWeights](FiniteHilbert/SmallSupportWeights.lean) isolates
  the smaller mass of a two-root determinant.
* [ThreeRootSource](FiniteHilbert/ThreeRootSource.lean) builds
  a three-root source of any smaller support in size at least three.
* [MaximalPencilClasses](FiniteHilbert/MaximalPencilClasses.lean) classifies
  the maximal algebra classes of all pencil sizes.
* [CompressionMinors](FiniteHilbert/CompressionMinors.lean) extends
  minor inclusion to rectangular restrictions.
* [CompressionObstruction](FiniteHilbert/CompressionObstruction.lean) bounds
  the number of blocks from one separated restriction.
* [ThinProfile](FiniteHilbert/ThinProfile.lean) recognizes
  one block per root by first nullities.
* [CyclicHyperplane](FiniteHilbert/CyclicHyperplane.lean) tests
  cyclicity by density of hyperplane restrictions.
* [UnpadRestriction](FiniteHilbert/UnpadRestriction.lean) recovers
  smaller targets from common-radical limits.
* [CyclicEquivalences](FiniteHilbert/CyclicEquivalences.lean) characterizes
  cyclicity by the determinant test and by the singular boundary.
* [IntrinsicCyclicity](FiniteHilbert/IntrinsicCyclicity.lean) proves
  the converse in any chart.
* [CyclicFiberTop](FiniteHilbert/CyclicFiberTop.lean) checks
  cyclicity on one nonzero determinant line.
* [ExpandedDeterminant](FiniteHilbert/ExpandedDeterminant.lean) recovers
  the full determinant multiset, including multiplicities.
* [DeterminantComparison](FiniteHilbert/DeterminantComparison.lean) compares
  a cyclic pencil with any regular target via the binary diagram.
* [CyclicDeterminantSection](FiniteHilbert/CyclicDeterminantSection.lean) constructs
  cyclic lifts for arbitrary binary forms, including pure powers.
* [DeterminantInsertion](FiniteHilbert/DeterminantInsertion.lean) exhibits
  the Galois insertion for the regular pencil order.
* [CollisionProfiles](FiniteHilbert/CollisionProfiles.lean) bounds
  each local kernel after a collision.
* [CyclicUpperSet](FiniteHilbert/CyclicUpperSet.lean) identifies
  cyclic pencils as an upper set isomorphic to the binary diagram.
* [CyclicIncoming](FiniteHilbert/CyclicIncoming.lean) identifies
  all covers entering the cyclic subset.
* [CyclicLeast](FiniteHilbert/CyclicLeast.lean) gives
  every pencil a least cyclic generalization.
* [FullDeterminantInsertion](FiniteHilbert/FullDeterminantInsertion.lean) finds
  the unique possible infinite fibre of the extended adjunction.
* [CyclicIncomingCounts](FiniteHilbert/CyclicIncomingCounts.lean) counts
  all incoming arrows at a cyclic pencil.
* [CyclicLiftLabels](FiniteHilbert/CyclicLiftLabels.lean) matches
  the incoming counts with the existing partition labels.
* [CyclicCommonArrows](FiniteHilbert/CyclicCommonArrows.lean) identifies
  the pencil sources of several targets with common binary sources.
* [CyclicCommonCounts](FiniteHilbert/CyclicCommonCounts.lean) counts
  the common upper covers and gives the sharp support bound.
* [TwistedPencilEvaluation](FiniteHilbert/TwistedPencilEvaluation.lean) computes
  the determinant after an automorphism of the ground field.
* [TwistedPencilRoots](FiniteHilbert/TwistedPencilRoots.lean) shows
  equivariance of the determinant on regular pencils.
* [TwistedCyclicLift](FiniteHilbert/TwistedCyclicLift.lean) proves
  equivariance of the cyclic section and the extended adjunction.
* [CyclicModuliFields](FiniteHilbert/CyclicModuliFields.lean) preserves
  moduli fields and closed fields for cyclic classes.
* [RegularPencilFields](FiniteHilbert/RegularPencilFields.lean) identifies the
  closed class field of any regular pencil with that of its determinant.
* [RelabelDeterminant](FiniteHilbert/RelabelDeterminant.lean) changes
  determinant roots without changing any attached Jordan partition.
* [SegreTypeSpectrum](FiniteHilbert/SegreTypeSpectrum.lean) realizes
  every available parameter count for each regular Segre type.
* [RegularParameterDrop](FiniteHilbert/RegularParameterDrop.lean) proves that
  a regular specialization retains all parameters or loses all of them.
* [UniformCodeDimension](FiniteHilbert/UniformCodeDimension.lean) reads
  dimension from a common spectrum over all countable bases.
* [CyclicCommonDimension](FiniteHilbert/CyclicCommonDimension.lean) gives
  the dimension of all simultaneous incoming families.
* [PolynomialOrbitFamilies](FiniteHilbert/PolynomialOrbitFamilies.lean) proves
  constructibility from a polynomial family of law representatives.
* [SegreLabelDomain](FiniteHilbert/SegreLabelDomain.lean) uses
  an open set of coordinates for the new root labels.
* [SegreTypeConstructible](FiniteHilbert/SegreTypeConstructible.lean) constructs
  each regular Segre type as a constructible set of classes.
* [SegreTypeSize](FiniteHilbert/SegreTypeSize.lean) gives
  singleton or continuum and the exact dimension of each type.
* [SegreRelabelTypes](FiniteHilbert/SegreRelabelTypes.lean) shows
  that relabeling preserves the entire type.
* [SegreTypePartition](FiniteHilbert/SegreTypePartition.lean) proves
  that two realized types with a common class coincide.
* [SegreTypeWords](FiniteHilbert/SegreTypeWords.lean) places
  every regular type on a finite grid of labels.
* [FiniteSegreTypes](FiniteHilbert/FiniteSegreTypes.lean) bounds
  the number of actual sets of classes after removing duplicate words.
* [SegreTypeUnions](FiniteHilbert/SegreTypeUnions.lean) proves
  constructibility of every relabeling-invariant condition.
* [SegreFamilyDimension](FiniteHilbert/SegreFamilyDimension.lean) computes
  the dimension from the largest possible support.
* [RealizePencilSupport](FiniteHilbert/RealizePencilSupport.lean) realizes
  all possible support sizes by cyclic classes.
* [RegularSupportStrata](FiniteHilbert/RegularSupportStrata.lean) computes
  the dimension at an exact number of roots.
* [RegularTopDimension](FiniteHilbert/RegularTopDimension.lean) proves
  that the maximal locus attains the full regular dimension.
* [RegularFullSupport](FiniteHilbert/RegularFullSupport.lean) forces a simple spectrum at full support and realizes
  all smaller supports of size at least two by noncyclic classes.
* [NoncyclicRegular](FiniteHilbert/NoncyclicRegular.lean) computes
  the sharp dimension outside the cyclic locus among regular classes.
* [RegularNonmaximal](FiniteHilbert/RegularNonmaximal.lean) computes
  the dimension of the nonmaximal regular locus.
* [NonmaximalPencilCount](FiniteHilbert/NonmaximalPencilCount.lean) proves
  the finite threshold for all nonmaximal pencil classes.
* [FreeKernelRows](FiniteHilbert/FreeKernelRows.lean) bounds
  the length of an independent sequence of singular kernel rows.
* [FirstRowRelation](FiniteHilbert/FirstRowRelation.lean) selects
  the first dependence at integral slopes.
* [ChangeKernelSlope](FiniteHilbert/ChangeKernelSlope.lean) changes
  the slope of a relation at an omitted node.
* [FullRowSupport](FiniteHilbert/FullRowSupport.lean) proves
  that the shortest relation uses every node.
* [MinimalKernelFrame](FiniteHilbert/MinimalKernelFrame.lean) constructs
  a frame with independence on the first nodes.
* [FrameRowRange](FiniteHilbert/FrameRowRange.lean) realizes the
  annihilator of the kernel of the frame coordinates by selected rows.
* [LiftResidualKernel](FiniteHilbert/LiftResidualKernel.lean) lifts
  residual kernel vectors at every slope.
* [SpareSlopeIndependence](FiniteHilbert/SpareSlopeIndependence.lean) shows
  that a sum in the spare kernel forces all summands to vanish.
* [ResidualIndependence](FiniteHilbert/ResidualIndependence.lean) proves
  independence of the residual kernels, including singular complements.
* [SimultaneousExtension](FiniteHilbert/SimultaneousExtension.lean) extends
  linear prescriptions on independent subspaces over any field.
* [RowOfSymmetricForm](FiniteHilbert/RowOfSymmetricForm.lean) recognizes
  rows of symmetric forms by vanishing on the radical.
* [MixedRowCorrection](FiniteHilbert/MixedRowCorrection.lean) corrects
  prescribed rows by multiples of a common functional.
* [CorrectResidualProducts](FiniteHilbert/CorrectResidualProducts.lean) matches
  the mixed products up to the spare coordinate.
* [CorrectedCrossTerm](FiniteHilbert/CorrectedCrossTerm.lean) computes
  the adjusted mixed products on the kernel.
* [ExactCrossProducts](FiniteHilbert/ExactCrossProducts.lean) separates
  all products without assuming the complement regular.
* [CrossCoordinateKernel](FiniteHilbert/CrossCoordinateKernel.lean) proves
  injectivity of the resulting coordinates.
* [CrossCoordinateEquivalence](FiniteHilbert/CrossCoordinateEquivalence.lean) upgrades
  the coordinates to a linear equivalence.
* [SplitMinimalFrame](FiniteHilbert/SplitMinimalFrame.lean) splits
  off the block by a simultaneous congruence of both forms.
* [SingularBlockSplitting](FiniteHilbert/SingularBlockSplitting.lean) splits
  off a singular block with predetermined integral slopes.
* [SingularDecomposition](FiniteHilbert/SingularDecomposition.lean) iterates
  the splitting to a regular residual pair of possibly zero size.
* [KroneckerForm](FiniteHilbert/KroneckerForm.lean) defines
  the symmetric Kronecker block, including index zero.
* [KroneckerSum](FiniteHilbert/KroneckerSum.lean) identifies
  block splitting with ordered congruence of an orthogonal sum.
* [KroneckerMember](FiniteHilbert/KroneckerMember.lean) proves
  full row rank of the rectangular part in every member.
* [KroneckerKernel](FiniteHilbert/KroneckerKernel.lean) reads
  both kernel conditions from separate tests.
* [KroneckerCorank](FiniteHilbert/KroneckerCorank.lean) computes
  the nullity of every nonzero member as one.
* [MemberTransport](FiniteHilbert/MemberTransport.lean) transports
  nullities through ordered congruence.
* [OrthogonalNullity](FiniteHilbert/OrthogonalNullity.lean) adds
  the number of singular blocks to each residual nullity.
* [SingularBlockTest](FiniteHilbert/SingularBlockTest.lean) recognizes
  singularity by a nonempty list of blocks.
* [ConstantPencilRank](FiniteHilbert/ConstantPencilRank.lean) characterizes
  constant rank by the absence of a regular summand.
* [SingleKroneckerBlock](FiniteHilbert/SingleKroneckerBlock.lean) characterizes
  a single Kronecker block by constant corank one.
* [IntrinsicKroneckerBlock](FiniteHilbert/IntrinsicKroneckerBlock.lean) extends
  this recognition to arbitrary finite-dimensional spaces.
* [KroneckerOutput](FiniteHilbert/KroneckerOutput.lean) absorbs
  every invertible change of the two outputs on a singular block.
* [ChangeDecompositionOutputs](FiniteHilbert/ChangeDecompositionOutputs.lean) moves
  a change of outputs to the residual pair alone.
* [AdjoinKroneckerBlock](FiniteHilbert/AdjoinKroneckerBlock.lean) constructs
  pairs with prescribed singular blocks and regular residual.
* [PermuteSingularBlocks](FiniteHilbert/PermuteSingularBlocks.lean) permutes
  the index list of a decomposition without changing the pair.
* [MatchDecompositions](FiniteHilbert/MatchDecompositions.lean) lifts
  equivalence of residuals through matching lists of blocks.
* [IndependentMembers](FiniteHilbert/IndependentMembers.lean) detects
  independent output forms via member nullities.
* [AdmissibleDecomposition](FiniteHilbert/AdmissibleDecomposition.lean) determines
  which decompositions have two independent outputs.
* [KroneckerClasses](FiniteHilbert/KroneckerClasses.lean) realizes
  precisely the admissible block data on algebra classes.
* [KroneckerClassMatch](FiniteHilbert/KroneckerClassMatch.lean) proves
  equality of algebra classes from matching block data.
* [FirstDependencyTest](FiniteHilbert/FirstDependencyTest.lean) recognizes
  regular pairs by independence at the integral slopes.
* [KroneckerRelations](FiniteHilbert/KroneckerRelations.lean) detects regularity
  by one relation count in size one above the number of variables.
* [TransportKroneckerRelations](FiniteHilbert/TransportKroneckerRelations.lean) transports
  each relation space across an ordered congruence.
* [OrthogonalRelations](FiniteHilbert/OrthogonalRelations.lean) splits
  the relation space as a product for any orthogonal sum.
* [KroneckerBalance](FiniteHilbert/KroneckerBalance.lean) forms
  the sum of the first rows of a tuple of kernel vectors.
* [KroneckerRelationKernel](FiniteHilbert/KroneckerRelationKernel.lean) identifies
  the relation space on one block with a kernel.
* [KroneckerNodeVectors](FiniteHilbert/KroneckerNodeVectors.lean) places
  the first coordinate vectors in the image of the row sum.
* [KroneckerBlockDefect](FiniteHilbert/KroneckerBlockDefect.lean) computes
  the relation count for each individual block.
* [SingularIndexFormula](FiniteHilbert/SingularIndexFormula.lean) reads
  each singular multiplicity by taking a second difference.
* [FiniteKroneckerTests](FiniteHilbert/FiniteKroneckerTests.lean) bounds
  the required tests by half the size rounded up.
* [KroneckerBasicRelation](FiniteHilbert/KroneckerBasicRelation.lean) exhibits
  the first nonzero relation and the span of its entries.
* [KroneckerOrthogonal](FiniteHilbert/KroneckerOrthogonal.lean) transports
  the common orthogonal complement of all tested relation entries.
* [OrthogonalSumRelations](FiniteHilbert/OrthogonalSumRelations.lean) splits
  this subspace across the summands.
* [KroneckerBlockOrthogonal](FiniteHilbert/KroneckerBlockOrthogonal.lean) identifies
  the complement on a block with its larger isotropic side.
* [RecoverFromRelations](FiniteHilbert/RecoverFromRelations.lean) carries a residual
  presentation across a summand vanishing on the tested complement.
* [RecoverRegularResidual](FiniteHilbert/RecoverRegularResidual.lean) recovers
  the regular summand from the bounded relation spaces.
* [ResidualCancellation](FiniteHilbert/ResidualCancellation.lean) cancels
  the radical of a restricted pair by comparing two linear sections.
* [UniqueRegularResidual](FiniteHilbert/UniqueRegularResidual.lean) proves congruence
  of the regular residuals independently of the chosen decompositions.
* [KroneckerClassification](FiniteHilbert/KroneckerClassification.lean) classifies
  symmetric pairs for both fixed and variable outputs.
* [KroneckerClassCriterion](FiniteHilbert/KroneckerClassCriterion.lean) classifies every algebra of
  Hilbert function (1,n,2) by singular indices and a regular residual.
* [ConjugateResidual](FiniteHilbert/ConjugateResidual.lean) proves
  invariance of singularity and independence under conjugation.
* [ConjugateKroneckerBlock](FiniteHilbert/ConjugateKroneckerBlock.lean) conjugates
  standard blocks using their integral slopes.
* [TwistedDecomposition](FiniteHilbert/TwistedDecomposition.lean) identifies
  the stabilizer of a class with that of its residual.
* [KroneckerModuliField](FiniteHilbert/KroneckerModuliField.lean) transfers
  moduli fields and parameter counts from independent residuals.
* [EquivalentPairs](FiniteHilbert/EquivalentPairs.lean) preserves
  independence through arbitrary changes of inputs and outputs.
* [ResidualChart](FiniteHilbert/ResidualChart.lean) puts
  any dependent regular pair in a scalar chart.
* [UniqueScalarResidual](FiniteHilbert/UniqueScalarResidual.lean) classifies
  dependent regular residuals by size alone.
* [DependentResidualField](FiniteHilbert/DependentResidualField.lean) proves absolute
  invariance and zero parameters for scalar and empty residuals.
* [ResidualAlgebra](FiniteHilbert/ResidualAlgebra.lean) characterizes
  when the residual defines its own algebra class.
* [KroneckerExtension](FiniteHilbert/KroneckerExtension.lean) gives
  a unique extension of every regular class by a prescribed list.
* [ExtendedFamily](FiniteHilbert/ExtendedFamily.lean) preserves
  the entire parameter spectrum of an arbitrary regular family.
* [ResidualCountBound](FiniteHilbert/ResidualCountBound.lean) bounds
  every singular class by the remaining regular size.
* [FullResidualSpectrum](FiniteHilbert/FullResidualSpectrum.lean) attains
  the whole interval by extending simple residuals.
* [SingularPencilDimension](FiniteHilbert/SingularPencilDimension.lean) computes
  the code dimension of the singular locus in each nonempty size.
* [FullNonmaximalDimension](FiniteHilbert/FullNonmaximalDimension.lean) computes
  the dimension of all nonmaximal classes, including singular ones.
* [SingularBlockCost](FiniteHilbert/SingularBlockCost.lean) bounds
  the size occupied by blocks in terms of their number and zero indices.
* [SingularEquality](FiniteHilbert/SingularEquality.lean) forces
  one zero index and a simple residual at positive equality.
* [AllPencilSpectrum](FiniteHilbert/AllPencilSpectrum.lean) computes
  the spectrum and dimension on the full pencil quotient.
* [NonsimpleDimension](FiniteHilbert/NonsimpleDimension.lean) computes
  the dimension outside the simple determinant stratum.
* [NonsimpleExtremal](FiniteHilbert/NonsimpleExtremal.lean) identifies
  the two possible types of positive extremal nonmaximal classes.
* [AffineOrthogonalSum](FiniteHilbert/AffineOrthogonalSum.lean) realizes
  orthogonal sum with a fixed symmetric pair by an affine map on laws.
* [KroneckerLawFamily](FiniteHilbert/KroneckerLawFamily.lean) adjoins
  a list of singular blocks by a polynomial family.
* [PairFamilyGraph](FiniteHilbert/PairFamilyGraph.lean) recognizes
  constructible relations from joint families of representatives.
* [QuadraticTableDomain](FiniteHilbert/QuadraticTableDomain.lean) pulls
  constructible loci back to the coefficient space of pencils.
* [ExtensionGraph](FiniteHilbert/ExtensionGraph.lean) proves
  constructibility of the extension relation and of images.
* [ExtensionDimension](FiniteHilbert/ExtensionDimension.lean) proves
  that extending a constructible regular family preserves dimension.
* [ExtendedSegreType](FiniteHilbert/ExtendedSegreType.lean) computes
  the dimension and cardinality for each extended Segre type.
* [ScalarPencilFamily](FiniteHilbert/ScalarPencilFamily.lean) counts
  the possible scalar residual classes, including residual size zero.
* [KroneckerIndexSet](FiniteHilbert/KroneckerIndexSet.lean) decomposes
  the locus for a prescribed list into disjoint constructible parts.
* [IndexLocusDimension](FiniteHilbert/IndexLocusDimension.lean) finds
  the nonempty loci, their dimensions and parameter counts.
* [IndexLocusCount](FiniteHilbert/IndexLocusCount.lean) counts
  finite loci for prescribed indices and proves the continuum case.
* [SmallSingularLists](FiniteHilbert/SmallSingularLists.lean) determines
  the possible singular lists in size three.
* [SmallRegularCounts](FiniteHilbert/SmallRegularCounts.lean) counts
  the regular classes in sizes zero through three.
* [LinearLawRank](FiniteHilbert/LinearLawRank.lean) carries
  a linear rank bound through arbitrary law closures.
* [BoundedMemberRanks](FiniteHilbert/BoundedMemberRanks.lean) transports
  simultaneous bounds on all members under rectangular restriction.
* [QuadraticNormalRank](FiniteHilbert/QuadraticNormalRank.lean) defines
  normal rank on classes and proves its monotonicity and stability.
* [PencilNormalRank](FiniteHilbert/PencilNormalRank.lean) reads
  the normal rank from the length of the singular list.
* [KroneckerActiveDimension](FiniteHilbert/KroneckerActiveDimension.lean) identifies
  the common radical with the contribution of zero indices.
* [PencilActiveBound](FiniteHilbert/PencilActiveBound.lean) bounds
  the active dimension and residual size and tests equality.
* [StableRankIdeal](FiniteHilbert/StableRankIdeal.lean) stabilizes
  the normal rank ideals with their induced orders and ambient covers.
* [StableNineDiagram](FiniteHilbert/StableNineDiagram.lean) identifies
  the stable diagram of nine vertices and ten ambient covers.
* [BilinearRankWitness](FiniteHilbert/BilinearRankWitness.lean) witnesses
  bilinear rank by dual lists with identity pairing matrix.
* [NormalRankByMinors](FiniteHilbert/NormalRankByMinors.lean) tests
  normal rank by the vanishing of the next system of minors.
* [NineRankLabels](FiniteHilbert/NineRankLabels.lean) labels
  all nine vertices by their normal ranks.
* [ThreeRankLabels](FiniteHilbert/ThreeRankLabels.lean) isolates
  the three singular ternary pencils inside the eight-class diagram.
* [StableThreeDiagram](FiniteHilbert/StableThreeDiagram.lean) proves the three-vertex
  diagram with its two ambient covers in every size at least three.
* [QuadraticClassClosure](FiniteHilbert/QuadraticClassClosure.lean) computes
  arbitrary closures using quadratic representatives alone.
* [ClosedQuadraticRanks](FiniteHilbert/ClosedQuadraticRanks.lean) proves
  closedness of the normal and active rank bounds for quadratic systems.
* [RectangularFamilyLimit](FiniteHilbert/RectangularFamilyLimit.lean) transports
  arbitrary families of limits across rectangular restrictions.
* [ClosedAdjoin](FiniteHilbert/ClosedAdjoin.lean) proves that adjoining
  inactive generators is a closed embedding for every output dimension.
* [LocallyClosedRanks](FiniteHilbert/LocallyClosedRanks.lean) proves
  local closedness for prescribed normal rank and active dimension.
* [MinimalIndexList](FiniteHilbert/MinimalIndexList.lean) uses
  indices zero and one to realize the largest possible regular residual.
* [ExactRankSpectrum](FiniteHilbert/ExactRankSpectrum.lean) computes
  the dimension, admissibility and parameter spectrum at fixed ranks.
* [RankFiniteness](FiniteHilbert/RankFiniteness.lean) decides
  finiteness and gives the continuum alternative at fixed ranks.
* [SharpRankStability](FiniteHilbert/SharpRankStability.lean) proves
  sharp stabilization and gives a homeomorphism of the rank ideals.
* [NearMinimalIndices](FiniteHilbert/NearMinimalIndices.lean) classifies
  lists with excess at most one over the minimum sum.
* [FiniteRankLists](FiniteHilbert/FiniteRankLists.lean) finds
  the two possible lists on finite joint rank strata.
* [FiniteRankCounts](FiniteHilbert/FiniteRankCounts.lean) counts
  every finite joint rank stratum, including dependent residuals.
* [RankStratumMaximizers](FiniteHilbert/RankStratumMaximizers.lean) identifies
  the indices and residual type of positive maximizers.
* [NormalRankSpectrum](FiniteHilbert/NormalRankSpectrum.lean) determines
  the exact normal rank locus and its parameter spectrum.
* [RankIdealDimension](FiniteHilbert/RankIdealDimension.lean) computes
  the dimension and cardinality alternatives for each rank ideal.
* [ExactRankCounts](FiniteHilbert/ExactRankCounts.lean) counts
  the finite normal rank strata and identifies the infinite cases.
* [QuadraticNullity](FiniteHilbert/QuadraticNullity.lean) proves
  closedness of lower bounds on an intrinsic nullity.
* [KroneckerRowMatrix](FiniteHilbert/KroneckerRowMatrix.lean) represents
  simultaneous relation spaces by a matrix linear in the pencil.
* [IndexSpecialization](FiniteHilbert/IndexSpecialization.lean) proves
  the row deficit inequalities for all specializations.
* [LocallyClosedArrows](FiniteHilbert/LocallyClosedArrows.lean) proves
  that Hasse arrows within the joint rank stratum are ambient arrows.
* [LocallyClosedIndices](FiniteHilbert/LocallyClosedIndices.lean) proves
  local closedness of index loci and the ambient cover test.
* [ResidualGrowth](FiniteHilbert/ResidualGrowth.lean) bounds
  the tests and proves even growth of the residual at constant rank.
* [ResidualSizeStrata](FiniteHilbert/ResidualSizeStrata.lean) recovers
  residual size from one defect at fixed rank and identifies the covers.
* [IndexPartitions](FiniteHilbert/IndexPartitions.lean) indexes
  singular multisets by ordinary partitions padded with zeros.
* [ResidualPartitionData](FiniteHilbert/ResidualPartitionData.lean) tests
  whether the rank, residual size and index sum are compatible.
* [ResidualPartitionLoci](FiniteHilbert/ResidualPartitionLoci.lean) decomposes
  each residual locus by partitions and identifies the active dimension.
* [UniformIndexCount](FiniteHilbert/UniformIndexCount.lean) counts
  the contribution of any subcollection of index partitions.
* [ResidualPartitionCounts](FiniteHilbert/ResidualPartitionCounts.lean) gives
  the restricted partition formula, dimension and continuum criterion.
* [RefinedPartitionCounts](FiniteHilbert/RefinedPartitionCounts.lean) refines
  the partition count by the number of active variables.
* [IndexColumn](FiniteHilbert/IndexColumn.lean) removes
  a column from a partition of prescribed length.
* [IndexPartitionRecurrence](FiniteHilbert/IndexPartitionRecurrence.lean) proves
  the recurrence for the number of bounded-length partitions.
* [IndexPartitionTable](FiniteHilbert/IndexPartitionTable.lean) evaluates
  the recurrence by a verified array update.
* [SelectedPartitionCount](FiniteHilbert/SelectedPartitionCount.lean) computes
  the length selection and tests nonemptiness by its count.
* [PencilRankReport](FiniteHilbert/PencilRankReport.lean) specifies
  the three possible answers on arbitrary constructible families.
* [ExactRankQuery](FiniteHilbert/ExactRankQuery.lean) certifies
  both modes of the normal rank query on algebra classes.
* [FeasibleIndexLength](FiniteHilbert/FeasibleIndexLength.lean) decides
  existence of a given active dimension by arithmetic alone.
* [ResidualRankQuery](FiniteHilbert/ResidualRankQuery.lean) certifies
  both residual size queries and avoids enumeration in infinite cases.
* [PencilRankRequest](FiniteHilbert/PencilRankRequest.lean) interprets
  the parsed arguments and output on the class quotient.
* [ExtensionLimits](FiniteHilbert/ExtensionLimits.lean) carries
  closures of arbitrary regular families through fixed singular blocks.
* [KernelDimensionLift](FiniteHilbert/KernelDimensionLift.lean) lifts
  vectors into subspaces satisfying a kernel dimension bound.
* [SimultaneousKernelLift](FiniteHilbert/SimultaneousKernelLift.lean) reduces
  an arbitrary set of linear tests to finitely many at the given point.
* [RecoveredSubspaceDimension](FiniteHilbert/RecoveredSubspaceDimension.lean) finds the
  codimension of the common orthogonal complement of the row entries.
* [MovingRowRelations](FiniteHilbert/MovingRowRelations.lean) moves
  relations of each length on a fixed-index locus.
* [MovingQuadraticInputs](FiniteHilbert/MovingQuadraticInputs.lean) restricts
  laws along polynomially moving input maps.
* [MovingRelationComplement](FiniteHilbert/MovingRelationComplement.lean) moves
  the common orthogonal complement of the bounded relations.
* [MovingResidualSection](FiniteHilbert/MovingResidualSection.lean) extends
  a residual section linearly from its moving basis vectors.
* [PolynomialResidualRecovery](FiniteHilbert/PolynomialResidualRecovery.lean) recovers
  the residual by polynomial restriction around any chosen pencil.
* [RepresentativeDecomposition](FiniteHilbert/RepresentativeDecomposition.lean) recovers
  the same residual orbit on every representative of an extension.
* [TopologicalCancellation](FiniteHilbert/TopologicalCancellation.lean) cancels
  singular blocks in the closure of an arbitrary family.
* [ExtensionHomeomorphism](FiniteHilbert/ExtensionHomeomorphism.lean) identifies
  the subspace topology on every extended regular family.
* [ExtensionOrder](FiniteHilbert/ExtensionOrder.lean) identifies
  the order on every extended regular family.
* [ScalarOutputLimit](FiniteHilbert/ScalarOutputLimit.lean) retains
  a single nonsingular member by a rank-one output map.
* [DependentResidualBottom](FiniteHilbert/DependentResidualBottom.lean) puts
  the dependent residual below the full index locus.
* [LocallyClosedExtensions](FiniteHilbert/LocallyClosedExtensions.lean) proves
  local closedness of the locus of independent extensions.
* [ExtensionHasse](FiniteHilbert/ExtensionHasse.lean) cancels
  fixed singular blocks in ambient Hasse arrows.
* [MergedGeometricMultiplicity](FiniteHilbert/MergedGeometricMultiplicity.lean) preserves
  the largest geometric multiplicity under rowwise merging.
* [GreatestOneRoot](FiniteHilbert/GreatestOneRoot.lean) finds
  the greatest one-root specialization of an arbitrary regular class.
* [LeastRegularClass](FiniteHilbert/LeastRegularClass.lean) identifies
  the regular locus as the principal upper set of the near-column class.
* [DependentResidualArrow](FiniteHilbert/DependentResidualArrow.lean) identifies
  the unique same-index arrow into a dependent residual.
* [IndexOrderType](FiniteHilbert/IndexOrderType.lean) identifies
  each index order with a regular order with an optional bottom.
* [SmallRegularDiagrams](FiniteHilbert/SmallRegularDiagrams.lean) isolates
  the regular diagrams on two and three generators.
* [RegularCoverNumbers](FiniteHilbert/RegularCoverNumbers.lean) counts
  covers of regular classes in sizes at most three.
* [AdjoinedBottomEdges](FiniteHilbert/AdjoinedBottomEdges.lean) counts
  the extra cover when a finite order has a least element.
* [IndexCoverCounts](FiniteHilbert/IndexCoverCounts.lean) counts
  all ambient arrows with both endpoints in a finite fixed-index locus.
* [BalancedIndexTests](FiniteHilbert/BalancedIndexTests.lean) recognizes
  balanced indices from two defects.
* [BalancedIndexRigidity](FiniteHilbert/BalancedIndexRigidity.lean) recovers
  the list and a residual of size at most one from two bounds.
* [RestrictedRowEquations](FiniteHilbert/RestrictedRowEquations.lean) identifies
  the equations for row relations on a restricted subspace.
* [OrthogonalDefectBound](FiniteHilbert/OrthogonalDefectBound.lean) bounds
  the dimension of relations supported on an orthogonal subspace.
* [SharpOrthogonalDefect](FiniteHilbert/SharpOrthogonalDefect.lean) locates
  every row entry when the balanced bound is sharp.
* [RecoveredRadical](FiniteHilbert/RecoveredRadical.lean) bounds
  the dimension of the radical of the recovered restriction.
* [RigidRecoveredSpace](FiniteHilbert/RigidRecoveredSpace.lean) recovers
  the same indices and subspace on a family with fixed restriction.
* [BalancedCongruence](FiniteHilbert/BalancedCongruence.lean) deduces
  input congruence for pairs agreeing on that subspace.
* [GenericLawNullity](FiniteHilbert/GenericLawNullity.lean) bounds
  nullity generically along a polynomial curve.
* [GenericRowDefects](FiniteHilbert/GenericRowDefects.lean) controls
  all bounded row defects simultaneously along a curve.
* [BalancedAffineLimits](FiniteHilbert/BalancedAffineLimits.lean) places
  an affine space of completions in the ordered closure.
* [BalancedRestrictionLimit](FiniteHilbert/BalancedRestrictionLimit.lean) transports
  the criterion along any embedding.
* [LimitOfCompletions](FiniteHilbert/LimitOfCompletions.lean) lifts
  an ordered limit through a fixed restriction map.
* [BalancedResidualCut](FiniteHilbert/BalancedResidualCut.lean) proves
  the balanced criterion for a limit of residual pullbacks.
* [OrthogonalSumLimit](FiniteHilbert/OrthogonalSumLimit.lean) preserves
  ordered limits under orthogonal sum.
* [CommonListLimit](FiniteHilbert/CommonListLimit.lean) lifts
  an ordered limit through a common list of blocks.
* [InverseImageCodimension](FiniteHilbert/InverseImageCodimension.lean) computes
  codimension under a surjective map and bounds it in general.
* [LiftResidualPlane](FiniteHilbert/LiftResidualPlane.lean) lifts
  a plane in a residual to a restriction of the full pair.
* [ResidualTransfer](FiniteHilbert/ResidualTransfer.lean) compares
  two classes by a cut of the target residual.
* [BalancedSublist](FiniteHilbert/BalancedSublist.lean) balances
  a sublist while keeping the residual.
* [ComplexIsotropicLine](FiniteHilbert/ComplexIsotropicLine.lean) finds
  an isotropic line on a complex space of dimension at least two.
* [IsotropicEigenvector](FiniteHilbert/IsotropicEigenvector.lean) finds
  an isotropic vector in a repeated eigenspace.
* [MultipleRootDirection](FiniteHilbert/MultipleRootDirection.lean) locates
  an isotropic direction at a multiple determinant root.
* [RegularHyperplaneSlice](FiniteHilbert/RegularHyperplaneSlice.lean) splits
  off the radical on the orthogonal hyperplane.
* [RadicalFactor](FiniteHilbert/RadicalFactor.lean) factors
  the restricted pair through a complement.
* [EigenlineReduction](FiniteHilbert/EigenlineReduction.lean) reduces
  a pencil along an isotropic eigenline.
* [ResidualChoice](FiniteHilbert/ResidualChoice.lean) chooses
  a residual representative and proves uniqueness in size zero or one.
* [RepeatedRootTransfer](FiniteHilbert/RepeatedRootTransfer.lean) trades
  a repeated root for the increment of a single index.
* [NonsimpleIndexRelation](FiniteHilbert/NonsimpleIndexRelation.lean) specializes
  a unique small residual to every nonsimple extension.
* [OrthogonalDimensionBound](FiniteHilbert/OrthogonalDimensionBound.lean) bounds
  an orthogonal subspace enlarged by the radical.
* [KernelInsideRestriction](FiniteHilbert/KernelInsideRestriction.lean) places
  a nonzero radical vector inside a prescribed subspace.
* [EigenvectorsInFlag](FiniteHilbert/EigenvectorsInFlag.lean) bounds
  distinct roots by independent eigenvectors in one subspace.
* [RankSizeFlag](FiniteHilbert/RankSizeFlag.lean) finds
  an orthogonal flag in a restriction of normal-rank size.
* [RankSizeSupport](FiniteHilbert/RankSizeSupport.lean) bounds
  the determinant support of each regular compression.
* [TupleCoincidences](FiniteHilbert/TupleCoincidences.lean) specializes
  coincidence patterns of unordered tuples.
* [LawRatioLimits](FiniteHilbert/LawRatioLimits.lean) tests
  ratios on a family of laws where the denominator is nonzero.
* [ClosedDeterminantSupport](FiniteHilbert/ClosedDeterminantSupport.lean) passes
  determinant support bounds to arbitrary limits.
* [CompressionSupportIdeal](FiniteHilbert/CompressionSupportIdeal.lean) proves
  that all regular compression bounds define closed lower sets.
* [LimitCompressionBound](FiniteHilbert/LimitCompressionBound.lean) obstructs
  specialization by a single regular compression.
* [RegularBlockHyperplane](FiniteHilbert/RegularBlockHyperplane.lean) exhibits
  a regular hyperplane of each singular block with prescribed roots.
* [TranslateBlockRoots](FiniteHilbert/TranslateBlockRoots.lean) moves
  the roots of a block independently of the other summands.
* [DisjointBlockRoots](FiniteHilbert/DisjointBlockRoots.lean) keeps
  the union of two sets of roots and chooses disjoint nodes.
* [ExtendBlockCompression](FiniteHilbert/ExtendBlockCompression.lean) extends
  a compression through a singular block.
* [WitnessCompression](FiniteHilbert/WitnessCompression.lean) realizes
  the residual roots and one extra root per unit of index sum.
* [SimpleResidualObstruction](FiniteHilbert/SimpleResidualObstruction.lean) excludes
  residual growth with a simple target spectrum.
* [OneIndexCriterion](FiniteHilbert/OneIndexCriterion.lean) decides
  when a single singular index can be raised upstairs.
* [FactoredRestrictionRank](FiniteHilbert/FactoredRestrictionRank.lean) bounds
  the kernel of a factored restriction by its codimension.
* [FullResidualFactor](FiniteHilbert/FullResidualFactor.lean) proves that
  a regular restriction of maximal size retains the entire residual.
* [AdditionalEigenvectors](FiniteHilbert/AdditionalEigenvectors.lean) locates
  eigenvectors at additional roots in the kernel.
* [ResidualRootInclusion](FiniteHilbert/ResidualRootInclusion.lean) bounds
  the number of extra roots and preserves the original support.
* [PullbackResidualFactor](FiniteHilbert/PullbackResidualFactor.lean) factors
  a restriction on the inverse image of the recovered space.
* [ResidualRootCount](FiniteHilbert/ResidualRootCount.lean) makes
  the residual support count independent of the regular chart.
* [SharpRestrictionBound](FiniteHilbert/SharpRestrictionBound.lean) bounds
  the determinant support of every restriction over one orbit.
* [AttainedRestrictionBound](FiniteHilbert/AttainedRestrictionBound.lean) attains
  the sharp bound with one explicit restriction.
* [PresentedResidualChart](FiniteHilbert/PresentedResidualChart.lean) normalizes
  the residual without changing the class.
* [MaximumRestrictionRoots](FiniteHilbert/MaximumRestrictionRoots.lean) computes
  the maximum number of roots from the singular indices and residual.
* [ClosedRootBounds](FiniteHilbert/ClosedRootBounds.lean) proves
  closedness of lexicographic bounds on normal rank and root count.
* [RootLossObstruction](FiniteHilbert/RootLossObstruction.lean) bounds
  the loss of distinct residual roots at fixed normal rank.
* [GreatestRegularSpectrum](FiniteHilbert/GreatestRegularSpectrum.lean)
  identifies a greatest regular class by its simple spectrum.
* [OneIndexAllResiduals](FiniteHilbert/OneIndexAllResiduals.lean)
  tests one index increase for an arbitrary residual.
* [RaiseDependentResidual](FiniteHilbert/RaiseDependentResidual.lean)
  places the dependent class below the unique raised class.
* [JointRankLabels](FiniteHilbert/JointRankLabels.lean)
  locates each label in the union of the two index loci.
* [JointRankComparison](FiniteHilbert/JointRankComparison.lean)
  compares marked classes by their labels.
* [JointRankRealization](FiniteHilbert/JointRankRealization.lean)
  proves uniqueness of every realized label.
* [JointRankIsomorphism](FiniteHilbert/JointRankIsomorphism.lean)
  transports the comparison table to the algebra quotient.
* [JointRankPrefix](FiniteHilbert/JointRankPrefix.lean)
  recovers both possible lists at feasible joint ranks.
* [FourRankDiagram](FiniteHilbert/FourRankDiagram.lean)
  identifies the four classes at residual bound two.
* [SevenRankDiagram](FiniteHilbert/SevenRankDiagram.lean)
  identifies the seven classes at residual bound three.
* [EqualRankOrder](FiniteHilbert/EqualRankOrder.lean)
  identifies the equal-rank order by padding a regular pencil.
* [UniqueRankStratum](FiniteHilbert/UniqueRankStratum.lean)
  excludes internal covers at residual bound zero or one.
* [JointRankCoverCounts](FiniteHilbert/JointRankCoverCounts.lean)
  counts the ambient covers at fixed joint ranks.
* [ExactRankLists](FiniteHilbert/ExactRankLists.lean)
  lists the two possibilities at ranks two and three with free active dimension.
* [ExactRankLabelTest](FiniteHilbert/ExactRankLabelTest.lean)
  removes precisely the dependent label at exact small rank.
* [ExactTwoDiagram](FiniteHilbert/ExactTwoDiagram.lean)
  realizes the three exact rank two vertices.
* [ExactThreeDiagram](FiniteHilbert/ExactThreeDiagram.lean)
  realizes the six exact rank three vertices.
* [ExactRankCoverCounts](FiniteHilbert/ExactRankCoverCounts.lean)
  counts all covers in the finite exact-rank levels.
* [TransportListing](FiniteHilbert/TransportListing.lean)
  transports an executable listing across an order isomorphism.
* [PencilRankTables](FiniteHilbert/PencilRankTables.lean)
  checks the sizes of the seven tables.
* [BasicRankListings](FiniteHilbert/BasicRankListings.lean)
  lists the regular binary and ternary orders.
* [JointRankListing](FiniteHilbert/JointRankListing.lean)
  selects the correct table for both ranks.
* [ExactRankListing](FiniteHilbert/ExactRankListing.lean)
  selects the correct table for exact normal rank.
* [RankTableCorrectness](FiniteHilbert/RankTableCorrectness.lean)
  certifies counts, ambient edges and paths on a class space.
* [RankTableAvailability](FiniteHilbert/RankTableAvailability.lean)
  tests finiteness using the count report.
* [RankDiagramQuery](FiniteHilbert/RankDiagramQuery.lean)
  certifies the returned normal-rank table on the actual classes.
* [NamedRankTable](FiniteHilbert/NamedRankTable.lean)
  keeps a specified interpretation of the keys throughout the proof.
* [RankKeyMeaning](FiniteHilbert/RankKeyMeaning.lean)
  matches printed names to the two-list classification.
* [RankNamedBases](FiniteHilbert/RankNamedBases.lean)
  proves the meaning of each padded regular key.
* [MarkedRankListings](FiniteHilbert/MarkedRankListings.lean)
  identifies the keys at all finite joint ranks.
* [NamedRankQuery](FiniteHilbert/NamedRankQuery.lean)
  certifies the names and order together for every normal-rank result.
* [WrittenRankDiagram](FiniteHilbert/WrittenRankDiagram.lean)
  recovers the labelled table from the strings sent to the printer.
* [RankOrderByCard](FiniteHilbert/RankOrderByCard.lean)
  classifies all finite rank orders up to isomorphism by cardinality.
* On terminal loci, [rational charts](FiniteHilbert/RationalChart.lean)
  and [simultaneous nonvanishing](FiniteHilbert/GridAvoidance.lean) yield
  [the exact number of ground-field models](FiniteHilbert/OpenFieldModels.lean)
  counted up to complex isomorphism. See [TerminalOpenCounts](FiniteHilbert/TerminalOpenCounts.lean)
  for the statements about integral models, conjugacy and parameter counts
  on each nonempty open.

### Fields of definition for individual classes

The two fixedness conditions have different quantifiers. A fixed
**orbit** over $k$ means the field of moduli is contained in $k$.
A **single presentation** fixed by all automorphisms over $k$
is equivalent to the existence of a $k$-form. The latter criterion
works over nonclosed subfields too.

~~~lean
#check FiniteHilbert.Presentation.form_iff_stable
#check FiniteHilbert.Presentation.form_iff_word_chart
#check FiniteHilbert.Presentation.Normalized.ideal_field
#check FiniteHilbert.Presentation.idealField_le
#check FiniteHilbert.Presentation.local_ranks
#check FiniteHilbert.Presentation.modality_by_ideals
#check FiniteHilbert.Presentation.modality_by_open_ideals
#check FiniteHilbert.Presentation.local_coordinates
#check FiniteHilbert.Presentation.maximal_rank
#check FiniteHilbert.Presentation.minimum_count
#check FiniteHilbert.Presentation.many_at_rank
#check FiniteHilbert.Presentation.stable_grid
#check FiniteHilbert.Presentation.stable_count
#check FiniteHilbert.Presentation.form_in_chart
#check FiniteHilbert.Presentation.unique_ideal_iff
#check FiniteHilbert.Terminal.Paired.opposite_field
#check FiniteHilbert.Terminal.Paired.opposite_rank
#check FiniteHilbert.Presentation.form_iff_fixed_relations
#check FiniteHilbert.Parameters.form_iff_radical_table
#check FiniteHilbert.Descent.integral_iff_rational
#check FiniteHilbert.Descent.integral_iff_sparse
#check FiniteHilbert.Terminal.Paired.dual_form_iff
#check FiniteHilbert.Terminal.Paired.formsOrderIso
#check FiniteHilbert.Terminal.Paired.dual_integral_iff
#check FiniteHilbert.BinaryForms.integral_reports
~~~

* [Generators](FiniteHilbert/SelectGenerators.lean) can be taken
  from the radical parts of the given basis. The [kernel](FiniteHilbert/FormToIdeal.lean)
  is fixed simultaneously. Conversely [a word chart](FiniteHilbert/IdealToForm.lean)
  supplies a basis with multiplication coordinates in $k$.
  [Subtracting the remainders](FiniteHilbert/FixedRelations.lean)
  gives a basis of fixed relations.
* [Changing the word basis](FiniteHilbert/PresentationField.lean)
  preserves the coordinate field, as does [annihilator duality](FiniteHilbert/DualIdealField.lean).
  In each [nonempty chart](FiniteHilbert/DenseChart.lean)
  the [spectrum of an ideal](FiniteHilbert/IdealSpectrum.lean) runs
  from the class count to that count plus the presentation orbit
  dimension, truncated by the ambient transcendence degree.
  It persists on [every open](FiniteHilbert/LocalCoordinates.lean)
  meeting the orbit. In positive orbit dimension the
  [minimum](FiniteHilbert/MinimalPresentations.lean) occurs $|k|$ times
  and [each higher attainable rank](FiniteHilbert/ExtraParameters.lean)
  occurs continuum many times.
* [Descent with prescribed words](FiniteHilbert/WordDescent.lean)
  follows by [varying generators](FiniteHilbert/GeneratorGrid.lean)
  over $k$. This gives [exact counts of invariant ideals](FiniteHilbert/IdealCardinality.lean)
  under fewer than $|k|$ open conditions. In
  [dimension zero](FiniteHilbert/UniqueIdeal.lean) the unique ideal is zero.
* [Radical coefficients](FiniteHilbert/RadicalCoordinates.lean)
  over $\mathbb Q$ yield a [computable integer table](FiniteHilbert/ClearRadical.lean).
  The [equivalence](FiniteHilbert/RationalForm.lean) with integral
  descent holds on infinite loci too.
* [Conjugation of ideals](FiniteHilbert/ConjugateIdeal.lean)
  is compatible with [radical laws](FiniteHilbert/ConjugatePresentation.lean).
  It [preserves the pairing](FiniteHilbert/TerminalConjugation.lean)
  in all degrees. This gives [another proof](FiniteHilbert/TerminalArithmetic.lean)
  of equality of modalities and the [same fields of definition](FiniteHilbert/TerminalDescent.lean).
  [Integer tables](FiniteHilbert/TerminalOrders.lean) exist simultaneously.
* For either binary diagram the [monic chart over a subfield](FiniteHilbert/BinaryFormCriterion.lean)
  reaches exactly the classes defined over it. In particular the
  [two reports](FiniteHilbert/BinaryIntegralCriterion.lean) exhaust the
  complex classes with integral forms. This says nothing about
  uniqueness of an order within one complex class.

### The diagram of binary forms in arbitrary degree

For the two binary diagrams in the [geometry paper](../paper/geometry.pdf),
use [`BinaryForms.relationDiagram` and
`BinaryForms.outputDiagram`](FiniteHilbert/BinaryDiagramAll.lean).
The first Hilbert function has a single relation in degree $d$,
the second a one-dimensional output in the same degree. In both,
the degrees below $d$ are full. Both maps take $d$ affine factors,
with repetitions. Their fields `same`, `order`, `arrow`, `maximal`,
`dim` and `chains` are the isomorphism, comparison, cover,
maximality, presentation dimension and flag-size theorems.
The maps are surjective. Every test takes place in `Classes H`.

~~~lean
open HilbertModality FiniteHilbert.BinaryForms

#check relationDiagram
#check outputDiagram
#check FiniteHilbert.BinaryForms.Diagram.arrow_two
#check FiniteHilbert.BinaryForms.Diagram.child_count
#check both_modalities

example : ModalityExactly [1,2,3,4,5,5] 2 ∧ ModalityExactly [1,2,3,4,5,1] 2 :=
  both_modalities (d := 5) (by decide)
~~~

* [Monic representatives](FiniteHilbert/BinaryClass.lean) use
  [products of linear forms](FiniteHilbert/ProductForms.lean) and
  [univariate splitting](FiniteHilbert/BinaryFactors.lean).
  [Viète's formulas](FiniteHilbert/BinaryVieta.lean) recover unordered
  factors, giving [projective equivalence](FiniteHilbert/BinaryIsomorphism.lean).
* [Lifting the ordering](FiniteHilbert/OrderedRoots.lean) works over
  any field. A [kernel test](FiniteHilbert/RootKernels.lean) and
  [persistence of equalities](FiniteHilbert/RootIncidence.lean)
  obstruct all other specializations. [Normalized slices](FiniteHilbert/TerminalSlice.lean)
  and [polynomial families](FiniteHilbert/TerminalFamilies.lean)
  connect these tests to the original quotient charts. Two explicit
  contractions give [the pure power](FiniteHilbert/BinaryContraction.lean)
  and [the exceptional block](FiniteHilbert/BinarySplit.lean).
* [Order](FiniteHilbert/BinaryOrder.lean), [covers](FiniteHilbert/BinaryHasse.lean),
  [grading](FiniteHilbert/BinaryGrading.lean) and
  [outgoing valencies](FiniteHilbert/BinaryChildren.lean) now depend
  on the projective orbit and block sizes alone.
  [Stratum counts](FiniteHilbert/BinaryStrata.lean) and
  [cardinalities](FiniteHilbert/BinaryCard.lean) apply to both functions.
  [Degrees two and three](FiniteHilbert/BinarySmall.lean) agree with F2 and F5.
* For any full last layer, [graphs](FiniteHilbert/TerminalGraph.lean)
  give [affine coordinates](FiniteHilbert/TerminalGraphDimension.lean)
  and [dimension $qr$](FiniteHilbert/TerminalSize.lean).
  [Generator selection](FiniteHilbert/SingleOutput.lean) and
  [the scalar tables](FiniteHilbert/SingleOutputBounds.lean) bound
  the orbit dimensions. The [grading forces equality](FiniteHilbert/TightGrading.lean).
  [Finitely many smaller classes](FiniteHilbert/FiniteLowerLevels.lean)
  give the [modality calculation](FiniteHilbert/BinaryModality.lean).
  `Checks/Duality.lean` checks that the calculation uses the general
  diagram argument independently of the companion's modality-one list
  and the separate quartic proofs.

### Compare split factors and list all projective matches

Give the $u_i$ in $\prod(X+u_iY)$ as integers or rational numbers.
The second diagram uses the annihilator of the same line.
A single list reports its projective symmetries on the support.
With `--to` the output compares the two classes, in the order given.
Identifications are the reordered target lists realized as images of
the source list. Repeated factors are recorded with their multiplicity.

~~~sh
lake env lean --run Checks/Hasse.lean --binary 0 0 1 2
lake env lean --run Checks/Hasse.lean --binary 1 2 3 4 --to 1/2 1 1/3 1/4
lake env lean --run Checks/Hasse.lean --binary-json 1 2 3 4 --to 0 0 1 1
~~~

The first input has two symmetries and covers $B_1$ and $B_2$.
The second comparison returns four identifications. The third pair
is incomparable. The vertex names `P` and `B1`, `B2`, … identify
individual classes. `top` describes the whole stratum of forms with
at least three distinct factors. The `same` field tests equality.
`forward` means the target is below or equal to the source and `arrow`
means the source covers the target. `backward` and `reverseArrow`
test the opposite direction. The class count and valencies are taken
over $\mathbb C$, including all classes without split rational input.

For `--binary-jsonl` supply one list such as `[0,0,1,"2/3"]` or a
pair such as `[[1,2,3,4],[0,0,1,1]]` per line. The degree must be
at least two. The text parser and JSON encoding are outside the
formal proofs.

~~~lean
#check FiniteHilbert.BinaryForms.Diagram.answer_correct
#check FiniteHilbert.BinaryForms.Diagram.local_counts
#check FiniteHilbert.BinaryForms.Diagram.local_targets
#check FiniteHilbert.BinaryForms.alignment_mem
#check FiniteHilbert.BinaryForms.alignment_count
~~~

* [Incoming arrows](FiniteHilbert/BinaryIncoming.lean) at $B_k$
  number zero, one or continuum as $d-k=1,2$ or $\ge 3$.
  [All valencies](FiniteHilbert/BinaryValencies.lean) include the
  pure power and the maximal classes. The [two short chains](FiniteHilbert/BinaryShort.lean)
  follow from the same proof without a classification lookup.
* [Descent](FiniteHilbert/RootMatchTest.lean) and
  [fractional linear changes](FiniteHilbert/RootMobius.lean)
  work over any coefficient field embedded in $\mathbb C$.
  [Normalized coordinates](FiniteHilbert/RootCoordinates.lean)
  handle infinity. Choose one source triple, then test at most
  [$s(s-1)(s-2)$ target triples](FiniteHilbert/RootHits.lean)
  for $s$ distinct target points. [Successful triples](FiniteHilbert/RootCorrespondence.lean)
  correspond bijectively to identifications.
* [Reconstruction](FiniteHilbert/RootReconstruction.lean)
  gives all [matched tuples](FiniteHilbert/RootSolutions.lean).
  [The report](FiniteHilbert/BinaryAnswer.lean) compares two rational
  lists and [the local diagram](FiniteHilbert/BinaryLocal.lean)
  lists the immediate targets and both valencies of the input vertex.
  [Independent rank tests](../checks/check_binary.py) compare the
  result against exact linear equations through degree 64.

### Marking one binary factor

In either terminal diagram choose $a=u_i$. Moving that point to
infinity gives $G_a(z)=\prod_j(1+(u_j-a)z)$ of degree $d-m_a$.
Use [affine normalization](FiniteHilbert/MarkedVector.lean)
to assign it a vector of $d+1$ coefficients. One vector equality
is equivalent to a projectivity of the unordered lists respecting
the two marks. For a fixed source point it suffices to test target
points of the same multiplicity. The two marks can represent chosen
copies of repeated factors.

~~~lean
#check FiniteHilbert.BinaryForms.Marked.same_vector
#check FiniteHilbert.BinaryForms.Marked.compare
#check FiniteHilbert.BinaryForms.Marked.intersection
#check FiniteHilbert.BinaryForms.Marked.realizes
#check FiniteHilbert.BinaryForms.Marked.distinguished
#check FiniteHilbert.BinaryForms.Marked.moduli
#check FiniteHilbert.BinaryForms.Marked.output_parameters
#check FiniteHilbert.BinaryForms.Marked.equation_over
#check FiniteHilbert.BinaryForms.Marked.root_iff
#check FiniteHilbert.BinaryForms.Marked.root_extension
~~~

Choose any nonempty group of marks by multiplicity. If they give
$N$ different vectors, the [bivariate polynomial](FiniteHilbert/MarkedResolvent.lean)
encoding this set generates the exact field of moduli $M$ through
its coefficients. A separate [separable polynomial](FiniteHilbert/MarkedEquation.lean)
of degree $N$ over $M$ gives both algebras over the extension obtained
by adjoining any one root. A unique multiplicity gives $N=1$.
For example, multiplicities $(3,2,2,2)$ give a distinguished triple
point, while $(3,3,2,2)$ need at most a quadratic extension by using
either pair. This is an upper bound on the degree of a field of
definition. Other models may require a smaller extension.

### Recover the terminal diagram from the affine diagram

For $0\le n<d$, homogenize a nonzero polynomial of degree at most $n$
to degree $d$. Its image has a point of multiplicity at least $d-n$.
[Forgetting that mark](FiniteHilbert/MarkedFibre.lean) is a finite-to-one
map onto this lower subset of either terminal diagram. It is onto
the whole diagram for $n=d-1$. Every outgoing cover and every
specialization lifts from the chosen source.

~~~lean
#check FiniteHilbert.BinaryForms.Marked.image_iff
#check FiniteHilbert.BinaryForms.Marked.surjective
#check FiniteHilbert.BinaryForms.Marked.fibreEquiv
#check FiniteHilbert.BinaryForms.Marked.lift_cover
#check FiniteHilbert.BinaryForms.Marked.lift_le
#check FiniteHilbert.BinaryForms.Marked.strict
#check FiniteHilbert.BinaryForms.Marked.dimension
#check FiniteHilbert.BinaryForms.Marked.degree_bound
#check FiniteHilbert.BinaryForms.Marked.count_mark
#check FiniteHilbert.BinaryForms.Marked.source_spectrum
#check FiniteHilbert.BinaryForms.Marked.source_dimension
~~~

For a two-point target with multiplicities $j,d-j$, where
$1\le j\le d/2$, use $n=d-j$. The immediate sources have
[dimension](FiniteHilbert/MarkedSources.lean) $d-j-2$ when $n\ge2$.
In degree five the dimensions at $B_1,B_2$ are $2,1$. For $n=1$
there are no sources.

The [sharp test](FiniteHilbert/HeavyMarks.lean) is $d=n+1$ for
surjectivity and $d\ge2n$ for injectivity. At equality the two
possible marks on a divisor with two equal halves give the same
affine class. Below the threshold, $z^n$ and $z^{d-n}$ collide.
At or above it, the [order isomorphism](FiniteHilbert/HeavyOrder.lean)
onto the image preserves [fields of definition](FiniteHilbert/HeavyField.lean)
and integral models. Even below the threshold, the entries of a
normalized mark generate the [exact relative field of moduli](FiniteHilbert/ChartField.lean)
of that chart.

~~~lean
#check FiniteHilbert.BinaryForms.Marked.injective_iff
#check FiniteHilbert.BinaryForms.Marked.surjective_iff
#check FiniteHilbert.BinaryForms.Marked.heavyIso
#check FiniteHilbert.BinaryForms.Marked.heavy_arrow
#check FiniteHilbert.BinaryForms.Marked.chart_moduli
#check FiniteHilbert.BinaryForms.Marked.chart_form
#check FiniteHilbert.BinaryForms.Marked.heavy_forget_moduli
#check FiniteHilbert.BinaryForms.Marked.heavy_forms
#check FiniteHilbert.BinaryForms.Marked.heavy_integral
~~~

### Common upper covers and the unlabelled order

Use `--binary-sources d` followed by indices in
$1,\ldots,\lfloor d/2\rfloor$, or `--tail-sources n` followed by
indices in $1,\ldots,n$. Here $n$ is the polynomial degree bound
$d-2$ for [long scalar tails](#long-binary-scalar-tails).
Neither tail length nor choice of the terminal
binary presentation affects the result. These queries count classes
covering **every** specified vertex, allowing other outgoing arrows.
Order and repetitions of labels have no effect. An empty list asks for
the full stratum with at least three projective points or two finite roots.

~~~sh
lake env lean --run Checks/Hasse.lean --binary-sources 6 2 3
lake env lean --run Checks/Hasse.lean --binary-sources 7 2 3
lake env lean --run Checks/Hasse.lean --tail-sources 3 2
lake env lean --run Checks/Hasse.lean --tail-sources 8 1 3 5
~~~

The first two answers are one class and a one-parameter family.
The third has two classes, one quadratic and one cubic. The last
has one parameter. For machine output append `-json` to either
flag, or append `-jsonl` and send one array of nonnegative integers
per line, with the degree or bound first. The fields are `kind`,
`classes` and `dimension`. Empty answers have zero classes and
null dimension. A continuum of classes has null class count. A
malformed line returns an error and the next line is still processed.

The [binary count](FiniteHilbert/CommonCounts.lean) assigns one
support point per prescribed multiplicity and uses the
[remaining degree](FiniteHilbert/CommonSelection.lean) for simple
roots. A scalar label may instead be the degree. Only
[two candidate degrees](FiniteHilbert/ScalarDegrees.lean) are needed.
The proofs of [binary](FiniteHilbert/CommonRanks.lean) and
[scalar](FiniteHilbert/ScalarCommonDimension.lean) dimension use
[all available ranks](FiniteHilbert/SupportRank.lean), preserving
each block. [Correctness](FiniteHilbert/SourceQueryProof.lean)
relates the answers to actual sets of complex classes and counts
the classes retained over an arbitrary subfield.

To prescribe **all** outgoing labels of a source, use `--binary-exact`
or `--tail-exact`. Both have the same JSON and JSON Lines variants.
An empty list gives an empty family. See [exact lower neighbourhoods](../topics/forms/STATEMENTS.md#exact-lower-neighbourhoods).

~~~sh
lake env lean --run Checks/Hasse.lean --binary-exact 13 2 4
lake env lean --run Checks/Hasse.lean --binary-exact 13 2 3
lake env lean --run Checks/Hasse.lean --tail-exact 7 2 3 5
lake env lean --run Checks/Hasse.lean --tail-exact 7 2 3 6
lake env lean --run Checks/Hasse.lean --tail-exact 7 2 3 7
~~~

The five answers are one class, a family of dimension three, one
class, no classes and a family of dimension one. The calculation
enumerates [integer partitions](FiniteHilbert/WeightPartitions.lean)
of the binary degree or the largest affine label. The
[binary collision lemma](FiniteHilbert/FoldedTriples.lean) explains
why two triples with the same labels force an infinite family.
The [binary](FiniteHilbert/BinaryExactQuery.lean) and
[scalar](FiniteHilbert/ScalarExactQuery.lean) correctness theorems
refer to the actual families of algebra classes.

The bottom vertex gives $\lfloor d/2\rfloor$ in a terminal diagram.
The sizes of the [pairwise intersections](FiniteHilbert/CommonPairs.lean)
recover [parity](FiniteHilbert/BinaryDegree.lean). This gives a
[complete order test](FiniteHilbert/BinaryClassification.lean)
in the terminal case. A terminal and a scalar diagram can agree
only for [two short chains](FiniteHilbert/CompareTails.lean).

The [classification of all isomorphisms](../topics/forms/STATEMENTS.md#all-isomorphisms-of-terminal-binary-orders)
starts with the [action on atoms](FiniteHilbert/AtomAction.lean).
The [high-degree argument](FiniteHilbert/AtomRigidity.lean) compares
triples. The [low-degree proof](FiniteHilbert/AtomSeparation.lean)
separates the remaining indices with three invariants, leaving
[one exchange each](FiniteHilbert/AtomSwaps.lean) in degrees 7 and 8.
The [assembly map](FiniteHilbert/AtomIsomorphisms.lean) allows arbitrary
bijections of maximal vertices with corresponding target sets.
The [kernel](FiniteHilbert/AtomKernel.lean) and
[section](FiniteHilbert/AtomSection.lean) give the group structure.
See [the full complex order](FiniteHilbert/BinaryOrderIsos.lean) and
[the two dimension shifts](FiniteHilbert/BinaryOrderShift.lean).

The full [declaration lookup list](Checks/Guide.lean) is executable. Run `lake env lean Checks/Guide.lean` from `lean/` to print the types.

### Computing the terminal diagrams from coefficients

Give the $d+1$ rational numbers $b_0,\ldots,b_d$ in
$f=\sum_{j=0}^d\binom dj b_jX^{d-j}Y^j$. The same list represents
one relation and the dual single output. The calculator decides
isomorphism over $\mathbb C$ even when neither form splits over
$\mathbb Q$.

~~~sh
lake env lean --run Checks/Hasse.lean --form 1 0 0 0 1 --to 0 0 0 1 0
lake env lean --run Checks/Hasse.lean --form 3 0 1 0 3 --to 0 0 1 0 0
lake env lean --run Checks/Hasse.lean --monic 0 0 0 1 --to 1 1 1 2
lake env lean --run Checks/Hasse.lean --form-key-json 1 0 0 0 1
~~~

* $X^4+Y^4$ covers $4XY^3$. It is incomparable with $6X^2Y^2$.
* $3(X^2+Y^2)^2$ and $6X^2Y^2$ represent the same class in each
  diagram. A complex projectivity identifies the two supports.
* `--monic` prepends $b_0=1$. The third comparison is the change
  $X\mapsto X+Y$.
* `--form-key` and `--monic-key` include a complete invariant,
  an array of rows indexed by $0,\ldots,d(d-1)$. Each row has
  $d+1$ rational entries, constant coefficient first. Comparing
  two inputs does not require printing the invariant.

All four commands accept `-json` or `-jsonl`. Each input line is
one coefficient array or a pair of arrays of the same length.
Use integers or quoted fractions. A zero form is rejected.
For example, in the `lean` directory run

~~~sh
printf '%s\n' '[[1,0,0,0,1],[0,0,0,1,0]]' '["1/3",0,1]' |
  lake env lean --run Checks/Hasse.lean --form-jsonl
~~~

The field `blocks` gives the number of distinct points of each
multiplicity. `P` is a pure power and `Bj` has multiplicities
$j,d-j$. The label `top` groups configurations with at least
three points, which may represent different classes. The report
lists the immediate targets, the number of immediate sources and
their dimension. `sourceDimension` is null for an empty family.
The two law-orbit dimensions differ by their offsets from the
common presentation-orbit dimension. In a pair, `forward` means
that the first specializes to the second, including equality.
`arrow` means that the first covers the second.

~~~lean
#check FiniteHilbert.Moments.form_report
#check FiniteHilbert.Moments.monic_report
#check FiniteHilbert.Moments.Reports.compare
#check FiniteHilbert.Moments.answer_correct
#check FiniteHilbert.Moments.signature_complete
#check FiniteHilbert.Moments.signature_arithmetic
#check FiniteHilbert.Moments.Arithmetic.form
~~~

[Power sums](FiniteHilbert/PowerSumIdentity.lean) and
[pointwise inversion](FiniteHilbert/MomentInverse.lean) let us
[normalize at all marks](FiniteHilbert/MomentCanonical.lean)
without factoring or solving equations over extensions.
[Finite evaluation](FiniteHilbert/MomentGrid.lean) reduces
comparison to scalar arithmetic. The [fast test](FiniteHilbert/MomentFast.lean)
compares multiplicity labels before evaluating the grid, and stops
as soon as one row differs. [The signature](FiniteHilbert/MomentFields.lean)
generates the field of moduli. The criterion for a model from
membership of its entries in the base field assumes an algebraically
closed base. In particular, a rational signature alone gives no
general claim of a rational model.

### Marked models from the coefficients

Use the same inputs as `--form` and `--monic`. For example
$X^2(X-Y)$ has two marked classes. Its two distinct normalized
polynomials are $Z$ and $Z^2$. Their projections agree at $0$ and
$1$ and differ at $2$. The first command returns the equation
$T^2-6T+8$ and its two trace rows. The next two recover the
two representatives. The last one reads a quartic with no rational
linear factor.

~~~sh
lake env lean --run Checks/Hasse.lean --form-model 1 -1/3 0 0
lake env lean --run Checks/Hasse.lean --form-model 1 -1/3 0 0 --mark 2
lake env lean --run Checks/Hasse.lean --monic-model-tables -1/3 0 0 --at 4
lake env lean --run Checks/Hasse.lean --form-model-tables 1 0 0 0 1
~~~

* The fields `point` and `markedClasses` give the first separating
  integer and the number $N$ of marked isomorphism classes.
  `equation` gives the coefficients in **ascending** order, with
  final entry $1$. The $N$ rows of `traces` start with the unit
  weight, then use the $d$ coordinates of the marked polynomial
  in ascending order. The array consisting of `equation` followed
  by `traces` is a complete invariant at fixed $d$. The mark itself
  need not be specified for comparison.
* `factors` lists the monic factors for each occurring multiplicity
  $m$ in increasing order. Their degrees count the marked classes of
  that multiplicity. The default picks the first linear factor.
  For the cubic these are $T-4$ for the simple point and $T-2$
  for the double point. Use `--mark m` to choose a particular
  multiplicity whose factor is linear. An absent or ambiguous mark
  gives an error. At least one factor is linear whenever the form
  has at most four distinct projective roots, in any degree.
* With `--at z` the query verifies the rational root $z$, returns
  the padded vector and converts it to the input convention of
  `--form`. When there is no linear multiplicity
  factor, omitting `--at` returns the equation, the factors and the
  traces. No splitting field or rational-root search is needed.
* Append `-tables` to either model command for the two integral
  multiplication tables of the recovered representative, when a
  root is selected. A different rational root can give different bases
  for the same two algebra classes.
* All four commands accept `-json` or `-jsonl`. Supply a single
  coefficient array per line, or `[[1,"-1/3",0,0],"2"]` to specify a
  root. The variant `[[1,"-1/3",0,0],{"multiplicity":2}]` selects the
  double point. Integers and strings representing rational numbers are
  accepted. An erroneous line returns an error object.

~~~lean
#check FiniteHilbert.Moments.form_model
#check FiniteHilbert.Moments.ModelTable.complete
#check FiniteHilbert.Moments.ModelTable.equation
#check FiniteHilbert.Moments.ModelTable.bijective
#check FiniteHilbert.Moments.ModelTable.primitive
#check FiniteHilbert.Moments.ModelTable.extension
#check FiniteHilbert.Moments.ModelTable.rational
#check FiniteHilbert.Moments.ModelTable.tables_exist
#check FiniteHilbert.Moments.ModelTable.tables_linear
#check FiniteHilbert.Moments.ModelTable.recognize
#check FiniteHilbert.Moments.ModelTable.product
#check FiniteHilbert.Moments.ModelTable.factor
#check FiniteHilbert.Moments.ModelTable.mark_exact
#check FiniteHilbert.Moments.ModelTable.by_mark
#check FiniteHilbert.Moments.automatic_tables
#check FiniteHilbert.BinaryForms.Marked.four_forms
~~~

The [search](FiniteHilbert/MomentSelection.lean) counts projection
values by gcd degrees. It chooses the first maximizing argument
in a [finite range](FiniteHilbert/SeparatingGrid.lean) and computes
the [squarefree part](FiniteHilbert/DistinctEquation.lean).
The [trace formula](FiniteHilbert/MixedFibre.lean) recovers every
[marked class](FiniteHilbert/PacketBijection.lean) over the extension
generated by a root. [ModelRecovery](FiniteHilbert/ModelRecovery.lean)
proves the field and degree statements. [ModelTables](FiniteHilbert/ModelTables.lean)
connects the recovered coordinates to the two integer multiplication
tables. A root tests descent with a mark.
Failure of this test does not establish failure of unmarked descent.

[Successive gcds](FiniteHilbert/PacketFactors.lean) compute the
[multiplicity factors](FiniteHilbert/FactorReport.lean) directly from
the trace table. The [geometric argument](FiniteHilbert/SmallMarkings.lean)
guarantees [automatic selection](FiniteHilbert/AutomaticModel.lean)
on supports of at most four points. For any linear factor the table
gives a [field test over arbitrary subfields](FiniteHilbert/ModelCriterion.lean).
The [chosen mark](FiniteHilbert/MarkIndex.lean) has the indicated multiplicity.

### Degree of a marking

Let $L$ contain the field of moduli. What is the least degree of
an extension of $L$ over which **one** normalized marked polynomial
is defined? In a separating table, adjoining a
root of $Q$ is [equivalent](FiniteHilbert/MarkDegree.lean) to adjoining
its whole marked vector. The [irreducible factors](FiniteHilbert/MarkOrbits.lean)
over $L$ correspond to orbits of vectors. The least degree is the
[smallest factor degree](FiniteHilbert/OptimalMark.lean). The gcds used
by the model commands split $Q$ by multiplicity. One multiplicity may
still contain several irreducible factors over $L$.

Let $s_m$ count distinct support points of multiplicity $m$ and
$s=\sum s_m$. The [sharp uniform bound](FiniteHilbert/WorstMark.lean)
is one if $s\le4$ and $\min_{s_m>0}s_m$ otherwise. For algebraically
independent support the [permutation argument](FiniteHilbert/IndependentOrbits.lean)
attains this value over every field between the field of moduli and the
[coefficient field](FiniteHilbert/BinaryCoefficientField.lean).
Thus a pattern [guarantees a rational marking](FiniteHilbert/GuaranteedMarks.lean)
exactly for $s\le4$ or some $s_m=1$.

[Prescribing $m$](FiniteHilbert/PrescribedMark.lean) changes the answer.
It is one for $s\le3$ and for $s=4$ with no unique weight, and $s_m$
in every other case. With weights $(2,1,1,1)$ the double point
costs one and a simple point can cost three.

The [rational examples](FiniteHilbert/RationalProfile.lean) attain
all these bounds simultaneously for each pattern. They use an
[interpolation argument](FiniteHilbert/BlockInterpolation.lean)
on roots of Eisenstein polynomials. For every $d\ge5$ there is a
simple rational form with two integral tables for which **every**
mark has degree $d$. Here $Q$ is irreducible over the rationals.
Failure to find a rational mark gives no obstruction to either
unmarked table.

### Several markings and their Galois group

For $r_m$ distinct ordered marks of multiplicity $m$, let $N_m$
be the degree of the corresponding multiplicity factor. Their
[joint field](FiniteHilbert/MarkTupleFields.lean) has degree at most
$\prod_m N_m!/(N_m-r_m)!$. The [exchange lemma](FiniteHilbert/LevelAction.lean)
and [tuple argument](FiniteHilbert/MarkTuples.lean) give equality over
any field between the field of moduli and the coefficient field when
the support is algebraically independent.

Choose any collection of multiplicity factors. The Galois group of
their [splitting field](FiniteHilbert/MarkSplitting.lean) acts
[faithfully](FiniteHilbert/MarkPermutation.lean) on those roots. The
degree divides the product of their factorials. With independent
support, the action gives the [full product](FiniteHilbert/MarkGalois.lean)
of symmetric groups. The [simple case](FiniteHilbert/SimpleGalois.lean)
gives $S_d$ for $d\ge5$. This last conclusion uses independence.
The rational construction above only requires transitivity at each
weight.

### Unmarked descent in every degree

The [quadratic bound](FiniteHilbert/UnmarkedBounds.lean) gives a common
extension of degree at most two over the field of moduli for the two
terminal binary models. If any multiplicity occurs at an odd number
of points, both models exist over the field of moduli itself. This
includes odd total degree and odd support size. One
[odd-degree factor](FiniteHilbert/UnmarkedOrbit.lean) of the
separating equation also suffices, even if different points give
the same marked class.

The [table criteria](FiniteHilbert/UnmarkedTable.lean) apply to the
calculator. In particular a multiplicity row of length four encodes
a cubic. Regardless of whether the cubic has a rational root,
membership of the invariant table entries in a subfield is
equivalent to existence of both models over that subfield.
For the rational subfield it is also equivalent to existence of
integral tables.

~~~lean
#check FiniteHilbert.Moments.ModelTable.quadratic
#check FiniteHilbert.Moments.ModelTable.odd_root
#check FiniteHilbert.Moments.ModelTable.odd_degree
#check FiniteHilbert.Moments.ModelTable.odd_row
#check FiniteHilbert.Moments.FieldTest.integral
~~~

The proof groups [reorderings](FiniteHilbert/OrderedLists.lean) by
[ordered projective invariants](FiniteHilbert/OrderedInvariant.lean).
Taking products over each group gives a
[common transformation factor](FiniteHilbert/OrderTransform.lean).
The [interpolated polynomial](FiniteHilbert/OrderPencil.lean) avoids
a prescribed finite set. Its [roots](FiniteHilbert/OrderRoots.lean)
yield at most two [normalized vectors](FiniteHilbert/OrderFibres.lean),
or one when the chosen stable set has odd size.
[Counting the preimages of each marked class](FiniteHilbert/OrderMarks.lean)
removes the uniqueness assumption used by the shorter construction
below.

### When the quadratic bound is sharp

The [descent criterion](FiniteHilbert/UnmarkedSharp.lean) depends
only on the multiplicity pattern. Every divisor of the
pattern descends to its field of moduli over every base if and only
if there are at most four support points or some multiplicity occurs
an odd number of times. For every other pattern there is a divisor
whose two algebras have field of moduli $\mathbb R$ over $\mathbb R$
and neither admits a real form.

The [fixed-point criterion](FiniteHilbert/FixedPole.lean) tests a point
of the projective line under the corrected field actions. With
[trivial stabilizer](FiniteHilbert/UniquePole.lean) each correction
is unique. The [antipodal action](FiniteHilbert/AntipodalReal.lean)
has no fixed point, and
[transporting conjugation](FiniteHilbert/PairedTransport.lean)
gives the [exact minimum](FiniteHilbert/UnmarkedDegree.lean)
for independent support over a subfield of the reals.
For six independent simple points the
[degrees](FiniteHilbert/UnmarkedSimple.lean) for zero, one and all
marks are $2,6,720$ over the same field of moduli.

~~~lean
#check FiniteHilbert.BinaryForms.Ordered.all_descend_iff
#check FiniteHilbert.BinaryForms.Ordered.fixed_iff
#check FiniteHilbert.BinaryForms.Ordered.minimum
#check FiniteHilbert.BinaryForms.Ordered.simple_degrees
~~~

### Degrees over arbitrary bases

An [odd-degree extension](FiniteHilbert/OddExtension.lean) above the
field of moduli preserves existence of each unmarked model. The
proof takes a chart with coefficients in the extension, chooses
[auxiliary points](FiniteHilbert/ChartPoints.lean) in its conjugate
charts and adds them with [weight at least $d+1$](FiniteHilbert/AuxiliaryMultiplicity.lean).
The original divisor is recovered by keeping weights at most $d$.
The [chosen mark](FiniteHilbert/EnlargedMark.lean) on the enlarged
divisor has odd orbit size, so the [odd orbit criterion](FiniteHilbert/UnmarkedOrbit.lean) applies.

Over a subfield $k$ the [set of degrees](FiniteHilbert/FormDegrees.lean)
is empty for an infinite field orbit. For a finite orbit of size
$m$, [the tower law](FiniteHilbert/DegreeTower.lean) multiplies
all degrees over the moduli field by $m$. In the two terminal
binary diagrams the [minimum](FiniteHilbert/BinaryIndex.lean)
is $m$ or $2m$ and is the greatest common divisor of the set.
The first value occurs precisely when the model descends to its
moduli field. For example a field orbit of size three and a
descent obstruction force the minimum to be six.

~~~lean
#check FiniteHilbert.BinaryForms.Ordered.odd_extension_iff
#check FiniteHilbert.Descent.scale_degrees
#check FiniteHilbert.BinaryForms.Ordered.index
#check FiniteHilbert.Descent.AttainedIndex.gcd
~~~

### When rational entries suffice

[The entry criterion](FiniteHilbert/RationalEntryTest.lean)
is exact when the multiplicity pattern is fixed. Rationality
of the table entries guarantees both integral models for every
divisor of that pattern exactly when there are at most four
support points or some weight occurs at an odd number of points.

For every other pattern,
[one choice of rational parameters](FiniteHilbert/RationalPairs.lean)
gives [two divisors](FiniteHilbert/RationalAntipodal.lean).
All their marked roots have degree two and generate
[the same splitting field](FiniteHilbert/AntipodalSplitting.lean).
The [weighted permutation actions](FiniteHilbert/PairedAction.lean)
are isomorphic. One pair of algebras has
[integral models](FiniteHilbert/PairedMarks.lean), and the other
[has no real model](FiniteHilbert/RationalObstruction.lean).
In particular, failure to find a rational mark does not determine
the answer. This comparison concerns the action on the roots.
The actual entries still distinguish the two classes.

~~~lean
#check FiniteHilbert.BinaryForms.Ordered.integral_entry_iff
#check FiniteHilbert.BinaryForms.Ordered.same_action_opposite_descent
#check FiniteHilbert.BinaryForms.Ordered.QuadraticMarks.table
~~~

### A sextic pair and the first exceptional degree

[The degree criterion](FiniteHilbert/DegreeDescent.lean)
for all classes over a real subfield is $d\le5$ or $d$ odd.
In degree six, take one point from each of three pairs,
$i,-1+i,2+2i$. Complete them with their conjugates in the first
case and with their antipodes in the second. The
[reduction lemma](FiniteHilbert/FrameReduction.lean) and
[two certificates modulo 29](FiniteHilbert/SexticReduction.lean)
prove that both stabilizers are trivial. The finite checks use
Lean kernel reduction. The
[pairing identities](FiniteHilbert/SexticPairs.lean) in the Gaussian
integers give the [descent comparison](FiniteHilbert/SexticDescent.lean).

In both diagrams the [two vertices](FiniteHilbert/SexticHasse.lean)
have the same single child $B_1$. The
[interchange of equal profiles](FiniteHilbert/ProfileOrder.lean)
fixes every other vertex and preserves both dimension and covers.

~~~lean
#check FiniteHilbert.BinaryForms.Ordered.relations_descend_iff
#check FiniteHilbert.BinaryForms.Ordered.outputs_descend_iff
#check FiniteHilbert.BinaryForms.Ordered.Six.sextics
#check FiniteHilbert.BinaryForms.Ordered.Six.rational_tables
#check FiniteHilbert.BinaryForms.Ordered.Six.separate
#check FiniteHilbert.BinaryForms.Ordered.Six.hasse
~~~

### Restricting the diagram to a subfield

All orders here still use complex isomorphism and specialization.
In either [binary diagram](#the-diagram-of-binary-forms-in-arbitrary-degree)
we can retain just the classes with a model over $k$, even when
$k$ is not algebraically closed.
[Strict specializations](FiniteHilbert/SplitSubdiagram.lean) have
integral models. Taking covers after restriction gives exactly the
retained arrows.

The four [nested vertex sets](FiniteHilbert/FieldVertices.lean) are
those with split support, a model over $k$, field of moduli equal
to $k$, and parameter count zero over $k$. In each set a profile
of at most three support points has one vertex, by
[matching the repeated blocks](FiniteHilbert/ProfileReindex.lean).
Every larger profile has $|k|$ vertices. [Moving one point](FiniteHilbert/SplitMotion.lean)
while fixing three others gives the lower bound. The
[upper bound](FiniteHilbert/FieldCardinality.lean) uses the count
of all vertices with parameter count zero.

All four are [elementary substructures](FiniteHilbert/SplitElementary.lean)
for the language of order, Hasse arrows and dimension labels.
For a unary formula with named vertices in the subdiagram, every
finite solution set is retained. Each infinite solution set has
[exactly $|k|$ solutions](FiniteHilbert/SplitWitness.lean) there.
This gives the [valencies](FiniteHilbert/SplitValencies.lean)
within the induced order, including the cardinality of each
infinite family of sources.

Matching [profile fibres](FiniteHilbert/ProfileFibres.lean)
gives [order isomorphisms](FiniteHilbert/FieldIsomorphism.lean)
even between fields of the same cardinality. Within one diagram
the law-orbit dimensions agree. Between the two diagrams it is
the presentation-orbit dimensions that agree. Over a real subfield
the two middle sets [coincide](FiniteHilbert/FieldEquality.lean)
exactly in degrees at most five and odd degrees.

~~~lean
#check FiniteHilbert.BinaryForms.Diagram.profile_card
#check FiniteHilbert.BinaryForms.Diagram.transfer
#check FiniteHilbert.BinaryForms.Diagram.witness_count
#check FiniteHilbert.BinaryForms.Diagram.valencies_over
#check FiniteHilbert.BinaryForms.FieldVertices.classification
#check FiniteHilbert.BinaryForms.relation_sets_equal
~~~

### A shorter proof for distinguished points

An odd number of selected support points suffices for unmarked
descent if their normalized markings distinguish them and the
selected marked classes are stable under field automorphisms.
For a selection by multiplicities one can test the hypothesis by
[comparing the two counts](FiniteHilbert/OddDescent.lean).
A [single odd-degree factor](FiniteHilbert/OddMarkOrbit.lean)
also suffices when a mark above it distinguishes its point.

The [coordinate construction](FiniteHilbert/OddCoordinates.lean)
pairs all but one of the selected points, uses [polynomial weights](FiniteHilbert/BracketWeights.lean)
to separate the orderings, then evaluates the resulting
[pencil](FiniteHilbert/BracketPencil.lean) twice. Each summand has the
[same multiplier](FiniteHilbert/BracketAction.lean) under a projectivity.
This gives a [field and integrality test](FiniteHilbert/OddFieldTest.lean)
using the entries of the model table. In [odd degree](FiniteHilbert/OddSupport.lean)
the points of odd multiplicity form a set of odd size.

For a simple algebraically independent divisor of odd degree $d\ge5$,
[the three degrees](FiniteHilbert/OddApplications.lean) over the field of
moduli are $1$ for the two unmarked algebras, $d$ for a single mark
and $d!$ for all marks together.

### Integral models in both binary diagrams

For $d\ge2$ the input can be split factors, monic parameters
$t_1,\ldots,t_d$ or all $d+1$ binomial coordinates of a relation
$f=\sum_i\binom di b_i X^{d-i}Y^i$. In the last case take the first
$s\in\{0,\ldots,d\}$ with $f(1,s)\ne0$ and normalize
$f(X,Y+sX)/f(1,s)$. The zero form gives an error.

~~~sh
lake env lean --run Checks/Hasse.lean --binary-tables 0 0 1 2
lake env lean --run Checks/Hasse.lean --monic-tables 3/4 1/3 0 0
lake env lean --run Checks/Hasse.lean --form-tables 0 2/3 -1 1
~~~

The first two inputs agree by expanding $X^2(X+Y)(X+2Y)$.
The third gives $Y(Y-X)(Y-2X)$, so all trials before $s=3$ fail.
The multiplier is $18$ and the integer entries are $11,108,972$.
For machine output append `-json` or use `-jsonl` and pass one array
per line. Use quoted fractions. Each output contains both tables.
The entries give the radical products. Adjoin the identity separately.

~~~lean
#check FiniteHilbert.BinaryForms.paired_relation
#check FiniteHilbert.BinaryForms.moduli_eq
#check FiniteHilbert.BinaryForms.forms_of_full
#check FiniteHilbert.BinaryForms.formTables_correct
#check FiniteHilbert.BinaryForms.formTables_none
#check FiniteHilbert.BinaryForms.splitTables_correct
~~~

* [Pairing](FiniteHilbert/BinaryPolar.lean) gives the binomial factors
  in the [product rules](FiniteHilbert/BinaryProducts.lean).
  [Monic coordinates](FiniteHilbert/BinaryInputs.lean) cover both
  class spaces. [Conjugation](FiniteHilbert/BinaryConjugation.lean)
  preserves the pairing and gives equal fields of moduli.
* [Shears](FiniteHilbert/BinaryFormShear.lean) allow an effective
  [search](FiniteHilbert/BinaryFormSearch.lean) by testing $d+1$
  points. [Descent](FiniteHilbert/BinaryFormFields.lean) works
  over any subfield containing the coefficients.
* [The tables](FiniteHilbert/BinaryTables.lean) are integral after
  [rescaling](FiniteHilbert/BinaryRational.lean). The [factor and monic reports](FiniteHilbert/BinaryTableReport.lean)
  and [homogeneous report](FiniteHilbert/BinaryFormTables.lean) have
  proofs for both classes. An [independent test](../checks/check_binary_tables.py)
  reconstructs the basis from products and compares all three inputs.

### Long binary scalar tails

For $2\le d<e$ take $H=(1,2,\ldots,d,1^{e-d+1})$.
The class invariant is zero or a multiset of at most $d-2$ points on
the affine line up to translation and dilation. The empty multiset
denotes a nonzero constant. The length of the multiset and all root
multiplicities matter.

~~~lean
#check FiniteHilbert.LongScalar.represented
#check FiniteHilbert.LongScalar.atPolynomial_eq
#check FiniteHilbert.LongScalar.normal
#check FiniteHilbert.LongScalar.same_length
#check FiniteHilbert.LongScalar.algebra_eq
#check FiniteHilbert.LongScalar.parameters
#check FiniteHilbert.LongScalar.normalized_parameters
#check FiniteHilbert.LongScalar.anchored_count
#check FiniteHilbert.LongScalar.modality
~~~

* [Adapted generators](FiniteHilbert/LongScalarNormal.lean) satisfy
  $x^{d-1}y=0$. Read the polynomial $F$ from
  $y^2(x+zy)^{d-2}=F(z)x^e$. [Two transverse factors](FiniteHilbert/LongScalarErrors.lean)
  remove all higher terms. [Lifting](FiniteHilbert/LongScalarLift.lean)
  and the [isomorphism criterion](FiniteHilbert/LongScalarCriterion.lean)
  prove both directions of the affine test. `decode` truncates its
  input, so the degree bounds in `atPolynomial_eq` are essential.
* The [root test](FiniteHilbert/LongScalarMatching.lean) includes
  repetitions. [Coordinate recovery](FiniteHilbert/ParameterRecovery.lean)
  applies to every class with a finite set of coordinates permuted by
  its stabilizer, provided fixing the coordinates fixes the class.
  For these algebras the [coordinates](FiniteHilbert/LongScalarFields.lean)
  can be taken to be the ratios of differences with common origin.
* With $s$ distinct roots the parameter count is
  [at most](FiniteHilbert/LongScalarUpper.lean) $\max(0,s-2)$.
  Appending any $r\le d-4$ parameters to $(0,1)$ preserves their
  transcendence degree for $d\ge4$. This proves
  [exact modality](FiniteHilbert/LongScalarModality.lean)
  $\max(0,d-4)$ directly. The proof includes all smaller strata.
  [The dependency check](Checks/Duality.lean) excludes the companion's
  quintic bound and the two global classifications.

For every $e>d$, write $O$ for the zero polynomial and $B_j$ for
$z^j$. The covers are
$B_0\to O$, $B_j\to B_0$ for $1\le j\le d-2$, and
$A\to B_j$ when $A$ has at least two distinct roots and $j$ is
its degree or a root multiplicity. In Lean the last arrow reads
`monoClass hd he.le j ⋖ algebra hd he.le u`.

~~~lean
#check FiniteHilbert.LongScalar.le_algebra
#check FiniteHilbert.LongScalar.covers
#check FiniteHilbert.LongScalar.covers_mono
#check FiniteHilbert.LongScalar.covers_constant
#check FiniteHilbert.LongScalar.unit
#check FiniteHilbert.LongScalar.valencies_mono
#check FiniteHilbert.LongScalar.continuum_sources
#check FiniteHilbert.LongScalar.source_spectrum
#check FiniteHilbert.LongScalar.source_dimension
#check FiniteHilbert.LongScalar.orderIso
#check FiniteHilbert.LongScalar.dimension_shift
#check FiniteHilbert.LongScalar.moduli_shift
~~~

* [Read the polynomial](FiniteHilbert/LongScalarSpecialization.lean)
  along a specialization by lifting a vector in the annihilator.
  [Order the reciprocal roots](FiniteHilbert/LongScalarPadding.lean)
  after translating and normalizing the polynomial. The
  [limit calculation](FiniteHilbert/LongScalarReciprocal.lean)
  distinguishes equality, coalescence and survival of one block.
  [Polynomial curves](FiniteHilbert/LongScalarIsolation.lean) realize
  the single-block limits. The [covers](FiniteHilbert/LongScalarHasse.lean)
  change both orbit dimensions by [one](FiniteHilbert/LongScalarLevels.lean).
* If $d\ge4$ and $1\le j\le d-2$, the immediate sources of $B_j$
  have [parameter dimension](FiniteHilbert/LongScalarSpectrum.lean)
  $\max(0,j-2,d-j-3)$. The [incoming count](FiniteHilbert/LongScalarIncoming.lean)
  is the continuum when this is positive. At $d=5,j=2$ there
  are exactly two sources, the simple pair and the double plus
  simple triple.
* [Changing the tail length](FiniteHilbert/LongScalarTransport.lean)
  preserves the order. The [dimension shift](FiniteHilbert/LongScalarShift.lean)
  is the change in tail length for presentation orbits. All fields
  and parameter counts stay the same.

### Descent and the long-tail calculator

Every class with a long binary scalar tail has a model over its [field of
moduli](FiniteHilbert/LongScalarForm.lean), relative to any base
subfield of $\mathbb C$. Center the roots of a nonzero polynomial
and make it monic. The remaining coefficients have positive
integer weights. [One normalization](FiniteHilbert/WeightDescent.lean)
makes all of them invariant under the full class stabilizer. The
[coefficient field](FiniteHilbert/LongScalarCoefficientField.lean)
is exact, even when the roots are not in that field. Changing the
[length](FiniteHilbert/LongScalarFormShift.lean) preserves descent.

~~~lean
#check FiniteHilbert.Weights.normalize
#check FiniteHilbert.LongScalar.descends
#check FiniteHilbert.LongScalar.descent_iff_fixed
#check FiniteHilbert.LongScalar.moduli_coordinates
#check FiniteHilbert.LongScalar.count_coordinates
#check FiniteHilbert.LongScalar.canonical_form
#check FiniteHilbert.LongScalar.standard_iff
#check FiniteHilbert.LongScalar.unique_list
#check FiniteHilbert.LongScalar.standard_table_iff
#check FiniteHilbert.LongScalar.answer_correct
#check FiniteHilbert.LongScalar.Describes.targets_iff
#check FiniteHilbert.LongScalar.Describes.target_unique
#check FiniteHilbert.LongScalar.Describes.valency
#check FiniteHilbert.LongScalar.Describes.sourceDimension
#check FiniteHilbert.LongScalar.total_correct
~~~

The [effective version](FiniteHilbert/WeightPivot.lean) uses Bézout's
identity on the active weights. For a centered monic polynomial of degree
$r$ the coefficient of $z^{r-i}$ has weight $i$. The [resulting
list](FiniteHilbert/DenseCanonical.lean) is invariant under dilation
and represents the input class. It gives a [complete invariant](FiniteHilbert/LongScalarStandard.lean)
over every coefficient field embedded in $\mathbb C$.

For $2\le d<e$ give the calculator the two integers `d e`,
then one to $d-1$ rational **ordinary coefficients** in ascending
order. Missing high coefficients are zero. Use `--to` to compare
two classes, including polynomials of different degrees.

~~~sh
lake env lean --run Checks/Hasse.lean --tail 5 7 1 -3 0 1 --to -1 0 12 8
lake env lean --run Checks/Hasse.lean --tail 9 11 0 0 0 1 0 2 0 1 --to 0 0 1
lake env lean --run Checks/Hasse.lean --tail-roots 5 8 1 1 -2 --to 0 0
lake env lean --run Checks/Hasse.lean --tail-tables 5 7 1 -3 0 1
~~~

* In the first example $F(2z+1)$ and $F(z)$ both give the
  canonical list `[-27,-27,0,1]`. The second example
  $z^3(z^2+1)^2$ covers $B_2,B_3,B_7$. [Iterated gcds](FiniteHilbert/DenseGcd.lean)
  with the derivative have degrees $7,4,1,0$. Their [successive
  differences](FiniteHilbert/DenseCounts.lean) count the roots of
  multiplicity at least $1,2,3$, respectively.
* `--tail-roots` accepts the actual roots with repetitions. An empty
  list gives the constant $1$. Use `--tail d e 0` for zero. Both
  formats accept `-tables`, giving the [canonical integral
  table](FiniteHilbert/LongScalarStandardTable.lean). Its multiplier
  clears the denominators after dividing the normalized coefficients
  by $\binom{d-2}{i}$. There is exactly one normalized rational list
  per complex class admitting an integral form. Integral orders within
  a class need not be unique.
* Append `-json` or `-jsonl` to any of the four flags. Each batch
  line is `[d,e,[values]]` or `[d,e,[values],[values]]`. Use integers
  or strings such as `"2/3"`. The five [comparison
  fields](FiniteHilbert/LongScalarAnswer.lean) are `same`, `forward`,
  `backward`, `arrow` and `reverseArrow`. Forward means the source
  specializes to the target. The [neighbours](FiniteHilbert/LongScalarNeighbours.lean)
  are immediate specializations. `sourceDimension` is null for an
  empty set of incoming neighbours. A positive-dimensional set has
  continuum cardinality. All polynomials with at least two distinct roots share
  the label `A`. Compare their canonical lists to test equality.
* [Independent checks](../checks/check_tails.py) compare root
  matching, nonsplit polynomials, normalized coefficients and every
  basis product in the sample of integral tables.

#### What the order determines over a subfield

Write $n=d-2$. Keep the complex classes admitting a $k$-model.
For every long tail they are exactly the [fixed classes](FiniteHilbert/ScalarProjection.lean).
The induced order includes the zero polynomial. It is
[elementary](FiniteHilbert/ScalarElementary.lean) in the language of
order, arrows and orbit dimensions. The proof uses the same
[transposition argument](FiniteHilbert/ProfileWitness.lean) as for
binary forms, by [lifting the replacements](FiniteHilbert/ScalarExchange.lean)
through homogenization.

For each [finite-root multiplicity pattern](FiniteHilbert/ScalarPatterns.lean)
the number retained is one through two distinct roots and $|k|$
thereafter. The [weight calculation](FiniteHilbert/AttachedWeights.lean)
also handles a tie for the largest multiplicity. The unique upper
cover of the least element has [exactly $n$ upper covers](FiniteHilbert/ScalarBound.lean).
Thus the [unlabelled order](FiniteHilbert/ScalarClassification.lean)
determines $n$ and, for $n\ge3$, the base cardinality. Conversely
these data suffice. The lengths of the two tails may differ.

The [partitions](FiniteHilbert/ScalarPartitions.lean) give
[exact counts](FiniteHilbert/ScalarCells.lean) for prescribed pairs
and triples. They force [rigidity of positive powers](FiniteHilbert/ScalarRigidity.lean)
except at $n=2$. The [induced permutation](FiniteHilbert/ScalarAction.lean)
and [independent bijections](FiniteHilbert/ScalarFactors.lean) on
the exact families describe every isomorphism, including
[composition](FiniteHilbert/ScalarFactors.lean).
There are [one or two](FiniteHilbert/ScalarAutomorphisms.lean)
for $n\le2$ and [$2^{|k|}$](FiniteHilbert/ScalarCardinality.lean)
for $n\ge3$ and fields of equal cardinality.
The [three dimension shifts](FiniteHilbert/ScalarOrderShift.lean)
apply to every order isomorphism.

~~~lean
#check FiniteHilbert.LongScalar.Exact.pair_nonzero
#check FiniteHilbert.LongScalar.Exact.pair_one
#check FiniteHilbert.LongScalar.Exact.triple_one
#check FiniteHilbert.LongScalar.Exact.factors
#check FiniteHilbert.LongScalar.Exact.factors_comp_label
#check FiniteHilbert.LongScalar.Exact.factors_comp_cell
#check FiniteHilbert.LongScalar.Exact.permutations
#check FiniteHilbert.LongScalar.Exact.independent
#check FiniteHilbert.LongScalar.Exact.oneIso
#check FiniteHilbert.LongScalar.Exact.twoIsos
#check FiniteHilbert.LongScalar.Exact.cardinal_between
#check FiniteHilbert.LongScalar.Exact.full_cardinality
#check FiniteHilbert.LongScalar.Exact.full_dimensions
#check FiniteHilbert.LongScalar.Projection.fixed
#check FiniteHilbert.LongScalar.Projection.transfer
#check FiniteHilbert.LongScalar.Projection.witness_count
#check FiniteHilbert.LongScalar.Projection.valencies_over
#check FiniteHilbert.LongScalar.Projection.pattern_small
#check FiniteHilbert.LongScalar.Projection.pattern_large
#check FiniteHilbert.LongScalar.Projection.isomorphic
#check FiniteHilbert.LongScalar.Projection.classification
~~~

#### Six fixed labels and a projective line

For $d=5<e$ the [diagram](FiniteHilbert/FiveDiagram.lean) has
$O,B_0,\ldots,B_3,Q=[z(z-1)]$ and $R_t$ for $t\in\mathbb P^1$.
A monic centered cubic $z^3+pz+q$ gives $B_3$ if $p=q=0$ and
otherwise gives $R_t$ with $t=-4p^3/(27q^2)$, allowing infinity.
The [test](FiniteHilbert/FiveCalculator.lean) reads this from
the canonical list. JSON uses strings for rational values and
`"infinity"`, with `null` outside this family. Every $R_t$ covers
$B_1,B_3$ and precisely $R_1$ also covers $B_2$. The third command
above tests the exceptional cover.

~~~lean
#check FiniteHilbert.LongScalar.Five.diagram
#check FiniteHilbert.LongScalar.Five.hasse
#check FiniteHilbert.LongScalar.Five.onVertex_correct
#check FiniteHilbert.LongScalar.Five.field_of_moduli
#check FiniteHilbert.LongScalar.Five.definition
#check FiniteHilbert.LongScalar.Five.integral
#check FiniteHilbert.Parameters.ScalarInvariant.rank
~~~

The common [scalar lemma](FiniteHilbert/ScalarInvariant.lean)
applies to any class whose stabilizer under field automorphisms
coincides with that of a scalar. It gives both fields and the
parameter count. Descent uses the polynomial representative here
and the explicit table for terminal quartics.

### The two quartic diagrams

For $H=(1,2,3,4,1)$ the [order isomorphism](FiniteHilbert/QuarticOrder.lean)
`TerminalQuartic.diagram` has source `TerminalQuartic.Vertex`.
Its vertices are `pure`, `triple`, `double` and `regular t` with
`t : Option ℂ`. Here `none` denotes infinity. In this notation
every regular class covers the triple root and just one, at
`some (-27/64)`, also covers the double-double form. Both
intermediate vertices cover the pure power. The [cover test](FiniteHilbert/QuarticHasse.lean)
works on actual algebra classes.

* [Reduction](FiniteHilbert/QuarticReduction.lean) uses the root lemma
  in `HilbertModality.BinaryQuarticTop` and two changes of generators.
* [Polynomial tests](FiniteHilbert/QuarticObstructions.lean) and
  [curves](FiniteHilbert/QuarticSpecializations.lean) prove both
  directions for the order after forgetting the basis.
* [All maximal chains](FiniteHilbert/QuarticFlags.lean) have two steps.
  [Valencies](FiniteHilbert/QuarticValencies.lean) include a single
  infinite incoming valency. The arrow relation has dimension one.
* [Orbit dimensions](FiniteHilbert/QuarticDimensions.lean) follow
  from strict increase on a chain and the [bound by three](FiniteHilbert/ScalarEuler.lean)
  for terminal binary forms of any degree $d\ge2$.

The [complementary diagram](FiniteHilbert/RelationDiagram.lean)
for $(1,2,3,4,4)$ has the same vertices and arrows. Now the
[binomial quartic](FiniteHilbert/RelationForm.lean) generates the
entire defining ideal inside the truncation by fifth powers.
[Evaluation on fourth powers](FiniteHilbert/RelationDual.lean)
and [prescribed generators](FiniteHilbert/ChosenProjection.lean)
prove [the classifier for one relation](FiniteHilbert/RelationClasses.lean).
Here the orbit and derivation dimensions are $144+i$ and $25-i$
at level $i$. A [single binary equation](FiniteHilbert/SingleBinary.lean)
gives an integral [word table](FiniteHilbert/SingleBinaryZ.lean)
whenever we know an integral replacement for the pure power.
The complementary [chart](FiniteHilbert/RelationModel.lean)
uses exactly the same normalized coefficients as the functional.
Its [parameter](FiniteHilbert/RelationConjugate.lean),
[field of moduli](FiniteHilbert/RelationFields.lean)
and [integral descent criterion](FiniteHilbert/RelationTables.lean)
are the same at corresponding vertices.

For **plane cubics** use `--plane-cubic` with ten ordinary coefficients
in decreasing lexicographic order
$x^3,x^2y,x^2z,xy^2,xyz,xz^2,y^3,y^2z,yz^2,z^3$.
Allow integers or fractions with positive denominator. The equation
is the relation for $(1,3,6,9)$ and the polynomial recording the
cube of a general linear element for $(1,3,6,1)$. In the latter
convention the coefficient of $xyz$ is six times the product of
the three generators in the chosen output coordinate.

~~~sh
lake env lean --run Checks/Hasse.lean --plane-cubic 0 0 0 0 1 0 1 0 0 1
lake env lean --run Checks/Hasse.lean --plane-cubic-json 0 0 1 0 0 0 1 0 2 3
printf '%s\n' '[0,0,1,0,0,0,1,0,"1/2",0]' '[0,0,1,0,0,0,1,0,0,0]' | lake env lean --run Checks/Hasse.lean --plane-cubic-jsonl
~~~

The first input gives the node `N`, with targets `C` and `S`.
The second gives the smooth class `W(8/9)`. The batch gives
`W(infinity)` and the cusp `C`. The cusp has every `W(t)` as an
immediate source, including the node. The reported `model` is a
canonical equation for the **complex** class. Equality of labels
need not imply equivalence by a rational change of variables.
The zero polynomial returns `{"kind":"zero"}` in JSON.

The text and JSON outputs include both integral tables of the
**input**. The first nine radical vectors are
$x,y,z,x^2,xy,xz,y^2,yz,z^2$. If $D$ is the product of denominators,
$d_i=D c_i$ and $p$ is the first nonzero coefficient index (starting
at zero), the relation basis ends in the nine cubic monomials
divided by $d_p$, skipping index $p$. In the output basis the
last coordinate of the cube of a linear form is $6D$ times the
input polynomial. The JSON keys are `relationTable`, `outputTable`,
`denominatorProduct` and `pivot`. Each table lists the nonzero
coefficients $[i,j,k,c]$ for $i\le j$, with indices starting at zero.

For **binary cubic pencils** at $(1,2,3,2)$ use `--cubic-pencil`.
Enter the two rows of the $2×4$ product matrix, reading the columns
as $x^3,x^2y,xy^2,y^3$ in the chosen output basis. Each entry can
be an integer or a fraction with positive denominator.

~~~sh
lake env lean --run Checks/Hasse.lean --cubic-pencil 1 2/3 0 0 0 1/3 -1/2 1
lake env lean --run Checks/Hasse.lean --cubic-pencil-json 1 0 0 0 0 0 0 1
printf '%s\n' '[[1,0,0,0],[0,0,0,1]]' '[0,1,0,0,0,0,1,0]' | lake env lean --run Checks/Hasse.lean --cubic-pencil-jsonl
~~~

The first example gives `R(1)`, with targets `T` and `D+`.
Its complementary dual is `R(-1)` with targets `T` and `D-`.
Both project to `R(-27/64)`. The two matrices in the last example
give `D+` and `D-`. The calculator reports all immediate sources,
all immediate targets, the three dimensions, and a sparse integral
representative in the basis $x,y,x^2,xy,y^2,x^3,x^2y$.
The table represents the complex class. The arithmetic of
isomorphisms between individual rational forms is a separate question.
The JSON field `coordinates` comprises the binomial quartic
coefficients and the signed coordinate as six rational strings.
A matrix of rank less than two gives `rank-deficient`.
See [the calculator theorem](FiniteHilbert/CubicPencilReport.lean)
and [independent checks](../checks/check_cubic_pencil.py).

Use `--quartic` for $(1,2,3,4,1)$ and `--quartic-relation` for
$(1,2,3,4,4)$. Both identify the **complex** class of a quartic
with rational binomial coordinates.
The polynomial is $aX^4+4bX^3Y+6cX^2Y^2+4dXY^3+eY^4$.
Each argument may be an integer or a fraction with a positive
denominator. A nonzero input yields all outgoing covers, both
valencies, the three dimensions and one integral table.
The following tuples have the same invariant ratio. The first gives
`R(-27/64)` with targets `T` and `D`, the second gives `D` with
target `P`.

~~~sh
lake env lean --run Checks/Hasse.lean --quartic 1 0 1 0 0
lake env lean --run Checks/Hasse.lean --quartic 1 0 1 0 9
lake env lean --run Checks/Hasse.lean --quartic-relation 1 0 1 0 0
lake env lean --run Checks/Hasse.lean --quartic-relation-json 1 0 1 0 9
lake env lean --run Checks/Hasse.lean --quartic-json 1/2 0 1 1 0
printf '%s\n' '[1,0,1,0,0]' '["-27/64","-27/64",0,1,0]' | lake env lean --run Checks/Hasse.lean --quartic-jsonl
~~~

Both commands accept the suffixes `-json` and `-jsonl`.
The JSON lines mode accepts integers or strings of fractions.
The zero tuple returns `{"kind":"zero"}`. The typed result is
certified in Lean for the [functional](FiniteHilbert/QuarticCalculator.lean)
and the [relation](FiniteHilbert/RelationCalculator.lean).
The [recognition proof](FiniteHilbert/QuarticInput.lean) shows
that identical labels are equivalent to complex isomorphism.
The [descent theorem](FiniteHilbert/QuarticFields.lean)
identifies the field of moduli over $k$ as $k(t)$
for finite $t$ and as $k$ at the other four vertices. Every
class descends to that field. [Integral tables](FiniteHilbert/QuarticTables.lean)
exist exactly for rational parameters and the four constant vertices.
This does not classify the possible forms of a fixed complex algebra
up to isomorphism over a smaller field.

### Smallest finite tests for quartics

The [marked diamond](FiniteHilbert/QuarticRemainder.lean) consists of
`P`, `T`, `D` and `R(-27/64)`. Its bottom `P` and triple root `T`
are exactly the vertices with infinitely many strict generizations.
For formulas in the order, directed covers, equality and predicates for
law-orbit dimensions, take the depth to be the maximum number of nested
quantifiers. [Optimal tests](FiniteHilbert/QuarticNamed.lean) give both
sides of the following table.

| Depth $m$ | Sentences without parameters | Four diamond vertices named |
| --- | ---: | ---: |
| 0 | 0 | 4 |
| 1 | 3 | 5 |
| $m\ge2$ | $m+3$ | $m+4$ |

The sets are lower sets. Even among all finite induced substructures,
no smaller one works. At depth zero the first column uses the empty
substructure allowed by Lean. At depth one it uses a three-vertex
chain. At depth three the six vertices are the diamond and
`R(0)`, `R(1)`. The finite test concerns the indicated fragment
of first-order logic. There are continuum many complex classes in
the entire diagram.

~~~sh
lake env lean --run Checks/Hasse.lean --quartic-test 3
lake env lean --run Checks/Hasse.lean --quartic-relation-test 1 --named
lake env lean --run Checks/Hasse.lean --quartic-test-json 5 --named
printf '%s\n' '[0,false]' '[1,false]' '[2,true]' | lake env lean --run Checks/Hasse.lean --quartic-relation-test-jsonl
~~~

JSON includes [integral tables](FiniteHilbert/QuarticPanel.lean)
for every displayed vertex. Each `targets` list gives the complete set
of outgoing arrows, which stays inside the sample. Both JSON lines
modes take pairs `[depth,named]`. The independent check in
`checks/check_quartic_samples.py` recovers the quartics from the
tables and plays the finite comparison game in small depths.

### Smallest finite tests for cubic systems

The language retains the specialization order, the cover arrows
and a predicate for each law orbit dimension. An unnamed test agrees
with the entire complex diagram on every sentence up to the specified
quantifier depth. With `--named`, all exceptional classes are available
as parameters. The [pencil](FiniteHilbert/PencilOptimal.lean) and
[plane cubic](FiniteHilbert/PlaneOptimal.lean) tests give these minima.

| Profile | Depth 0 | Depth 1 | Depth 2 | Depth $m\ge3$ | Named, any $m$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $(1,2,3,2)$ | 0 | 3 | 6 | $m+5$ | $m+6$ |
| $(1,3,6,1)$ and $(1,3,6,9)$ | 0 | 6 | 9 | $m+7$ | $m+8$ |

~~~sh
lake env lean --run Checks/Hasse.lean --cubic-pencil-test 2
lake env lean --run Checks/Hasse.lean --plane-cubic-test 2
lake env lean --run Checks/Hasse.lean --cubic-pencil-test-json 3 --named
printf '%s\n' '[0,false]' '[2,false]' '[3,true]' | lake env lean --run Checks/Hasse.lean --plane-cubic-test-jsonl
~~~

Both commands accept `-json` and `-jsonl`. One JSON line takes the
pair `[depth,named]`. The output gives the minimum, parameters and
vertices with their full outgoing arrows, dimensions and integral
tables. Each plane cubic row includes both tables and the common
representative in the coefficient order of `--plane-cubic`. See
[the independent tests](../checks/check_cubic_samples.py).

### Smallest finite tests for quaternary pencils

For `[1,4,2]` and `[1,4,8]` the same labels work. Each row gives
the presentation dimension and the two pairs of radical-law orbit
and derivation dimensions. The commands below select a smallest
test of the indicated depth in the language of order, arrows
and dimension predicates.

```sh
lake env lean --run Checks/Hasse.lean --quaternary-pencil-test 1
lake env lean --run Checks/Hasse.lean --quaternary-pencil-lower-test 1
lake env lean --run Checks/Hasse.lean --quaternary-pencil-test-json 2 --named
printf '%s\n' '[0,false]' '[1,false]' '[3,true]' | lake env lean --run Checks/Hasse.lean --quaternary-pencil-lower-test-jsonl
```

At depth one the first test has eleven classes, one at each level.
Requiring a lower set gives the seventeen classes below or equal
to `G(0)`. At depth zero both tests are empty. At depth $m\ge2$
both use the twenty-one fixed classes and $m-1$ moving classes.
With `--named`, the fixed classes are parameters and we include
$m$ moving classes at every depth. JSON Lines accepts pairs
`[depth, named]`.

The JSON field `below` lists all strict specializations in the
full diagram. The fields `targets`, `inherited` and `covers` give,
respectively, all immediate specializations, those retained in
the sample and the immediate specializations in the sampled order.
For `E1` the short depth-one test keeps just `E2` as an original
target. Recomputing covers adds `E5` because `E3` is absent.

See the [five incomparability questions](../topics/pencils/STATEMENTS.md#finite-tests-in-four-variables)
that force the fixed classes at depth two and
[the independent checks](../checks/check_quaternary_samples.py)
for the lists of levels and the finite comparison games.

### Integer tables for quaternary pencils

Use a fixed label `R0` through `R11`, `D`, or `E0` through `E7`.
For moving classes use `G(infinity)` or `G(t)` with rational $t$ other
than $-27/64$. Fractions must have positive denominators. Quote the
parentheses in a shell.

~~~sh
lake env lean --run Checks/Hasse.lean --quaternary-model 'G(1/2)'
lake env lean --run Checks/Hasse.lean --quaternary-model-json E3
printf '%s\n' '"D"' '"R9"' '"G(infinity)"' | lake env lean --run Checks/Hasse.lean --quaternary-model-jsonl
~~~

The `matrices` field contains two integer upper triangles in the order
`00 01 02 03 11 12 13 22 23 33`. Their entries are the two coordinates
of the generator products. The polar relations use these rows with
off-diagonal entries doubled. The `outputTable` and `relationTable`
fields list the nonzero radical structure constants for $(1,4,2)$
and $(1,4,8)$. Entries `[i,j,k,c]` contribute $c e_k$ to $e_i e_j$.
The depth tests include the three fields on every JSON vertex.

The [integral model criterion](FiniteHilbert/QuaternaryIntegralLabels.lean)
identifies the complex classes admitting integral models. The
[table algorithm](FiniteHilbert/QuaternaryTables.lean) gives one pair of
tables per rational label. See also the [independent model checks](../checks/check_quaternary_models.py).

### Classify and compare rational quaternary pencils

Give two symmetric matrices in the upper-triangle order above.
Their entries are bilinear products, so an off-diagonal entry $c$
contributes $2c x_i x_j$ to the associated quadratic form.
The example is the pencil at $t=1/2$.

~~~sh
lake env lean --run Checks/Hasse.lean --quaternary-pencil -1 0 0 0 0 2 0 0 0 2 -4 0 2 0 -8 0 0 0 0 0
lake env lean --run Checks/Hasse.lean --quaternary-compare R1 R4
printf '%s\n' '[[-1,0,0,0,0,2,0,0,0,2],[-4,0,2,0,-8,0,0,0,0,0]]' | lake env lean --run Checks/Hasse.lean --quaternary-pencil-jsonl
printf '%s\n' '["R1","R4"]' '["E0","D"]' '["G(1/2)","R1"]' | lake env lean --run Checks/Hasse.lean --quaternary-compare-jsonl
~~~

Use `-json` for a single answer or `-jsonl` for a batch. A pencil is a flat
array of twenty entries or two arrays of ten. In JSON use integers and
strings such as `"-2/7"` for exact fractions. The field `outputRank` is the
dimension of the span of the two matrices. If it is less than two,
`label` is null. The five entries of `determinant` are given in the
binomial convention $ax^4+4bx^3y+6cx^2y^2+4dxy^3+ey^4$.
The fields `width2` and `width3` give the dimensions of the minor
spaces. For a one-dimensional span, `quadraticRank` or `hessianRank`
[distinguishes the root types](../topics/pencils/STATEMENTS.md#classification-by-minors).
The top-level `outputTable` and `relationTable` come from the input
after multiplying both matrices by `denominator`. The field
`canonical` is the complete model report for the same complex orbit.

The comparison command takes two labels or forty entries. In a JSON
batch each operand may be a label or a pencil. With source first, `strict`
means that the target is a strict degeneration and `cover` tests the
arrow in the full diagram. The reverse flags interchange the operands.
The answers work on both polar diagrams. See the
[independent matrix and comparison checks](../checks/check_quaternary_input.py).

### Pencil counts by rank and residual size

For `(1,n,2)`, `--rank-count n b` imposes exact normal rank $b$.
Use `--residual-count n b r` to prescribe the dimension $r$ of
the regular residual as well. Either command accepts one final
argument $m$ for the active dimension. The inputs are nonnegative
integers. Impossible data give an empty answer.

~~~sh
lake env lean --run Checks/Hasse.lean --rank-count 8 5 6
lake env lean --run Checks/Hasse.lean --residual-count 22 16 2
lake env lean --run Checks/Hasse.lean --residual-count-json 22 16 2 18
printf '%s\n' '[4,3]' '[8,5,6]' | lake env lean --run Checks/Hasse.lean --rank-count-jsonl
printf '%s\n' '[22,16,3]' '[22,16,4]' | lake env lean --run Checks/Hasse.lean --residual-count-jsonl
~~~

The first three counts are 7, 42 and 9. The last two residual
inputs give the empty set and a continuum of dimension one.
See the [joint rank conditions](../topics/pencils/STATEMENTS.md#counting-at-fixed-ranks)
and the [partition formula for a fixed residual size](../topics/pencils/STATEMENTS.md#counts-by-residual-size).
The latter uses two array rows, with no partition enumeration.

Each JSON answer contains `n`, `rank`, `residual`, `active`, `kind`,
`classes` and `dimension`. Unspecified filters are null. The three
values of `kind` are `empty`, `finite` and `continuum`. An empty locus
has zero classes and null dimension. An infinite locus has null
class count and positive dimension. A malformed line gives an
error object and leaves the next query usable.

[PencilRankRequest](FiniteHilbert/PencilRankRequest.lean) verifies the
numeric parser, count and dimension on the algebra quotient. The
[independent test](../checks/check_pencil_ranks.py) compares the JSON
output to direct enumeration of singular lists and residual types in
small sizes and to Euler's recurrence in large examples.

### Hasse diagrams at fixed normal rank

Use the same arguments as for a normal-rank count. For a finite
stratum the diagram lists every vertex, including sinks. An arrow
points from a class to an immediate specialization in the full
algebra order. The [seven nonempty tables](../topics/pencils/STATEMENTS.md#named-diagrams)
are indexed by the number of classes.

~~~sh
lake env lean --run Checks/Hasse.lean --rank-diagram 8 5 6
lake env lean --run Checks/Hasse.lean --rank-diagram-json 4 3
printf '%s\n' '[8,5,6]' '[8,5]' '[1,2]' | lake env lean --run Checks/Hasse.lean --rank-diagram-jsonl
~~~

The first command gives the following diagram.

~~~text
(1,8,2)    normal rank 5    active dimension 6
Classes 7    dimension 0
Covers 7
O1 → O2
raised → O2
O2 → O3  O4
O3 → O5
O4 → O5
O5 → scalar
scalar → ∅
~~~

Here the list of singular indices is $0,0,1$ at the five ternary
extensions and at the dependent vertex "scalar". The list at
"raised" is $0,0,2$. The two maxima have the same successors.
[RankKeyMeaning](FiniteHilbert/RankKeyMeaning.lean) identifies each
by its index list and residual. In the binary diagrams the names
"simple" and "double" record two distinct roots and a double root.

The JSON result adds two fields to the rank count. The field
"adjacency" contains pairs of a name and a list of child names.
The field "covers" counts the arrows. In the empty case these
fields are an empty list and zero. For a continuum both are null.
The last example above exercises all three cases.

[WrittenRankDiagram](FiniteHilbert/WrittenRankDiagram.lean) proves
the result from a parsed list of natural numbers through the exact
lists of strings passed to the printer. [RankOrderByCard](FiniteHilbert/RankOrderByCard.lean)
gives the unique name-preserving isomorphism between finite rank
orders of equal size. JSON decoding, formatting and stream I/O are
tested separately by [the diagram tests](../checks/check_rank_diagrams.py).
A residual-size filter can give more than seven classes. The residual
command only returns counts and dimension.

### Regular diagrams below simple pencils and cyclic pairs

Use `--regular-count n` for the number of regular classes and covers
below a pencil with $n$ distinct roots. Supply a second integer $m$
to use the cyclic pair of weights $m,n-m$. The input must satisfy
$n\ge2$ and, when supplied, $0<m<n$. The source is included in
both modes. A simple source of size two is the cyclic pair of weights
one and one. The same labels and counts work for the polar classes.

~~~sh
lake env lean --run Checks/Hasse.lean --regular-count 100
lake env lean --run Checks/Hasse.lean --regular-count 100 50
lake env lean --run Checks/Hasse.lean --regular-diagram 4
lake env lean --run Checks/Hasse.lean --regular-diagram-json 6 3
printf '%s\n' '[2]' '[4]' '[6,3]' | lake env lean --run Checks/Hasse.lean --regular-diagram-jsonl
printf '%s\n' '[80]' '[100,50]' | lake env lean --run Checks/Hasse.lean --regular-count-jsonl
~~~

The count command uses the [partition-number formula](../topics/pencils/STATEMENTS.md#counting-regular-covers)
and two rows of a dynamic program. At size 100 a simple source
has 359,799,167 regular vertices and 2,253,836,505 arrows.
Use the diagram command for small sizes. The adjacency list gives
every vertex followed by its immediate specializations. Vertices
with no successors have empty lists.

In JSON, `n` is the size, `source` is `simple` or `cyclic`, `top` names
the source vertex, and `regularClasses` and `regularCovers` are the two
counts. Each entry of `adjacency` is `[key, targets]`. A key is a list
of partitions in decreasing parts. The empty key `[]` represents the
extra simple vertex, `[[4,2]]` represents $U(42)$ and `[[2,1],[3]]`
represents $V(21,3)$. The two lists of a pair are in lexicographic
order. For instance the two successors of `[[3],[3]]` are `[[6]]`
and `[[2,1],[3]]`. A malformed JSON line yields an error object
and subsequent lines are still processed.

[WrittenRegularDiagram](FiniteHilbert/WrittenRegularDiagram.lean)
proves the source, vertex, cover and path interpretation of these
nested integer lists. [WrittenPolarDiagram](FiniteHilbert/WrittenPolarDiagram.lean)
transports it to the polar side. The parser for numeric lists is
checked in [RegularCommand](FiniteHilbert/RegularCommand.lean).
The JSON interface and the illustrative large numbers are
tested separately in [check_regular.py](../checks/check_regular.py).

### Terminal Hilbert functions

For $n$ generators, specify the last degree $d$ and the number
$q$ of surviving monomials in that degree. Every lower entry is
full. Alternatively give the entire sequence with `--terminal-h`.

~~~sh
lake env lean --run Checks/Hasse.lean --terminal 4 2 8
lake env lean --run Checks/Hasse.lean --terminal-h 1 4 8
lake env lean --run Checks/Hasse.lean --terminal-json 3 3 1
printf '%s\n' '[4,2,8]' '[2,10000000000000000000,1]' | lake env lean --run Checks/Hasse.lean --terminal-jsonl
printf '%s\n' '[1,4,8]' '[1,3,6,1]' | lake env lean --run Checks/Hasse.lean --terminal-h-jsonl
~~~

The first two commands give length 13 and modality one. The
largest presentation orbit has dimension 15 and the largest law
orbit has dimension 111. The minimum automorphism dimension is 33.
Both the classes and covers have cardinality continuum.

The compressed path computes two binomial coefficients and does
not construct the prefix. It requires $n\ge1$, $d\ge2$ and
$1\le q\le\binom{n+d-1}{d}$. The two JSON lines modes expect
one array per line. Each valid record contains `n`, `d`, `q`,
`r` (the dimension of the relations), `length`, `modality`,
`classes`, `covers`, `maxPresentation`, `maxLaw` and `minAut`.
Counts are natural numbers or the string `"continuum"`. An invalid
line yields an object with an `error` field. See the
[correctness and attainment proofs](FiniteHilbert/TerminalReportProof.lean)
and [tests](../checks/check_terminal.py).

### Parameters along a chain

For an individual class $a$, let $K_a$ be the least algebraically
closed subfield of $\mathbb C$ containing $k$ over which the algebra
has a form. It exists by [the minimum table proof](FiniteHilbert/MinimumTable.lean).
Let $j(a)$ be its orbit dimension. As the radical basis varies, the
transcendence degree of the coefficients ranges over the entire
interval $[d_k(a),d_k(a)+j(a)]$ up to the ambient bound $\tau$.

Write a chain as $a_m>\dots>a_0$, with the arrows pointing toward
$a_0$. The **joint** number of parameters needed over $K_{a_m}$
for all its classes is at most $j(a_m)-j(a_0)-m$. If the dimension
drops by one at every step then every vertex is defined over the
field of the source. The bound is proved for any proper comparisons.

If $K_a\ne\mathbb C$, the outgoing valency of $a$ is finite exactly
when every target $b$ has $K_b\subseteq K_a$. There is an analogous criterion for incoming
arrows. Thus $K_a=K_b$ on any cover with only finitely many choices
at both ends. The minimum is taken among algebraically closed fields.
The argument makes no assertion about intersections of arbitrary
fields of definition.

### The parameters of an incidence pattern

Fix a finite tuple of classes. If $p$ is the joint minimum over $k$
and $J$ is the sum of the orbit dimensions, then all ranks from $p$
to $p+J$ that are at most $\tau$ occur among representative tuples.
On a nonempty
constructible family of tuples invariant under automorphisms over
$k$, the minima themselves form an interval beginning at zero.
Concatenating the codes gives a constructible set of dimension $s$.
The attainable minima are exactly the natural numbers bounded by both
$s$ and $\tau$. If $J$ is constant, $s$ is the dimension of the table
locus minus $J$.

Every infinite diagram has continuum many maximal chains, with only
finitely many lengths. At any given length the number is finite or
continuum. In the second case there are exactly $|k|$
chains defined over the algebraic closure of $k$ and continuum many
at each positive parameter level that occurs.

For a specified source $a$, take all paths of $d$ covers and total
orbit-dimension drop $\delta$. The target can be any vertex. The
joint rank over $K_a$ and the dimension of the nonempty code locus
are at most $\delta-d$. When $K_a\ne\mathbb C$, the path family is
finite exactly when every vertex on every path admits a form over
$K_a$. The path family is always finite for $\delta=d$. The finite counts are
uniformly bounded at fixed $H$. The proof of this bound is
noncomputable.

### The elementary diagram and its finite configurations

For any subfield $k$ of $\mathbb C$, `Diagrams.algebraic k H`
retains the classes with a form over the algebraic closure of $k$
in $\mathbb C$. We still take isomorphisms and closures over
$\mathbb C$. The language names the order, covers and every
orbit dimension. [Formulae](FiniteHilbert/DiagramFormulas.lean) pull
back to constructible conditions on tables. The Tarski–Vaught
criterion then gives elementarity with any algebraic parameters.
In particular, the order on this substructure introduces no covers.
A finite set of incoming or outgoing neighbours is unchanged. An
infinite one has exactly $|k|$ neighbours in the induced diagram.

[Finite patterns](FiniteHilbert/FinitePatterns.lean) preserve
the full pair of valencies as well. Given a finite set of named
algebraic classes and a tuple length, a single finite extension of
$k$ and a single finite set of classes over it suffice for **all**
patterns of that length. Arrows in the pattern are measured in the
full diagram. Neither this finite set nor the extension is computed.

[Conjugation](FiniteHilbert/ConjugateOrder.lean) preserves the
order. This also explains why any increase in parameter count
forces continuum many targets of the same orbit dimension.

## Scope

The formalisation imports the companion's geometric finite list,
normal-form results and counting theorems using the pinned source.
The two projects are checked together. The Lean proofs may follow a
different route from the prose. In particular, the closure tests are
proved in law coordinates and transported to ideals. The components
and their intersections refer to the underlying spaces of complex points.

The general calculator takes a Hilbert function. The quartic
query also accepts a presentation by five coefficients. An arbitrary
multiplication table is outside the input specification. The formal guarantees end at the Lean values, including
the string-labelled adjacency list, the lists of standard monomials
and the sparse multiplication tables. The shell interface, JSON and CSV
conversion, the Python programs, numerical tangent checks and the
drawings are checked separately. Covers may have
arbitrarily large dimension drops, even on finite chains.
