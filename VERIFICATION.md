# Correspondence and checks · 28 December 2026

The two reader folders are [I](output/finite-orders/) and [II](output/geometry/). Keep each guide beside its own `main.pdf`. Its numbered references open the corresponding paper page in viewers supporting relative PDF links. The page numbers and Lean names work independently of viewer support. Both Lean entries import the shared [project](lean/). The [build script](companion/verify.sh) regenerates the six files and runs the checks locally.

## Paper I · Finite degeneration orders

Use the namespace `FiniteHilbert.Orders` in [Orders.lean](lean/FiniteHilbert/Orders.lean), including the imported [tables](lean/FiniteHilbert/OrderTables.lean). `Classes H` is the quotient by algebra isomorphism, with `Arrow a b` pointing towards the smaller element. An order isomorphism transports covers, paths and vertex labels. The field is a row and an empty locus is excluded.

| Paper | Guide | Statements and principal declarations |
|---|---|---|
| 1.1 | 1–4 | `classification`, `table_correct`, `namedOrder` cover the list, integral forms, numbers, maximal lengths and interpretation of printed labels |
| 1.2 | 1, 4 | `components` for laws and presentations, `meeting` for the exceptional intersection |
| 2.1 | 1 | `closureCriterion`, `dimensions` and the local section at the target |
| 3.1 | 2–3 | `rankChains`, `terminalDuality`, including the dimension shifts |
| 3.2 | 2, 4 | `pencils`, `pencilExamples`, `arrows_pencils` and the two dimension lists |
| 4.1 | 2–3 | `binary`, `gridArrows`, `binaryExamples` include the two excluded intermediate tails for a = 3 |
| 4.2 | 2–3 | `scalar`, `arrows_f6`. The terminal cubic uses the three root partitions |
| 4.3 | 2, 4 | `cubicPencil`, `arrows_f7short`, `arrows_f7long`. Delete D′ and exactly its two incident edges at s = 2 |
| 4.4 | 2–3 | `cubic` and `arrows_f8_1` through `arrows_f8_3` |
| 5.1 | 1, 2, 4 | `tails`, `arrows_f9tail`, `meeting`, `noncontainment`, `exceptionalLargest` |
| 5.2 | 2–3 | `layers`, `arrows_body`, `arrows_terminal`, `lastJoin`. The index k includes the final layer |
| 6.1 | 2–3 | `hypersurface` gives the seven-element chain |
| 6.2 | 2, 4 | `pair`, `arrows_f12` for every tail length at least two |
| 6.3 | 2–4 | `orbitTable`, `rankFormula`, `table_correct`. One extra dimension at nonminimal vertices in the last two cases |
| 6.4 | 4 | `boundaries`, `exceptionalLargest` for openness, density, gradings and pure boundaries |
| 7.1 | 5 | `counts`, including both error terms, the mean and decay at all powers. `smallLengths`, `sixTable`, `maxima`, `tie88`, `lateMaxima` check the following examples and exceptions |
| 7.2 | 5 | `orders`, `orderCount`, `ambiguity`, including the four versus five maximal paths |
| 7.3 | 5 | `recoverability`, `cancellation` with separate cutoffs 17 and 31 |
| 7.4 | 5 | `recognition`, `sixCriteria`, `byClassCount`, `obstruction`. Necessity as well as sufficiency for every subset of the six measurements |

## Paper II · Closed orbits and fields of definition

Use `FiniteHilbert.Geometry` in [Geometry.lean](lean/FiniteHilbert/Geometry.lean). The law dimension o on the opening page is j in the text. In §§4–5, n denotes an affine degree bound. The base k for parameter counts is countable. A separate field L need not be countable.

| Paper | Guide | Statements and principal declarations |
|---|---|---|
| 1.1 | 1 | `orbitModels`, `orbitDimensions`, `automorphism_dimension` in the parent namespace |
| 2.1 | 1–2 | `closedClasses`, `nets`, `extendedNets`, `quadratic`. See also `Monomial.Diagram.dimension` for arbitrary monomial quotients |
| 2.2 | 2 | `sharpDimension`, `halfLayer`. The field and full truncations have dimension zero. The two tests coincide for n = 2 |
| 3.1 | 3 | `invariant`, `stratumParameters`, `parameters`, `density`, `idealFields`, `presentationParameters`. The last three include the unnumbered conjugacy and open-set statements |
| 3.2 | 3 | `infiniteDiagrams` for the common finite boundary and all its maximal elements. `allForms` is the finite comparison using the integral tables of I |
| 3.3 | 3 | `valencies` for constructibility and the cardinalities of infinite fibres |
| 3.4 | 3 | `fields`, `chains`, `neighboursOver`, `elementary`. The joint bound concerns all vertices of any strict chain |
| 4.1 | 4 | `scalarClassification`, `scalarCovers`, `scalarDimensions`, `scalarIncoming`, `scalarSources`. Also `scalarDescent`, `scalarSymmetries`, `scalarCubics` |
| 5.1 | 5 | `binaryDiagrams`, `binaryDiagramLaws`, `binaryCovers`, `binarySources`, `binaryFields`, `binarySubdiagram`, `binaryOrders`, `forgetMark`, `scalarOrders` |
| 6.1 | 6 | `markingDegree`, `rationalMarking`, `markEquation`, including first maximizing evaluation and the mark equation |
| 6.2 | 6 | `oddFactorRoot`, `unmarkedDescent`. An odd-degree factor need not be irreducible. The degree-two bound is common to the two models |
| 6.3 | 6 | `sharpDescent`, `independentMinimum`, `rationalObstruction`. The guarantee quantifies over all divisors of a pattern and all countable bases |
| 6.4 | 7 | `quarticDiagrams`, `quarticFields` for both choices of the last layer, including the exceptional parameter −27/64 |

## Review and dependency

The numbered results, abstract claims, tables and examples were reviewed before extending Lean. The topic audits cover [I](topics/finite-orders/AUDIT.md), [II §§1–3](topics/geometry/AUDIT.md) and [II §§4–6](topics/forms/AUDIT.md). The literature appendices distinguish prior theorems from the present arguments. The thesis comparison in I is limited to the public abstract. No priority determination is inferred from it.

No counterexample to a numbered result was found. In II, 5.1(iv) the order classification forgets dimensions. Keeping the labels also recovers the tail length at the zero polynomial. The revised text specifies this distinction, the countability convention and the split-line requirement. In I the socle test concerns the relative fixed-function locus. In II the open-set calculation uses saturation and the mark algorithm distinguishes a vanishing indicator from a value. These are clarifications of the proof and scope.

The [published companion](https://github.com/qiaoyikun/hilbert-modality-one/blob/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/manuscript/main.pdf) and both Lake files now use `efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db`. The installed Lake package was fetched from the exact local Git object with the published GitHub URL retained in the manifest. The separate reference checkout was read only. Relative to `5b1888f`, the finite-list statements and counting inputs used here are unchanged. The revised companion moves the B, D, F and G upper bounds to TerminalRows and uses new terminal geometry in HigherClassification. The dependency points from this project to the companion only.

| Uses in the main arguments | Verification against the revised companion |
|---|---|
| I §1, three uses | Table 1 p. 4 has indices t = a−1 and t = k−1. Theorem A.1 p. 91 includes the field and is the explicit finite-list input. The other mention gives provenance |
| I §4.3 | §6.1 pp. 29–30 gives four leading kernels. The finite cases exclude e = 6 |
| I §5.1 | §10.1, Lemma 10.3 gives the two cubic types. The present calculation connects them |
| I §5.2, three uses | Lemma 10.4 applies at n = 3, k ≥ 3. Equation (10.6) concerns the split case with no ones. Lemma 10.6 and (10.9)–(10.13) supply the lift comparison. Retain the shear correction in the last coefficient and the test 3p−2k−2 |
| I §6.2 | Lemma 13.3 and (13.1) give a cover by ten labels for s ≥ 2. Separation and limits need an additional argument |
| I §7, three uses | Proposition 2.11 for positive Macaulay growth, Corollary 15.3(ii) for the combined count and Theorem 15.2, (15.1) for its exact formula from 31 |
| II §4 | Lemma 5.3 pp. 25–26 uses d ≥ 3 and e > d. The proof here also treats d = 2 |

The 13 original citations are accounted for above. New comparisons in the appendices include §3.6, (3.7)–(3.8), Corollary 3.10 and Example 3.11, Lemma E.1, Proposition E.2 with (E.1)–(E.3), and Corollary E.3.

## GitHub version v2026.12

The [release](https://github.com/qiaoyikun/finite-hilbert-functions/releases/tag/v2026.12) identifies the exact Git commit. [SHA256SUMS](SHA256SUMS) covers the six reader files, the atlas, the toolchain and the Lake configuration and manifest. The [build instructions](BUILD.md) give the commands for reproducing the checks.

The final review clarified that the upper-right diagram on page 4 of guide I represents two pencil cases with the same order. The supporting geometry notes now use a consistent variable index and explicitly restore the countable base field for the neighbour criterion and elementary subdiagram. The only change to a Lean source since the checks below was removal of a trailing blank line from the Geometry entry and its distributed copy. The mathematical statements, proofs, main PDFs and dependency pins are unchanged.

## Local verification before the release review

On 28 December the working project passed `lake --rehash build`, the complete [verification script](companion/verify.sh) and the separate [Lean–Python comparison](checks/check_lean.py). The output from both Lean entries through kernel replay and the numerical checks matched the previous run exactly. All six reader files were byte-identical. Both freshness checks passed again after verification.

- **Clean local build, 26–27 December.** With Lean 4.21.0 and the companion at `efa7e357`, we ran `LEAN_NUM_THREADS=2 lake build` in an isolated copy with empty build directories for both research libraries. Lake rebuilt all 3,477 modules from those libraries required by `FiniteHilbert`, including `HilbertModality.Terminal.Threshold`, both reader entries and their tables. We reused the pinned third-party caches, including Mathlib. This run tested the working sources before the release review.
- **Freshness.** All ten package revisions matched the manifest. The isolated and working copies agreed on 3,524 source, check and configuration files. Each of the 2,882 local and 595 companion modules had a build log entry and new `.olean`, `.ilean` and `.trace` files. In the working tree, `lake --no-build build` accepted the installed builds before and after the [verification script](companion/verify.sh).
- **Artifact integrity.** A read-only check recomputed Lake's binary hashes for the `.olean`, `.ilean` and `.c` files of all 6,400 modules, including third-party imports. All 19,200 matched.
- **ProofWidgets, 27–28 December.** [ProofWidgets v0.0.62](https://github.com/leanprover-community/ProofWidgets4/tree/6980f6ca164de593cb77cd03d8eac549cc444156/widget) tracks a stale `package-lock.json.hash`. The [workspace rule](companion/proofwidgets.py) changes only the package's `configFile` setting in the local override. Lake hashes the lockfile as a source input, leaving tracked files untouched. Each run checks the widget inputs against Git, the local release archive against its SHA-256 and all 19 JavaScript files and their trace against the archive. This uses the released JavaScript without an npm rebuild. Both modes rejected all eight deliberate changes in an isolated test copy and passed after restoration.
- **Transitive rehash.** The [local rehash procedure](BUILD.md) kept all ten Git revisions, the toolchain and the manifest unchanged. `lake --rehash build` recompiled 5,468 modules across ProofWidgets (7), Mathlib (1,988), HilbertModality (595) and FiniteHilbert (2,878). All seven ProofWidgets module traces matched the independently recomputed hash of the 22 inputs. The four unaffected local modules retained their clean builds from 26 December. Both `lake --no-build --rehash build` and `lake --no-build build` passed in the isolated copy and in the working project.
- **Kernel.** [Audit](lean/Checks/Audit.lean) traversed 57,153 safe, non-partial declarations in 2,882 local and 595 companion modules. Its only axioms were `propext`, `Quot.sound` and `Classical.choice`. [Replay](lean/Checks/Replay.lean) began without either project. It verified 9,206 required names and replayed 57,145 distinct declarations, including 44,086 distinct theorems. The audit deduplicates within each project. Replay also merges identical declarations across the two projects.
- **Compiled statements.** [Readers](lean/Checks/Readers.lean) printed all 101 new public theorem types and verified ten sets of proof dependencies. These include the path to `HilbertModality.intrinsicFiniteClassification`. The project examples, all 3,392 existing guide lookups and all 1,170 [dependency checks](lean/Checks/Duality.lean) passed. Both distributed Lean files compiled separately with `lake env lean -DautoImplicit=false` without errors or warnings.
- **Editorial checks.** The clean Lean rebuild and verification left all six reader files byte for byte unchanged. Both main PDFs had previously compiled without TeX or BibTeX warnings. All 49 pages across the four PDFs were visually inspected. An isolated source rebuild reproduced the guides and Lean copies byte for byte, and reproduced the extracted text and layout of both main papers. [The distribution check](companion/check.py) compared the copies, 32 numbered destinations, guide navigation, Lean names, TikZ edges and pinned versions. These comparisons and the translation from prose to formal statements are editorial checks. The literature reviews and priority questions are outside the Lean proofs.
- **Numerical cross-checks.** [Lean and Python](checks/check_lean.py) agreed on 4,380 finite diagrams through length 80, including 129,300 vertex labels, 157,332 arrows, chain lengths and ranks. They also agreed on 3,618 infinite cases and nine invalid inputs. Lean's counts matched the pinned companion's `computations/lengths.py` for lengths 1–1,024, 3,003, 10⁶ and 10¹². The binary tests passed for 274 split inputs through degree 64, eight malformed requests and recovery. The layer comparison tested every k from 3 to 30, including exclusions. The all-parameter results use proofs in Lean.
