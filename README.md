# Hilbert functions and degenerations of local Artinian algebras

[Download the two papers and guides](https://github.com/qiaoyikun/finite-hilbert-functions/releases/tag/v2026.12) · [Interactive atlas](paper/atlas.html) · [Lean proofs](lean/) · [Verification](VERIFICATION.md) · [Build and check](BUILD.md)

**Fix a Hilbert function. Which algebras realize it, and which can specialize to which?**

We study finite-dimensional commutative local complex algebras up to unmarked isomorphism. For the maximal ideal $\mathfrak m$, write $H=(1,h_1,\ldots,h_e)$ with $h_i=\dim_{\mathbb C}\mathfrak m^i/\mathfrak m^{i+1}$. We allow filtered algebras. A downward arrow means an immediate proper specialization in the locus with this same $H$.

## Papers

Each folder contains the detailed paper, its proof-free guide and its Lean entry file.
The [release](https://github.com/qiaoyikun/finite-hilbert-functions/releases/tag/v2026.12) provides one ZIP per topic. Keep each guide beside its main PDF for the page links. To compile the Lean entries, use the full repository and its shared [proof library](lean/).

| Topic | Guide | Paper with literature appendix | Lean 4 |
|---|---|---|---|
| I. Finite orders | [5 pages](output/finite-orders/guide.pdf) | [20 pages](output/finite-orders/main.pdf) | [Orders.lean](output/finite-orders/Orders.lean) |
| II. Closed orbits and fields | [7 pages](output/geometry/guide.pdf) | [17 pages](output/geometry/main.pdf) | [Geometry.lean](output/geometry/Geometry.lean) |

1. [Finite degeneration orders of local Artinian algebras](paper/main.pdf) · [Source](paper/main.tex)
   For every finite-type function we determine the classes, covers and orbit dimensions. At fixed length, the numbers of classes and covers determine the order. Either count, the length and the dimension of the closed orbit in the space of laws recover the Hilbert function.
2. [Closed orbits and fields of definition of local Artinian algebras](paper/geometry.pdf) · [Source](paper/geometry.tex)
   For arbitrary Hilbert functions we classify closed classes and study the parameters of a specialization. Every infinite diagram has a vertex with continuum many incoming covers. The binary examples compare affine and projective classification and the cost of descent with and without a marked point.

For $(1,3,2)$ there are eight classes, nine covers and one dense orbit. Appending any positive number of ones gives eighteen classes, 31 covers and two components. For $(1,3,2,1,1)$ the [socle test](topics/finite-orders/dimensions.tex) settles the containment question in [Cartwright–Erman–Velasco–Viray, Table 4.1](https://msp.org/ant/2009/3-7/ant-v3-n7-p02-p.pdf#page=21).

## Explore one case

From the repository root, with Python 3.9 or later, run

```sh
python3 -B checks/hasse.py 1 3 2
python3 -B checks/hasse.py --dimensions 1 3 2 1
```

Download [the atlas](paper/atlas.html) and open it locally for 27 examples and their multiplication tables. Place [main.pdf](paper/main.pdf) beside it for the section links.

## Research and tutorials

| Topic | Where to start |
|---|---|
| [1. Finite type](topics/finite-type/) | Earlier classification, the companion proof and the F1–F12 list |
| [2. Finite orders](topics/finite-orders/) | **Primary research** · All-length diagrams, dimensions, counts and reconstruction |
| [3. Geometry and fields](topics/geometry/) | **Research and tutorial** · Sharp equality cases and common boundaries, with background on constructible codes |
| [4. Binary forms](topics/forms/) | **Research and tutorial** · Common sources, marked and unmarked descent, and classical orbit boundaries |
| [5. Symmetric pencils](topics/pencils/) | Additional software and mathematical documentation outside the two papers |

## Formalisation of the two papers

The [publication review](PUBLICATION.md#review-index) indexes 32 numbered results and the comparisons with earlier work. The table links each part of the papers to existing Lean results. The [correspondence and check record](VERIFICATION.md) gives the statements by number, the scope of the proofs and the tests on the two guides.

| Manuscript | Statements and review | Lean entry points |
|---|---|---|
| [I. Finite orders](paper/main.tex) | [Statements](lean/STATEMENTS.md) · [19 numbered results](topics/finite-orders/AUDIT.md) | [Classification](lean/FiniteHilbert/Classification.lean) · [Counting](lean/FiniteHilbert/Counting.lean) · [Reconstruction](lean/FiniteHilbert/RecognitionTest.lean) |
| [II. Closed orbits and fields, §§1–3](paper/geometry.tex) | [Statements](topics/geometry/STATEMENTS.md) · [7 numbered results](topics/geometry/AUDIT.md) | [Closed classes](lean/FiniteHilbert/ShiftedClassification.lean) · [Infinite diagrams](lean/FiniteHilbert/InfiniteDiagrams.lean) · [Fields of moduli](lean/FiniteHilbert/ClassField.lean) |
| [II. Binary forms and descent, §§4–6](topics/forms/) | [Statements](topics/forms/STATEMENTS.md) · [6 numbered results](topics/forms/AUDIT.md) | [Scalar tails](lean/FiniteHilbert/LongScalarHasse.lean) · [Binary diagrams](lean/FiniteHilbert/BinaryDiagramAll.lean) · [Marked descent](lean/FiniteHilbert/MarkedDescent.lean) |

Both papers use the [same Lean library](lean/FiniteHilbert.lean). The [declaration list](lean/Checks/Guide.lean) prints theorem types. The [build instructions](BUILD.md) cover the examples, axiom audit and kernel replay.

## Classification input

The [original version](https://github.com/qiaoyikun/finite-hilbert-functions/tree/49cbec5543406640528fc54a4d669245a33557b9) proves the finite list directly. The [Lean dependency](lean/lakefile.toml) and [paper bibliography](paper/refs.bib) both use HilbertModality [`efa7e35`](https://github.com/qiaoyikun/hilbert-modality-one/tree/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db). For reference, the revised [modality-one paper](https://github.com/qiaoyikun/hilbert-modality-one/blob/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/manuscript/main.pdf) states the finite classification separately as Theorem A.1 on page 91. Its [five-page guide](https://github.com/qiaoyikun/hilbert-modality-one/blob/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/output/pdf/hilbert-functions.pdf) gives the two lists on pages 2 and 3.

- [Proof guide](lean/README.md) and [mathematical statements](lean/STATEMENTS.md)
- [Classification on actual classes](lean/FiniteHilbert/Classification.lean) and [named rank queries](lean/FiniteHilbert/NamedRankQuery.lean)
- [Python checks and their scope](checks/README.md)
- [Shared TeX preamble](paper/preamble.tex) and [bibliography](paper/refs.bib). Both drivers read the sources under `topics/`.

## Contributions and license

The original research was carried out mainly by GPT-6.2 and GPT-6.3 and the
original writing mainly by DeepSeek-V4.1-Flash. GPT-6 working through Codex
carried out the present revision. The human contribution was chiefly the
choice of problem and supervision.

The manuscripts and notes are under [CC BY 4.0](LICENSE). The programs in
`checks/` are under the [MIT license](checks/LICENSE). The guides adapt the
[modality-one layout](https://github.com/qiaoyikun/hilbert-modality-one/blob/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/companion/build.py).
No additional licence is specified here for the Lean sources, guide-building
scripts or generated atlas. The pinned dependencies are obtained separately.

## Citation

The preprints are anonymous. Cite each by title, year (2026) and version
`v2026.12`. [BibTeX entries](CITATION.bib) link to the versioned papers.
To verify the distributed files and the dependency pins, run
`shasum -a 256 -c SHA256SUMS` at the repository root.
