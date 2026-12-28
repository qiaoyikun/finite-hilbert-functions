# Build and check

From the repository root, use Elan for Lean. See [the proof guide](lean/README.md)
for dependencies, individual declarations, CLI examples and verification scope.

```sh
(cd lean && lake exe cache get)  # first setup
(cd lean && lake build)
(cd lean && lake env lean Checks/Readers.lean)
(cd lean && lake env lean Checks/Examples.lean)
(cd lean && lake env lean Checks/Duality.lean)
(cd lean && lake env lean Checks/Audit.lean)
(cd lean && lake env lean --run Checks/Replay.lean)
```

The [declaration list](lean/Checks/Guide.lean) prints the types used in the longer proof guide. To check all of them, run `(cd lean && lake env lean Checks/Guide.lean)`.

## Current papers and introductions

The [correspondence and verification record](VERIFICATION.md) covers the current sources and dependency.
The scripts in [companion/](companion/) regenerate just the six reader files in [output/](output/).
Run the complete check with `bash companion/verify.sh` after fetching dependencies.
For a PDF-only rebuild, compile both TeX sources as below, then run the first two commands.

```sh
python3 -B companion/build.py
python3 -B companion/check.py
(cd lean && lake env lean -DautoImplicit=false ../output/finite-orders/Orders.lean)
(cd lean && lake env lean -DautoImplicit=false ../output/geometry/Geometry.lean)
```

The guide builder uses ReportLab and reads the local TeX auxiliary files to locate results.
The checker uses pypdf and checks the installed dependency as well as the copies, labels and diagrams.
See [the tested Python versions](companion/requirements.txt). Use `PYTHON` to select an interpreter for the shell script.
The TrueType fonts are Crimson Pro, Open Sans, Noto Sans Mono and DejaVu from TeX Live 2026.
The default search root is `/usr/local/texlive/2026/texmf-dist/fonts/truetype`.
Set `FONT_DIR` to a different tree containing the same fonts if needed. The guides themselves use no TeX engine.

## Local rehash with ProofWidgets v0.0.62

The pinned release tracks a stale `widget/package-lock.json.hash`. With the upstream
rule, even `lake --no-build --rehash build` rewrites that file and invalidates the
JavaScript bundle. For this local verification, start with the clean pinned package
and its cached `ProofWidgets4.tar.gz` and extracted JavaScript. From the project root run

```sh
python3 companion/proofwidgets.py install
(cd lean && LEAN_NUM_THREADS=2 lake --rehash build)
(cd lean && lake --no-build --rehash build && lake --no-build build)
```

The [installer](companion/proofwidgets.py) uses `lean/.lake/package-overrides.json`
to select a local build rule for the same Git revision. Lake hashes the lockfile as
a source input. Each use checks the widget sources against Git, the local archive
against its recorded SHA-256 and the installed JavaScript and trace against that
archive. It needs Python 3.9+ on `PATH` as `python3`. The first build recompiles
affected Lean imports. The override persists in this workspace and can be checked
with `python3 companion/proofwidgets.py verify`. Reinstall it if recreating `.lake`.

## Historical checks on 25 December 2026

The two tables in this section concern the earlier snapshot and its original dependency pin.

Lean 4.21.0 used HilbertModality revision `5b1888f4f3481cc90573d45be74cb2b59155d413` and the installed dependency cache. The library sources and calculator were unchanged from the previous verified snapshot. The separate [Guide.lean](lean/Checks/Guide.lean) contains the declaration lookups formerly printed in the proof guide.

| Check | Observed result |
|---|---|
| Build, examples and guide | Passed, including 3,392 declaration lookups |
| Proof dependencies | 1,170 verification messages, including the interpretation of the printed rank labels |
| Kernel replay across the two projects | 3,444 modules, 53,024 distinct declarations, 40,820 distinct theorems and 9,105 required names |
| Axiom audit | 53,027 safe, non-partial declarations checked. Only `propext`, `Classical.choice` and `Quot.sound` |
| Finite orders | 4,380 diagrams through length 80. Selected tangent-space comparisons also passed |
| Rank queries | 1,936 rank counts, 25,335 residual counts and 2,283 diagram queries. Malformed-input recovery and all nine single-query cases passed |
| Quaternary pencils | 78 models, 156 integral tables, 158 independent and 16 dependent input pairs, 868 comparisons in both directions |
| Manuscripts | Both then-current papers rebuilt in an isolated extraction with identical extracted text. The archived original also compiled |
| Atlas | Regenerated all 27 examples and compared the resulting HTML byte for byte |

The checks above concern the earlier local snapshot. See the [verification record](VERIFICATION.md) for the current release. The remaining commands below include further optional cross-checks.

### Checks repeated during the theorem review

The [review index](PUBLICATION.md) covers 32 numbered results in the two papers. The software checks in the tables describe the pre-split library. That earlier manuscript revision involved no new formalisation. The original sources under the historical topic were compared with revision 49cbec5. The proof library, calculator, Python sources and atlas were byte-identical to the preceding verified snapshot. The kernel replay and axiom counts above refer to that unchanged code.

| Check | Observed result |
|---|---|
| Closed representatives | 9,755 representatives for 3,933 functions through length 20, with nine malformed profiles rejected |
| Quadratic and sharp counts | 6,149 quadratic inputs and 18,379 equality-case counts |
| Binary forms and scalar tails | 274 split inputs, 298 coefficient queries, 766 exact signature rows, and common-source and exact-boundary comparisons against root partitions |
| Cubics | 1,335 matrices for cubic pencils and 433 plane cubics covering all eight singular types |
| Finite tests | Quartics, cubic pencils, plane cubics and quaternary pencils passed. All 2,048 subsets of the eleven quaternary levels gave precisely six shortest separating sets |
| Terminal systems | 92,357 direct inputs and 92,337 full profiles, plus rejection checks |
| Regular pencils | 106 diagrams with 13,375 vertices and 32,004 arrows, plus 1,949 count requests |
| Revised manuscripts | Finite orders 19 pages and closed orbits 15 pages, including references. No LaTeX or BibTeX warnings |

These tests check the specified finite inputs and the correspondence with code. The individual mathematical arguments and scope restrictions are in the [review](PUBLICATION.md).

## Calculator examples

```sh
(cd lean && lake env lean --run Checks/Hasse.lean 1 3 2 1)
(cd lean && lake env lean --run Checks/Hasse.lean --length 6 7 30)
(cd lean && lake env lean --run Checks/Hasse.lean --terminal 4 2 8)
(cd lean && lake env lean --run Checks/Hasse.lean --rank-count 8 5 6)
(cd lean && lake env lean --run Checks/Hasse.lean --rank-diagram 8 5 6)
(cd lean && lake env lean --run Checks/Hasse.lean --residual-count 22 16 2 18)
(cd lean && lake env lean --run Checks/Hasse.lean --regular-count 100)
(cd lean && lake env lean --run Checks/Hasse.lean --regular-diagram 6 3)
(cd lean && lake env lean --run Checks/Hasse.lean --quartic-test 3)
(cd lean && lake env lean --run Checks/Hasse.lean --cubic-pencil-test 2)
(cd lean && lake env lean --run Checks/Hasse.lean --plane-cubic-test 2)
(cd lean && lake env lean --run Checks/Hasse.lean --chain-profile 1 3 2 1)
(cd lean && lake env lean --run Checks/Hasse.lean --summary 1 1000000000000 1)
(cd lean && lake env lean --run Checks/Hasse.lean --dimensions 1 3 2 1)
(cd lean && lake env lean --run Checks/Hasse.lean --tables 1 3 5)
(cd lean && lake env lean --run Checks/Hasse.lean --closed-tables 1 3 3 1)
(cd lean && lake env lean --run Checks/Hasse.lean --closed 1 3 3)
(cd lean && lake env lean --run Checks/Hasse.lean --sharp-count 1 4 10 10)
(cd lean && lake env lean --run Checks/Hasse.lean --closed-profile 1 6 10)
(cd lean && lake env lean --run Checks/Hasse.lean --maxima 19 21 86 88 89)
(cd lean && lake env lean --run Checks/Hasse.lean --closed-dimensions 1 3 3 1)
```

## Cross-checks with Python

Run with assertions enabled. The commands compare independent calculations with the Lean executable. See the [test inventory](checks/README.md).

```sh
python3 -B checks/check_lean.py
python3 -B checks/check_closed.py
python3 -B checks/check_quadratic.py
python3 -B checks/check_dimensions.py
python3 -B checks/check_sharp.py
python3 -B checks/check_profiles.py
python3 -B checks/check_maxima.py
python3 -B checks/check_orbits.py
python3 -B checks/check_summary.py
python3 -B checks/check_chains.py
python3 -B checks/check_tables.py
python3 -B checks/check_quartic.py
python3 -B checks/check_binary.py
python3 -B checks/check_binary_tables.py
python3 -B checks/check_tails.py
python3 -B checks/check_forms.py
python3 -B checks/check_models.py
python3 -B checks/check_common_sources.py
python3 -B checks/check_orders.py
python3 -B checks/check_inverse.py
python3 -B checks/check_recognition.py
python3 -B checks/check_symmetry.py
python3 -B checks/check_quartic_samples.py
python3 -B checks/check_cubic_pencil.py
python3 -B checks/check_plane_cubic.py
python3 -B checks/check_cubic_samples.py
python3 -B checks/check_quaternary_samples.py
python3 -B checks/check_terminal.py
python3 -B checks/check_regular.py
python3 -B checks/check_quaternary_models.py
python3 -B checks/check_quaternary_input.py
python3 -B checks/check_pencil_ranks.py
python3 -B checks/check_rank_diagrams.py
```

## Manuscripts and atlas

The [finite paper](paper/main.tex) reads the sources under [finite orders](topics/finite-orders/). The [second paper](paper/geometry.tex) reads [geometry](topics/geometry/) and [binary forms](topics/forms/). Both use the same preamble, contributions and bibliography. Keep the folder layout below the repository root. Neither PDF build requires the other paper or Lean. The third TeX command reproduces the historical manuscript. Use TeX Live with BibTeX, TikZ and latexmk. Regenerating the atlas requires
Graphviz and a built Lean project.

```sh
(cd paper && latexmk -norc -pdf -halt-on-error main.tex)
(cd paper && latexmk -norc -pdf -halt-on-error geometry.tex)
(cd topics/finite-type/original && latexmk -norc -pdf -halt-on-error main.tex)
python3 -B checks/check_table.py | diff - checks/counts.txt
python3 -B checks/check_hasse.py
python3 -B checks/check_tangent.py
python3 -B checks/atlas.py paper/atlas.html
```
