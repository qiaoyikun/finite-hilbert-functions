# Hilbert functions of finite type over Artinian local algebras

Revised preprint, December 2026. The repository includes the manuscript, its LaTeX sources, proof notes and exact computational checks.

## Overview

Let $A$ be a finite-dimensional commutative unital local algebra over
$\mathbb{C}$ with maximal ideal $\mathfrak{m}$ and residue field $\mathbb{C}$,
and let $H = (1,h_1,\dots,h_e)$, where
$h_i = \dim_{\mathbb{C}} \mathfrak{m}^i/\mathfrak{m}^{i+1}$, be its Hilbert
function. The paper classifies the admissible $H$ for which only finitely many
isomorphism classes occur. The finite cases consist of the field and the
twelve rows of Table 1. Every other admissible sequence has continuum many
realizations.

The proof compares filtered presentations under arbitrary changes of
generators. For example, $(1,3,2)$ has eight classes. Appending any positive
number of ones gives exactly eighteen classes. The number of finite-type
Hilbert functions of length $\ell$ is $\tfrac54\ell+O(\log\ell)$.

Appendix A explains the scope of the computations and the open question
of finer normal forms in the binary cubic drop case.

**Read the paper:** [`paper/main.pdf`](paper/main.pdf)

## Use of AI

The research reported here was carried out mainly by the large language models
**GPT-6.2** and **GPT-6.3**, and the writing was carried out mainly by
**DeepSeek-V4.1-Flash**. The work was done within an agentic workflow that
included automated review rounds and the exact computational checks in
`checks/`. The contribution of the human author was limited to the choice of
the problem and supervision.
The same disclosure appears at the end of the introduction of the manuscript.

## Repository contents

| Path | Contents |
|------|----------|
| `paper/` | LaTeX sources (`main.tex`, `sections/`, `refs.bib`) and the compiled `main.pdf` |
| `notes/` | Detailed source-analysis notes (Parts A–G) on which the manuscript was built, with `Sources.md` on the role and scope of each cited source, and the bibliography |
| `checks/` | Exact computational checks quoted in Appendix A: Macaulay-growth and classification test (`finite_type.py`), exhaustive table enumeration (`check_table.py`), and parameter-family witnesses in Macaulay2 (`witnesses.m2`) and Node.js (`word_check.js`), with their recorded outputs |

## Building the paper

Requires a TeX Live installation with `pdflatex`, `bibtex` and `latexmk`:

```sh
cd paper
latexmk -pdf main.tex
```

The repository already contains the built PDF, so this step is optional.

## Reproducing the computational checks

The scripts need Python 3.9+ (standard library only) and Node.js; Macaulay2 is
needed only for `witnesses.m2`. From the `checks/` directory:

```sh
cd checks

# Classification test on two Hilbert functions
python3 -B finite_type.py 1 2 2 2 1 1          # Continuum
python3 -B finite_type.py 1 2 2 2 1 1 1 1      # Finite (binary quadratic)

# Exhaustive enumeration: output must match counts.txt
python3 -B check_table.py | diff - counts.txt

# Parameter families: both implementations must reproduce witnesses.txt
node word_check.js | diff - witnesses.txt
M2 --no-threads -q --silent --no-prompts --stop --no-debug \
   -e 'pilotOnly=false; load "witnesses.m2"; exit 0' | diff - witnesses.txt
```

See [`checks/README.md`](checks/README.md) for what each computation tests and
for the recorded outputs.

## Status and scope of the repository

- The manuscript gives the current statements and proofs. The notes in
  `notes/` are the source material and may differ in notation and numbering.
- The introduction and Appendix A describe the scope of the literature
  references and the use of standard results.
- The computational checks test selected consequences and examples.
  The general argument is independent of these checks.

## License

- The manuscript and notes (`paper/`, `notes/`) are licensed under the
  **Creative Commons Attribution 4.0 International** license — see [`LICENSE`](LICENSE).
- The programs in `checks/` are licensed under the **MIT** license — see
  [`checks/LICENSE`](checks/LICENSE).

## Citing

The manuscript is currently anonymous. Until a final publication reference
exists, please cite it by title and year:

```bibtex
@misc{hilbertFunctions2026,
  title        = {Hilbert functions of finite type over {A}rtinian local algebras},
  year         = {2026},
  howpublished = {Preprint},
  note         = {Manuscript with LaTeX sources and computational checks}
}
```
