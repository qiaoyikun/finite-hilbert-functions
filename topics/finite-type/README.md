# 1. Which Hilbert functions have finite type?

[All topics](../../README.md) · [Literature and priorities](../../PUBLICATION.md) · [Reproduction](../../BUILD.md)

**Proof and literature review** · [Earlier and current results](../finite-orders/AUDIT.md)

**Tutorial and foundations.** Start with the field and Table 1 of the [main paper](../../paper/main.pdf). Finite type means that at least one and only finitely many unmarked isomorphism classes realize the function. We consider all local complex algebras with the given Hilbert function, including filtered ones.

The [earlier version](https://github.com/qiaoyikun/finite-hilbert-functions/tree/49cbec5543406640528fc54a4d669245a33557b9) contains a direct proof. The [companion](https://github.com/qiaoyikun/hilbert-modality-one/tree/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db) adapts earlier material and gives a geometric classification through modality one. The current proof imports its finite list. The [assembly theorem](../../lean/FiniteHilbert/Classification.lean) identifies the rows with actual classes. Use [finite_type.py](../../checks/finite_type.py) for a numerical check.

## Historical sources

The [complete LaTeX source of the earlier paper](original/main.tex)
is preserved from commit `49cbec5`. Compile it in `topics/finite-type/original/` with
`latexmk -norc -pdf main.tex`. That paper gives a direct proof of the
finite-type classification. The proof notes below document its development.
They use the earlier numbering and occasionally different parameters.

The [finite paper](../../paper/main.pdf) gives the class counts and Hasse
diagrams. Its driver and bibliography are in [paper/](../../paper/). The current [classification and counts](../finite-orders/) have their own source files.
For the revised classification, see Theorem A.1 of the [modality-one paper](https://github.com/qiaoyikun/hilbert-modality-one/blob/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/manuscript/main.pdf) and its [proof index](https://github.com/qiaoyikun/hilbert-modality-one/blob/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/companion/Reader.lean). The [Lake pin](../../lean/lakefile.toml) selects this same revision, `efa7e35`.

| File | Contents |
|------|----------|
| `proofs/A.md` | Statement, basic cases and count |
| `proofs/B.md` | Two generators and one quadratic relation |
| `proofs/C.md` | Two generators with a full quadratic layer |
| `proofs/D.md` | Two quadratic outputs in higher dimension |
| `proofs/E.md` | Higher dimensions and the general reduction |
| `proofs/F.md` | Three generators with a binary quadratic layer |
| `proofs/G.md` | Three generators and one or two quadratic relations |
| `Sources.md` | The role and scope of each cited source, and what each source is and is not used for |
| `references.bib` | Bibliography (the earlier paper) |

The original computational checks in [`checks/`](../../checks/) use the labels of these
notes, and the output files `counts.txt` and `witnesses.txt` refer to their proof
parts and section numbers.
