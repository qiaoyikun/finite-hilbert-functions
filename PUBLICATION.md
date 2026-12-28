# Two papers on degenerations of local Artinian algebras

The papers have separate introductions, notation and proofs. Both use the original A4 layout, 11-point type and 1.1-inch margins.

| Paper | Pages including references | Mathematical input |
|---|---:|---|
| [I. Finite degeneration orders](paper/main.pdf) | 20 | The earlier finite-type list, the cited normal-form comparisons and the classification of plane conic pencils |
| [II. Closed orbits and fields of definition](paper/geometry.pdf) | 17 | General orbit and field arguments developed in §§1–3. Only the comparison following Corollary 3.2 invokes the integral representatives from I, Theorem 1.1 |

The [verification record](VERIFICATION.md) connects the two introductions to the full texts and Lean proofs.
The literature reviews are [I, Appendix A](topics/finite-orders/literature.tex) and II, [Appendix A.1](topics/geometry/literature.tex) and [A.2](topics/forms/literature.tex).

## Reading the two papers

Paper I asks which edges occur once there are finitely many vertices. The main cases are in §§4–6. The last section asks how much of the diagram and Hilbert function can be recovered from numerical data.

Paper II asks what can be said even when the set of vertices is infinite. Its general results concern minimal classes, parameter counts and common lower sets. The comparison between affine and projective actions leads to the distinction between choosing a mark and constructing a model.

The finite scalar-tail calculation is I, Proposition 4.2. The general affine order and its field of moduli argument are in II, §4. The former §8 now occupies II, §§2–3 and §§5–6. The two papers make no use of the general modality formula for linear systems. In II, Theorem 3.3 concerns constructibility of the order and valencies.

## Review index

The assessments refer to numbered results in the present texts. A research candidate merits a closer priority check. A mixed result combines earlier work with a possible additional contribution. Tutorial results present known mathematics or short applications. Supporting results provide tools used later. The review used independent AI readings, direct calculations and comparisons with sources. External peer review and claims of priority remain separate questions.

| Evidence | Numbered results | Research candidate | Mixed | Tutorial | Supporting |
|---|---:|---:|---:|---:|---:|
| [Finite orders](topics/finite-orders/AUDIT.md) · I | 19 | 4 | 10 | 3 | 2 |
| [Geometry and fields](topics/geometry/AUDIT.md) · II, §§1–3 | 7 | 2 | 2 | 2 | 1 |
| [Binary diagrams and descent](topics/forms/AUDIT.md) · II, §§4–6 | 6 | 1 | 4 | 1 | 0 |
| **Total** | **32** | **7** | **16** | **6** | **3** |

## 1. Which Hilbert functions have finite type?

**Tutorial and foundation.** The [earlier project](https://github.com/qiaoyikun/finite-hilbert-functions/tree/49cbec5543406640528fc54a4d669245a33557b9) already states the full list. The [pinned companion, Theorems A.1 and 14.1](https://github.com/qiaoyikun/hilbert-modality-one/tree/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/manuscript) handles modality zero and one. Its [notices](https://github.com/qiaoyikun/hilbert-modality-one/blob/efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db/NOTICES.md) describe the material adapted from the earlier project. Paper I takes exhaustiveness as an input.

[Loginov, Theorem 1](https://arxiv.org/pdf/1410.5654) treats the homogeneous two-generator setting. The broader question includes nonlinear coordinate changes and arbitrary embedding dimension. [Chertolyas, HSE thesis record](https://www.hse.ru/en/edu/vkr/928677319) concerns this classification. Both the English and [Russian university records](https://www.hse.ru/edu/vkr/928677319) identify the aim, with no accessible full text in those records. The extent of overlap is unresolved. The earlier project also gives the counts in F1–F3, F5, F6, F9 and F10.

**Reader route.** [Historical proofs](topics/finite-type/) → [current Table 1](topics/finite-orders/sec01-intro.tex) → [Lean assembly](lean/FiniteHilbert/Classification.lean).

## 2. What are the classes and covers at fixed H?

**Primary research.** The strongest case for a contribution is the uniform result over all finite rows, especially the unbounded families, with all covers, orbit dimensions, chain data and numerical reconstruction. At fixed algebra length the two counts determine the order. One count and two of length, closed law-orbit dimension and closed automorphism dimension recover the function. See [§7](topics/finite-orders/sec07-counting.tex).

**A concrete comparison at length eight.** For $H=(1,3,2,1,1)$, [Cartwright–Erman–Velasco–Viray, Lemmas 4.6–4.8 and Table 4.1](https://msp.org/ant/2009/3-7/ant-v3-n7-p02-p.pdf#page=21) leave the containment of the smaller family undecided. In the presentation space the two orbit closures have dimensions 12 and 11. On the first, $\dim(\operatorname{Soc}A\cap\mathfrak m^2)=2$. It is one at the generic class of the second. A kernel dimension cannot fall on specialization. The smaller closure therefore does not lie in the larger. Their intersection is the irreducible ten-dimensional closure of $B_2$. [The proof](topics/finite-orders/dimensions.tex) also covers every positive tail. This answers the comparison in that paper. A later independent resolution remains possible.

**Worked examples with predecessors**

| Example | What was already available |
|---|---|
| Stretched algebras F2 | [Elias–Valla, §3](https://arxiv.org/pdf/0709.3182) give structure theorems for stretched algebras. Keep the rank chain as an introduction. |
| Length at most six | [Poonen, Table 1](https://math.mit.edu/~poonen/papers/dimension6.pdf) gives the local classes. [Kaygorodov–Lopes–Popov, Theorem 2 and Figure B](https://arxiv.org/pdf/1907.00685) give the five-dimensional commutative associative nilpotent degeneration graph. Adjoin a unit and restrict to a fixed Hilbert function to compare at length six. |
| Ternary pencils and their polars | [Abdallah–Emsalem–Iarrobino, §3](https://arxiv.org/pdf/2110.04436) and [Goel, §2.2](https://arxiv.org/pdf/2310.18571) give earlier orbit data. |
| Two components for $(1,3,2,1)$ | [Cartwright–Erman–Velasco–Viray, Theorem 3.5 and Proposition 4.3](https://msp.org/ant/2009/3-7/ant-v3-n7-p02-p.pdf#page=14) include this presentation locus. Compare the full order and the extension to arbitrary positive tails separately. |

The [classification proof](lean/FiniteHilbert/Classification.lean) maps labels to actual unmarked classes. The [atlas](paper/atlas.html) illustrates selected indices. It cannot substitute for the quantified results.

## 3. What survives in infinite diagrams?

**Research with standard foundations.** Prioritize sharp equality cases, common boundaries and parameter loss in chains. Shifted representatives combine standard Borel geometry with the fixed-function argument. In particular, every infinite diagram has a vertex with continuum many incoming covers. The proof combines finiteness of closed classes with the smallest orbit dimension carrying infinitely many classes. See [paper II, §§2–3](paper/geometry.pdf) and [the Lean argument](lean/FiniteHilbert/InfiniteDiagrams.lean).

**Tutorial.** The correspondence between strong stability and Borel invariance in characteristic zero is standard, as reviewed by [Alberelli–Lella](https://msp.org/jsag/2019/9-1/jsag-v9-n1-p01-s.pdf). Separate the fixed-function argument with nonlinear substitutions from that background. For constructible equivalence relations, [Marker, Theorem 7.1, attributed to Poizat](https://library2.msri.org/books/Book39/files/marker.pdf#page=19) gives elimination of imaginaries over algebraically closed fields. Existence of constructible codes is therefore classical. The paper constructs them via finite sets of laws and tracks their fields. It does not assert the existence of a global geometric quotient.

## 4. What changes when one marks a point?

The [binary orbit boundary](topics/forms/binary.tex) uses the classical argument of [Aluffi–Faber, Proposition 2.1](https://arxiv.org/pdf/alg-geom/9205005#page=6). The calculations of common sources, order recovery and the affine comparison deserve separate attention. For [descent](topics/forms/descent.tex), compare [Bresciani, Lemmas 21 and 26, Theorem 33 and Proposition 34, journal numbering](https://doi.org/10.1016/j.jalgebra.2024.02.021) on reduced divisors. The two algebra problems require a model on the split projective line. The questions to compare most carefully are the cost of choosing an original support point up to projectivity, and the criterion for a multiplicity pattern to guarantee descent for every divisor of that pattern.

## Checks on the revised arguments

- The finite branch of the scalar-tail argument uses transitivity on triples for the final cubic. Longer tails reduce to affine polynomials of degree at most two. The comparison in paper II allows arbitrary degree and gives the full boundary calculation.
- In the F3 recognition test one needs the lower bound $z\ge i(i-1)+2$. Equality in $z=(i-1)(d-1)$ alone also holds for $(1,2,2)$.
- On an irreducible presentation locus a dense family of conjugates requires $p=P$ and $d_k=\dim Y_H-P$. The calculation uses the open stratum only. For $(1,2,1)$ both ranks are rational but only rank two is dense.
- In the descent calculation the factor under a projectivity must be independent of the conjugate ordered data. The product over the stabilizer orbit in II, Theorem 6.2 establishes this. In the quartic calculation the substitutions in the multiplication table and the dual polynomial act on different variables.

## Release and scope of review

The two papers are anonymous preprints. [Version v2026.12](https://github.com/qiaoyikun/finite-hilbert-functions/releases/tag/v2026.12) includes the papers, statement guides, shared Lean library, atlas and editable sources. See the [citation entries](CITATION.bib), [contributions and licence terms](README.md#contributions-and-license) and [verification record](VERIFICATION.md).

The reviews above assess mathematical arguments and their relationship to the literature. They do not establish priority or constitute external peer review. In particular, the comparison with the Chertolyas thesis is limited to its public abstract. The [reproduction instructions](BUILD.md) distinguish the Lean proofs from the numerical and editorial checks.

## Questions suitable to leave open

These are directions beyond the current proofs. Each needs its own literature check before being described as an open problem.

- Compute explicit orders for further nonterminal positive-modality families and sharper modality formulas beyond the companion’s lower bounds.
- Compute degenerations between different Hilbert functions at fixed length for additional families. Compare [Koncki–Rimányi, §§8–9](https://arxiv.org/pdf/2607.16022) for the existing general framework.
- Classify distinct forms of one complex algebra over a specified field, beyond deciding existence. Study which classification and dimension statements survive in positive characteristic.
