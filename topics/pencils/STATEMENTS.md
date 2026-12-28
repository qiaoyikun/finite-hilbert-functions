# Symmetric pencils in Lean

[Topic guide](README.md) · [Notation and classification](../../lean/STATEMENTS.md) · [Proof locations](../../lean/README.md)

- [Congruence and four variables](#congruence-and-four-variables)
- [Regular pencils in arbitrary size](#regular-pencils-in-arbitrary-size)
- [Collisions and counting](#collisions-and-counting)
- [Cyclic pencils](#cyclic-pencils)
- [Singular pencils and ranks](#singular-pencils-and-ranks)
- [Named diagrams](#named-diagrams)

## Congruence and four variables

**One change of variables from two.** Let $B:V\times V\to W$
and $C:V'\times V'\to W'$ be symmetric bilinear maps over an
algebraically closed field of characteristic different from two,
with finite-dimensional source spaces. If $u,v:V\to V'$ and
$w:W\to W'$ are linear isomorphisms and
$$
 wB(x,y)=C(ux,vy),
$$
there is a linear isomorphism $g$ with $wB(x,y)=C(gx,gy)$.
The output change $w$ is preserved, even if every scalar member
of the system is singular.

Indeed $T=vu^{-1}$ is self-adjoint for $C$. It has a square root
$S$ polynomial in $T$, hence also self-adjoint, and $g=Su$ works.
To see the polynomial assertion, construct $s^2=X$ modulo any
polynomial nonzero at zero. Given $s^2-X=fh$, lift from $f$ to
$(X-a)f$ by adding $cf$ to $s$. Choose $c$ to make
$h+2cs+c^2 f$ vanish at $a$. If $f(a)\ne0$ one can prescribe a
square root of $a$ there. Otherwise $s(a)^2=a\ne0$, so the condition
is linear with nonzero slope. Apply this to the characteristic polynomial.

Consequently the isomorphism problem for $H=(1,n,q)$ is exactly
ordinary tensor equivalence of the symmetric multiplication maps,
allowing independent changes in both inputs.

See `Congruence.square_mod`, `Congruence.polynomial_root`, `Congruence.symmetrize`, `SymSq.class_tensor`.

**Regular systems of quadrics.** Write $B_\ell(x,y)=\ell(B(x,y))$.
If $C_a$ is nonsingular, a prescribed output change $w$ lifts to
a congruence between $B$ and $C$ iff $B_{aw}$ is nonsingular and
one linear isomorphism $u$ intertwines
$$
 B_{aw}^{-1}B_{\ell w}\quad\text{and}\quad C_a^{-1}C_\ell
 \qquad(\ell\in (W')^*).
$$
These are operators on the input spaces, with each bilinear form
read as a map into the dual. For the converse choose the second
input independently by the requirement
$C_a(ux,vy)=B_{aw}(x,y)$. Intertwining now gives the same identity
for every $\ell$, and the square-root lemma makes the two input maps
equal. This reduces isomorphism of regular systems to simultaneous
similarity, without choosing normal forms for any of the forms.

See `Congruence.ratio_change`, `Congruence.simultaneous`, `SymSq.regular_classes`.

**Regular pencils.** Fix two independent quadrics $B_0,B_1$ on
a finite-dimensional space and suppose $B_0$ is invertible. Set
$T=B_0^{-1}B_1$, and similarly $S=C_0^{-1}C_1$ for another pencil.
The two algebras are isomorphic exactly when, for some scalars
$a,b,c,d$ with $ad-bc\ne0$ and a linear isomorphism $u$,
$$
 u(cI+dT)=Su(aI+bT).
$$
There is no extra nonsingularity test. A vector in the kernel of
$aI+bT$ would also belong to that of $cI+dT$, so it must vanish.
Thus this is the usual projective change of coordinate on similarity
classes, including pencils with nontrivial Jordan blocks.

See `RegularPencil.Fraction.injective`, `RegularPencil.classification`, `RegularPencil.class_iff`.

**Lifting a partial isomorphism.** Let $A:U\to W$ and $B:V\to W$
be surjective linear maps over any field, with $\dim U=\dim V<\infty$.
On any subspace $M\le U$, an injective linear map $j:M\to V$ with
$Bj=A|_M$ extends to an isomorphism $f:U\to V$ with $Bf=A$.

To start, correct an arbitrary extension using a right inverse of $B$.
Take such an extension of largest rank. If $0\ne x\in\ker f$, then
$x\notin M$. Choose $y\in\ker B$ outside the image of $f$, which is
possible since $Bf$ is onto and $f$ is not. Add $y\ell$ to $f$,
where $\ell$ vanishes on $M$ and $\ell(x)=1$. This preserves both
requirements and strictly increases the image. As a consequence,
similarity of two endomorphisms of equal-sized spaces follows from
similarity on their images.

See `LinearLift.extend`, `LinearLift.on_image`.

**A rank test for similarity.** Two endomorphisms $T,S$ of
$n$-dimensional spaces over an algebraically closed field are similar
iff the ranks of $(T-tI)^j,(S-tI)^j$ agree for every scalar $t$
and $1\le j\le n$. Choose an eigenvalue $a$ of $T$ and pass to the
images of $T-aI,S-aI$. At $a$ the restricted ranks are the old
ranks shifted by one place. At any other $t$ the nullities are
unchanged because $\ker(T-tI)^j\subseteq\operatorname{im}(T-aI)$.
The same tests therefore work on two smaller spaces. Lift the
resulting isomorphism by the preceding lemma. This argument
requires neither a choice of Jordan bases nor a separability
hypothesis on the characteristic polynomials.

See `Operator.part_same`, `Operator.part_other`, `Operator.similar_iff`.

**Complete projective rank invariant.** Set
$R_T(x,y,j)=\operatorname{rank}((xI+yT)^j)$.
Two regular pencils of size $n$ have isomorphic algebras iff some
$a,b,c,d$ with $ad-bc\ne0$ satisfy
$$
 R_T(xa+yc,xb+yd,j)=R_S(x,y,j)
 \qquad (x,y\in K,\ 1\le j\le n).
$$
In the forward direction the matrix multiplying the transformed
operator is a power of $aI+bT$, which commutes with $cI+dT$ and
is invertible. Conversely the test at $(1,0,1)$ ensures
invertibility, so $(aI+bT)^{-1}(cI+dT)$ has the shifted ranks of $S$
and is similar to it. Only $(1,0,1)$ and $(-t,1,j)$ are needed.

See `RegularPencil.RankChange.realize`, `RegularPencil.projective_iff`, `RegularPencil.ranks_iff`, `RegularPencil.all_powers_iff`, `RegularPencil.dual_ranks_iff`.

**Five singular members in dimension at most four.** Let $A,B:V\to V^*$
be symmetric and $\dim V\le4$. Suppose that at five distinct scalars
$t_i$ there are vectors $x_i$ with $Ax_i=t_i Bx_i$ and $Bx_i\ne0$.
Then there are $x,y$ with
$$
 Ax=0,\quad By=0,\quad Bx=Ay\ne0 .
$$
In particular every member is singular. If there is a common radical
this conclusion about singularity holds directly.

Here is the dimension argument. Distinct $x_i$ are pairwise
orthogonal for both forms. In a dependence among the five, at
least two coefficients are nonzero, say those at $i,j$. It follows
that $Bx_i,Bx_j$ annihilate the span of all five vectors. If these
two covectors were independent, that span would have dimension at most
two. Yet $x_i,x_j,x_k$ are independent for any third index $k$, by
applying $A-t_k B$ to a relation. Thus we may rescale the second of
the two vectors to have the same $B$-image as the first. Take $y$
to be their difference divided by $t_i-t_j$ and set $x=x_i-t_i y$.
The argument works over any field with five distinct parameters.

**The singular block.** Let $2$ be invertible. Given
$Ax=By=0$, $Bx=Ay=L\ne0$, choose $e$ with $L(e)=1$.
Replacing $e$ by $e-\frac12 B(e,e)x-\frac12 A(e,e)y$ makes
both its squares vanish. Then $e,y,x$ span a block on which the pair
takes the values $(2uv,2uw)$ at $ue+vy+wx$. The three covectors
$L,Ae,Be$ give its coordinates. Their common kernel is orthogonal
to the block for both forms. In dimensions three and four this leaves
zero or one further variable, respectively.

**No-common-radical singular pencils.** Over any infinite field of
characteristic different from two, with zero common radical, an
everywhere singular pencil in dimension three or four has, up to
simultaneous basis changes in inputs and output, just one possible
class per dimension. The respective diagonal values can be written
$$
 (2uv,2uw),\qquad (2uv+z^2,2uw).
$$
Indeed the last two coefficients, a vector $d$, are nonzero in
dimension four. Any invertible output change sending $d$ to $(1,0)$
is absorbed by the same input change on $(v,w)$. In particular the
form $(uv+z^2,uw+fz^2)$ is independent of $f$ up to equivalence.
Subtract $f$ times the first generator and send $w$ to $w-fv$.

**A concrete fourth-variable representative.** Use radical basis
$u,v,w,z,p,q$ and define the nonzero products by
$uv=z^2=p,\ uw=q$, with commutativity. The Hilbert function is
$(1,4,2)$. Both output coordinates occur, there is no common radical
in degree one, and the two forms have a linear kernel vector.
Consequently this class represents every essential singular pencil
in the diagram. Its dual gives a class at $(1,4,8)$.

**Rectangular changes in a quadratic system.** For symmetric maps
$A:\operatorname{Sym}^2 U\to W$ and $B:\operatorname{Sym}^2 V\to Z$
write $A\rightsquigarrow B$ when the law of $B$ lies in the
Zariski closure of the laws of
$$
 (x,y)\longmapsto g A(fx,fy),\qquad f:V\to U,\quad g:W\to Z .
$$
The maps may be arbitrary. This relation is transitive, and in equal
input and output dimensions it agrees with degeneration of the
corresponding radical multiplications. The proof inserts the generators
and projects the product onto the output space. These operations are
linear on laws. Conversely square input and output changes can be
perturbed to invertible ones by subtracting the same generic scalar
multiple of the identity. This costs no surjectivity or nondegeneracy
assumptions on the intermediate systems.

**Adding unused generators.** For $0<n\le m$ and $q>0$, adjoining
$m-n$ generators that annihilate the entire radical embeds the
specialization order at $(1,n,q)$ as a lower set at $(1,m,q)$.
It preserves and reflects covers. Its image is exactly the classes
for which the common radical of the quadrics has dimension at least
$m-n$, equivalently the socle of the local algebra has dimension at
least $q+m-n$.

Indeed, precomposition with any surjection onto the first space
gives a system equivalent in both directions for the rectangular
relation, using a linear section. For a system $B$ on $m$ generators
the rank of $x\mapsto B(x,-)$ is $m+q$ minus the radical annihilator
dimension. This rank can only decrease under degeneration. If it is
at most $n$, factor the operator through an $n$-dimensional space.
The resulting system on $n$ generators recovers $B$ on pullback.

**Singularity is closed.** Suppose that every output functional
gives a degenerate form on the input space of a quadratic system.
This property persists under rectangular restriction in the same
input dimension, with any number of outputs, and under specialization
of algebra classes. A singular input substitution already has a
kernel. An invertible one transports a kernel for the pulled-back
functional. Each resulting determinant is polynomial in the law.
In particular the singular pencils give a lower set in each order.

**Restricting the essential singular pencil.** Let $E_i$ for
$0\le i\le7$ denote the eight ternary classes in the order
$O_1,O_2,O_3,O_4,O_5,O_7,O_6,O_8$, with an extra annihilating
generator. Write $D$ for the essential singular pencil in four
variables. The singular locus consists of the eight $E_i$ together
with $D$, and $D$ specializes to $E_1$. Indeed, the substitution
$(u,v,w,z)=(x,x/2,y/2,z)$ gives $(x^2+z^2,xy)$, the second
ternary representative with its outputs interchanged.

**A discriminant obstruction.** The essential singular quaternary
pencil $D$ does not specialize to $E_0$. On restriction to any
three-dimensional input, write the original coordinates as
$u,v,w,z$. The polar matrix for a member with coefficients $c,d$
has determinant
$$
 -8c\,\det(u,cv+dw,z)^2.
$$
Thus every output substitution yields a binary cubic with zero
discriminant, a polynomial condition preserved by taking limits.
The first ternary representative has three distinct roots. Consequently
$D$ specializes to every $E_i$ except $E_0$.

**The nine singular classes.** Both $H=(1,4,2)$ and $H=(1,4,8)$
have a lower set of nine singular pencil classes, using the output
pencil and the relation pencil respectively. Their ten covers, all
covers in the full order, are
$$
  D,E_0\longrightarrow E_1,\quad E_1\longrightarrow E_2,E_3,\quad
  E_2\longrightarrow E_4,\quad E_3\longrightarrow E_4,E_5,\quad
  E_4\longrightarrow E_6,\quad E_5,E_6\longrightarrow E_7.
$$
No comparison between $D$ and $E_0$ holds. All arrows are oriented
from a class to a strict specialization.

**Block sizes without a choice of basis.** For an endomorphism
$T$ of a finite-dimensional vector space over an algebraically closed
field there is a list of pairs $(a_i,m_i)$, unique up to permutation,
with $m_i>0$, $\sum m_i=\dim V$, satisfying
$$
  \dim\ker(T-tI)^j=\sum_{a_i=t}\min(j,m_i)
  \qquad(t\in K,\ j\ge0).
$$
To construct the list, pick an eigenvalue $t$ and pass to the image
of $T-tI$. Lengthen each block at $t$ by one and add blocks of
length one until their number is $\dim\ker(T-tI)$. All other
parts are unchanged. Successive differences of nullities count
blocks at $t$ of length greater than $j$. This also proves uniqueness.

**Projective block criterion.** For regular symmetric pencils,
choose the first member invertible and take the block list of its
ratio with the second. The two classes agree exactly when one list
is obtained from the other by permuting the blocks and changing every
eigenvalue by the same fractional transformation
$$
  x\longmapsto\frac{c+dx}{a+bx},\qquad ad-bc\ne0.
$$
The denominator must avoid the recorded eigenvalues. All lengths
are retained, even when several blocks have the same eigenvalue.
For a member $(r,s)\ne(0,0)$ the nullity of $(rI+sT)^j$ is
$\sum_{r+sa_i=0}\min(j,m_i)$. This converts the rank criterion
into the list comparison and gives the same test for dual classes.

**A symmetric model for a single block.** On $K^m$ let
$N(x_0,\ldots,x_{m-1})=(x_1,\ldots,x_{m-1},0)$. The operator
$tI+N$ has shifted nullity $\min(j,m)$ at $t$ and zero at every
other scalar. The form $B(x,y)=\sum_{i+j=m-1}x_i y_j$ is
nondegenerate, symmetric, and makes this operator self-adjoint.
These assertions hold over any field.

**Symmetric realization.** Every finite list of positive block
lengths and eigenvalues is realized by a self-adjoint operator
for a nondegenerate symmetric form. Use the orthogonal sum of the
anti-diagonal models. In particular, over an algebraically closed
field every endomorphism is self-adjoint for some nondegenerate
symmetric bilinear form. The two forms $B$ and $B(T-,-)$ are
independent precisely when $T$ is nonscalar.

**Admissible lists.** For the Hilbert function $(1,n,2)$, a block
list of size $n$ is admissible exactly when all lengths are positive
and no eigenvalue supports $n$ blocks. Indeed the missing case is
a scalar ratio. The condition is equivalent to surjectivity of the
multiplication when the first member is invertible. For every
admissible list the symmetric realization therefore gives an actual
algebra with this Hilbert function.

**Moduli of regular pencils.** In any number of variables $n$,
the regular classes at $(1,n,2)$ are in bijection with admissible
lists of size $n$ modulo simultaneous fractional transformation and
permutation. A class is regular exactly when it has a representative
with first member invertible. Together with the singular lower set
this partitions the entire specialization order. In four variables
duality identifies the regular complement at $(1,4,8)$ with the
same quotient.

**Two numerical invariants for block lists.** Put
$$
  b=\sum_i m_i^2,\qquad
  e=\sum_{i,j:\,a_i=a_j} m_i m_j.
$$
Both are invariant under projective matching. The second is the
sum of the squares of the total multiplicities of the eigenvalues.
For total size four the values $4,6,8,10,16$ distinguish the
partitions $1111,211,22,31,4$. In the repeated-root cases, the
ordered pair $(b,e)$ will distinguish the classes.

### Segre labels in four variables

**The twelve discrete regular classes in four variables.** In
Segre notation parentheses group blocks sharing an eigenvalue.
Use $0,1,2$ for the successive distinct eigenvalues. All these
lists are admissible and have different scores $(b,e)$.

| Index | Segre symbol | $b$ | $e$ |
| ---: | :--- | ---: | ---: |
| 0 | $211$ | 6 | 6 |
| 1 | $31$ | 10 | 10 |
| 2 | $22$ | 8 | 8 |
| 3 | $(11)11$ | 4 | 6 |
| 4 | $4$ | 16 | 16 |
| 5 | $(21)1$ | 6 | 10 |
| 6 | $2(11)$ | 6 | 8 |
| 7 | $(31)$ | 10 | 16 |
| 8 | $(11)(11)$ | 4 | 8 |
| 9 | $(111)1$ | 4 | 10 |
| 10 | $(22)$ | 8 | 16 |
| 11 | $(211)$ | 6 | 16 |

**Exhaustion for a repeated root.** In size four, every admissible
list is projectively equivalent to one of the twelve listed records
or has four distinct roots. First permute the lengths to one of
$4,31,22,211,1111$. In the last case group the equal entries,
discarding the scalar possibility. For support of size at most three,
a projectivity sends the distinct eigenvalues, in the order used in
the table, to $0$, then $1$, then $2$. Thus there is exactly one
repeated-root class for each displayed score.

**Comparison with binary forms.** For a tuple $u$ with $d$
distinct entries, let $S(u)$ consist of $(u_i,1)$ for every $i$.
A projective match from $S(u)$ to $S(v)$ is equivalent to a
permutation of the entries of $v$ and a projectivity taking each
$u_i$ to the corresponding entry of $v$. Thus it is equivalent to
equality of the associated binary-form classes. In degree four the
score of $S(u)$ is $(4,4)$, different from all twelve discrete
regular classes.

**The four distinct roots and the quartic parameter.** The simple
quaternary pencils are indexed bijectively by the regular quartic
parameters $t\in\mathbb P^1(\mathbb C)\setminus\{-27/64\}$.
Here a finite parameter is written as $\mathrm{some}(t)$, and the
remaining point as $\mathrm{none}$. The quartic diagram identifies
this stratum intrinsically as the maximal vertices with exactly one
outgoing cover. Indeed the multiplicities of a maximal quartic are
either $1,1,1,1$, giving only the $3+1$ target, or $2,1,1$, giving
both $3+1$ and $2+2$. Only $-27/64$ has the second behavior.

**All quaternary pencils.** The classes at each of $(1,4,2)$
and $(1,4,8)$ admit a bijective labelling by the disjoint union
$$
 \{0,\ldots,11\}\;\sqcup\;\{0,\ldots,8\}\;\sqcup\;
 (\mathbb P^1(\mathbb C)\setminus\{-27/64\}).
$$
The first summand consists of regular pencils with a repeated
root, the second of singular pencils, and the last of regular
pencils with four distinct roots. The complement of the last
family has exactly $21$ classes. Corresponding vertices in the
two labellings are dual.

**Determinant of a block list.** If $L=((a_i,m_i))$ records $T$ then
$$
 \det(rI+sT)=\prod_i(r+sa_i)^{m_i}.
$$
This uses triangularity of the single-block matrix and multiplicativity
of the determinant on direct sums. For a regular pencil the binary determinant
is this product times the determinant of the first, invertible member.

**Specialization tests on the space of quadratic laws.** For
two classes of the same size, every polynomial vanishing at all
quadratic representatives of the first also vanishes at all such
representatives of its specializations. It suffices to check
invertible pullbacks. For polynomial functions $F_i,D$ of the
law, every polynomial identity on the tuple $(F_i/D)$ is
preserved between representatives on the open chart $D\ne0$.

**The determinant roots of a pencil.** Write $u=(u_1,\ldots,u_n)$
for the eigenvalues in a block list repeated with their block
lengths. Then $\prod_i(r+su_i)$ is its determinant product.
A change of generators in the regular chart applies a single
projectivity to this tuple. In particular, the first form being
nonsingular implies that every denominator is nonzero.

**The determinant order map.** If a regular pencil specializes
to a regular pencil in the algebra order, the determinant binary
forms specialize in their own order. This holds in every size $n\ge2$.
On a chart where the leading coefficient is nonzero, the elementary
symmetric coordinates of the roots are ratios of polynomial functions
of the law, with the leading coefficient as common denominator.
Lifting an unordered limit to an ordered limit gives the assertion.

### Determinant strata

**Determinant strata in size four.** Number the four multiple-root
quartics by $0,1,2,3$ for $4,31,22,211$, respectively. The images
of $R_0,\ldots,R_{11}$ are $3,1,2,3,0,1,2,0,2,1,0,0$.
A specialization between them must go down the diamond $3>1,2>0$.
A simple pencil can specialize among regular pencils only to itself
or to types $31$ and $4$ of the determinant. No such specialization
into a simple pencil can start at a multiple-root pencil.

**Why the two scores stop at dimension four.** There are two regular
classes for $(1,5,2)$ with block lists $((21),(11))$ and $(2,(111))$.
Both have score $(7,13)$, but a projectivity must preserve the total
multiplicity at the unique block of length two. This multiplicity is
three in the first list and two in the second.

**Reading chains on a fixed four-dimensional space.** For each
partition of four, concatenation transports the direct sum of the
standard Jordan shifts to a single coordinate formula. Suppose
$J$ is the latter formula for a block list $L$. For a pencil $(A,B)$
with $A$ invertible it suffices to give an invertible matrix $E$
with $A(EJx,y)=B(Ex,y)$ for every $x,y$ to certify the block list.
No eigenvectors in the specialized fibre have to be limits of
eigenvectors in the general fibre.

**Pencils with moving eigenvalues.** With at most three distinct
eigenvalues the position of the support is immaterial. A certificate
for a block list therefore proves membership in the orbit of $R_i$
once the two scores agree with row $i$. With four distinct eigenvalues
the quartic parameter must be retained.

**Specialization by a curve of symmetric products.** Let $A(t)$ be
a symmetric bilinear map of two fixed complex vector spaces, with
polynomial coefficients. If its law has class $a$ outside a finite
set of parameter values, every value where it has the prescribed
Hilbert function gives a class below $a$. Only membership of the
special fibre and the cofinite family in the indicated orbits is
required.

**A two-dimensional block.** For the hyperbolic pairing
$H(x,y)=x_0y_1+x_1y_0$ the matrix
$T=\left(\begin{smallmatrix}a&c\\ b&a\end{smallmatrix}\right)$
is self-adjoint. For $b=t^2,c=1$ and $t\ne0$ its eigenvalues
are $a-t,a+t$, both simple. For $b=0,c\ne0$ it is one Jordan
block at $a$. For $b=c=0$ it gives two one-dimensional blocks at
$a$. These are polynomial deformations for the same first pairing.

**Orthogonal sums.** For the first member $H\oplus H$, use a
second member obtained from any two of the preceding pieces.
The block list is the concatenation of the two lists, and varying
all six entries polynomially gives a polynomial family of laws.

**Five block splittings.** In the four-variable order the
comparisons $R_0\to R_3$, $R_2\to R_6$, $R_5\to R_9$,
$R_6\to R_8$, $R_{10}\to R_{11}$ are obtained by replacing one
length-two block by two length-one blocks at the same eigenvalue.
Here and in the next constructions the arrows initially assert
specialization. The cover assertion requires exclusion of intermediate
classes.

**Five root collisions of two-dimensional summands.** Let $P(t)$
denote the two-dimensional ratio with diagonal $t/2$ and off-diagonal
entries $1,t^2/4$. For $t\ne0$ its eigenvalues are $0,t$ and $P(0)$
is a single length-two block at zero. Moving one or both summands
gives $R_0\to R_2$, $R_3\to R_5$, $R_3\to R_6$, $R_8\to R_{10}$
and $R_9\to R_{11}$. The auxiliary root $1$ requires omitting
$t=1$ where it coincides with $t$.

**Coordinates for moving symmetric pencils.** Use the ten entries
on and above the diagonal to specify a symmetric $4\times4$ matrix.
In the associated bilinear form the off-diagonal coefficient of
$x_i y_j+x_j y_i$ is the matrix entry itself. In the square, the
coefficient of $x_i x_j$ is twice that entry. Two such rows give
a pencil and polynomial entries give a polynomial family.

**A length-three chain with moving diagonal.** On the first three
coordinates take the upper bidiagonal matrix with diagonal $a,b,c$
and superdiagonal $1,1$, and on the last coordinate take $d$.
A nonsingular symmetric pairing making it self-adjoint is
$$
 \begin{pmatrix}
 (a-b)(a-c)&a-c&1\\
 a-c&1&0\\1&0&0
 \end{pmatrix}\oplus(1).
$$
This supplies a polynomial section even when the three roots merge.
For $a=b=0,c=t\ne0$ the block list is $(0,2),(t,1),(d,1)$.
For pairwise distinct $a,b,c$ all four blocks are singletons.
In both assertions $d$ may equal any of the other roots.

**Three collisions with a length-three target block.** Put
$a=b=0$, $c=t$ in the preceding family. With $d=1,0,t$,
respectively, this gives the comparisons $R_0\to R_1$,
$R_5\to R_7$ and $R_6\to R_7$. Only the first of these
requires excluding $t=1$ in addition to $t=0$.

**Specialization of every simple parameter.** For four distinct
numbers $u_i$, put $h_i(t)=t-u_3+u_i$ and $D(t)=h_0h_1h_2$.
Use the projectivity
$$ z\longmapsto tD(t)/(t-u_3+z) $$
away from the finitely many exceptional values. After cancellation
the images are $th_1h_2,th_0h_2,th_0h_1,D(t)$. In the three-chain
family these specialize to $0,0,0,D(0)$, with $D(0)\ne0$. Hence
every $G_s$ specializes to $R_1$. This includes the parameter at
infinity.

**Four roots at one point.** For the upper bidiagonal matrix with
diagonal $0,0,c,d$ and unit superdiagonal take the first member
$$
 A(c,d)=\begin{pmatrix}
 0&cd&-d&1\\
 cd&-c-d&1&0\\
 -d&1&0&0\\
 1&0&0&0
 \end{pmatrix}.
$$
It has determinant one, and the matrix is self-adjoint for this
pairing. With $(c,d)=(0,t)$ or $(t,t)$ the general block list is
respectively $31$ or $22$, while at $t=0$ it is $4$. These
families prove $R_1\to R_4$ and $R_2\to R_4$.

**Splitting a length-three block.** For the first member
$2x_0x_1+x_2^2+x_3^2$ use the second member
$x_1^2+2t x_1x_2+x_3^2$. The vector $e_1$ generates a chain of
length three when $t\ne0$. It generates a chain of length two
at zero, where $e_2$ supplies a separate block. Thus $R_1\to R_5$.

**Splitting the length-four block.** Keep the pairing
$2x_0x_2+x_1^2+x_3^2$ and take as second form
$2x_1x_2+t(x_1+\mathrm i x_3)^2$. At $t\ne0$ the successive
iterates of $e_2$ are $e_1$, $e_0+t(e_1+\mathrm i e_3)$, and
$t e_0$, followed by zero. At $0$ the singleton $e_3$ splits
off the three-chain. This proves $R_4\to R_7$.

**The passage from $(31)$ to $(22)$.** With the first pairing
$2x_0x_1+2x_2x_3$, take the second form $2x_1(x_3+t x_2)$.
For $t\ne0$, the vector $e_1$ generates a three-chain ending at
$2t e_0$, with $e_2-t e_3$ a separate eigenvector. At $t=0$
there are two chains of length two. Thus $R_7\to R_{10}$.

**The essential singular point.** The pair
$(2x_0x_1+t x_2^2+x_3^2,\,2x_0x_2)$ gives $R_7\to D$.
For $t\ne0$ the first member is nonsingular and the chain
$te_0\mapsto e_2\mapsto e_1\mapsto0$ leaves $e_3$ as an
additional singleton. At $t=0$ the pencil is singular and has
no common radical.

**The ternary restriction test.** For a projection representing
a quaternary pencil $P$, the inequality $E_i\le P$ holds precisely
when projection changes from four inputs to three have the ternary
representative of $E_i$ in their closure. A single linear
substitution of three inputs into the four coordinates, followed
by a linear change of outputs, suffices if it gives the desired
ternary pair on squares.

**Two specializations to the ternary open orbit.** The normalized
three-block plus singleton pair restricts under
$(x_0,x_1,x_2,x_3)=(y/2,x,y,z)$ to $(x^2+y^2+z^2,2xy)$.
For $(11)(11)$ use the two products of
$x+y\pm\mathrm i z$ and $x-y\pm\mathrm i z$. Their sum and
difference give the same ternary pencil. Thus $R_7,R_8\to E_0$.

**Two more singular specializations.** For the pair
$(2x_0x_1+2x_2x_3,2x_1x_3)$ use
$(y/4,x+\mathrm i z,y/4,x-\mathrm i z)$ and divide the
second output by two. For the pair $(2x_0x_1+2x_2x_3,x_1^2)$
use $(0,z,x/2,y)$. This gives $R_{10}\to E_1$ and
$R_{11}\to E_2$.

### Quaternary covers

**A finite list of comparisons.** Let $C$ have vertices
$R_0,\ldots,R_{11},D,E_0,\ldots,E_7$ in that order. In addition to
the ten singular covers, use the arrows in the following table.
The lower relation of $C$ is the reflexive transitive closure.
$$
\begin{array}{c|l@{\qquad}c|l}
R_0 & R_1,R_2,R_3 & R_6 & R_7,R_8\\
R_1 & R_4,R_5 & R_7 & R_{10},D,E_0\\
R_2 & R_4,R_6 & R_8 & R_{10},E_0\\
R_3 & R_5,R_6 & R_9 & R_{11}\\
R_4 & R_7 & R_{10} & R_{11},E_1\\
R_5 & R_7,R_9 & R_{11} & E_2
\end{array}
$$
As a finite poset $C$ has $21$ vertices and $33$ covers.
The subsequent comparison proof concerns the actual algebra order.

**The positive direction.** The assignment from $C$ to the
classes of $(1,4,2)$ is injective and monotone. All $33$ displayed
generating comparisons and hence all $173$ strict comparisons
of $C$ hold. Every simple parameter has all of $\downarrow R_1$
below it.

**Comparisons involving a simple pencil.** For any parameter $s$
and any class $x$, $x<G_s$ holds exactly when $x\le R_1$.
Every $G_s$ is maximal and has the single outgoing cover $R_1$.
The remaining classes form precisely $\downarrow R_0$. Hence
the maximal classes are the $G_s$ and $R_0$.

**Four exclusions suffice.** The fixed part of the algebra order
is isomorphic by the given labels to $C$ if and only if
$$
 R_4\nleq R_3,\qquad D\nleq R_8,\qquad
 E_5\nleq R_9,\qquad E_0\nleq R_{10}.
$$
Indeed the determinant test and the singular lower set dispose of
all other possible extra comparisons, using transitivity and
antisymmetry together with the already proved positive direction.

**A square member survives restriction.** If the second form
of a quaternary pencil is the square of a linear form, then every
ternary pullback with arbitrary output change has a nontrivial
linear combination of rank at most one, possibly zero. The ternary
minor test therefore excludes all four classes $E_0,E_1,E_3,E_5$.
This applies to $R_9$ and in particular proves $E_5\nleq R_9$.

**The adjugate on ternary restrictions.** If $F(a,b)$ is the
matrix of a member, let $X$ have first column zero and remaining
columns the three input vectors of a ternary restriction. Then
$$
 \det(2F(a,b)|_X)=8\bigl(\operatorname{adj}(X)
 \operatorname{adj}(F(a,b))\operatorname{adj}(X)^\top\bigr)_{00},
$$
where the left hand side uses the last three columns. Output
changes make a linear substitution for $(a,b)$. The identity
continues to hold for all singular changes.

**A repeated root on every ternary restriction of $(22)$.**
For $R_{10}$ take $2x_0x_1+2x_2x_3$ and $2x_1x_3$. The
adjugate of the member with coefficients $a,b$ has a common
factor $a^2$ with a linear matrix quotient. Every determinant
cubic of a ternary restriction has zero discriminant, even
after an arbitrary change of output coordinates. This excludes
$E_0\le R_{10}$.

**Sampling the adjugate.** At any fixed list of coefficient pairs
$(a_j,b_j)$ and positions $(r_i,s_i)$ the determinant
$$
 \det \left[\operatorname{adj}(F(a_j,b_j))_{r_i,s_i}\right]_{i,j}
$$
is polynomial in the law. For an input change $X$, the new
adjugate has the form $\operatorname{adj}(X)\operatorname{adj}(F)
\operatorname{adj}(X)^\top$ after the output substitution. This
includes singular changes.

**An obstruction from the span of minors.** Suppose all adjugates
of $P$ lie in the span of $k$ fixed matrices. Every square sample
of size $n>k$ has determinant zero at every specialization of $P$.
On a pullback of $P$ the sample matrix factors through a vector
space of dimension $k$. Polynomiality carries the vanishing to the
closure.

**Small adjugate spans.** In the representative with first
member the identity matrix and second member
$\mathrm{diag}(0,0,1,z)$, the adjugate is diagonal and its first
two entries agree. When $z=1$ the final two entries also agree.
Its span therefore has dimension at most three for $R_3$ and
at most two for $R_8$.

**Two nonzero sample determinants.** For $R_4$ the first row
of the adjugate in reverse order is
$(a^3,-a^2b,ab^2,-b^3)$. Evaluate at $(1,0),(1,1),(1,-1),(0,1)$.
For $D$ the entries $(2,2),(1,2),(1,1)$ in zero-based notation
are $(-a^3,a^2b,-ab^2)$. Evaluate at the first three pairs.
Both sample determinants are $2$. The two span bounds now give
$R_4\nleq R_3$ and $D\nleq R_8$.

**The fixed lower set.** The four exclusions hold. Therefore
$x\le R_0$ if and only if $x$ is one of the $21$ fixed classes,
and the labelling is an order isomorphism $C\simeq\downarrow R_0$.
Exactly $33$ covers have a source in this lower set. They are
covers in the full order.

**The complete quaternary order.** The Hasse diagrams for both
$(1,4,2)$ and $(1,4,8)$ are the fixed diagram $C$ with one
additional maximal vertex $G_t$ for each $t\in\mathbb P^1(\mathbb C)
\setminus\{-27/64\}$. Its only cover is $G_t\to R_1$. The two
order isomorphisms take corresponding vertices to dual algebras.
This describes all comparisons, including those between the regular
and singular loci and between distinct values of the parameter.

**The determinant as a map of ordered sets.** A regular class has
a unique determinant class in the quartic diagram, characterized by
the common binary product of the roots of any block list. The map
is monotone. For each [repeated-root class](#determinant-strata),
sum the block lengths at each root to obtain its multiplicity in
the determinant. The simple class $G_t$ has determinant the regular
quartic of parameter $t$.

**Largest pencil of each determinant type.** In four variables the
unique regular class given by a single block per root is greatest
in its determinant fibre. For types $4,3+1,2+2,2+1+1$ the classes
are $R_4,R_1,R_2,R_0$ respectively, and on four distinct roots
they are $G_t$. This assignment is monotone.

**Adjunction for cyclic pencils.** The determinant and the assignment
$w\mapsto C(w)$ of the cyclic pencil give a Galois insertion of
the quartic order into the regular order. For every regular $x$,
$$x\le C(w)\quad\Longleftrightarrow\quad \det(x)\le w.$$
Every singular class lies below every $C(w)$. Consequently the
principal ideal of $C(w)$ consists of the whole singular locus and
the inverse image of the principal ideal of $w$.

**Stabilizers under adjoining generators.** Let $A$ denote the
multiplication on the generator space $V$ with values in a fixed
output space. Pull it back along a split surjection $f:U\to V$
with section $g$. An endomorphism $T$ of $U$ stabilizes the
quadratic relations infinitesimally if and only if $fTg$ stabilizes
the original relations and $fT(\ker f)$ lies in the common radical
of $A$. Both conditions follow by evaluating the derivation identity
on the summands $gV,\ker f$.

**Infinitesimal orbit splitting.** Write $\mathfrak s_A$ for the
stabilizer from the preceding statement. The quotient of $\operatorname{End} U$
by the stabilizer of $f^*A$ is the direct sum of $\operatorname{End} V/\mathfrak s_A$
and $\operatorname{Hom}(\ker f,\operatorname{im} A^\sharp)$, where
$A^\sharp(x)=A(x,-)$. The second component records the active part
of $fT$ on the new generators. Any pair is realized by lifting the
two components along linear sections.

**Dimension shift for unused generators.** For every quadratic class
$a$ of profile $(1,n,q)$ and $m\ge n>0$, $q>0$, put $e$ equal to the
rank of its multiplication tensor in the first input. If $b$ is
obtained by adding $m-n$ generators that annihilate the maximal
ideal, then
$$p(b)=p(a)+(m-n)e.$$
Here $p$ denotes the dimension of the minimal presentation orbit.
The old generators may themselves have a common radical.

**Active ranks of the ternary pencils.** In the enumeration
$O_1,O_2,O_3,O_4,O_5,O_7,O_6,O_8$ the first six systems use three
active generators and the last two use two. Equivalently the
common radical is the space of translations preserving both
quadratic polynomials. The two-output condition excludes a
one-dimensional active space.

**An upper bound for $R_9$.** The pair consisting of a nonsingular
ternary quadratic form and a square in the remaining variable admits
three independent infinitesimal rotations and two independent
rescalings of the summands. Its presentation dimension is at most
$16-5=11$.

**Forced dimensions on the fixed diagram.** In order $R_0,\ldots,R_{11}$
the presentation dimensions are $15,14,14,14,13,13,13,12,12,11,11,10$.
At $D,E_0,\ldots,E_7$ they are $11,11,10,9,9,8,7,6,5$.
These values are forced by the adjoined dimensions, the upper bounds
$15$ and $p(R_9)\le11$, and strict increase with the order.

**Dimensions of both quaternary diagrams.** Every moving class has
presentation dimension $p=15$. At every vertex of $(1,4,2)$ the
dimension of the orbit of the radical law is $12+p$ and that of
the derivation space is $24-p$. For $(1,4,8)$ the corresponding
dimensions are $96+p$ and $48-p$. The presentation label is the
same on the two sides.

**All covering codimensions in four variables.** On either side,
exactly four covers have codimension greater than one. They are
$R_5\to R_9$, $E_3\to E_5$, $E_4\to E_6$ and $E_5\to E_7$.
Each has drop two both in the law and the presentation orbit.
Every other cover has drop one, including every cover from a
moving class.

**A dual rigidity test.** On a finite poset give $x$ the weight
$\#\{z:z\le x\}$. The two sums of weights over $y\ge x$ and $y\le x$
are intrinsic. If the pairs of sums separate all vertices then the
poset is rigid. This is the dual of the principal-filter test.

**Rigidity of the twenty-one fixed classes.** The principal-ideal
scores separate all vertices, so the finite diagram is rigid even
without marking the common lower set. This applies also to the
principal ideal of $R_0$ as a poset of algebra classes.

**Intrinsic fixed and moving loci.** Write $J$ for the classes with
infinitely many strict generalizations and $T$ for the maximal
classes with strict lower set $J$. In the quaternary order,
$J=\downarrow R_1$ has size $16$, $T$ consists of the $G_t$ and
$T^c=\downarrow R_0$ has size $21$. The parameter set is in
bijection with $\mathbb C$.

**All order automorphisms of quaternary pencils.** An automorphism
fixes each of the twenty-one classes in $\downarrow R_0$ and acts
on the $G_t$ by an arbitrary permutation. Restriction to the
parameters is a bijection compatible with composition.

**Every identification between the dual orders.** All order
isomorphisms from $(1,4,2)$ to $(1,4,8)$ are obtained uniquely
by permuting the simple parameters and taking the polar. They
agree on every fixed vertex. They preserve presentation dimensions,
add $84$ to the dimension of the orbit of the radical law and add
$24$ to the dimension of the automorphism group. Only the identity
permutation gives a dual pair at every vertex.

### Finite tests in four variables

**Incomparability at selected levels.** For any finite list of
dimensions $d_i$, a diagram records at $x$ the truth values
$$B_i(x)\quad\Longleftrightarrow\quad
\exists y:\ \dim\mathcal O_y=d_i,\quad x\nleq y,\ y\nleq x.$$
The existence of a vertex with a prescribed dimension and a
prescribed pattern of these answers is expressible at depth two.
This only uses order and orbit-dimension predicates.

**Depth two forces a finite level.** Let $L$ be a finite orbit
dimension level on which the incomparable-witness patterns are
pairwise distinct. Any induced subdiagram passing depth two contains
$L$ in full. A pattern in the smaller diagram may differ from its
ambient value. Nevertheless every ambient pattern needs a distinct
witness at the same level in the smaller diagram. This gives an
injection from $L$ into itself with image in the sample.

**The two labelled systems.** In either quaternary order the
exceptional set for the dimension-labelled language is the
twenty-one fixed vertices. Exactly one of these, $R_0$, is at
the top dimension. A subdiagram is elementary if and only if it
contains every fixed vertex and infinitely many moving vertices.
With names for the fixed classes, a finite sample containing them
passes depth $n$ precisely for size at least $21+n$.

**Five levels suffice.** For quaternary pencils use presentation
dimensions $7,10,11,12,14$ for the five incomparability questions.
Among the twenty-one fixed vertices the presentation label and
the five answers distinguish every vertex. At the largest dimension
$R_0$ has no incomparable vertex of dimension $12$, whereas each
moving class is incomparable with $R_8$ of that dimension.

**All exceptional vertices are forced at depth two.** Every
non-top level is finite and separated by the five questions. Hence
any test of depth at least two contains all twenty non-top classes.
Once these are included, no probe loses a possible witness. At the
top dimension the pattern of $R_0$ therefore forces $R_0$ itself.

**Exact depth criterion for both quaternary diagrams.** For $n\ge2$
a finite induced subdiagram passes all sentences of quantifier depth
at most $n$ if and only if it includes all twenty-one fixed classes
and has at least $n+20$ elements. Such a sample is automatically a
lower set. Equivalently it contains at least $n-1$ simple classes
in addition to the fixed classes.

**Unrestricted minimum at depth one.** Precisely eleven dimension
levels occur, with presentation dimensions $5$ through $15$. A
sample passes depth one exactly when it meets each level. One
possible minimum sample is $R_0,R_1,R_4,R_7,D,E_1,E_2,E_4,E_5,
E_6,E_7$.

**Minimum depth-one lower sets.** A lower set passes depth one
exactly when it contains a maximal vertex. The ideal of $R_0$ has
size $21$ and the ideal of each $G_t$ has size $17$. Thus the
minimum under the lower-set constraint is $17$, and the minimizers
are precisely the principal ideals of moving classes.

**Sharp probe lists.** A list of presentation levels for the
questions “Is some vertex of that level incomparable with $x$?”
distinguishes all fixed vertices in conjunction with the dimension
of $x$ precisely when it meets each of
$$\{7,9\},\quad\{10\},\quad\{11\},\quad\{12\},\quad\{13,14,15\}.$$
Hence at least five questions of this form are needed and there
are six minimum sets of levels. The necessity already holds on
the fixed vertices with the questions evaluated in the whole diagram.

**Recognition in the actual orders.** In either algebra order,
replace every queried presentation level by its radical-law label.
The dimension and these answers distinguish every fixed class
and distinguish the moving family from them exactly for the lists
in the preceding criterion. No two moving classes can be
distinguished this way.

**Executable rational vertices.** The fixed indices and the
parameters in $\mathbb P^1(\mathbb Q)\setminus\{-27/64\}$ give
distinct vertices. Their labels compute the three dimensions on
each side. The lists of strict specializations and of direct
specializations are exact against all complex algebra classes.

**Explicit samples.** The base list uses the fixed order of the
table. Append $G_0,\ldots,G_{m-1}$ for a lower set of size $21+m$.
The eleven representatives of the levels give the short depth-one
test. The seventeen-element lower test starts at $G_0$. None of
these lists repeats an algebra class.

**Attainment and optimality.** At depth zero take the empty
sample. At depth one the minima are $11$ and $17$ without and
with the lower-set constraint, respectively. At depth $n\ge2$
take the base followed by $n-1$ consecutive parameters for a
minimum test of size $n+20$ in both senses. When the entire base
is named, adding $n$ parameters suffices and is optimal.

**Two cover relations on a finite sample.** The inherited arrow
predicate means a cover in the full order with both endpoints in
the sample. The Hasse relation of the sampled order allows extra
edges when intermediates are omitted. The lists are computed and
proved separately for any finite list of rational labels. They
coincide on lower sets.

**What the sample rows certify.** There are unrestricted,
lower-set and named tests. The row for $l$ reports both dimension
triples, the ambient targets, the inherited arrows and the
covers in the finite order. For named samples, lower samples and
all samples at depth at least two, every ambient target is retained.
For the short depth-one sample $E_1$ has the extra induced cover
$E_1\to E_5$ because $E_3$ is absent.

**The actual quartic attached to a root list.** Let $u$ be a list of
four complex numbers, with repetitions allowed. Write
$\prod_i(1+u_i s)=1+4bs+6cs^2+4ds^3+es^4$. The output class of the
binary root diagram at $u$ has socle functional $(1,b,c,d,e)$
in the quartic chart. This identifies the two parametrizations
including their binomial factors.

**The determinant on every regular locus.** For $n\ge2$, expand
each block $(u_i,m_i)$ into $m_i$ copies of $u_i$. Sending a
regular pencil to the image of this list in either binary
degree-$n$ diagram defines an order-preserving map. Every record
of every representative gives the same class.

**Reading a determinant in one chart.** If $A$ is invertible
and $\det(A+sB)=c\,q(1,s)$, the determinant class of the pencil
has binary quartic presentation $q$. Here $q$ uses binomial
coordinates. Five evaluations suffice to compare all the coefficients
with their common scale. The construction agrees with the map
in the preceding paragraph.

**Independence of the leading term.** If a pencil represents
a class and $\det(A+sB)=c\,q(1,s)$ with $q\ne0$ and $c\ne0$,
its determinant class has presentation $q$. Indeed,
$(A,B)\mapsto(A+tB,B)$ induces the substitution $s\mapsto s+t$
and preserves the pencil class. Choose $t$ with $q(1,t)\ne0$
and undo the corresponding basis change on the binary form.

**Matrix convention.** For the two symmetric $4\times4$
matrices of the products of the four generators, the determinant
defined on radical laws evaluates to $\det(rA+sB)$. An off-diagonal
entry is the coefficient of the product $x_i x_j$ in the chosen
socle coordinate, so no factor of two is included in that entry.

**Sparse symmetric linearization.** Take $A$ and $B$ given by
$$
A+sB=
\begin{pmatrix}
-a-4bs&0&s&0\\
0&-4s&1&0\\
s&1&0&0\\
0&0&0&1
\end{pmatrix}.
$$
Over any commutative ring the determinant is $a+4bs+4s^3$.
The two products $x_3^2$ and $x_0x_2$ are the coordinate vectors
of the output. In particular the complex multiplication is onto.

**All simple fibres and a section.** The determinant fibre over
the smooth quartic with parameter $t\ne-27/64$ consists exactly
of $G_t$. In the preceding matrix take $(a,b)=(t,t)$ for finite
nonzero $t$, $(1,0)$ at $0$, and $(0,1)$ at infinity. The resulting
pencil represents $G_t$ without extracting roots.

**A fixed projection gives a model.** For any quadratic
multiplication $A:\operatorname{Sym}^2\mathbb C^n\to\mathbb C^q$
representing a class of Hilbert function $(1,n,q)$, assume
the projection is fixed under all automorphisms over $k$.
Then the algebra has a $k$-form. The choice of splitting of
the radical in the definition of its law may be arbitrary.

**The action on the simple family.** Conjugation by $\sigma$
sends the sparse pencil with entries $a,b$ to the one with
entries $\sigma a,\sigma b$, hence $G_t$ to $G_{\sigma t}$.
The point at infinity is fixed. If $a,b$ lie in $k$, the explicit
model descends to $k$.

**Normalization of the outputs.** In the preceding quadratic
criterion one can assume simply that $\ker A$ is invariant.
Select $q$ quadratic monomials whose images are a basis. The
projection sending those monomials to the coordinate vectors
and having the given kernel is unique and therefore fixed.

**Selection of inputs.** From any radical basis of a law with
Hilbert function $(1,n,q)$, select $n$ vectors projecting to a
basis modulo the square. Their products recover a presentation
of the same class after identifying the $q$-dimensional output
with a subspace of the given radical.

**Quadratic field criterion.** A class of Hilbert function
$(1,n,q)$ has a $k$-form if and only if it admits a presentation
whose kernel is fixed by every automorphism over $k$. For necessity
select the inputs of the preceding paragraph from a radical table
over $k$. The products give linear equations over $k$ for the kernel.

**Polar descent.** For any pair of quadratic classes represented
by projections with mutually annihilating complementary kernels,
each class has a $k$-form exactly when the other does. The proof
uses the canonical pairing and an invariant kernel. It does not
require that $k$ be algebraically closed.

**Moduli fields of the quaternary classes.** Put $z=t$ on $G_t$
for finite $t$, and $z=0$ on $G_\infty$ and all fixed vertices.
In either diagram the stabilizer of the class under field
automorphisms is the stabilizer of $z$. The field of moduli over
$k$ is $k(z)$ and the parameter count is one if $z$ is transcendental
over $k$, zero otherwise.

**The rational labels.** A vertex is the image of a rational
label precisely when its scalar $z$ belongs to $\mathbb Q$.
Every field of definition must contain $z$. In the moving family
this condition suffices by the sparse pencil.

**Polar coefficients.** Write $p$ for an unordered pair
of generator indices, $e_p$ for the corresponding monomial and
$w_p$ for $1$ on the diagonal and $2$ elsewhere. With the
canonical pairing one has $w_p\langle z,e_p\rangle=z_p$.

**Two equations from an integral pencil.** Clear a common
denominator of the two products to obtain integer columns $c_p$.
They give the output table after scaling the output basis. For
$u_p=w_pc_p$ the two rows of the matrix $(u_p)_p$ give relations
among the images of the monomials in the polar algebra.

**Existence of pivots.** Write $[p,q]=\det(u_p,u_q)$. If the
original projection is surjective, some $[p,q]$ is nonzero.
Otherwise the alternating form on the two outputs pulls back to zero,
contradicting surjectivity.

**Enumeration.** The search through all pairs of monomials finds
two distinct pivots with $\Delta=[p,q]\ne0$ whenever the outputs
are independent. The retained index type has size
$\binom{n+1}{2}-2$.

**Sparse rows.** Encoding a finite integer vector by its
nonzero terms evaluates to the sum over the whole index type
in any complex vector space.

**Elimination formula.** For any family $z_x$ satisfying both
relations and any two distinct pivot indices $p,q$,
$$\Delta z_x=\sum_{t\ne p,q}
\big(\Delta\delta_{xt}-[t,q]\delta_{xp}-[p,t]\delta_{xq}\big)z_t.$$
The identity also holds for vanishing $\Delta$.

**Both integral tables.** For every integral pencil giving a
class of Hilbert function $(1,n,2)$, the pivot algorithm returns
an integer multiplication table of its polar class. Use the
images of retained monomials divided by $\Delta$ as the output
basis of the second algebra. No regularity condition is required.

**Dependence test.** On any pair of integer rows, a nonzero
weighted minor gives an explicit right inverse on the two
corresponding columns. The polar table algorithm succeeds
exactly for surjective pencils.

**Descent over the field of moduli.** The moving class $G_t$
and its polar have models over their common field of moduli
$k(t)$, interpreted as $k$ at infinity. Each fixed class on
both sides has field of moduli $k$.

### Integral models

**Integral matrix coordinates.** An ordered pair of symmetric integral
$4\times4$ matrices $A,B$ gives the ten unordered product columns
$(A_{ij},B_{ij})$. Scalar extension of these columns is the projection
whose bilinear forms have matrices $A,B$.

**Clearing a denominator.** If a second pair represents $d$ times
the same two quadratic forms on all squares, with $d\ne0$, its radical
law is in the same orbit. In particular, the sparse pencil with data
$(a,b)$ can be written integrally given $da,db,d\in\mathbb Z$.

**Moving integral pairs.** For $t=m/d\ne0,-27/64$ take the sparse
pencil with $a=b=t$ and clear $d$ once. At zero take $(1,0)$,
at infinity $(0,1)$, both with $d=1$. This gives $G_t$.

**Blocks with integral entries.** The two-by-two sums and the length
three and four chains have symmetric integer matrices whose extensions
are precisely the projections used to identify those blocks.

**Regular fixed pairs.** For $0\le i<12$ the $i$th integral pair
represents $R_i$. The root choices in these representatives only fix
the Segre type up to projective equivalence.

**Padding an integer pencil.** The essential singular class has
matrices with entries zero or one. In a ternary representative one
zero row and column per form adjoin a single common radical direction,
independently of the choice of representative.

**Ternary entries.** Double each ternary quadratic form to make its
symmetric matrix integral, then pad. The resulting eight pairs
represent $E_0,\ldots,E_7$ in order.

**Uniform integral section.** Each label $R_i,D,E_j,G_t$ with
$t\in\mathbb P^1(\mathbb Q)\setminus\{-27/64\}$ selects an integral
matrix pair of the indicated complex class. Its ten columns span a
two-dimensional space after scalar extension.

**Paired multiplication tables.** The integral columns give a
radical table of rank six. The weighted two-row pivot algorithm
always succeeds for these labels, and returns a rank twelve table
representing the polar class.

**Integral polarity in all sizes.** In a quadratic polar pair
either class has a rational form if and only if the other does.
The same equivalences hold for an integral form and for the existence
of an integral multiplication table.

**Exact fields in both diagrams.** All $21$ fixed pairs have
integral representatives. Over any subfield $k\subseteq\mathbb C$
the classes admitting forms on either side are precisely these and
$G_t$ for $t\in\mathbb P^1(k)$ outside the discriminant value.
Every class descends to its field of moduli, and admits an integral
model exactly when its scalar belongs to the prime field.

**Uniqueness of the table label.** On either side every complex
class admitting an integral model occurs at a unique rational label.
A pair of classes is polar with integral models if and only if
one and only one label gives both classes. Uniqueness concerns
the label, with no assertion about isomorphism over $\mathbb Z$.

**Models form elementary lower sets.** In either quaternary
diagram a subset is elementary precisely when it is infinite, is
a lower set and contains $R_0$. For any commutative ring $K$
equipped with an algebra structure on $\mathbb C$, the classes
admitting $K$-forms meet these three conditions. The order, the
ambient cover predicate and the orbit dimension predicates are
all retained.

### Classification by minors

**Minor systems.** Let $A:\mathrm{Sym}^2\mathbb C^n\to\mathbb C^q$
be any projection. For tuples $X,Y$ of $k$ input vectors, take the
function $z\mapsto\det(z(A(X_iY_j)))_{i,j}$ on output covectors.
Write $M_k(A)$ for the span of these functions and $r_k$ for its
dimension. By alternation it suffices to test distinct basis vectors.

**Covariance.** Under independent invertible changes in the two
input slots and an invertible output change $w$, all $M_k$ change
by pullback along the same dual map $w^*$. In particular all
$r_k$ are invariants of the unmarked algebra.

**Coordinate generators.** Taking one ordering of each set of
$k$ distinct row indices and similarly for columns spans $M_k$.
Permutations of either tuple only change signs.

**The affine chart.** When $q=2$, each $F\in M_k$ is homogeneous
of degree $k$. Its restriction $F(1,t)$ is a polynomial of degree
at most $k$ with coefficient of $t^k$ equal to $F(0,1)$.

**Interpolation.** Evaluation at $(0,1)$ and any $k$ points
$(1,t_i)$ with distinct $t_i$ is injective on $M_k$. Thus the
rank of the array of sampled coordinate minors is $r_k$.

**A pivot over a field.** On a subspace containing a column $x$
with $x_0\ne0$, the map
$y\mapsto(x_0 y_j-y_0 x_j)_{j>0}$ has kernel the line of $x$.
If the entire first row vanishes, dropping it preserves dimension.

**Base change for columns.** When the entries lie in a commutative
ring mapping to a field, each elimination step commutes with scalar
extension. The pivot must remain nonzero in that field.

**Division-free rank.** For a list of vectors over a ring embedded
in a field, repeated elimination by this rule counts the dimension
of their span over the field, including dimension zero.

**Exact minor measurement.** A list of sampled minor vectors
whose entries map to the prescribed evaluations in $\mathbb C$
therefore gives $r_k$ by the same executable rank routine.

**Four input variables.** Six pairs and four triples suffice in
the two index slots. For $k=2$ take affine samples $0,1$ and for
$k=3$ take $0,1,-1$, in each case adjoining infinity.

**Submatrix evaluation.** For two symmetric matrices $A,B$ of
size four, the minor of $xA+yB$ on any two index tuples maps
to the corresponding evaluation of the complex minor system.

**Executable widths.** The arrays with $36$ columns of length
three and $16$ columns of length four give the respective widths
$r_2,r_3$ for any input ring embedded in $\mathbb C$.

**Fixed minor dimensions.** On $R_0,\ldots,R_{11}$ the pairs
$(r_2,r_3)$ are
$(3,4),(3,4),(3,4),(3,3),(3,4),(3,3),(3,3),(3,3),(3,2),(2,2),(3,2),(2,2)$.
On $D,E_0,\ldots,E_7$ they are
$(3,3),(3,1),(3,1),(2,1),(3,1),(2,1),(3,0),(1,0),(1,0)$.

**Minor lines.** If $r_k=1$, generators in two equivalent
pencils differ by a nonzero scalar and an invertible linear change
of the two arguments. The assertion holds for every nonzero minor.

**Selecting a generator.** For a nonzero minor system the first
nonzero sampled column really is the evaluation of a nonzero minor.
In dimension one this selects a generator of the entire system.

**Two small rank tests.** For a cubic with ordinary coefficients
$(a,b,c,d)$ use the quadratic with coefficients
$(3ac-b^2,9ad-bc,3bd-c^2)$. This is its Hessian up to scale.
Both this construction and the quadratic rank test commute with
extension to $\mathbb C$ from the input ring.

**Quadratic lines.** The rank is two for a product of independent
linear forms, and one for a nonzero square up to scalar, after
arbitrary changes of the two coordinates.

**Cubic lines.** The Hessian ranks of the cubic normal forms with
three, two and one distinct roots are respectively two, one and
zero after any invertible change of the variables and any nonzero
rescaling.

**Corner minors.** For $E_0$ through $E_4$ the leading three-row
principal minor is respectively $2y(4y^2-x^2),-2x^2y,-2x^2y,-2y^3,-2y^3$.
For $E_6,E_7$ the leading two-row minor is $4xy,-y^2$.

**Arbitrary representatives.** On the five cubic lines the
Hessian rank of any generator is respectively $2,1,1,0,0$. The
two quadratic lines have ranks two and one, respectively.

**Root types from samples.** Selecting the first nonzero column
and applying the relevant quadratic test returns the same ranks
over every input ring embedded in the complex numbers.

**The singular decoder.** On a singular pencil with independent
outputs, use $r_3$ to separate $D$ from the groups $E_0$ through
$E_4$ and $E_5$ through $E_7$. The two widths and the rank tests
on the one-dimensional minor systems recover the unique label
in all nine cases.

**Quartic reconstruction.** From the values at $\infty,0,1,-1,2$
recover a quartic in the binomial convention $(a,b,c,d,e)$. Its
ordinary middle coefficients are $4b,6c,4d$. The degree bound
alone suffices, so the formula works when the leading term vanishes.

**Determinant from the matrices.** The four-row minor equals the
determinant of the operator read from the radical law. Expansion
along the first row evaluates it in the input ring.

**Rational quartic input.** The five evaluated determinants
reconstruct $\det(xA+yB)$ at every complex point, with the
coefficient of $y^4$ computed at infinity.

**The zero test.** The quartic classifier returns no label
precisely on the singular locus. Otherwise its label is the
projective determinant class of the pencil.

**The regular decoder.** A regular complex pencil with rational
determinant label has its class determined by this label and
$r_2,r_3$. For simple roots the label alone suffices. No
rationality of the pencil itself is required for this implication.

**Validity of the two outputs.** The rank of the product columns
equals the rank of the complex projection. This gives the necessary
and sufficient input test for Hilbert function $(1,4,2)$.

**Quaternary pencil classifier.** For rational symmetric matrices
$A,B$ the algorithm returns no label exactly when their span has
dimension less than two. It returns a given label exactly when the
complex radical law belongs to the orbit represented by that label.

**Round trip and image.** Applying the classifier to the integral
matrices of any rational label gives back that label. Its image
in the output diagram consists precisely of the complex classes
with integral models.

**Rational columns in any size.** For a pencil on $n$ variables,
the least common multiple of all denominators is positive and
divides $d$ exactly when every entry denominator divides $d$.
Clearing it gives integral columns for the original projection.

**Tables in the input coordinates.** For a quaternary pair the
cleared columns are exactly the two supplied upper triangles
scaled by the common denominator. The polar pivot search succeeds
precisely for independent matrices.

**Four tables per answer.** An independent pair has an answer.
Its output and polar tables, and the two canonical tables given by
the returned label, represent the same pair of polar classes.

**Separate changes of parameter.** For each $k$, retain $r_k$ and,
only when $r_k=1$, the projective equivalence class of the line
$M_k$. Equality of these data allows a separate change on the
pencil for each size. Each such line can be aligned by replacing
only one representative in its orbit.

**The top minor.** The space $M_4$ is spanned by the determinant
quartic. It has dimension zero precisely on the singular locus
and one elsewhere.

**Aligned determinant lines.** For complex pencils with the same
nonzero top data the projective determinant class is common to the
two orbits. This conclusion does not require a rational label.

**Regular completeness.** Two regular complex quaternary pencils
with the same projective determinant class and the same two lower
widths are isomorphic. The minor lines in sizes two and three need
no further comparison in this case.

**Shared tests on a line.** For a given size, if the data match,
choose representatives so any fixed numerical function on binary
forms can be tested on a shared generator when the width is one.
No requirement is made at other widths.

**Singular completeness.** Two singular complex quaternary pencils
with matching data at sizes two and three are isomorphic. Each
size can use its own projective identification.

**Complete minor criterion.** For two independent quaternary
pencils over $\mathbb C$, the output algebras are isomorphic if
and only if the minor data match at sizes two, three and four.
Equivalently the polar algebras are isomorphic. The separate
identifications then admit a single simultaneous replacement
carrying every minor system to its counterpart.

**Pairwise comparison.** For two labels, equality, membership in the
list of strict specializations and membership in the immediate target
list decide isomorphism, strict degeneration and the cover relation
in both diagrams. Applying this to the computed labels gives the
same decisions directly from the two matrix pairs.

**Homogeneous expansion.** Write $m_{ki}=x^{k-i}y^i$ on the
dual output plane. Every element of the system of order $k$ is the sum
of these monomials with coefficients read from its affine polynomial.
The leading coefficient gives its value at $[0:1]$.

**Two tests for equality of minor spaces.** Finding all $k+1$
monomials proves fullness. Finding the first $k$ and proving vanishing
at $[0:1]$ identifies the space $x\mathbb C[x,y]_{k-1}$.
All order-zero systems agree. Orders larger than the matrix vanish.

**Zero rows.** At an output covector where the nonzero rows lie in
a set of cardinality less than $k$, every element of the order-$k$
system vanishes. The statement holds for any output dimension.

**Last system.** For any number of symmetric matrices of size $n$,
the order-$n$ system is generated by the determinant of their linear
combination, allowing the zero form.

**Simultaneous equivalence.** One output isomorphism aligns all
minor systems precisely when we can make them equal by one change of
output coordinates. Such a change preserves the algebra class.

**Regularity.** For pencils of arbitrary size $n$, the last system
is nonzero if and only if the class lies outside the singular locus.

**A row and column cover.** If each nonzero entry of a matrix lies
in a selected row or a selected column, every permutation term of order
strictly greater than the total number of selected rows and columns
is zero. This holds for arbitrary finite row and column supports.

**Vanishing of a system.** For an arbitrary symmetric tensor the
same cover condition on its vector-valued entries forces the entire
minor space to vanish in those orders, including minors on arbitrary
vectors.

**Linear pencils.** A symmetric $n$ by $n$ matrix with homogeneous
linear entries defines a projection on the symmetric square. Evaluation
recovers the matrix and its selected minors. An entry $x$ and an entry
$y$ suffice to prove surjectivity.

**Expansions.** Laplace expansion along the first row in sizes four
and five keeps the remaining indices in increasing order.

**Two regular pencils on five variables.** Use
$H_2(x,y)=((0,x),(x,y))$ and $H_3(y,x)=((0,0,y),(0,y,x),(y,x,0))$.
The pencils $A=H_2(x,y)\oplus[x]\oplus H_2(y,x)$ and
$B=H_3(y,x)\oplus[x]\oplus[x]$ both give surjective projections.
The entries of each evaluated tensor recover these symmetric matrices.

**Small minors.** For each of the two pencils explicit choices
of rows and columns produce every monomial of degree one, two or three.
Thus the corresponding systems are full.

**The hyperplane.** At $[0:1]$ each example has at most three
nonzero rows. Both have fourth minors $x^4,x^3y,x^2y^2,xy^3$,
so both fourth systems are exactly $x\mathbb C[x,y]_3$.

**Determinants of the two pencils.** The last systems in the shared
coordinates are the lines generated by $x^3y^2$ and $-x^2y^3$.

**Separate equivalence.** The two size-five systems are equal
at every order except five. At order five interchange $x$ and $y$.

**Incompatibility.** A single projective change carrying the fourth
and fifth systems into their counterparts would fix the zero $[0:1]$
and interchange the two roots of the determinant. This rules out
even simultaneous inclusion in these two orders.

**Failure in size five.** Even among regular pencils, separate
projective equivalence of the full spaces in all orders does not
imply algebra isomorphism. The examples give distinct classes both
for $(1,5,2)$ and for the polar Hilbert function $(1,5,13)$.

**Singular pencils on six variables.** Take
$A(P)=\left(\begin{smallmatrix}0&P\\ P^t&0\end{smallmatrix}\right)$ with
$P=((x,y,0,0),(0,x,y,0))$ or $P=((x,y,0,0),(0,0,x,y))$.
Both projections are surjective.

**Full systems below the rank.** For both size-six pencils,
every monomial of degree one, two or three occurs as a minor.

**Fullness in degree four.** Each pencil has all five monomials
of degree four as minors. Every nonzero entry occurs in the first two
rows or columns, so both systems vanish from degree five on.

**Indistinguishable minor spaces.** The two singular pencils have
literally equal systems at every order. The identity output map
therefore realizes simultaneous equivalence.

**The common radical.** The last basis vector is in the common
radical of the first size-six pencil. For the second pencil, six
coordinates of products against basis vectors read back the six input
coordinates, so the common radical vanishes.

**Failure for singular pencils.** Simultaneous equivalence of all
minor spaces fails to distinguish these two singular classes in
$(1,6,2)$ and their two polars in $(1,6,19)$.

**Evaluation at an endomorphism.** Let $T$ act on $V=K^n$ over any
field and write $R=K[X]$. Evaluation $\epsilon:R^n\to V$ sends a
constant vector to itself and $pu$ to $p(T)\epsilon(u)$.

**Truncated relations.** Let $L_j$ be generated in $R^n$ by
$Xv-Tv$ for constant vectors $v$ and by $X^j R^n$. Evaluation takes
$L_j$ into $\operatorname{im}T^j$ and $X^a v$ reduces to $T^a v$
modulo $L_j$.

**Reduction to constants.** The polynomial vector $u$ is congruent
to its constant evaluation modulo $L_j$. In particular, $u\in L_j$ if
and only if $\epsilon(u)\in\operatorname{im}T^j$.

**The quotient dimension.** Evaluation induces a $K$-linear
isomorphism $R^n/L_j\simeq V/\operatorname{im}T^j$. Its dimension
is $\dim_K\ker T^j$. This works in every characteristic.

**Elementary divisors of the truncated lattice.** If a
$K[X]$-submodule $L\subseteq R^n$ contains $X^jR^n$, it has full
rank over $R$. Each Smith coefficient divides $X^j$ and hence is
associated to $X$ raised to its degree.

**Product formula.** The $K$-dimension of $R^n/L$ is the degree
of the product of the Smith coefficients. For $L_j$ this product is
therefore associated to $X^{\dim\ker T^j}$.

**Complementary factors.** For any $k$ distinct indices, the
product of all Smith factors divides $X^{j(n-k)}$ times the product
of the selected factors. Thus the latter weighted product is divisible
by $X^{\dim_K(R^n/L)}$.

**Weighted alternating forms.** For every alternating $k$-form
$a$ over $R$ and $v_1,\dots,v_k\in L$, the polynomial
$X^{j(n-k)}a(v_1,\dots,v_k)$ is divisible by $X^{\dim_K(R^n/L)}$.
It suffices to test injective tuples of the Smith basis of $L$.

**Attainment.** The determinant of a Smith basis of $L$ is
associated to $X^{\dim_K(R^n/L)}$. Hence $X^r$ divides all determinants
of $n$ elements of $L$ precisely for $r\le\dim_K(R^n/L)$.

**Testing on generators.** To prove that a multilinear map takes
tuples from a span into a fixed submodule, it suffices to test tuples
from its generating set. In particular, divisibility of full
determinants is tested on generator tuples.

**Expanding a cutoff row.** Suppose every order-$k$ coordinate
minor of $X I-T$ multiplied by $X^{j(n-k)}$ is divisible by $X^r$.
The same is true after replacing any of the rows by multiples of
$X^j$. Expansion along such a row reduces the order by one and absorbs
exactly one factor $X^j$.

**The weighted minor criterion.** For any field and endomorphism
$T$ of $K^n$, the inequalities $r\le\dim_K\ker T^j$ are equivalent to
divisibility by $X^r$ of every order-$k$ coordinate minor formed from
rows $Xv-Tv$, multiplied by $X^{j(n-k)}$, for $0\le k\le n$.

**Extending functionals.** Every $K$-linear functional $\ell$ on
$K^n$ has an $R$-linear extension sending a constant vector to the
constant polynomial $\ell(v)$. Its value on $Xv-Tv$ at $X=z$ is
$\ell(zv-Tv)$. Coordinate functionals extend to coordinate projections.

**Operator minors.** For $k$ vectors $v_i$ and functionals $\ell_b$,
write $p(X)=\det(\ell_b((XI-T)v_i))$. This is an alternating evaluation
of the relation vectors. The preceding divisibility test is unchanged
if all such functionals are allowed in place of coordinates.

**Local test on a binary form space.** At $[t:-1]$ let $V(t,e,r)$
consist of forms $F$ for which $X^r$ divides $X^e F(t+X,-1)$.
This is a linear subspace. For a pencil $A$, put
$B(A,t,j,r)\iff M_k(A)\subseteq V(t,j(n-k),r)$ for $0\le k\le n$.

**Normalized chart.** If the first member is nonsingular, write
$T$ for its ratio with the second. At $[t+z:-1]$ the pencil is the
first pairing applied to $(zI-(T-tI))v$ and $w$. All covectors occur
by varying $w$. Thus the operator minors are precisely the polynomials
obtained from pencil minors in this chart.

**Reconstruction at each root.** In the normalized chart,
$B(A,t,j,r)$ holds precisely when $r\le\dim\ker(T-tI)^j$.
Consequently coefficient-space inclusion $M_k(A)\subseteq M_k(B)$
at every order implies the opposite inequality for all local kernel
dimensions, provided both first members are regular.

**A minor nonzero at the origin.** If $\operatorname{rank}T\ge m$,
one can choose $m$ vectors and $m$ functionals with
$\ell_b(Tv_i)=\delta_{bi}$. Their operator minor has nonzero constant
term.

**Adding a kernel vector.** If $\dim\ker T>k$, then for any
$k$ functionals there is a nonzero vector $u\in\ker T$ killed by all
of them. Some functional takes value one on $u$.

**Padding.** If $\dim\ker T>k$, every order-$k$ operator minor
multiplied by $X$ is an order-$(k+1)$ operator minor. The added row has
first entry $X$ and zero elsewhere.

**Descending the test.** Let $j\ge1$ and suppose $X^r$ divides
every weighted minor of order $k+1\le n$, where $2k<n$. If the rank
is at least $k+1$, a constant term forces $r\le j(n-k-1)$. Otherwise
the kernel has dimension greater than $k$ and padding gives
divisibility in order $k$ as well.

**Upper half suffices.** For $j\ge1$ the order tests on
$\lceil n/2\rceil\le k\le n$ alone are equivalent to
$r\le\dim_K\ker T^j$. The bound is valid over an arbitrary field.

**Upper orders in the normalized chart.** For $j\ge1$, restriction
of $B(A,t,j,r)$ to orders $2k\ge n$ leaves its truth value unchanged.
Inclusion of these upper spaces suffices for the kernel inequalities.

**Recovering similarity.** If the first members are regular and
the corresponding spaces of orders $2k\ge n$ through $n$ agree, the dimensions of all shifted
kernels agree. Thus the two ratios are similar. The resulting
congruence keeps the ordered output coordinates fixed.

**Finding the same regular member.** The first pairing is
nonsingular exactly when a form in the top system is nonzero there.
Consequently the same member is regular for both pencils when these
systems agree. A single output change then puts both in a regular
chart.

**Fixed matching map.** For systems of symmetric matrices, any
fixed output isomorphism carrying one tensor to the other by changes
in the inputs carries every minor space to its counterpart. In the
opposite direction for regular pencils, equality of the upper spaces gives
congruence in the original coordinates.

## Regular pencils in arbitrary size

**Recognition of regular pencils in all sizes.** If $B$ is a
regular complex symmetric pencil, a prescribed invertible output map
$w$ carries the spaces $M_k(A)$ to $M_k(B)$ for $\lceil n/2\rceil\le k\le n$ if and
only if there is a single $f\in{\rm GL}_n$ with
$wA(x,y)=B(fx,fy)$ for all $x,y$. In particular the simultaneous
orbit of the spaces is a complete invariant.

**Algebras and their polars.** For Hilbert function $(1,n,2)$,
assuming the second class is regular, isomorphism is equivalent to a
simultaneous match of all minor spaces. For the polar Hilbert function
$(1,n,\binom{n+1}{2}-2)$ the same test on the two relation pencils
is equivalent to isomorphism.

**Upper-order class test.** When $b$ is regular, choosing the same
output change at every order $\lceil n/2\rceil\le k\le n$ decides
$a=b$ and the equality of the two polar classes. Every such change
automatically identifies the spaces of all lower orders.

**Removing the weight.** For every polynomial $p$ and all
nonnegative integers $e,r$, one has $X^r\mid X^ep$ if and only if
$X^{r-e}\mid p$, with truncated subtraction. Thus
$V(t,e,r)=V(t,0,r-e)$.

**Common order.** The extended natural number $\nu_t(M)$ is the
least $i$ for which some member of $M$ fails to vanish to order $i+1$.
The empty minimum is infinite. For a polynomial space $M$, the test
$M\subseteq V(t,e,r)$ is equivalent to $r\le e+\nu_t(M)$.

**The minimum formula.** For a regular first member, every
$t\in\mathbb C$ and every $j\ge1$,
\[
\dim\ker(T-tI)^j=\min_{\lceil n/2\rceil\le k\le n}
   \bigl(j(n-k)+\nu_t(M_k)\bigr).
\]
The minimum is taken in the extended natural numbers.

**Support of the profile.** For a valid list of blocks of total
size $n$, $\operatorname{profile}(t,n)$ is the total multiplicity at
$t$. The sum of these multiplicities over any finite set is at most
$n$, with equality exactly on sets containing all block roots.

**A one-sided root set.** For two operators with records of the same
size $n$, matching the shifted nullities for $1\le j\le n$ at the
roots of the first record suffices for similarity. The comparison
at $j=n$ forces the second record to have no other roots.

**Numerical recognition in a common chart.** Fix nonsingular
first members and let $S$ be the at most $n$ roots of the first
operator's record. Testing $\nu_t(M_k)$ only for $t\in S$ and
$\lceil n/2\rceil\le k\le n$ is equivalent to congruence with fixed
outputs. Agreement of these finitely many numbers forces equality of
the full spaces in every order.

**Roots of the determinant.** In a regular chart the tested
parameters are exactly the roots $t$ of $\det(tA_0-A_1)$, with
at most $n$ distinct values. Their membership can therefore be
specified without choosing a block list.

**Comparing numbers only.** In a chart where both first members
are regular, the equality of the upper minor orders at the roots
of $\det(tA_0-A_1)$ is equivalent to equality of all the minor spaces,
and to congruence with the ordered output fixed.

**The numerical test on classes.** Normalize the first pencil
once. To compare it with another, find a change of output on the
second whose first member is nonsingular and which passes the root
test against the first pencil. Existence is equivalent to isomorphism
of the output algebras, and also of their polars.

**Leading data of an operator minor.** The polynomial
$\det(\ell_b((XI-T)v_i))$ has degree at most $k$ and its $X^k$
coefficient is $\det(\ell_b(v_i))$. In particular it is monic of
degree $k$ for dual frames.

**Fixed row frames.** A tuple $v$ with a dual tuple $d$ has a
monic degree-$k$ minor. Write $W_v$ for the vector space spanned by
its operator minors as the covectors vary. Every element has degree
at most $k$.

**Invariant row span.** Suppose every functional vanishing on
the rows also vanishes on their images under $T$. Then every minor
on these rows factors as the minor for a dual frame times the
determinant of the leading matrix.

**Row reduction.** If the span is not invariant, a covector
annihilating all rows detects the image of one pivot row. Subtract
multiples of this row from the others. Every minor is unchanged,
and the covector now kills the images of all nonpivot rows.

**Deleting the pivot.** The remaining rows have a dual frame.
Every minor on them occurs up to sign among the original minors.
Conversely a polynomial dividing all minors on these rows divides
all the original minors by expansion along the pivot.

**One lower-order frame.** In the noninvariant case there is a
frame $u$ with one fewer row for which $W_u\subseteq W_v$ and every
common divisor for $u$ is also a common divisor for $v$.

**Removing a leading term.** For a degree bound $k+1$, subtraction
of the leading coefficient times a monic frame minor leaves degree
at most $k$. It preserves any divisibility condition shared by the
minor and the given polynomial.

**Fixed-row span theorem.** Over any field, $W_v$ is precisely
the degree-at-most-$k$ polynomials divisible by every common divisor
of the minors on $v$. No factorization into linear factors is needed.

**Local form.** Over an algebraically closed field one can
replace common polynomial divisors in the fixed-row criterion by
the powers of the individual linear factors.

**Linearity in one row.** With all other vectors and all
covectors fixed, an operator minor is linear in the remaining
row as a polynomial-valued function.

**Simultaneously avoiding subspaces.** Over an infinite field,
let a finite family of vector-valued functions on a finite tuple be
linear or constant in each variable separately. If each function can
avoid its assigned linear subspace, all can do so on the same tuple.
The subspaces may differ and the vector spaces need not be
finite-dimensional.

**Finitely many tests on the row space.** Given finitely
many linear subspaces of the polynomial ring, there is a tuple of
$k$ rows for which containment of the row space in each test
subspace implies containment of the row space for every tuple.

**Frames and the leading term.** For $k\le n$ there
is a pair of dual frames of length $k$. A row tuple admits a dual
frame exactly when at least one minor has nonzero coefficient of
$X^k$. This supplies the linear test for
independence.

**A finite list of possible common powers.** On a row frame,
any positive power $(X-t)^r$ dividing every minor satisfies $r\le k$
and $t$ is an eigenvalue of the operator. The degree bound comes
from the monic frame minor. Off the spectrum, applying a left
inverse of $tI-T$ to the columns makes the evaluated determinant one.

**One frame for all roots.** If $K$ is infinite and $k\le n$,
there is a row frame whose minors have precisely the same common
linear factors, with multiplicity at every $t\in K$, as all minors
of size $k$. Include the leading coefficient test and the powers at
every eigenvalue in a single finite family.

**The full space of operator minors.** Let $K$ be algebraically
closed and $0\le k\le n$. The span of the size-$k$ minors of
$XI-T$ is exactly the space of polynomials of degree at most $k$
divisible by all their common root powers. One fixed frame of
$k$ rows already spans this whole space as the columns vary.

**The regular affine chart.** Restriction to $(z,-1)$
is injective on the homogeneous forms of degree $k$ represented
by a polynomial chart. Agreement on this line forces agreement of
the other chart polynomials away from zero and hence everywhere,
including their leading coefficients.

**Translation of a root condition.** For a polynomial $p$
representing $F(z,-1)$, membership in the unweighted local space at
$t$ of order $r$ is equivalent to $(X-t)^r\mid p$. This follows
by substituting $X+t$ and $X-t$ in the two directions.

**Identification on the regular chart.** For a pencil
with invertible first member and ratio operator $T$, the restrictions
of all forms in its size-$k$ minor space are precisely the polynomial
functions belonging to the size-$k$ operator span for $T$. The
pairing of the first member identifies arbitrary covectors with
column vectors.

**The complete linear system with prescribed base orders.**
Assume the first member is regular and $k\le n$. A homogeneous
form of degree $k$ belongs to the minor space exactly when its
restriction to the regular chart has degree at most $k$ and
vanishes to every order shared by the minors at every point.

**Order by common multiplicities.** Let $A$ and $B$ have
regular first members. Their sizes may differ. In each common
size $k$, $\mathcal M_k(A)\subseteq\mathcal M_k(B)$ if and only if
$\nu_t(\mathcal M_k(B))\le\nu_t(\mathcal M_k(A))$ for every $t$.
Equality corresponds to pointwise equality of orders.

**Support and finiteness.** For a regular pencil and
$0\le k\le n$, the common order at any finite point is at most
$k$. It vanishes away from the determinant roots. This includes
the empty minor.

**One-sided finite test for inclusion.** For each $k$,
to test $\mathcal M_k(A)\subseteq\mathcal M_k(B)$ it suffices to
compare the common orders at the roots of $\det B$. The set of
tested points is the same for every $k$ and has at most the size
of $B$ elements. This applies to regular pencils of different sizes.

**A cofactor vector.** On $k+1$ fixed input vectors and
$k$ fixed covectors, take the signed maximal minors. Pairing this
vector with any new column gives the determinant obtained by
prepending that column.

**Divisibility after row replacement.** Let $D$ be square,
and let $i$ be a row. If $p$ divides every entry of a linear
combination of the rows and every cofactor minor along $i$, then
$p^2$ divides $\det(D)$ times the coefficient of row $i$ in that
combination. This argument works over any commutative ring.

**Three consecutive sizes.** If $p$ divides all size-$(k+1)$
minors, then $p^2$ divides the product of a size-$(k+2)$ minor
and a size-$k$ minor on its last $k$ rows. Their columns are
arbitrary and need not be nested. Expand along the second row
after replacing it by the cofactor combination of the last $k+1$
rows built from the smaller column tuple.

**Nested witnesses.** Fix two column tuples, an injection of
the smaller row positions into the larger, and two subspaces to
avoid. Over an infinite field, if each minor can separately avoid
its subspace, a common row tuple makes both avoid them while
respecting the prescribed nesting.

**Bounding the order of a product.** If neither of two
polynomials is divisible by the next power beyond $a$ and $b$
respectively, any power of $X$ dividing the product has exponent
at most $a+b$.

**Convexity of the minor orders.** For an operator over an
infinite field let $d_k$ be the largest exponent such that $X^{d_k}$
divides all size-$k$ minors. Then $2d_{k+1}\le d_k+d_{k+2}$
whenever these orders are finite. The two extremal minors can
be chosen on nested rows with unrelated columns.

**Discrete convexity.** For a naturally valued sequence on
$0,\dots,n$ with nondecreasing successive differences, a local
minimum, tested only against the neighbors in the interval, is a
global minimum. With initial value zero the sequence is
nondecreasing.

**Supporting slopes.** Suppose $f$ is convex on
$\{0,\dots,n\}$ and $0\le f(i)\le i$. For each $k$ there is
$j\le n$ such that $j(n-i)+f(i)$ is minimized at $i=k$.
Take $j=0$ at zero and the preceding first difference elsewhere.

**Inverse minimum formula.** For such $f$, put
$g(j)=\min_{0\le i\le n}\{j(n-i)+f(i)\}$. Then
$f(k)=\max_{0\le j\le n}\{g(j)-j(n-k)\}$. In particular, for
two such pairs, pointwise comparison through $n$ is equivalent
for the original sequences and for their transforms.

**Existence of the operator orders.** Over any field, for
each $k\le n$ there is a unique common exponent $d_k$ lying
between zero and $k$. Weighting the minors by $X^e$ shifts the
exponent by $e$.

**The two transforms for operators.** Over every infinite field
the common orders of $XI-T$ at zero and $g(j)=\dim\ker(T^j)$
form a minimum pair. In particular the largest common exponent
for size $k$ is $\max_{0\le j\le n}(\dim\ker(T^j)-j(n-k))$.
No eigenvalue splitting or Jordan normal form is needed.

**Finite orders on a regular pencil.** Define $d(t,k)$ to
be the common order of the minor space on the regular chart,
as a natural number. For $k\le n$ this is the exact exponent at
zero for the operator $T-tI$.

**The maximum formula for every minor size.** In a regular
chart with ratio $T$ write $h_j(t)=\dim\ker(T-tI)^j$. Then
$$
\nu_t(M_k)=\max_{0\le j\le n}\{h_j(t)-j(n-k)\}.
$$
A Segre record computes the same maximum from its truncated block
length sums. The order sequence in $k$ is convex and the two
formulas are inverse.

**Ordered recognition in the regular chart.** For regular
pencils of the same size the following are equivalent. All upper
half minor spaces of $A$ lie in those of $B$. This holds in all
sizes. At each determinant root $t$ of $B$, the shifted nullities
of $A$ are at least those of $B$ for $1\le j\le n$. Only a
fixed chart is involved.

**Comparison at one size.** For a minimum pair $(f,g)$
one has $f(k)\le a$ precisely when $g(j)\le j(n-k)+a$ for
every $0\le j\le n$. Thus the $k$th order is zero if the nullity
of the $j$th power is at most $j(n-k)$ for all $j$.

**Splitting one two-block.** Suppose a root has $r$
blocks of size two, with no further block at that root. Replacing
one by two singletons changes the nullity at $j=1$ from $r$ to
$r+1$ and leaves all others fixed. The common order changes
only for $k=n-r$, where it goes from zero to one.

**Records for a missing size below the top.** For
$n=2(r+1)+s\ge3$, take $r+1$ two-blocks at $0$ and $s$
singletons at $1$. For the second list split a two-block at $0$.
Both are admissible of size $n$. They have different lengths,
which rules out projective equivalence.

**The only changed root and power.** The two records agree
for every $(t,j)\ne(0,1)$. At $0$ the first profile is
$(r+1)\min(j,2)$, and the second has value $r+2$ at $j=1$.

**Exact order change for these records.** For any two
minimum pairs with these profiles at $t$, the order sequences
agree at every index except possibly $n-(r+1)$ at $t=0$.
There the values are zero and one, respectively.

**A missing determinant.** For $n\ge2$, compare one
block of length $n$ at $0$ with a block of length $n-1$ at $0$
and a singleton at $1$. Both records are admissible and they
cannot match. At any root and power $j$ the two profiles are at
most $j$, so all orders below size $n$ vanish.

**An indispensable index.** For $n\ge2$ write
$I_n=\{k:2\le k\le n,\ 2k\ge n\}$. For every $k\in I_n$
there exist two admissible records of size $n$ that are not
projectively equivalent but have the same common orders in
every available size other than $k$.

**Realized witnesses.** For each required size $k$, two
distinct regular algebra classes with Hilbert function $(1,n,2)$
have representatives with literally equal minor spaces in every
size except $k$, including the zero spaces above $n$.

**The size-one space is automatic.** For any surjection
$\operatorname{Sym}^2 V\to W$, the size-one minors span all
linear functions on $W^*$. Every invertible change of $W$ sends
that space onto the size-one space of any other surjection with
the same target, even for a different source dimension.

**Sufficient sets of sizes.** Suppose $n\ge2$ and $S$
contains $I_n$. Two pencils representing algebra classes, the
second regular, are isomorphic precisely when one output change
identifies the minor spaces for all $i\in S$. The permitted
sizes in $S$ need not be bounded by $n$.

**Exact recognition criterion.** A set $S$ of sizes
separates the regular $(1,n,2)$ algebra classes by one simultaneous
change of coordinates if and only if it contains $I_n$. Each
omitted required index admits counterexamples with identical
spaces in all other sizes in fixed coordinates. For $n=2$ the
determinant alone is necessary and sufficient.

**Exact criterion on the polar side.** For $n\ge2$ and
$2+m=\binom{n+1}{2}$ with $m>0$, the same sets of sizes
recognize the polar $(1,n,m)$ classes of regular pencils. Existence
and uniqueness of the dual classes transfer both necessity and
sufficiency.

**Unique smallest test.** Among finite sets of sizes, the
unique least set is $I_n$. It has cardinality $\lfloor n/2\rfloor+1$
for $n\ge3$, and cardinality one for $n=2$. The uniqueness and
count apply on both sides of polarity.

**Endpoint bounds.** For a minimum pair on $0,\dots,n$,
put $m=f(n)$. Then $g(0)=0$, $g(j)\le m$ for all $j$, and
$g(j)=m$ for $j\ge n$. Every minimum is attained.

**Long powers.** If $m=f(n)<2(j+1)$, then
$g(j+1)=\min(m,g(j)+1)$. Once the root multiplicity is known,
only the first $\lfloor m/2\rfloor$ powers can carry additional
information.

**Small minors.** For $i<n$ and $2(n-i)>m$ one has
$f(i)=\max(0,f(i+1)-1)$. Consequently the top order and
the last $\lfloor m/2\rfloor$ orders below it determine
all the others.

**Root multiplicities.** The order of the top minor space
at $t$ equals the total size of blocks over $t$. Its sum over the
determinant roots is $n$. Inclusion of the top spaces for regular
pencils of the same size forces equality of the top spaces and
of all their multiplicities.

**Local tests for inclusion.** For two regular pencils of
the same size test only roots $t$ of the proposed containing
pencil $B$. Require equal determinant multiplicities $m_t$ and
compare the common orders in sizes $n-b$ for $1\le b\le
\lfloor m_t/2\rfloor$. This is equivalent to inclusion of the
minor spaces in every size.

**Local tests using powers.** Instead one can compare
$\dim\ker(T-tI)^j$ for just $1\le j\le\lfloor m_t/2\rfloor$
at the same roots, again with equal determinant multiplicities.
The result is equivalent to the complete inclusion test.

**Two equivalent local signatures.** For two minimum pairs
with common terminal value $m$, the sequences $f$ agree exactly
when their entries $f(n-b)$ agree for $1\le b\le\lfloor m/2\rfloor$.
The same condition is equivalent to agreement of $g(j)$ in
that short range. Thus one can choose which signature to use
separately for each root.

**Mixed tests on the first determinant.** Normalize both
pencils in a common regular chart. At each distinct root of
the first determinant compare its multiplicity, and choose
either short signature to compare there. Agreement in this
test is equivalent to congruence with the output fixed.

**Class-level mixed recognition.** For either the output
or the polar algebras, fix a regular chart of the first pencil
and any assignment of signature choices to its roots. Isomorphism
is equivalent to existence of a single output change on the
second giving a regular chart and passing all these local tests.

**Exact query count.** Apart from checking determinant
multiplicities, the mixed test uses
$\sum_t\lfloor m_t/2\rfloor\le\lfloor n/2\rfloor$ scalar entries.
Twice the count plus the number of odd multiplicities is $n$.

**Finite comparison on a chosen table.** Given the finite
support of the first determinant, compare top multiplicities
there and compare one number at each member of the query set.
The entries may be read as orders or shifted nullities according
to the chosen mode at that root. The finite comparison is
equivalent to fixed-output congruence.

**Simple determinant roots.** If the first regular pencil
has only simple determinant roots, congruence in a common
regular chart is equivalent to equality of the two determinant
lines. The second pencil need not be assumed to have simple roots.

**Testing a fixed determinant.** Encode the blocks over
one root by a list of positive lengths $L$ of sum $m$.
Write $s_L(j)=\sum_{\ell\in L}\min(j,\ell)$. For a specified
query $b$, a pair of lists of sum $m$ is a witness if each
has fewer than $n$ parts, their profiles differ, and all
other entries of the chosen short row coincide.

**The first query.** The lists $(m)$ and $(m-1,1)$
separate the first minor-order query at every $m\ge2$ in
ambient size $n\ge3$. Their orders in codimension at least two
vanish. For $m=2,3$ the same pair handles the single power query.

**A power entry in isolation.** When $m\ge4$ and
$1\le b\le\lfloor m/2\rfloor$ compare $(b,b)$ and
$(b+1,b-1)$, appending the same extra block $m-2b$
and omitting lengths zero. Both have fewer than $n$ parts.
The profiles agree at all powers except $b$.

**Higher order entries.** To test codimension $b\ge2$
at a fixed multiplicity $m=2b+s$, take the lengths
$(s+2,2^{b-1})$ and $(s+2,2^{b-2},1,1)$. The first two
nullities of the first list are $b$ and $2b$. Splitting the
last two-block isolates the required order.

**Indispensability at the level of partitions.** For
$n\ge3$, $m\le n$, and every $b$ with $1\le 2b\le m$,
there is such a witness for either of the two short rows. This
includes the case $m=n=3$ where splitting a two-block into two
singletons on top of a singleton would violate surjectivity.

**Removing one root.** Delete from a valid block record
all blocks labelled $t$. The size decreases by the multiplicity
at $t$, the profile there becomes zero, and all other profiles
and multiplicities are unchanged.

**Changing the lengths at one root.** Replace the removed
blocks by any partition of the same multiplicity with fewer
than $n$ parts. The resulting record is admissible, has the
original multiplicity at every root and keeps every other
profile unchanged.

**No projective coincidence after replacement.** A projective
change of variable preserves the multiset of all block lengths.
Cancelling the unchanged summand leaves the two different local
partitions. Thus the two new records cannot match, even if roots
of the same multiplicity can be exchanged.

**Concrete entries from a block record.** In a regular
chart, a short-table entry can be read from any Segre record.
After changing a single partition the determinant line stays
fixed. The entry at the changed root is computed by that
partition alone.

**Algebras in a determinant fiber.** A point of the fiber
records a representative, regular first member, its algebra
class, and equality of its determinant line to the prescribed one.
Each allowed local replacement gives such a point and recovers
its modified block record.

**Matching all but one local query.** Fix the determinant
line of a surjective regular pencil and choose either type of
short table at each root. For $n\ge3$, deletion of any one
entry allows representatives on this line with different algebra
classes and with every remaining entry equal.

**The complete table on a prescribed line.** Two points in
the determinant fiber agree on all prescribed queries exactly
when their representatives are congruent in the fixed chart.
In particular they then give the same algebra class.

**No entry is redundant in a fixed table.** Let $n\ge3$
and prescribe the determinant line of any surjective regular
pencil. Fix one signature choice at each root. Among subsets
of its specified finite table, only the entire table separates
nonisomorphic classes. This result applies to deleting entries from the chosen rows.

**The polar and size-two cases.** The same local deletion
criterion holds for the polar classes. For $n=2$ every two
points in a fixed determinant fiber already give the same class,
so the empty table suffices.

**Regularity on an arc.** Along any polynomial family of
symmetric pencils the determinant of the first member is a scalar
polynomial. If the first member is regular at zero then it is
regular for all but finitely many parameters.

**Realizing an orbit along the regular part.** A pencil
with regular first member and a record representing $x$ lies
in the orbit of $x$. Along a polynomial family it suffices to
check this for nonzero parameters where the first member is
regular, provided it is regular at zero. The zero fiber then
gives a specialization of algebra classes.

**A presentation of a regular ratio.** Suppose a regular
ordered pencil on $V$ has entries $B(fx,fy)$ and
$B(Tfx,fy)$, where $f:V\to U$ is linear and the spaces have
the same finite dimension. Then $f$ is invertible and the ratio
is conjugate to $T$. No inverse, nor any hypothesis on $B$,
is needed in the presentation.

**Pairs of forms on arbitrary vector spaces.** An ordered
pair of symmetric bilinear forms on a finite-dimensional complex
space yields a quadratic projection after a choice of coordinates.
Injectivity of the first form gives regularity, and a presentation
of the pair transfers to the projection.

**An arc criterion in terms of presentations.** On a finite
complex space, let both forms of a symmetric pair depend
polynomially on a parameter. Suppose the special first form
is nondegenerate and the special pair presents a ratio with
record representing $y$. If the generic pairs admit presentations
by operators with records representing $x$, then $y\le x$.
The presenting operators and bases may vary with the parameter.

**Orthogonal sums of deformations.** Adding the same
symmetric presentation in a second space preserves polynomial
dependence and injectivity at the special fiber. The new ratio
is presented by the direct sum of the two operators.

**Specialization of two prescribed records.** A polynomial
family presenting $T$ for each nonzero parameter and $S$ at zero,
with nondegenerate first form at zero, gives the specialization
whenever the two records represent algebra classes. One may
first add any unchanged summand admitting a symmetric pairing.

**Translation of a ratio.** Adding $\lambda$ times the
first form to the second adds $\lambda I$ to the ratio on
both fibers. Thus a deformation at zero gives one at any
common eigenvalue.

**The elementary block move to be proved.** For $p\ge q+2$,
replace blocks $p,q$ at a single root by $p-1,q+1$,
omitting a zero length. Keep every other block fixed. We will
exhibit a specialization whenever the resulting records are
admissible. Use the reversed coordinate basis $e_i$ of a block
of length $m$, indexed from zero and extended by zero outside
the block. The nilpotent operator sends $e_i$ to $e_{i+1}$.

**Hankel forms in chain coordinates.** Set $\delta_m(s)=[s+1=m]$.
The usual antidiagonal form takes the value $\delta_m(i+j)$
on chain vectors $e_i,e_j$. Any function $a$ supported on
$0,\ldots,m-1$ gives a form with entries $a(i+j)$, including
when either vector vanishes.

**Convolution on a finite chain.** A shifted vector
$v_i=\sum_{\ell<p} z_\ell e_{i+\ell}$ advances to $v_{i+d}$
under the $d$-th power. Pairing with another atom convolves
the moments with $z$. For $\delta_m$ with $m\le p$ this keeps
just $z_{m-1-s}$ when $s<m$, and zero otherwise.

**First cancellation.** Write $h=p-q$,
$a_s=\delta_{p-1}(s)-t^2\delta_p(s)$,
$c_s=t^h\delta_p(s)$ and $z_\ell=-t^h/t^{2(\ell+1)}$.
At $t\ne0$ the convolution of $z$ with $a$ equals $c$.
All but the last antidiagonal cancel by $t^2 z_{\ell+1}=z_\ell$.

**Second cancellation.** Use on the short block the correction
$b_s=-t^h z_{p-1-s}$ for $s<q$, zero otherwise. Then
$\sum_{\ell<p} z_\ell c_{s+\ell}+b_s$ is equal to
$-t^{2(s-q)}$ for $q\le s<p$, and zero elsewhere. In particular
all the final entries are polynomial even when a shear coefficient
has a pole.

**Moving vectors on the original pair of blocks.**
Take $F=H_p(a)\oplus H_q(b)$ with $H_m(u)_{ij}=u_{i+j}$.
Use $E_i=(e_i,0)$ and $G_i=(v_i,e_i)$ on the two chains.
For $t\ne0$ the three pairings on $EE,EG,GG$ are the moments
$a,c,d$, respectively, at $i+j$, with $d$ the surviving
short moment. Applying the nilpotent operator to the first
argument increases the sum by one.

**The two Gram matrices.** On the new indices
$\{0,\ldots,p-2\}\sqcup\{0,\ldots,q\}$ write $M_u(t)$ for
the block matrix with moments $a,c,c,d$ at $i+j+u$.
It is symmetric for every $u$ and $t$. At $t\ne0$ the
original pairing on the moving vectors recovers this same table.

**Polynomial forms in a fixed basis.** A symmetric table in
any finite basis extends uniquely to a symmetric bilinear form.
If the entries depend polynomially on a parameter, so do its
values on all pairs of fixed vectors. A second table agreeing
on the basis after a linear substitution agrees everywhere.

**A polynomial family of symmetric pairs.** Equip the target
chains with their product basis. The Gram forms of $M_0(t)$
and $M_1(t)$ give a polynomial pair on this fixed space. The
calculation on moving vectors presents the original nilpotent
ratio for every nonzero parameter.

**The fiber at zero.** For $p\ge q+2$ the three moments
specialize to $\delta_{p-1},0,-\delta_{q+1}$. Thus the first
form is the orthogonal sum of the antidiagonal pairings
with opposite signs and is nonsingular. The second is obtained
by one nilpotent step on the two new chains.

**Transfer at a single eigenvalue.** For every complex $a$
and $p>q$ the direct sum $J_p(a)\oplus J_q(a)$ deforms to
$J_{p-1}(a)\oplus J_{q+1}(a)$ through a polynomial family of
symmetric pairs. The case $p=q+1$ merely exchanges the lengths.

**A zero-length convention.** Write $[a;m]$ for a singleton
block when $m>0$ and the empty list when $m=0$. This records
$J_m(a)$ in both cases and contributes $\min(m,j)$ to the
profile at $a$ and zero elsewhere. The rule holds over any field.

**Specialization of algebra classes by a single transfer.**
For a regular pencil with two independent outputs, replace the
two indicated lengths at $a$ by $p-1,q+1$ and keep an arbitrary
complementary list fixed. If both records give algebra classes,
the second class lies in the Zariski closure of the first.
Reordering either list has no effect.

**Dominance at fixed size.** For block lists with root labels
in any set write $L\preccurlyeq M$ if $h_L(a,j)\le h_M(a,j)$
for every $a,j$, with $h$ the shifted-nullity profile.
At equal size the total multiplicity at each root is forced to
agree. Indeed all totals weakly increase and their sum is fixed.
Consequently no assumption on separate determinant data is needed.

**Endpoints of a strict interval.** If the two profiles differ,
choose the first positive difference at one root $a$, say at
$q+1$. Let $p$ be the first later position of equality.
Then $p\ge q+2$, both endpoints $q,p$ are positions of equality,
and every interior difference is strictly positive.

**Block lengths at the endpoints.** At a positive index of equality
adjacent to a strict difference, the discrete second-difference
identity forces the source to have strictly more blocks of that
length than the target. Thus $p$ occurs in the source and $q$
also occurs if it is positive.

**Isolating the chosen pair.** Move the two endpoint lengths
to the front by a permutation. Keep the remaining list $R$,
erasing only the long block when $q=0$. This gives valid source
and target block lists of the same size.

**Effect of a transfer.** Replacing $p,q$ at $a$ by
$p-1,q+1$ adds exactly one to $h(a,j)$ on $q<j<p$ and
changes no other entry. For a strict interval the resulting
profile therefore stays below the prescribed target profile.

**A decreasing integer.** The sum of the squares of all block
lengths drops by exactly $2(p-q-1)$ in a strict transfer.
Thus one can induct on this sum without enumerating roots or
choosing an ordering of the blocks.

**Paths of transfers.** Between two block lists put an edge for
a strict transfer, allowing permutations at no cost. Every
$k$-step path preserves size, increases the nullity profile
weakly, and lowers the sum of squares by at least $2k$.

**Factorization theorem for profiles.** Given two valid block
lists over an arbitrary label set, equality of sizes and
pointwise increase of the profile are equivalent to the
existence of a finite path of transfers. Its length is bounded
by half the difference of the sums of squares.

**Specialization by dominance.** Let $L,M$ represent classes
$x,y$ of Hilbert function $(1,n,2)$ in regular charts. If
$h_L(a,j)\le h_M(a,j)$ for all $a,j$ then $y\le x$. Indeed,
the terminal condition $h_M(a,1)<n$ forces independence of
the two outputs at every intermediate profile. Realize each
step and apply transitivity in the order on algebra classes.

**Strictness survives forgetting the coordinates.** Along a
profile increase, the represented classes are equal exactly
when the block lists differ by a permutation. A nonempty path
strictly lowers the sum of squares, an invariant even under a
simultaneous projectivity of the roots. Thus any genuine increase
gives a strict specialization.

**The ordered problem.** Keep the output coordinates fixed.
The input orbit of a symmetric system $A$ consists of laws of
$A(f\,\cdot,f\,\cdot)$ for $f\in\mathrm{GL}_n$. Write
$\operatorname{Limit}(A,B)$ when the law of $B$ belongs to
its Zariski closure. This is transitive and is unchanged by
constant changes of input basis. Our next goal is an exact
criterion for this relation on regular pencils.

**Vector-valued polynomial tests.** A finite sum of polynomial
scalar functions of a law times fixed vectors has polynomial
composition with each linear functional. If all values on a set of
laws lie in a fixed subspace, then so do the values on its Zariski
closure. This uses separation in the algebraic dual and works for
an infinite-dimensional target as well.

**Polynomial determinants with values in a ring.** For any
commutative complex algebra, products and determinants of
polynomial maps of the preceding kind are again polynomial.
In particular the output may be a function on the entire dual
space of the system.

**Reading minors on the full law space.** Restrict each input
to the first $n$ coordinates and project the product to the last
$q$. Pair with a variable output covector, then take a determinant
along fixed input frames. This polynomial map of the ambient law
recovers the corresponding minor of a symmetric system.

**Necessary minor inclusions in all output dimensions.** If
$\operatorname{Limit}(A,B)$ for ordered symmetric systems,
then $M_k(B)\subseteq M_k(A)$ for every $k$. This requires
neither regularity nor independence of the outputs.

**Records for ordered pencils.** For a regular first member
use the record of the ratio in that chart, taken up to permutation
only. Equal records put the two pencils in one input orbit.
Every positive-length record of the right size has a regular
realization, including a scalar ratio.

**Polynomial families for the ordered problem.** Suppose two
operators deform by a polynomial pair as above. Then any regular
realizations of their respective records are related by the
ordered Zariski closure. The proof uses only the input basis
change that follows from similarity of the ratios.

**Transfer paths with ordered outputs.** Every transfer path
gives an ordered limit. In the ordered space the intermediate
realizations need only be regular, so there is no admissibility
restriction. In particular this also covers the final
specialization to a scalar ratio.

**Ordered orbit closure theorem.** For symmetric pencils
$A,B$ with nonsingular first members and records $L,M$, the
following are equivalent. The input orbit closure of $A$ contains
$B$. All minor spaces of $B$ are contained in those of $A$.
The inclusions hold for $\lceil n/2\rceil\le k\le n$.
Every shifted nullity of $B$ is at least that of $A$.
There is a path of transfers from $L$ to $M$.

**Changing output coordinates.** Taking any fixed linear
combination of the outputs preserves ordered limits, also when
the combination is rectangular. In particular an invertible
change on both pencils preserves and reflects the relation.

**Coordinate-free criterion with regular target.** For
arbitrary ordered pencils $A,B$ of size $n$, suppose $B$
has some regular member. Then $B$ is an ordered limit of $A$
if and only if $M_k(B)\subseteq M_k(A)$ for
$\lceil n/2\rceil\le k\le n$. In particular neither regularity
of $A$ nor a choice of affine chart needs to be assumed.

**Short inequalities in either representation.** At each root
$t$ of the source of multiplicity $m$, check the same determinant
multiplicity in the target. Independently at each such $t$,
compare either the first $\lfloor m/2\rfloor$ shifted nullities
or the common minor orders of codimensions $1$ through
$\lfloor m/2\rfloor$. In each entry the target must be at least
the source. These tests are equivalent to ordered specialization.

**Forgetting coordinates and taking polars.** For any number
of outputs an ordered limit gives a specialization of the
underlying algebra classes if both systems represent such
classes. The same order comparison holds for their polar
classes. No choice of basis in either output is part of the
resulting algebra statement.

**Testing a strict specialization.** For regular representatives
of algebra classes, an ordered limit is strict after forgetting
the coordinates if and only if at least one of its minor-space
inclusions is strict. The same assertion holds for polar classes.

**Exactly which minor sizes decide ordered closure.** On
surjective regular pencils of size $n\ge2$, a set of minor
sizes decides ordered closure by inclusion if and only if it
contains every $k$ with $2\le k\le n$ and $n\le 2k$.
Sufficiency only requires regularity of the target. Necessity
uses both directions of the proposed test on the sharpness
witnesses for equality.

**Ordered comparison on a prescribed determinant line.**
For representatives $U,V$ of the same determinant fiber and
any fixed choice of local tests, $V$ is an ordered limit of $U$
if and only if the finite table of $U$ is coordinatewise at most
that of $V$.

**Output range along ordered limits.** For any number of
outputs an ordered limit has image in the original output
range. In particular every predecessor of a surjective system
is surjective.

**Intervals stay in the determinant fiber.** Between two ordered
orbits in a fixed regular, surjective determinant fiber, every
intermediate ordered pencil remains regular and surjective and
has the same determinant line. Thus a cover in this fiber is a
cover among all ordered symmetric pencils of that size.

**First possible increase of a local entry.** If a fiber has
two tables differing at one coordinate only, order the pair by
that coordinate. Keep the smaller table and take the least
attainable larger value with all remaining entries unchanged.
There is no intermediate attainable value.

**Local sharpness by covers.** For size $n\ge3$ and a fixed
surjective regular determinant fiber, every coordinate of any
mixed short table is the sole changing entry on some Hasse edge
of the ordered congruence classes. Its endpoints also give a
strict algebra specialization after forgetting the output basis.

**Recognizing a single transfer from its profile.**
A transfer with label $a$ and endpoints $q,p$ adds exactly the
indicator of $a$ and the open interval $(q,p)$ to the profile.
It gives a strict comparison, and determines a strict interval
with those endpoints.

**Possible subintervals.** Between the source and target of a
single move, any nonempty strict interval out of the source has
the same label and endpoints nested in the original interval.
If the endpoints agree, it already attains the target profile.

**An indivisible transfer.** A strict transfer is a cover for
the profile order when $p=q+2$ or the source contains no length
strictly between $q$ and $p$ at this root. A proper nonempty
strict subinterval would require an intervening block length.

**Extracting a prescribed pair.** Whenever the lengths $p>q$
are present at one label (with $q=0$ allowed), one can display
them first and leave the remaining list unchanged. This applies
both at the two original endpoints and to a proposed smaller move.

**Proper submoves.** If $q\le u<v\le p$ and $v-u\ge2$,
a move on $(u,v)$ out of the same source is below the prescribed
profile increase on $(q,p)$. When either endpoint differs,
the smaller move leaves a strict gap at $q+1$ or $p-1$.

**An intermediate list whenever the rule fails.**
If $p-q\ge3$ and a block of length $r$ satisfies $q<r<p$ at
this label, at least one of $r-q,p-r$ is at least two.
The corresponding proper submove gives a valid intermediate
list of the same size, strictly between the endpoint profiles.

**Hasse rule for labeled profiles.** At fixed size, the
dominance order on valid lists modulo permutations has a cover
exactly for a transfer satisfying the preceding length condition.
This holds with an arbitrary set of labels.

**Cover test directly on block lists.** Equivalently, after
a permutation the two lists have the same remaining list $R$
and initial blocks $(a,p),(a,q)$ and $(a,p-1),(a,q+1)$, with
the zero-length convention, $p\ge q+2$, and either $p=q+2$
or no intervening length at $a$.

**Hasse rule for ordered regular pencils.** For two pencils with
regular first members, the first input orbit covers the second
if and only if their block lists pass the preceding test.
Every intermediate ordered pencil is automatically regular
in this same chart.

**Two size-six covers.** At a single root, $(4,2)$ covers
both $(4,1,1)$ and $(3,3)$ in the ordered problem. The first
edge creates a third block and the second balances the two
existing blocks.

**Keeping auxiliary coordinates in an ordered-root lift.**
In order to follow collisions we will lift the order of the
roots together with a varying pencil. First, if a polynomial
in $d$ variables is symmetric over any commutative coefficient
ring $R$, it is a polynomial in the elementary symmetric
functions. The same expression is valid simultaneously under
every specialization $R\to k$ to a field.

**Combining separating polynomials.** Allow coefficients to
be evaluated by homomorphisms $f_b:R\to k$ as the base point
$b$ varies. If $f_b$ is surjective at the point being tested and
each ordering of its tuple can be separated from a family by a
polynomial, a single polynomial vanishes on the family and
equals one at every such ordering.

**Relative ordered-root lemma.** If $(b,e(x))$ lies in the
closure of $\{(a,e(y)):(a,y)\in S\}$ for the elementary
symmetric map $e$, some ordering of $x$ makes $(b,x)$ a
closure point of $S$. Only surjectivity of the coefficient
evaluation at $b$ is needed. A product over permutations
reduces the assertion to the symmetric-polynomial theorem.

**Joint equations for a law and its ordered roots.** Take the
coefficient ring to be the polynomial ring in the law entries.
Each coefficient evaluation is surjective. Thus a joint limit of
the law and the elementary symmetric values lifts to the law and
one ordered tuple. Forgetting the law gives the corresponding
limit of ordered tuples.

**Clearing a joint equation.** Substitute $F_i/D$ for each
root coordinate in a polynomial with law-dependent coefficients.
A sufficiently large common power of $D$ makes its value polynomial
in the law entries. The identity used for clearing holds even
where the denominator vanishes.

**Testing a rational graph on an orbit.** Suppose $y\le x$
and a representative of $y$ has nonzero denominator.
If the graph of the rational coordinates on all representatives
of $x$ with nonzero denominator lies in a set, the corresponding
point for $y$ is in its joint closure.

**Selecting root coordinates.** Fix a root tuple $u$ for
the source list $L$. For each label of $L$ choose a position
$\iota(a)$ at which it occurs. Only positions of actual labels
matter. The choices are available for every positive size.

**Moving the labels while retaining their lengths.** If
$M$ represents the same class as the source $L$, there is
a projective image $w$ of its ordered tuple $u$ such that
$w$ lists the roots of $M$ and replacing every label $a$ of
$L$ by $w_{\iota(a)}$ gives $M$ up to a permutation.

**Joint lift along an algebra specialization.** Suppose $L$
represents $x$ and $B$ represents $y\le x$, with regular first
member and ordered root tuple $v$. Some ordering $w$ of $v$
makes $(B,w)$ a joint limit of regular ordered pencils with
record obtained by tracking $L$ along projective images of $u$.
The label changes in this statement are simultaneous across
all blocks and all tests.

**Monic divisibility persists at joint limits.** Take two
univariate polynomials whose coefficients are polynomial in the
law and ordered roots. If the divisor is monic, divisibility
on a family persists on its joint closure, since evaluation
commutes with division by a monic polynomial.

**Summing vanishing orders at a collision.** Select finitely
many positions that are distinct in value on the moving family
and have one common value $t$ at the limit. If a polynomial
vanishes to order at least $r_a$ at each selected value on
the family, it vanishes to order at least $\sum r_a$ at $t$
in the limit. Use the product of the corresponding monic factors.

**A universal univariate minor.** For fixed row and column
vectors build a polynomial determinant with coefficients in
the law coordinates. At the law of $A$ it gives the restriction
of the desired minor to $(X,-1)$. This identity holds for any
ordered tuple of moving roots.

**Divisibility of all frame minors.** For a pencil in a regular
chart, an integer $r$ is bounded by the common order at a root
exactly when every universal minor on two fixed frames is
divisible after specialization by $(X-t)^r$.

**Orders on a tracked pencil.** On projective images of the
source tuple, the position map is injective on the distinct
labels of $L$. The shifted nullities at each of their images
equal the old shifted nullities, so all common minor orders
there equal the corresponding source orders.

## Collisions and counting

**Simultaneous collision inequalities.** If the algebra class
of a regular pencil $A$ specializes to that of $B$, fix any
ordering $u$ of the roots of $A$ and a regular first member on
each. There is a single ordered projective limit $w$ listing the
roots of $B$. With $\phi(a)=w_{\iota(a)}$, every root $t$ and
every size $k\le n$ satisfy
\[
 \sum_{a\in\operatorname{supp} L,\ \phi(a)=t}
      \nu_a(M_k(A))\ \le\ \nu_t(M_k(B)).
\]
All inequalities use the same assignment $\phi$.

**One block per root.** A row is a list of blocks with no repeated label. The nullity of its $j$-th shifted power at $t$ equals $\min(j,m_t)$, with $m_t$ the total length there. Packing a list into a single row preserves all $m_t$ and the total length. It preserves the block multiset if the list is already a row.

**The longest row.** For a valid list of labelled blocks, choose one longest block at each label. Their list is a nonempty row whenever the original list was nonempty, and occurs as an initial segment after permuting the blocks.

**Simultaneous sorting.** Every valid list of blocks is a permutation of a concatenation of nonempty rows. For each label the lengths decrease weakly down the rows, with absent lengths taken to be zero.

**A sharp cut.** After deleting the first $c$ sorted rows, write $r_c(t)$ for the remaining length at $t$. For every $j$ the profile satisfies $h_j(t)\le jc+r_c(t)$. Equality holds when $j$ is the largest remaining block length at $t$, taken as zero when no block remains.

**Minor orders from the rows.** For a regular pencil of size $n$ and a sorted block record, the common order of its $k$-minors at $t$ is precisely $r_{n-k}(t)$ for $0\le k\le n$.

**Merging rows along a map of labels.** In each row independently, identify labels according to $f$ and add block lengths with the same image. The merged list is valid and has unchanged total length. If $f$ is injective on the original support, the merged blocks are exactly the relabelled originals up to permutation.

**Adding multiplicities over a fibre.** The total length at $t$ after relabelling by $f$ is the sum of the old lengths over the fibre of $t$, computed inside any finite set containing the original labels. The same identity holds for every concatenation of merged rows.

**The merged rows stay sorted.** Componentwise inequalities between row lengths are preserved when summing over fibres. Consequently, after an arbitrary collision the row at each index is already the correct row of the sorted merged partition.

**Exact residual sums.** For any source record sorted into rows and any map $f$, the sum of the source orders of size $k$ over $f^{-1}(t)$ is the length at $t$ after deleting the first $n-k$ merged rows.

**One dominance test for a fixed collision.** For any chosen map $f$ of the source roots, the full set of collision inequalities is equivalent to the ordinary dominance test from the rowwise merged record to the target record. This equivalence does not need an assumption about the realizability of $f$.

**A quotient map for a divisor.** If $d$ divides $p$ in $K[X]$, reduction defines a surjective linear map $K[X]/(p)\to K[X]/(d)$, with kernel precisely the classes of multiples of $d$. This includes constant monic divisors.

**Rank of multiplication in a polynomial quotient.** For monic $p,d$ and a Bézout identity $up+vg=d$ with $d\mid p,g$, the kernel of multiplication by $g$ modulo $p$ has dimension $\deg d$. The image equals the kernel of reduction modulo $d$.

**Powers of a factor.** If $p=b^m q$ is monic with $q$ coprime to the monic polynomial $b$, the nullity of multiplication by $b^j$ modulo $p$ is $(\deg b)\min(j,m)$. The proof works also for $j=0$ and $m=0$.

**A cyclic operator with prescribed shifted nullities.** For multiplication by $X$ on $K[X]/(p)$, if $p=(X-t)^m q$ with $q$ coprime to $X-t$, then the $j$-th power of the shift at $t$ has nullity $\min(j,m)$.

**The row polynomial.** A list of blocks $(a_i,m_i)$ with labels sent to a commutative ring by $w$ defines the monic product $\prod_i(X-w(a_i))^{m_i}$. This construction commutes with base change and has degree $\sum_i m_i$ over a nontrivial ring.

**The cyclic record.** On the quotient by the row polynomial, multiplication by $X$ has exactly one block of size $m_t$ at each label $t$ of positive total length. This is the packed list, including when distinct input labels acquire equal values in the field.

**A top-coefficient functional.** Modulo a monic $p$ of degree $d$, let $\lambda$ take the coefficient of $X^{d-1}$ in the reduced representative. Every nonzero class has a monomial multiple with nonzero $\lambda$. Indeed if its reduced representative has degree $r$, one can take $X^{d-1-r}$.

**Symmetric product pairing.** The bilinear form $B(x,y)=\lambda(xy)$ is symmetric and nondegenerate, and multiplication by $X$ is self-adjoint for it. These assertions hold for every monic polynomial over a field, without separability.

**Fixed power coordinates.** For every monic $p$ of degree $d$, transport the quotient to $K^d$ by the power basis. In these coordinates the pairing of two basis vectors after $e$ powers of the operator is $[X^{d-1}]\bigl(X^{i+j+e}\bmod p\bigr)$.

**Symmetric realization in constant coordinates.** In dimension $d$, take the two Hankel matrices of the preceding formula for $e=0,1$. If $p$ is monic of degree $d$, the first form is invertible and the two forms present the operator of multiplication by $X$ on $K[X]/(p)$, here over $\mathbb C$.

**Polynomial dependence of the Hankel entries.** Reduction by a monic polynomial commutes with coefficient maps. For a row whose labels are entries of a variable tuple, every matrix entry therefore has one global polynomial expression, including on the diagonals where roots coincide.

**Pairs carrying block records.** A symmetric pair $(B,C)$ carries $L$ if $B$ is nondegenerate and $C(x,y)=B(Tx,y)$ for an operator with record $L$. Orthogonal sums concatenate such records. The condition persists on transporting the pair to standard coordinates.

**A cyclic family for one row.** With $w$ allowed to be any function on the labels of $L$, the Hankel pair of the row polynomial has block record obtained by relabelling $L$ by $w$ and packing equal labels. The assertion also holds for an empty list.

**Polynomial families of symmetric pairs.** A family on a fixed vector space is polynomial if evaluation of either form on any two fixed vectors is polynomial in the root tuple. Orthogonal sums preserve this property. After a fixed change of coordinates all components of the corresponding quadratic tensor are polynomial.

**A family for the entire record.** Given sorted rows and a choice of position for each source label, there exists a polynomial family on a fixed space. For every tuple $v$ the family carries the rowwise merge along $a\mapsto v_{\iota(a)}$. This includes tuples with arbitrarily many equal entries.

**Realization on the original input space.** If the rows have total size $n$, one polynomial family of projections $\mathrm{Sym}^2(\mathbb C^n)\to\mathbb C^2$ realizes every merged record, with first member regular at every tuple. Surjectivity is not required at the scalar ratios.

**Transporting a root limit to a law limit.** Let $A(v)$ be a family of quadratic projections polynomial on all tensor entries. If $w$ is in the Zariski closure of $S$ and all laws for $v\in S$ lie in a set $E$, then the law of $A(w)$ is in the closure of $E$.

**Transport along an actual projectivity.** If the tuple $v$ is in the ordered projective orbit of $u$, the relabelling $a\mapsto v_{\iota(a)}$ is a single fractional linear transformation on the support of $L$. It has no pole there. Every injective relabelling preserves admissibility.

**The projective orbit gives the same algebra class.** If $L$ represents $x$, sorting it and merging its rows along the positions of an actual projective image of the source tuple again gives a record representing $x$.

**Realizing a collision.** Suppose the rowwise merge along an ordered projective limit has an admissible block record. Then the corresponding algebra class is a specialization of the source. The ordered limit can be any Zariski closure point of the source tuple.

**Factoring a specialization.** Suppose the ordered tuple $w$ is a projective limit and its merged partition dominates the target at each label. There is a class $z$ with the merged record and $y\le z\le x$, obtained by the polynomial construction followed by fixed-label transfers. Target admissibility forces admissibility of the intermediate record.

**Regular specialization in all sizes.** For regular representatives of two algebra classes of Hilbert function $(1,n,2)$ and fixed orderings $u,v$ of the source and target determinant roots, $y\le x$ if and only if some permutation of $v$ is a projective limit of $u$ and satisfies the simultaneous minor inequalities. In the sufficient direction the candidate tuple need not first be identified with the roots of the target.

**Block-list criterion for an algebra degeneration.** If $L$ and $M$ represent $x$ and $y$, sort $L$ into rows. Then $y\le x$ exactly when some ordered projective limit of the source labels gives, by rowwise sums, a list dominating $M$. There is no choice of target tuple in this criterion.

**Passing to a tuple limit.** A tuple at the origin of a continuous-at-zero complex family belongs to the Zariski closure of a set containing the family on a punctured neighbourhood of zero. In particular an affine contraction realizes any constant tuple.

**One exceptional root.** Fix $a,b,c\in\mathbb C$ with $b\ne c$. The homographies $z\mapsto(bt+c(z-a))/(t+z-a)$ tend to $b$ at $a$ and to $c$ elsewhere. On any finite ordered tuple these give a family regular at zero, after cancelling the common factor at the exceptional positions.

**Ordered projective limits.** The Zariski closure of the ordered projective orbit of a complex tuple consists exactly of the projective images, constant tuples and assignments giving one source value an exceptional image and all other source values a common image.

**Allowed maps of the support.** In an affine chart an allowed root assignment is either a homography without poles on the source support or the map taking $a$ to $b$ and everything else to $c$ (including $b=c$). Applying any allowed map to the ordered source tuple produces a projective limit.

**Lifting an ordered limit to an assignment.** Conversely every projective limit of a nonempty ordered source tuple agrees with an allowed map applied to the whole tuple. Existence of one position per label suffices for this direction.

**Only the support matters.** The merge of sorted rows depends only on the restriction of the assignment to the original labels. For an admissible record the total size is automatically at least two.

**Complete regular-to-regular algebra order.** For any two regular records $L,M$ of the same size, take the partitions of $L$ in decreasing order of block lengths. Then $M$ is a specialization of $L$ if and only if an allowed map on the source labels sends $L$ to a rowwise sum whose shifted nullities at every label are at most those of $M$. This criterion uses the records alone.

**The minor and polar criteria.** The same order is equivalent to the existence of one allowed assignment satisfying the simultaneous inequalities on common minor orders. Both the partition and minor versions transfer under the order isomorphism to the dual Hilbert function $(1,n,\binom{n+1}{2}-2)$.

**A finite upper-half comparison.** It suffices to test the minor inequalities for $\lceil n/2\rceil\le k\le n$, at the images of the source roots alone. The equivalence with the full inequalities holds for each fixed assignment, even one that is not allowed by projective geometry.

**The target support is forced.** If the collision bounds hold, then the multiplicity of every target root is the sum of the source multiplicities mapping to it. The image of the support is exactly the target support. This makes the search for assignments finite.

**Finite comparison in a chart.** Given orderings of the source and target roots with multiplicity, try permutations of the target ordering. Each candidate must pass either the finite equality and cross-ratio test or a single-exception test on positions. Only upper-half minor inequalities at source images remain. The same finite test decides the polar comparison.

**The total lengths below the cuts.** For a list of rows $R$ put $D_c(R)=|R_{c+1}|+|R_{c+2}|+\cdots$, where each row size is the sum of its block lengths. Merging any sets of labels preserves the whole sequence $D$, including the size $D_0$.

**The dual equality at a cut.** For every $t,j$ there is a cut $c$ at which $H_L(t,j)$ equals $jc$ plus the length at $t$ below the cut. Consequently dominance of two sorted lists is equivalent to comparison of all the residual lengths separately at each label.

**Equality of all cut totals detects a permutation.** Whenever one sorted list dominates another, its sequence $D$ is pointwise at most the other sequence. Equality forces agreement of every labelled partition, up to permutation of the blocks.

**Two monotone invariants of regular classes.** Along a regular specialization $x\to y$ the number of distinct roots weakly decreases and all the cut totals weakly increase. If the cut totals stay fixed, the target is the pure rowwise merge for any assignment witnessing the comparison.

**Injective assignments.** Each entry of an ordered determinant tuple is in the label support. An allowed map injective there takes the ordered tuple to an actual projective image, even when given in the single-exception form. In that case the source has at most two distinct labels.

**Fixed support size.** If a regular specialization preserves the number of distinct roots, it can be represented by a fixed-label comparison after a projective change. If it also preserves the cut totals, it is an equality of algebra classes.

**The possible drops in support size.** A regular specialization losing distinct roots leaves only one or two. In particular there is no regular specialization from a five-point spectrum to one with three or four points.

**The adjacent changes in the number of labels.** A support drop from two roots to one, or from at least three roots to two, permits no intermediate number of roots for a regular algebra. Every class above a regular target is regular.

**Pure collisions are covers at adjacent support sizes.** Suppose $y\le x$ preserves all cut totals. If the number of distinct roots drops from two to one or from more than two to two, $x$ covers $y$ in the full order of algebra classes.

**Rigidity of a support-changing cover.** Every comparison factors through a pure collision having the target support. A cover with a strict drop in the number of roots therefore preserves all cut totals and has exactly the merged target record.

**Isolating one label.** A valid list with at least two distinct labels is admissible. Whenever the source has at least two labels, isolating any one of them and sending all others to a second point gives a regular class below the source, with exactly two labels and the original cut totals.

**A single-root target.** For a regular target with only one distinct root, $y\le x$ holds if and only if $D_c(x)\le D_c(y)$ for every cut. Thus the total profile of the rows suffices and the individual cross-ratios of the source disappear.

**Factoring a large collapse.** If $x$ has at least three distinct roots and a regular $y\le x$ has one, there is a regular class $z$ with two distinct roots and $y<z<x$. One can choose any source root to isolate in constructing $z$.

**All covers with a change of support.** For regular records of unequal support cardinality with the source larger, a cover is exactly an adjacent drop of support size and an allowed rowwise merge equal to the target record up to permutation. Equivalently, the records are comparable, the drop is adjacent and all cut totals agree.

**Replacing a local partition.** Delete the blocks at one label $a$ of $L$ and insert there a copy of the blocks at $b$ of $N$. The resulting list has the profile of $N$ at $b$ in place of the one at $a$, and all other profiles are unchanged.

**Local intervals of a profile cover.** If $L$ covers $M$ in the order of fixed labels, every realized local profile lying between the profiles of $L$ and $M$ at $a$ is one of those endpoints. The intervening profile is allowed to come from an entirely different label or list.

**Alignment on preserving support size.** For a comparable pair with the same number of labels, there is a bijection of supports matching weakly increasing local profiles. Equality of every matched pair of profiles implies equality of the classes.

**Sums of monotone functions of local profiles.** With the support cardinality fixed, summing any increasing statistic over the local profiles gives an increasing statistic on the order of regular records. In every strict comparison there are two strictly ordered local profiles such that any statistic separating them gives a strict inequality of sums.

**Change of a sum under one transfer.** A transfer from $L$ to $M$ at $a$ has the same effect on a sum of local statistics as replacing the single value at $a$. For an indicator function this changes the sum by at most one.

**Two separating counts.** If every increasing natural-valued function separating $S<T$ also separates $P$ from $Q$ in the same direction, then $P\le S<T\le Q$. The two functions needed are indicators of the complement of the lower set of $S$ and of the upper set of $T$.

**Strict comparisons inside a candidate cover.** Suppose the two endpoint lists differ by a fixed-label cover. In any strict algebra comparison inside their interval, a local profile must change from the very same lower endpoint to the very same upper endpoint. In particular the number of profiles lying outside the lower set of the first profile strictly increases.

**A fixed-label cover remains an algebra cover.** For represented lists $L,M$ related by dominance with fixed labels, the corresponding classes form a Hasse edge precisely when $L,M$ form a profile cover. The proof excludes intermediates even when the endpoints admit nontrivial permutations of the roots.

**Fixed-support edges of unlabelled records.** Suppose two regular records have equally many distinct roots. The first class covers the second exactly when one allowed injective relabelling makes them differ by a single transfer satisfying the ordered length test.

**Hasse rule for regular algebra classes in every size.** In the full isomorphism-class order at $(1,n,2)$, with both endpoints regular, all covers are exactly (i) one length-test transfer after an injective projective alignment, or (ii) one pure rowwise collision, dropping from two labels to one or from at least three to two. No restriction to regular intermediates is assumed. Both alternatives hold for the dual Hilbert function as well.

**Sections on a moving support.** Each permitted map $f$ of a nonempty finite set $S$ of roots has a section on its image given by one projectivity without poles on $f(S)$. A genuine projectivity has its inverse, while a two-valued specialization admits an affine section through any chosen pair of preimages.

**Fixed alphabet for a regular lower set.** Fix any representative of a regular class $x$. Every regular $y\le x$ admits a record whose labels belong to the chosen support of $x$. The retraction to that support preserves all block lengths and keeps distinct target roots distinct.

**Enumerating all labeled records.** Use one letter for each point of a finite set $S$ and a continuation symbol. Read a block $(s,m)$ as $m-1$ continuations followed by $s$. Every positive record of size $n$ supported on $S$ arises by decoding a word of length $n$ ending in a letter (unless $n=0$).

**Exact list before quotienting.** If $n>0$, all words of length $n$ ending with a letter decode to valid records of that size supported in $S$, and every such record occurs. This concerns positivity and size, before removing non-surjective pencils or identifying isomorphic classes.

**Uniform local finiteness on the regular locus.** For a regular pencil class $x$ of size $n$ with $r$ distinct roots, there are at most $r(r+1)^{n-1}$ regular classes below $x$, including $x$. Every full order interval with regular lower endpoint is finite. No bound for singular specializations is asserted here.

**Testing maps on distinct roots.** Enumerate the $r$ distinct source roots once each. An assignment to this list comes from a permitted map exactly when the ordinary projective tuple test or the single-exception test succeeds. Repeated roots are unnecessary at this step.

**Record inequalities without a matrix.** For a size-$n$ record put $d_k(t)=\max_{0\le j\le n}(h_t(j)-j(n-k))$, where $h_t(j)$ is the sum of $\min(j,m)$ at $t$. The upper-half inequalities use only these numbers at the distinct roots and the fibers of a proposed assignment.

**Finite comparison of two records.** For distinct supports $S,T$ try the functions $S\to T$. The target is below the source exactly when one passes the test on distinct roots and the upper-half inequalities. Every successful assignment is onto. Comparing in both directions tests equality of represented algebra classes.

**Filtering the words.** Given an admissible source record $L$ of size $n$, discard words with $h_t(1)=n$ for some letter and those failing the comparison with $L$. The surviving words represent exactly the regular lower set, with a surjection to the actual algebra classes.

**Exact finite quotient.** Quotient the surviving words by two-way comparison. The order induced by the one-way comparison gives an order isomorphism with the actual regular lower set. Its cardinality counts isomorphism classes with no multiplicities.

**Exact Hasse diagram and counts.** In the finite word quotient, a cover is a cover of actual algebra classes in the full order. For sorted representatives it is detected by the transfer-or-collision rule. Directed paths recover the comparison, and both vertex and arrow counts agree with those of the regular lower set.

**Polarity of the enumeration.** When $q+2=N_2(n)$, the same finite quotient describes the polar regular lower set in $(1,n,q)$. It gives the same counts and detects covers of the full polar order.

**Generation by elementary covers.** If the target is regular, specialization in the full order is equivalent to a finite directed path whose every step is a Hasse transfer or a pure adjacent collision. The upper endpoint need not be assumed regular. A path of length zero is allowed.

**Covers under a change of output coordinates.** Simultaneously composing the two ordered pencils with an invertible map of the output space preserves and reflects covers. If the first member of the target pencil is regular, every ordered comparison is a cover exactly when its image in the algebra order is a cover.

**Forgetting the ordered basis.** For two ordered pencils representing algebra classes and related by an ordered specialization to a regular pencil, a cover of ordered orbits is equivalent to a cover of the algebra classes, and also to a cover of their polar classes. No initial choice of a common regular member is necessary.

**Every essential coordinate is attained on an algebra cover.** Fix a surjective size-$n$ pencil with regular first member and $n\ge3$. For any mixture of the two shortened tests on its determinant fiber and any retained coordinate, there are two ordered pencils differing only at that coordinate which form a cover both as ordered pencils and as algebra classes. Their polar classes also form a cover.

### Normalized slopes and splitting fields

**The normalized slopes.** Over any field of characteristic zero the four slopes $(0,1,2,\lambda)$ are distinct exactly when $\lambda\notin\{0,1,2\}$. A projective match between finite lists preserves injectivity. The last assertion uses only the field axioms.

**Two ordered charts suffice.** For distinct $a,b,c,d$ set $N=(d-b)(c-a)$ and $D=(d-a)(c-b)$. The equation for the fourth image is $(2D-N)\lambda=2D$. If $2D=N$, interchange the first two source points. The new denominator is $2N-D=3D\ne0$, and the fourth image is $4/3$. No extension of the coefficient field is needed.

**Exhaustion of the simple stratum.** Every simple four-root spectrum gives the same algebra as one with slopes $(0,1,2,\lambda)$. If its roots are in an embedded coefficient field, one can take $\lambda$ in that field. In particular every moving class $G_t$ occurs.

**Determinant of the normalized pencil.** Put $z=\lambda-1$, $P(z)=1+3z^2$, $Q(z)=1-9z^2$. In binomial coordinates the determinant is $(1,(\lambda+3)/4,(3\lambda+2)/6,\lambda/2,0)$, with invariants $I=P(z)/12$ and $J=Q(z)/216$.

**Readback of the moving parameter.** For $\lambda\notin\{0,1,2\}$ the represented algebra is $G_t$ precisely for $t=-27P(z)^3/(64Q(z)^2)$, using infinity when $Q(z)=0$. Equality of these parameters is equivalent to isomorphism of normalized algebras.

**No spurious slopes.** The comparison of two normalized parameters can be cleared across the pole as $P(x)^3Q(y)^2=P(y)^3Q(x)^2$ in centered coordinates. The exceptional value $-27/64$ occurs precisely at the excluded slopes $0,1,2$. Thus a fiber over a moving label already consists entirely of good slopes.

**Factorization into three opposite pairs.** Set $u=(x+1)/(3x-1)$, $v=(x-1)/(3x+1)$. If $Q(x)\ne0$, the solutions of $P(x)^3Q(y)^2=P(y)^3Q(x)^2$ are $\pm x,\pm u,\pm v$ with coincidences allowed. The factorization works over every field of characteristic zero.

**Distinctness away from the exceptional values.** If $1+x$ is a good slope and $P(x)Q(x)\ne0$, the three squares in the factorization are nonzero and pairwise distinct. Clearing denominators in the differences gives $(x-1)(3x+1)P(x)$, $(x+1)(3x-1)P(x)$ and $16xP(x)$.

**Two or six solutions over the coefficient field.** For each good slope $1+x$, the cleared equation in the centered variable $y$ has two solutions when $P(x)=0$ or $Q(x)=0$, and six otherwise. This counts distinct solutions in the field containing $x$ itself.

**Exact fibers of the normalized slope.** For every simple class $G_t$ the set of permissible $\lambda$ representing it has size $2$ for $t=\infty$ or $0$, and $6$ otherwise. The harmonic fiber is $\{2/3,4/3\}$, while at zero the slopes satisfy $3\lambda^2-6\lambda+4=0$.

**Shifted powers of a diagonal operator.** Over any field, for $T=\operatorname{diag}(u_i)$ and $j>0$, restriction to the indices with $u_i=t$ identifies $\ker (T-t)^j$ linearly with the coordinate space on that set.

**The diagonal record in every size.** A diagonal operator on $\mathbb C^n$ has one length-one block for each coordinate, including repeats. For an injective list with $n\ge2$ this record is admissible and has $n$ distinct labels.

**The actual diagonal pencil.** In every size define $A_u$ by the symmetric product $(x,y)\mapsto(\sum_i x_i y_i,\sum_i u_i x_i y_i)$. The first form is regular, its ratio is $\operatorname{diag}(u_i)$ and the coordinate products vanish off the diagonal with square $(1,u_i)$ on axis $i$.

**Classification of the multiplication tables.** For any record of length-one blocks, the corresponding diagonal law lies in exactly the represented algebra orbit, for arbitrary $n$ and with repeated slopes allowed. For pairwise distinct slopes and $n\ge2$, isomorphism is equivalent to a projective match up to permutation.

**Products in the radical.** Use the companion's standard input and output inclusions $X_i,U,V$ into the radical of dimension $n+2$. In the diagonal law the only nonzero products are $X_i^2=U+u_iV$. Products with an output vanish on both sides.

**Recognizing simple spectra in a diagonal table.** If a diagonal law specializes to a regular class with $n$ distinct roots, its own $n$ slopes are necessarily pairwise distinct. This applies in particular to equality of classes.

**Fiber theorem for the actual laws.** Let $A_\lambda$ have squares $u$, $u+v$, $u+2v$, $u+\lambda v$ and all other products zero in the radical. The full set of $\lambda\in\mathbb C$ whose laws are in the orbit of $G_t$ is exactly the above fiber. Its cardinality is $2$ at $0,\infty$ and $6$ elsewhere, with no distinctness assumption on inputs.

**Repeated members of the affine chart.** The three remaining slopes $\lambda=0,1,2$ all represent the discrete quaternary class $(11)11$ with a single doubled eigenvalue and two other eigenvalues. They form its entire affine fiber.

**The entire affine line.** For arbitrary radical laws $\beta$ of dimension six the set of slopes with $A_\lambda$ in the orbit of $\beta$ has size $0,2,3$, or $6$. Two members are isomorphic exactly when their quartic labels agree, including the three repeated members.

**The companion's coordinate splitting.** For two independent vectors $A,B\in\mathbb C^2$ and nonzero scalars $c_i$, send the input axes of the companion law to $c_i$ times the corresponding standard axes and its last two axes to $A,B$ in the radical square. This is an invertible change of the six-dimensional radical, for the chosen splitting used by the quadratic laws.

**Comparison of the four output directions.** Under this change of basis, the companion's lines have representatives $A,B,A+B,A+wB$. If their coordinates are $c_i^2(1,u_i)$, the transported product is exactly the diagonal pencil with slopes $u_i$.

**Comparing the actual orbits.** If the four new directions are nonzero multiples of $(1,u_i)$ and $u$ is a permutation of the four normalized slopes, choose square roots of the multipliers. The resulting change of radical coordinates gives equality of the two law orbits, including repeated slopes.

**From the companion's parameter to the normalized slope.** For $w\ne-1$ take $A=(1,0)$ and $B=(1,2)$. This gives slopes $(0,2,1,2w/(1+w))$. At $w=-1$ use $A=(2,2)$ and $B=(-1,-2)$ instead, giving $(1,2,0,4/3)$. Thus the two families have an explicit common representative for every companion parameter.

**The inverse on the affine charts.** The map $w\mapsto 2w/(1+w)$ takes $\mathbb C\setminus\{-1\}$ bijectively onto $\mathbb C\setminus\{2\}$ with inverse $\lambda\mapsto\lambda/(2-\lambda)$. Including the second chart at $w=-1$, precisely $w=0,1$ give a repeated direction.

**Transfer of complete parameter fibers.** For a moving class $G_t$, substitute $w=\lambda/(2-\lambda)$ in its finite affine fiber. The result is precisely its companion fiber off $w=-1$. That extra parameter occurs exactly for $t=\infty$. The companion's repeated member has fiber $\{0,1\}$.

**Exact moving fibers in the companion code.** The orbit of $G_\infty$ meets the companion line at $w=-1,1/2,2$. The orbit of $G_0$ meets it at the two roots of $w^2-w+1$. All other simple orbits meet it at exactly six parameters.

**A uniform replacement for a finite-fiber bound.** Every orbit meets each affine family (the companion's or the normalized pencil) in $0,2,3$ or $6$ points. In particular the maximum size is six, attained at the moving parameter $t=1$. This strengthens the bare finiteness assertion for $\operatorname{Pencil.law}$ with its original quantifier over all six-dimensional laws.

**The normalized pencil as a polynomial family.** The normalized representative is an affine-linear function of its last slope, including the three coincidences. Its radical law stays in the Hilbert locus $(1,4,2)$ for every parameter.

**Simultaneous rationality of a fibre.** Let $k\subseteq\mathbb C$ be any subfield. The centred parameters belonging to a given nondegenerate quartic are obtained from any one by field operations. If one member of a normalized slope fibre belongs to $k$, then every member belongs to $k$.

**Split spectra and rational normalization.** Write $\operatorname{Split}(k,t)$ if $G_t$ is represented by four distinct finite slopes in $k$. This holds exactly when one (equivalently, every) parameter on the $(0,1,2,x)$ line giving $G_t$ lies in $k$. The change of chart is over $k$, including the pole.

**A real root criterion.** The polynomial $64r(1-9z^2)^2+27(1+3z^2)^3$ has a real root exactly for $r\le -27/64$. The sign at $0$ and $1/3$ gives the sufficient direction. The difference $(1+3z^2)^3-(1-9z^2)^2=27z^2(z^2-1)^2$ gives the obstruction.

**Fibre equations without extraneous roots.** A finite parameter $r$ is the label of $1+z$ exactly when $64r q(z)^2+27p(z)^3=0$, including non-simple slopes. No denominator root is added. This equation commutes with any characteristic-zero field embedding.

**Field of definition versus split spectrum.** The harmonic class splits over every subfield of $\mathbb C$. At a finite parameter $r$, splitting over $k$ is equivalent to a root in $k$ of $64r q(z)^2+27p(z)^3$. Splitting implies $r\in k$, hence the existence of a $k$-form.

**The real split locus.** Among simple quaternary classes, the ones admitting a split real spectrum are exactly $G_\infty$ and $G_r$ with real $r<-27/64$. In particular, $G_0$ has a rational model but no split real spectrum.

**From an affine line to a family.** For any Hilbert function $H$, a polynomial line of laws in $X_H$ with finite fibres over every isomorphism class is a law family on the whole affine line and witnesses modality at least one.

**Two complete families for the same lower bound.** The line with directions $0,1,2,x$ and the companion's line with directions $0,\infty,1,w$ each witness modality at least one for $(1,4,2)$. In both cases the parameter space is all of $\mathbb A^1$ and six is the sharp bound on orbit fibres.

**The orbit of a scalar.** Write $O_k(x)$ for the values $\sigma x$ under automorphisms of $\mathbb C$ fixing $k$ pointwise. A finite orbit has size $[k(x):k]$, and the orbit has size one precisely when $x\in k$.

**Finite stable sets.** In a finite set of complex numbers preserved by all automorphisms over $k$, the size of each orbit is the degree of a simple extension. Any common divisor of these degrees divides the cardinality of the set. In particular, if every point generates the same field $E$ over $k$, then $[E:k]$ divides this cardinality.

**A fixed point in coprime degree.** If $S\subseteq E\subseteq\mathbb C$ is a finite stable set with $[E:k]$ prime to $|S|$ and $[E:k]$ prime, then some element of $S$ lies in $k$. The same conclusion holds trivially for a nonempty set when $[E:k]=1$.

**The smallest splitting field.** Let $E_k(t)$ be the subfield of $\mathbb C$ generated by $k$ and all normalized slopes of $G_t$. It is the least extension over which the class splits, and $E_k(t)=k(x)$ for every one of its normalized slopes $x$.

**Conjugates and degrees of slopes.** When $t\in\mathbb P^1(k)$ the normalized slopes form a finite stable set. The field $E_k(t)$ has positive degree dividing the fibre size, hence dividing six. It has degree one precisely on the split locus.

**The centred squares.** Write $S_t=\{(x-1)^2:A_x\simeq G_t\}$. Its size is one at the two exceptional parameters, and three otherwise. If $t$ is defined over $k$, the set is stable under automorphisms over $k$ and contained in $E_k(t)$.

**Cubic test.** For a finite label $r$, the centred squares form the entire zero set of $C_r(s)=64r(1-9s)^2+27(1+3s)^3$ in $\mathbb C$. Thus the existence of a $k$-rational centred square is a cubic root test over $k$, even if no normalized slope lies in $k$.

**The quadratic test and reconstruction.** For $A_{z+1}\simeq G_r$ with finite label $r$, put $D=-27-64r$ and $d(z)=27z(z^2-1)/(1-9z^2)$. Then $d(z)^2=D$ and $z=d(z)(1-9z^2)/(27(z^2-1))$. Thus one centred square and a choice of sign of $\sqrt{D}$ recover a normalized slope.

**Splitting by two small tests.** For a simple finite label $r$, splitting over $k$ is equivalent to the conjunction that $-27-64r$ is a square in $k$ and $C_r$ has a root in $k$. These conditions themselves force $r\in k$.

**A quadratic generator.** For $a^2\in k$, the field $k(a)$ has degree one or two, with degree two exactly when $a\notin k$. In particular, every finite degree extension containing such an $a\notin k$ has even degree.

**The factor two.** Let $r\in k$ be a finite simple parameter. If $-27-64r$ is a square in $k$, every centred square generates $E_k(r)$, so the degree divides three. Otherwise a genuine quadratic subextension is contained in $E_k(r)$, and the degree is even.

**The factor three.** A root of the squared-slope cubic in $k$ is equivalent to the splitting degree being one or two. One direction uses $k(z)=k(z+1)$ when $z^2\in k$. Conversely in degree two the stable set of squared slopes has odd size, and therefore contains a point of $k$.

**Exact splitting degree.** If $r\in k$ and $r\ne-27/64$, write $a=1$ if $-27-64r$ is a square in $k$ and $a=2$ otherwise. Write $b=1$ if $C_r$ has a root in $k$ and $b=3$ otherwise. Then $[E_k(r):k]=ab$. The harmonic class has degree one over any $k$. The equianharmonic class has degree one or two according as $-3$ is or is not a square in $k$.

**The cubic determines the slopes away from zero and infinity.** For a centred slope $z$, put $s=z^2$, $v=((z+1)/(3z-1))^2$. Then $v$ also lies in $S_t$, and $(6v+2)z=(9s+1)v-s-1$. The coefficient $6v+2$ is nonzero unless $t=0$. Thus the field generated by all the roots of the cubic already contains every normalized slope for a finite nonzero label.

**Polynomials over the ground field.** For $r\in k$, define $C_r(X)\in k[X]$ by the squared-slope equation and $F_r(X)=C_r(X^2)$. Their root sets in $\mathbb C$ are $S_t$ and the centred slopes, respectively. Polynomials are regarded over $k$ throughout, even when no root belongs to $k$.

**Splitting fields of the two equations.** At every finite $r\in k$ the least field carrying a split configuration is the splitting field of the sextic. For $r\ne 0$ it is also the splitting field of the cubic. At $r=0$ the cubic has only the root $-1/3$, so this last assertion can fail.

**Galois property.** Whenever $t$ is defined over $k$, the smallest field of split slopes $E=E_k(t)$ is finite Galois over $k$. The cardinality of $\operatorname{Aut}_k(E)$ is the degree in the two-test formula.

**Faithfulness on a generating set.** For a finite stable scalar set $S$ over $k$, the natural action of the automorphism group of $k(S)$ on $S$ is faithful. When the group order equals $|S|!$ it realizes the full permutation group.

**The Galois group.** For a parameter defined over $k$ the automorphism group of $E_k(t)/k$ is cyclic in degrees one, two and three. In degree six its natural action on the three centred squares identifies it with the full symmetric group $S_3$.

**An integral cubic on a rational slice.** For $r=m/16$, the substitution $Y=(3+9s)/4$ takes $C_r(s)=0$ to $Y^3+m(Y-1)^2=0$. If $m\in\mathbb Z$ and $Y\in\mathbb Q$ then $Y$ is integral, since its reduced denominator $b$ satisfies $b^3\mid b^2$. Now $Y-1$ divides $1$, forcing $(Y,m)=(0,0)$ or $(2,-8)$.

**The integral parameter line.** Every integer $m$ defines a valid label $t=m/16$. On this line the cubic test over the prime field succeeds precisely when $m=0$ or $m=-8$.

**Integer square test.** At $r=m/16$, the quadratic test over $\mathbb Q$ reduces to $-27-4m$ being a square in $\mathbb Z$. No rational square root with a nontrivial denominator is possible.

**A degree classification on the integer slice.** For $m=0,-8$ the splitting degree at $m/16$ is two. For every other integer it is three when $-27-4m$ is an integer square and six otherwise. In particular all positive $m$ give degree six, and $m=-(n^2+3n+9)$ gives degree three for every $n\ge0$.

**Stable configurations and labels.** An injective quadruple $u$ represents $G_t$ exactly when a permutation of any one normalized tuple for $t$ lies in the projective orbit of $u$. If the entries of $u$ form a stable set over $k$, then $t\in\mathbb P^1(k)$.

**A sufficient condition for equality of fields.** If $u$ represents $G_t$, then $E_k(t)$ lies in $k(u)$. If every automorphism over $k$ carrying $u$ to a projectively equivalent ordered tuple fixes $u$ pointwise, equality holds. Indeed every automorphism fixing the slope field gives such a projective match.

**Finitely many exceptional fourth points.** For two distinct ordered triples of distinct finite points, the projectivity matching them fixes only finitely many finite points. Indeed the cross equality at a common fourth point is a polynomial equation of degree at most two, and an identity forces the triples to agree coordinatewise.

**Adding a fourth point.** If $A$ is an ordered triple with distinct entries and stable image over $k$, then adjoining any $x\in k$ outside its image gives a simple class defined over $k$. For each fixed simple class only finitely many such $x$ occur, since an ordered match is unique once three distinct points are fixed.

**Generic recovery from the fourth point.** With a stable triple $A$, remove its entries and the finite union of fixed loci for its nontrivial permutations. Then every $k$-rational fourth point produces a parameter $t$ with $E_k(t)=k(A)$. A conjugate ordered match would induce one of those permutations and fix the fourth point, hence must be trivial.

**Infinitely many realizations.** For any subfield $k\subseteq\mathbb C$ and any stable set $S$ of three distinct points, infinitely many pairwise nonisomorphic classes $G_t$ have $t\in\mathbb P^1(k)$ and $E_k(t)=k(S)$. This statement concerns the actual complex isomorphism classes admitting forms over $k$.

**A split or quadratic field as a triple.** If $z\ne0$ and $z^2\in k$, then $\{0,z,-z\}$ is a stable triple and generates $k(z)$. It realizes infinitely many classes with that field. For an exceptional rational label the unique centred square is always in $k$.

**The fields that occur.** For a fixed $E\subseteq\mathbb C$ containing $k$, the following are equivalent. The field occurs as $E_k(t)$ for a $k$-rational parameter, it is generated by a stable set of three distinct elements, and it occurs for infinitely many distinct classes with $k$-rational parameter. In the ordinary case use the three roots of $C_r$, and in the exceptional cases use an opposite pair together with zero.

**Degree strata over the prime field.** For a fixed integer $d$, infinitely many simple quaternary classes with rational invariant have splitting degree $d$ precisely for $d=1,2,3,6$. All other strata are empty. Witnesses are $\infty,0,-7/16,1/16$ in that order.

**Stable sets as root sets.** Every finite set $S\subset\mathbb C$ stable over $k$ is the full root set of a monic separable polynomial over $k$ of degree $|S|$. Conversely, the complex roots of any polynomial over $k$ form a stable set, with cardinality equal to the degree in the separable case.

**Cubic characterization of the fields.** The intermediate fields occurring as $E_k(t)$ at $k$-rational parameters are precisely the splitting fields in $\mathbb C$ of monic separable cubics over $k$. Every such field occurs for infinitely many simple classes with a $k$-form.

**A parameter line with finite fibres for each field.** For any field $E$ occurring as a least splitting field, there is a function $k\to\mathbb P^1(k)$ taking values in $\{t:E_k(t)=E\}$ with finite fibres. Away from finitely many entries the map comes from the varying fourth point. On the exceptional set choose a fixed admissible parameter in the same stratum.

**Exact cardinality of each field stratum.** For every splitting field $E$ of a monic separable cubic over $k$, the set of complex classes $G_t$ having a $k$-form and least split field $E$ has cardinality $|k|$. The same count holds for any nonempty degree stratum, and the classes have the single outgoing cover $G_t\to R_1$.

**Polar forms, cardinalities and arrows.** In the $(1,4,8)$ diagram take the polar images of the field and degree strata. Exactly the same cubic fields occur, every nonempty stratum has cardinality $|k|$, and each member has a $k$-form. Its only outgoing cover is the polar of $R_1$.

### Regular targets of cyclic and simple pencils

**Cyclic sources in arbitrary size.** A record is cyclic when there is just one block per root. For any two valid records $L,M$ of equal size, with $L$ cyclic, profile dominance from $L$ to $M$ is equivalent to equality of the total lengths at each root. In particular packing the blocks of a record into one block per root gives the largest possible regular source for the fixed multiplicities.

**Determinant test for a cyclic source.** Suppose $x$ has record $L$ with one block at each root and $y$ is any regular class with record $M$. Then $y\le x$ exactly when one allowed assignment of the roots of $L$ produces the same total multiplicities as $M$. This conclusion is independent of the partitions at the target.

**Rigidity at a simple spectrum.** For an injective $n$-tuple $u$, its diagonal record is cyclic and has total length at most one at every root. A valid list with the same totals is a permutation of the same list of singleton blocks. This is the extreme case of the two inequalities $\min(j,m_t)\le h_t(j)\le m_t$.

**Two multiplicities from one exception.** The assignment sending a root $a$ to $b$ and every other root to $c$ sends the multiplicities to $m[b]+(n-m)[c]$, where $m$ is the total at $a$. This also includes $b=c$ and $a$ absent. For a simple spectrum the result can always be written $[b']+(n-1)[c]$.

**Simple regular sources.** Let $x$ have $n\ge 2$ pairwise distinct roots. A regular $y$ specializes from $x$ exactly when $y=x$ or the determinant of $y$ has multiplicities $1,n-1$ at two possibly coincident roots. In the second case the partitions of these multiplicities are unrestricted subject to admissibility.

**The cyclic two-root class.** For $0<m<n$ let $B_{n,m}$ have the two blocks $(0,m),(1,n-m)$. For any regular $y$ with record $M$, $y\le B_{n,m}$ exactly when $M$ has multiplicities $m,n-m$ at two possibly equal points.

**Unique regular cover below a simple spectrum.** For $n\ge3$, a simple regular $x$ has $B_{n,1}$ as its unique lower cover with regular target. Indeed for a regular $y$, $y<x$ iff $y\le B_{n,1}$. This is a cover in the full specialization order, since every class above a regular class is regular.

**Partitions at the roots.** At a root $t$ take the multiset of all lengths with label $t$. Its sum is the total multiplicity, its multiplicity of $m$ is the count of $(t,m)$, and for valid records it is a partition of the total. Equality of these multisets at all roots is equivalent to equality of records up to permutation.

**One-root records.** For a partition $P$ of $m$, write $[a:P]$ for its blocks at $a$. They form a valid record of size $m$ with partition $P$ at $a$ and no parts elsewhere. Relabelling only changes $a$. A valid record having total zero at any label has no parts there.

**Omit exactly the column.** Write $1^n$ for the partition into ones. For $P\vdash n$, $\#P<n$ iff $P\ne 1^n$. For any valid record the first profile at $a$ counts its parts there. In particular $[a:P]$ is admissible exactly when $P\ne1^n$.

**Normalized classes on one or two roots.** For $P\vdash n$ other than $1^n$ put $U(P)=[0:P]$. For $P\vdash m$, $Q\vdash r$ with $m,r>0$ and $m+r=n$, put $V(P,Q)=[0:P]\sqcup[1:Q]$. Both define actual regular classes, of support cardinalities one and two respectively.

**Equality for one and two roots.** One-root records are classified by their partitions, independently of the coordinate. On two distinct roots any ordered pair of labels can replace $(0,1)$ without changing the class. One- and two-root classes are disjoint.

**The only identification for two roots.** If $P,P'\vdash m$ and $Q,Q'\vdash r$, $V(P,Q)=V(P',Q')$ precisely when the corresponding multisets of parts agree in the given order or in the opposite order. The opposite order is possible only for $m=r$.

**Unequal and equal weights.** The two-root class map is injective on ordered pairs of partitions of distinct positive weights. When the weights agree it induces an injection from the symmetric square of the set of partitions.

**Recovering the coordinates.** Suppose a regular record of size $n=m+r$ has masses $m$ at $a$ and $r$ at $b$. For $a=b$ all its parts form a unique partition of $n$ other than $1^n$. For $a\ne b$ they split into partitions of $m$ and $r$, supported at the indicated points.

**Regular lower set of a cyclic pair.** For $m,r>0$, $n=m+r$, the regular classes below $B_{n,m}$ form the disjoint union of the image of $U$ and the image of $V$ for weights $m,r$. The formula includes $B_{n,m}$ itself.

**Size of each layer.** Let $p(m)$ denote the ordinary partition number. The one-root range has $p(n)-1$ classes. The two-root range has $p(m)p(r)$ classes for $m\ne r$, and $\binom{p(m)+1}{2}$ for $m=r$.

**Two-root cyclic count.** With $m+r=n$ and both weights positive, the number of regular classes weakly below $B_{n,m}$ is $p(n)-1+p(m)p(r)$ if $m\ne r$, and $p(n)-1+\binom{p(m)+1}{2}$ if $m=r$. The count includes the source.

**Count and common specializations of simple pencils.** For a simple regular pencil $x$ on $n\ge3$ variables, the regular lower set is $\{x\}\sqcup\downarrow_{\rm reg} B_{n,1}$. It has $p(n)+p(n-1)$ vertices. Two distinct simple sources have exactly $\downarrow_{\rm reg} B_{n,1}$ as their common regular lower set, with greatest element $B_{n,1}$.

**Computing the partition number.** Sorting the parts gives a bijection from integer partitions of $n$ to the weakly increasing lists in the binary-form partition enumerator. Counting its distinct outputs therefore gives $p(n)$, including $p(0)=1$.

**The quaternary check.** Every $G_t$ has precisely eight regular specializations including itself. Its unique regular lower cover is the previously tabulated class $31$. A simple ternary pencil has five regular specializations.

**Descending lists of parts.** Let $\tau_P(c)$ denote the sum of all parts left after removing the largest $c$ from the partition $P$ (or zero if none remain). Sorting a partition in descending order and putting each part in a singleton row realizes $\tau_P$ as the residual size of the corresponding ranked list.

**Local profiles and residual lengths.** Given any two ranked records and a chosen label in each, the first nullity profile is pointwise at most the second if and only if its residual lengths at all cuts are at most the corresponding residual lengths of the second. This only uses the two sharp cut bounds and does not require equality of dimensions or of labels.

**Profiles of partitions.** Put $h_P(j)=\sum_i\min(j,P_i)$. For any partitions, including partitions of different sizes, $h_P\le h_Q$ iff $\tau_P\le\tau_Q$. In a ranked record, a label with profile $h_P$ has residual lengths $\tau_P$.

**Residual lengths for the normalized classes.** Every ranked arrangement of $[a:P]$ has residual lengths $\tau_P$. A ranked arrangement of $[0:P]\sqcup[1:Q]$ has residual lengths $\tau_P+\tau_Q$. These quantities are independent of the ordering of the block record.

**The one-root layer and the comparison across layers.** For noncolumn partitions $P,S$ of $n$, $U(S)\le U(P)$ iff $\tau_P\le\tau_S$. For positive weights $m+r=n$, $U(S)\le V(P,Q)$ iff $\tau_P+\tau_Q\le\tau_S$. No two-root class specializes from a one-root class.

**Covers across the layers.** For any $P\vdash m$, $Q\vdash r$, $S\vdash m+r$ with $m,r>0$ and $S$ noncolumn, $U(S)\lessdot V(P,Q)$ iff $\tau_S=\tau_P+\tau_Q$. The arrow is an actual cover in the algebra order.

**Rowwise addition.** Add two lists of positive parts term by term, padding the shorter one with zeros. This preserves positivity and decreasing order, adds the totals and adds the residual totals at every cut.

**Sum of two partitions.** For $P\vdash m$ and $Q\vdash r$ the positive row sums define a partition $P+Q$ of $m+r$ satisfying $\tau_{P+Q}=\tau_P+\tau_Q$. If $m,r>0$ the first row has length at least two, hence the result is noncolumn.

**Explicit arrow.** Each $V(P,Q)$ has exactly one lower cover of the form $U(S)$, namely $U(P+Q)$. Its entire one-root lower set consists of the one-root classes weakly below that cover.

**The dominance order.** On partitions of $m$ put $Q\le P$ when $\tau_P\le\tau_Q$. Equality of these tail functions forces equality of partitions. This gives a partial order, used locally for the proofs. A partition edge $P\to Q$ means a cover in this order.

**A fixed-multiplicity interval.** Suppose a partially ordered set parametrizes valid records of fixed size with a given multiplicity function, up to permutation, and comparison agrees with dominance. Then its covers are exactly the fixed-label profile covers. Consequently a comparable pair of admissible representatives gives an algebra cover exactly when the parameters are adjacent. No assumption is required that all parameters are admissible.

**One-root arrows.** The map $P\mapsto[0:P]$ parametrizes all records with sole multiplicity $n$ at $0$. For admitted $P,Q$, $U(Q)\lessdot U(P)$ iff $P\to Q$ is an ordinary dominance cover, equivalently a permitted single transfer on their lists of parts.

**Fixed positions on two roots.** With the roots ordered as $(0,1)$, all fixed-multiplicity comparisons are the product order on the corresponding partitions. An aligned algebra cover changes one partition by a single dominance cover and leaves the other fixed.

**Aligning the two roots.** In a comparison of two-root classes the root bijection is either the identity or the transposition. At the corresponding positions the source partition dominates the target partition. The transposition case forces equal root weights when both classes use the same ordered weights.

**Order on the two-root layer.** In fixed weights the comparison $V(P',Q')\le V(P,Q)$ holds exactly for componentwise dominance in either orientation. When $m\ne r$ the ordered pair is forced. When $m=r$ the order is the symmetric square of the dominance poset.

**Covers on the two-root layer.** For unequal weights the covers are precisely the product covers. For equal weights the same rule applies after possibly exchanging the two target partitions. Every such cover descends to the full algebra order, and there are no extra covers produced by the quotient.

### Counting regular covers

**Counting directed edges.** For subsets $S,T$ of a poset, count pairs $(x,y)\in S\times T$ with $y\lessdot x$, taking the cover in the ambient poset. An injective parametrization reflecting and preserving covers gives a bijection of its parameter arrows with the arrows inside its range.

**Adding a layer.** Let $S,T$ be finite disjoint parts of a poset. If there is no arrow from $T$ to $S$ and each vertex of $S$ has exactly one lower cover in $T$, the union has $e(T)+e(S)+|S|$ arrows, where $e$ counts covers in the ambient order.

**Product edge count.** For finite posets $A,B$ there are $e(A)|B|+|A|e(B)$ directed covers in $A\times B$. Each cover changes exactly one coordinate and is determined by that coordinate's cover and the other coordinate's value.

**Counting exchange orbits of edges.** Suppose a map $A^2\to B$ identifies exactly unordered pairs, and a cover between its values means a product cover in one of the two orientations. Each arrow in its image is then uniquely of the form $\{u,w\}\to\{v,w\}$ for one cover $u\to v$ and one $w\in A$. Thus there are $e(A)|A|$ arrows, including those incident with repeated entries.

**Two-root edge formula.** Let $e(m)$ denote the number of covers of the dominance order on all partitions of $m$. Inside the $V$ layer there are $e(m)p(r)+p(m)e(r)$ arrows if $m\ne r$, and $e(m)p(m)$ if $m=r$.

**Bottom of the dominance order.** For $n\ge2$ the column $1^n$ lies below every partition. The unique partition covering it is $(2,1^{n-2})$. Indeed the latter has first profile value $n-1$ and all subsequent profile values $n$.

**Deleting a bottom vertex.** A least element with a unique upper cover accounts for a single ordered edge. All covers between remaining vertices are unchanged on deleting it. The arrow count of the complement is one less than that of the ambient order.

**One-root edge formula.** The one-root layer has $e(n)-1$ arrows for $n\ge2$. More precisely, restoring the bottom partition adds one arrow and recovers the dominance edge count on all partitions.

**Total edge count for cyclic pairs.** Write $v_{m,r}$ and $e_{m,r}$ for the number of vertices and internal arrows of the two-root layer. The regular Hasse diagram below $B_{n,m}$ has exactly $e(n)-1+e_{m,r}+v_{m,r}$ arrows. The term $v_{m,r}$ counts the arrows where the two roots coalesce.

**Exact size of the regular diagram below a simple pencil.** Let $n\ge3$ and $x$ have $n$ distinct roots. Then the numbers of vertices and arrows in its regular lower set are
$$
p(n)+p(n-1),\qquad e(n)+e(n-1)+p(n-1).
$$
The first arrow to $B_{n,1}$ compensates for the deleted bottom arrow in the one-root partition layer.

**Polarity and the ambient edge count.** The edge count of the finite regular subposet equals the number of actual algebra covers with both endpoints in that subposet. Polarity preserves both this number and the vertex count. In particular the two formulas for a simple source also hold in the diagram of Hilbert function $(1,n,\binom{n+1}{2}-2)$.

**Transfer endpoints in an integer partition.** Mark $p$ in $P$ and mark $q$ in its support augmented by $0$. If $p\ge q+2$, they specify a cover precisely when $p=q+2$ or no part is strictly between $q$ and $p$. The unit increment of the profile is exactly on $q<j<p$.

**Existence and uniqueness of the transferred partition.** An allowed pair $q,p$ of endpoints determines exactly one target partition $Q$. Conversely the two partitions $P,Q$ on a cover determine both endpoints through the interval of strict increase of the profile.

**Which part sizes give an edge?** For a part $p>0$, a lower endpoint exists if and only if $p-1$ is absent from the support augmented by zero, or $p\ge2$ and $p-2$ belongs to it. In the first case use the largest value below $p$ in the augmented support. Otherwise the lower endpoint must be $p-2$. In all cases it is unique.

**Indexing dominance edges.** Directed covers of the partitions of $n$ are in bijection with a choice of $k=0,\ldots,n-1$ and a partition admitting an outgoing cover whose larger part is $k+1$. There is a single such cover for each marked partition, even when a size occurs more than once.

**Removing prescribed parts.** For a multiset $D$ of positive integers of sum $s$, the partitions of $n$ containing $D$ are equinumerous with the partitions of $n-s$ when $s\le n$. If $s>n$ there are none. Write $p_n(s)$ for this zero-extended count.

**Single sizes and consecutive pairs.** The number of partitions containing $k+1$ is $p_n(k+1)$. Requiring also that $k$ occur in the support augmented by zero gives $p_n(2k+1)$, even at $k=0$.

**Three consecutive sizes.** For $k>0$, requiring $k+1,k,k-1$ in the augmented support of a partition of $n$ gives exactly $p_n(3k)$ choices. For $k=1$ this removes just $2$ and $1$. The contribution at $k=0$ is defined to be zero.

**Counting a fixed upper size.** Fix $k\ge0$. The number of partitions of $n$ marked for a cover at $k+1$, plus the number containing the consecutive pair $k+1,k$ in the augmented support, equals the number containing $k+1$ plus the number containing the consecutive triple $k+1,k,k-1$, with no triple at $k=0$. This equality holds separately at each partition.

**The two arithmetic progressions.** Summing the marked-size identity, the consecutive-pair contribution cancels every odd shift. Triple marks give exactly the shifts by positive multiples of three. Each summand with shift larger than $n$ vanishes.

**A formula using only partition numbers.** For every $n\ge0$,
$$ e(n)=\sum_{j\ge1}\bigl(p(n-2j)+p(n-3j)\bigr), $$
where $p(0)=1$ and $p(i)=0$ for negative $i$. In particular an even shift divisible by three is counted twice. This converts all the regular arrow totals for cyclic two-root and simple pencils to partition numbers.

**Restricted partitions.** Let $p_k(n)$ count partitions of $n$ with all parts at least $k$. For $k=1$ this is $p(n)$. If $n<k$ the count is $[n=0]$.

**Partition recurrence.** For $0<k\le n$, $p_k(n)=p_{k+1}(n)+p_k(n-k)$. Separate partitions containing $k$ from those without it. In the first case erase one copy of $k$, allowing repetitions among the remaining parts.

**One row of the table.** If an array gives $p_{k+1}(i)$ for $i<N$ with $k>0$, form a row from left to right by copying the entry at $i$ and adding the already filled entry $i-k$ when $k\le i$. The resulting array has exactly $N$ entries and gives $p_k(i)$ for every $i<N$.

**Full partition table.** Start with the row for $k=N+1$, then admit sizes $N,N-1,\ldots,1$. The final array has indices $0,\ldots,N$ and returns $p(i)$ at every index. The computation uses two rows and $O(N^2)$ additions of natural numbers.

**Calculating the dominance edge count.** In the table through $N$, compute $e(i)$ for $0\le i\le N$ by adding the entries at nonnegative shifts $i-2k,i-3k$ for positive $k$. The sum is independent of the chosen upper limit once $N\ge i$.

**Effective counts for every cyclic pair.** For $1\le m<n$ compute both numbers for $B_{n,m}$ from the partition table through $n$, including $m=n-m$. The table gives the exact cardinalities of the regular vertices and the actual directed covers.

**Effective counts for simple pencils.** A simple pencil in size two already represents $B_{2,1}$, with two regular vertices and a single arrow. For all $n\ge2$ the executable count of regular vertices and covers of a simple pencil agrees with the algebra order. Only sizes $n\ge3$ require the extra source vertex.

**Exact examples.** The simple regular diagram sizes $(\#V,\#E)$ in dimensions $2$ through $10$ are $(2,1),(5,5),(8,9),(12,15),(18,25),(26,40),(37,60),(52,91),(72,133)$. Each $G_t$ therefore has eight regular vertices and nine arrows. At $B_{6,3}$ the exact counts are sixteen and twenty-three.

**Canonical partition names.** A partition is printed as its weakly decreasing list of parts. Equality of names implies equality of sizes and, at fixed size, equality of partitions. Reversing the existing increasing partition enumeration gives exactly these names. Each occurs once, since the recursive branches have different first parts.

**Computing a transfer.** For a move from $P$ to $Q$ with endpoints $q,p$, erase one occurrence of each of $p,q$ from the decreasing name of $P$, ignoring a missing zero. The remaining list is still decreasing, so insert $q+1,p-1$ in order with two linear scans. The result is the name of $Q$.

**Listing the outgoing covers.** Scan pairs consisting of a part $p$ and a part or zero $q$, require $q+2\le p$, and retain a gap of two or an empty open interval in the support. Applying the transfer and removing repeated names gives exactly the lower covers in the dominance order.

**Names for regular vertices.** Use a distinguished simple source symbol, one decreasing list for a noncolumn partition and an unordered pair of lists sorted lexicographically for a two-root class. Two pairs have the same name precisely when the two corresponding algebra classes coincide, including when the multiplicities agree.

**Listing the one-root layer.** Enumerate the partitions of $n$ and retain the lists of length strictly less than $n$. The normalization excludes precisely the column and lists every one-root key once.

**Listing the two-root layer.** Form the Cartesian product of the lists for the two multiplicities. If the multiplicities are equal retain only the lexicographically ordered half, including the diagonal. This lists each unordered key once even when both entries agree.

**The complete list for two weights.** With $m,r>0$ and $m+r=n$, attach to a one-root or two-root partition datum its class and its key. Equality of the keys is equivalent to equality of classes. Concatenating the two disjoint key lists enumerates the keys of precisely the regular classes at or below $B_{n,m}$, without repetition.

**Outgoing lists on normalized keys.** For a simple top use the pair $([1],[n-1])$. For a one-root key retain its noncolumn children. For a pair include the row sum and the keys obtained by moving one coordinate, then suppress duplicates. The resulting membership test is symmetric and no list has repeated entries.

**Two-root neighbors.** Before adjoining the row-sum arrow, the generated neighbors are precisely the keys of lower product covers. On unordered pairs these give exactly the two-root algebra covers. The two possible lifts in the equal-weight case have the same key after exchange.

**All regular outgoing arrows.** For each partition datum the lower list consists exactly of the keys of data whose algebra classes it covers. In addition to dominance covers in the same layer, each two-root vertex contributes one arrow to its row sum. There are no one-root to two-root arrows.

**Certifying generated rows.** For a source $x$ and a list of vertex keys, a certificate labels the regular lower set injectively with exactly that list, without duplicates. Each row at a key consists of precisely the labels of the classes covered in the full algebra order among these regular vertices. A parametrization with matching equality fibres and these cover lists gives such a certificate.

**The top class of a cyclic diagram.** The one-part partitions $(m),(r)$ with $m+r=n$ give exactly $B_{n,m}$. The cyclic diagram has a certificate sending its greatest class to this pair of singleton lists.

**Adjoining the simple source.** In size $n\ge3$ the class of a simple spectrum lies strictly above $B_{n,1}$. The enlarged lower set is parametrized by an optional old vertex, where the absent value represents this new greatest element. Its key is fresh and all old labels remain distinct.

**Simple diagrams, including size two.** The new source has the single outgoing arrow to $B_{n,1}$, and the old rows do not change. For $n=2$ use the cyclic diagram itself. This supplies an exact certificate for every injective list of slopes of length at least two. Its greatest element is labeled by the extra simple key for $n\ge3$ and by $([1],[1])$ for $n=2$.

**Flattening the diagram.** Use the list of pairs (key, outgoing keys) as the adjacency table. Projecting the first entries recovers the vertex list. Flattening the adjacency table gives the directed covers with the general class first, each exactly once, with no edges to unlisted keys.

**Counting and listing agree.** The lengths of the vertex and directed edge lists equal the two cardinalities of the regular lower diagram. In particular they agree with the output of the partition-number table, which avoids constructing the lists.

**Path criterion on keys.** A directed path of length zero or more between two printed keys exists exactly when the second algebra class is a specialization of the first. Every intermediate class in such an interval is regular, so this also tests the order in the full algebra space.

**Calculator correctness.** For each of the simple and cyclic-pair commands there is an injective encoding of the actual regular lower set. The printed vertex and edge lists have no repetitions, encode exactly these classes and covers, and their lengths coincide with the fast counts. Paths coincide with comparisons.

**The same rows after polarity.** For a dual pair the same keys label the polar regular lower set bijectively. Paths, actual covers and the two cardinalities are preserved. This transports both commands to Hilbert function $(1,n,\binom{n+1}{2}-2)$.

**Computed rows.** At $B_{6,3}$, the two moves from the equal pair $([3],[3])$ give just one neighbor $([2,1],[3])$. The other target is $[6]$. The unequal pair on the next row has three different targets. At size two there is one edge, and the simple diagram in size four has exactly eight vertices and nine edges.

**Regular query input.** The input $[n]$ asks for the regular diagram of a simple source and is valid for $n\ge2$. The input $[n,m]$ asks for $B_{n,m}$ and is valid for $0<m<n$. These are all accepted inputs. Re-encoding and reading them recovers the same command.

**Source semantics.** The one-argument command ranges over every class with an injective list of slopes, and the two-argument command denotes the specified cyclic pair. Both choices are realized. In the first case use the diagonal pencil on the consecutive integer slopes $0,\ldots,n-1$.

**Two evaluations of a command.** Both the direct partition counts and the full diagram apply uniformly to every class described by the query. The actual counts are independent of the chosen simple spectrum. In particular the list lengths agree with the fast counts for every accepted command, without any algebraic input.

**Machine-readable labels.** Encode the extra simple source as the empty list, a one-root key as a list containing one partition and a paired key as a list containing two partitions. This code is injective and flattening the encoded rows simply maps the two endpoints of each original arrow.

**No repetitions in the output.** Every accepted command produces distinct encoded vertex names and distinct ordered pairs of names as edges. Their lengths agree exactly with the answer of the count command.

**Encoded paths.** A path in the encoded adjacency table between two encoded keys lifts to a path before encoding, and conversely. This includes the length-zero path, and no new path is introduced by encoding.

**Identifying the source.** A simple spectrum with at least three slopes is labeled by the empty list of partitions. In size two its key is the same as that of $B_{2,1}$. For $B_{n,m}$ the source key is the sorted pair $([m],[n-m])$. The outgoing rows can be read from this key regardless of the enumeration order.

**End-to-end interpretation.** For each permitted source the actual list of rows with nested integer labels gives a bijective naming of the regular lower set, identifies the greatest class, lists exactly the directed algebra covers and recovers the full order by paths.

**Polar machine output.** The same encoded rows have a second interpretation on the polar lower set. Under the order isomorphism the source label stays the same, the edges remain actual covers and the counts remain valid.

**The complete quaternary example.** The regular lower set of each $G_t$ has eight vertices and nine arrows. Lean checks the complete array of source labels and outgoing lists, including the empty row at $U(211)$, by evaluation.

## Cyclic pencils

**Residue in a larger quotient.** Over any field, for monic $p,q$ write $R_p=K[X]/(p)$ and let $\rho_p$ be the coefficient in degree $\deg p-1$ after reduction, zero on the zero ring. Then $\rho_{pq}(qa)=\rho_p(a)$ for every polynomial $a$. This remains valid for $p=1$ or $q=1$.

**Bézout comparison.** If $u q+v p=1$ for monic $p,q$, then $\rho_p(u a)+\rho_q(v a)=\rho_{pq}(a)$. Thus $\rho_p(u a)=\rho_q(-v a)$ when $\deg a+1<\deg p+\deg q$. Both weights are units in their respective quotient rings.

**Weighted product forms.** For a unit $w$ in $R_p$, the form $F_{p,w}(x,y)=\rho_p(wxy)$ is symmetric and nondegenerate. Multiplication by every polynomial is self-adjoint for this form. In particular the ordered pair of forms associated with $1,X$ has ratio multiplication by $X$.

**Lifting short polynomials.** A residue class in $R_q$ has a unique representative of degree below $\deg q$. Use its image in $R_p$ and multiply by $u$, an inverse of $q$ modulo $p$. This is a linear map and multiplication by $q$ recovers the original representative modulo $p$.

**Compression of the weighted pair.** Suppose $n=\deg p\ge r=\deg q$ and $u q+v p=1$. Put $E x=u\widetilde x\bmod p$, using the reduced representative modulo $q$. For every polynomial $a$ of degree at most $n-r$,
$$ F_{p,q}(a E x,E y)=F_{q,-v}(a x,y). $$
Indeed the degree of $a\widetilde x\widetilde y$ is at most $n+r-2$. Thus, if $r<n$, the same restriction works for both members $1,X$ of the ordered pair.

**Rectangular restrictions with fixed outputs.** For systems of the same number of quadrics, allow arbitrary linear maps on the inputs and keep the output coordinates fixed. Membership in the Zariski closure of these restrictions is transitive, closed under further restriction and implies the existing rectangular comparison allowing output maps.

**Ordered limits.** For square input size the closed restriction condition is exactly membership in the closure under simultaneous congruence with ordered outputs. Perturb an arbitrary input matrix by a scalar multiple of the identity. More generally a polynomial family lying in a fixed closed restriction set for cofinitely many parameters lies in it for all parameters.

**Coordinate model.** Given monic $p$ of degree $n$, an identification of $\mathbb C^n$ with $R_p$, and a weight invertible in $R_p$, the symmetric pair $(F_{p,a},F_{p,a}(X\cdot,\cdot))$ gives a pencil with nonsingular first member. Its ratio has precisely the block data of multiplication by $X$.

**Every cyclic pencil has the weighted model.** Put $p=\prod_{(s,j)\in L}(X-s)^j$. If the ordered pencil $A$ has the thin record $L$, then for every weight prime to $p$ a linear change of input coordinates identifies $A$ with that weighted pair on $R_p$. For a general record the same model realizes the packed record, one block at each root.

**Exact rectangular restriction.** Let $A,B$ be ordered cyclic pencils over $\mathbb C$ of sizes $n>m$, with invertible first members and relatively prime characteristic polynomials of their ratios. Then $B$ is the restriction of $A$ along an injective map $\mathbb C^m\to\mathbb C^n$. The equality is exact in the prescribed output coordinates.

**Separating the spectra.** If no label of $L$ occurs in $M$, then their monic products are coprime, including after packing $M$. Packing changes neither the support nor the multiplicities.

**Regularity away from a finite set.** For a pencil with an invertible first member and record $L$, the form $C-tB$ is invertible precisely off the support of $L$. Hence avoiding a finite set of slopes is a condition on the ranks of finitely many members.

**Ordered compression for a separated target.** If a cyclic source has record $L$, every smaller pencil regular at the first member and at every slope of $L$ belongs to the closure of the input restrictions. First realize a cyclic pencil with the same multiplicities as the target, then use dominance inside that fixed spectrum.

**Generic regularity on a line.** In any number of outputs and at any fixed functional, if the member of $D$ is invertible, the same member of $B-tD$ is invertible for cofinitely many $t$. The pencil of systems is a polynomial arc.

**Avoiding finitely many slopes.** For any finite $S\subset\mathbb C$ and any target $B$, there is a direction $D$ such that $B-tD$ is regular at the first member and all slopes of $S$ for cofinitely many $t$. Hence any property stable under specialization along polynomial arcs can be checked on this open set.

**All smaller pencils.** If $A$ has a regular first member and a cyclic ratio, the ordered restrictions of $A$ to $m$ variables are Zariski dense in all ordered pairs of symmetric forms whenever $m<n$. No surjectivity or regularity of the target is required. More generally, it suffices for the active input rank of the target to be strictly smaller than $n$.

**The common-radical part of a cyclic boundary.** For every cyclic class $x$ in size $n$, any class of active dimension $<n$ is singular and strictly below $x$. For $0<m<n$ the classes of active dimension at most $m$ form a lower set there, order-isomorphic to the whole diagram for $[1,m,2]$ by adjoining $n-m$ inactive variables. Its covers are ambient covers.

**A continuum of arrows inside each large cyclic boundary.** If $n\ge5$, adjoining $n-4$ inactive variables to the simple four-variable classes produces a continuum of singular classes strictly below every cyclic class in size $n$. All have the same strict lower set, namely the principal ideal of the padded $R_1$, and cover that vertex.

**Small principal ideals.** In sizes $n\le 4$ the entire singular locus is finite. Since each regular lower set is finite, every single pencil has finitely many specializations, even in size four where the whole diagram is infinite.

**Sharp finiteness threshold for cyclic ideals.** Let $x$ be a cyclic pencil in size $n$. Then $\downarrow x$ is finite exactly when $n\le4$. For $n\ge5$ there are continuum many singular strict specializations of $x$, already among the immediate sources of a single vertex. The regular part remains finite at every size.

**A fixed summand under specialization.** If $C+f^*T$ lies in the closed restriction set of $A$ for every rectangular $f$, then so does $C+w^*H$ for any $H$ in the closed restriction set of $T$ and any $w$ of the appropriate size. All output maps are identities.

**Polynomial arcs with a constant summand.** Adding a fixed system to a pullback of a polynomial arc preserves polynomiality. In particular one may impose regularity at finitely many slopes on a residual pencil, prove closed restriction membership there, and then specialize the residual pencil freely.

**Quadratic arcs of systems.** For three fixed systems $B,C,D$ of the same size, $B+tC+t^2D$ is a polynomial arc. Its value at zero belongs to every closed restriction set containing its nonzero members.

**Cancellation of the pole.** For linear maps $U,W,V$ with $A(U,U)=A(U,W)=0$ as bilinear products, the pullback along $t^{-1}U+W+tV$ extends polynomially through zero. Its constant term is $A(U,V)+A(V,U)+A(W,W)$, hence this symmetric system lies in the closed restriction set of $A$.

**An isotropic flag in the weighted model.** Suppose $\deg p=\deg q+2k+1$ and $uq+vp=1$. In the product pair on $R_p$ with weight $q$ the classes of polynomials of degree $<k$ are totally isotropic for both members and orthogonal to the embedded copy $u\widetilde R_q$. This includes the zero-dimensional residual space.

**Evaluation vectors.** Write $d(t)=(1,t)$. For a monic $p$ and any unit weight $q$ in $R_p$, every scalar $t$ admits a vector $z_t$ with $A(\bar a,z_t)=a(t)d(t)$ whenever $\deg a+1<\deg p$. It represents evaluation on reduced polynomials in the first pairing.

**Interpolation at a spare point.** At $k$ distinct nodes $t_i$ the Lagrange polynomials $\ell_i$ have degree $<k$ and $\ell_i(d)\ne0$ at any further node $d$. For $\deg p\ge 2k+1$, the pair against $z_{t_j}$ is zero off the diagonal, and the pair against $z_d$ has the nonzero factor $\ell_i(d)$.

**Realizing the singular cross terms.** If $p,q$ are monic coprime and $\deg p=\deg q+2k+1$, the pair on $R_p$ with weight $q$ has vectors $U_i,V_j,V_*$ with $A(U_i,V_j)=\delta_{ij}e(t_i)$ and $A(U_i,V_*)=e(d)$, where $e(s)=(1,s)$. Each $U_i$ is orthogonal to every $U_j$ and the residual copy of $R_q$.

**Extending the columns by linearity.** For vectors $U_i,V_j,Z$ satisfying the diagonal and common-column identities in a bilinear system, put $U(b)=\sum_i b_iU_i$ and $V(a,c)=\sum_i a_i V_i-cZ$. Their product is the cross term $\sum_i b_i(a_i e(t_i)-c e(d))$. Orthogonality of the columns extends to these linear combinations.

**The ordered singular block with a cyclic residual pencil.** Write $K$ for a symmetric system of cross terms $\operatorname{cross}(\beta x,\alpha y,\gamma y)+\operatorname{cross}(\beta y,\alpha x,\gamma x)$ at distinct $t_i,d$. When $\deg p=\deg q+2k+1$ and $uq+vp=1$, the sum of $K$ and any pullback of the weighted model on $R_q$ with weight $-v$ belongs to the closed restrictions of the model on $R_p$ with weight $q$.

**Arbitrary regular residual blocks away from the source.** For a cyclic source of size $n=2k+1+r$, one may attach to the singular cross terms any pullback of an $r$-variable regular pair whose first member is invertible and whose spectrum is disjoint from the source. Pack the target blocks before applying the explicit construction.

**A singular block with arbitrary complement.** Let $A$ be any cyclic source with invertible first member, $n=r+2k+1$. For arbitrary $H$ of size $r$, a singular cross block plus the pullback of $H$ is in the ordered restriction closure of $A$. In equal dimensions this gives an ordered degeneration. The ambient coordinate maps may be singular.

**A finite relation with a distinguished term.** In any family $(\phi_t)_{t\in K}$ in a finite-dimensional vector space over an infinite field $K$ there are distinct $d,t_1,\ldots,t_k$ and nonzero coefficients $c_i$ such that $\phi_d=-\sum c_i\phi_{t_i}$ and the rescaled rows $c_i\phi_{t_i}$ are independent. The empty sum is allowed.

**Independent dual coordinates.** An independent $k$-tuple of linear functionals defines a surjection onto $\mathbb C^k$. This applies to the empty tuple as well.

**Rows at distinct slopes.** A pair value $v$ annihilated by the member at slope $a$ equals $v_0(1,a)$. Two distinct slopes have independent value directions. A frame for $B$ consists of distinct $t_1,\ldots,t_k,d$, a surjection $\beta$ onto $\mathbb C^k$ and vectors $\xi_i,z$, with $z\ne0$, such that $B(\xi_i,y)=(\beta y)_i(1,t_i)$ and $B(z,y)=-(\sum_i(\beta y)_i)(1,d)$.

**Selecting the rows.** Every entirely singular symmetric pencil admits a frame. Choose a nonzero vector in each kernel, apply the finite relation lemma to their first-form rows, and rescale. Independence of the retained rows gives the required surjection.

**Isotropy of the selected vectors.** For a frame, all $\xi_i,z$ lie in $\ker\beta$. Distinct slopes force the off-diagonal products to vanish. The last row is the negative sum on first components, so the diagonal products vanish too.

**Coordinates on the isotropic subspace.** The map $J(a,c)=\sum a_i\xi_i+cz$ lands in $\ker\beta$ and satisfies $B(J(a,c),y)=\sum(\beta y)_i(a_i(1,t_i)-c(1,d))$. Evaluation on a lift of a coordinate basis vector singles out one summand.

**Independence of the frame vectors.** The map $J$ is injective. Testing a relation against a lift of the $i$-th coordinate vector gives $a_i(1,t_i)=c(1,d)$, hence every $a_i=0$. Then $cz=0$ implies $c=0$, also for $k=0$.

**Splitting two nested subspaces.** Suppose $J:\mathbb C^k\oplus\mathbb C\to\mathbb C^n$ is injective, $\beta:\mathbb C^n\to\mathbb C^k$ surjective and $\beta J=0$. A left inverse $P$ of $J$ makes $(P,\beta)$ surjective, so the common kernel has dimension $r$ with $n=r+2k+1$.

**A complement with a projection.** There are maps $\iota:\mathbb C^r\to\ker\beta$ and $\pi:\mathbb C^n\to\mathbb C^r$ with $\pi J=0,\ \pi\iota=1$, and $x=J(Px)+\iota(\pi x)$ for every $x$ in $\ker\beta$. Thus changing the residual pencil along $\pi$ leaves the rows of $J$ fixed.

**Extending coordinates from the kernel.** Choose $Y_i$ with $\beta Y_i=e_i$. A linear map can be prescribed on $\ker\beta$ and given arbitrary values at the $Y_i$. Agreement on these two pieces determines it uniquely.

**Testing a symmetric block identity.** The desired sum of cross terms is bilinear. Two symmetric maps agreeing on $\ker\beta$ squared, on $Y_i\times\ker\beta$, and on every pair $Y_i,Y_j$ agree everywhere.

**Resolving a vector in two directions.** If $s\ne t$ the coefficient of $(1,s)$ in $v$ relative to $(1,s),(1,t)$ is $(v_1-tv_0)/(s-t)$. When $s=t$ and $v$ lies on that line, use $v_0/2$ twice. A diagonal value $v$ is moved onto the line at $s$ by adding two copies of $c(1,d)$ with $c=(v_1-sv_0)/(2(s-d))$.

**Solving all entries at once.** For a symmetric matrix $(D_{ij})$ with values in $\mathbb C^2$ there are scalars $a_{ji},c_i$ such that $D_{ij}=(a_{ji}e(t_i)-c_j e(d))+(a_{ij}e(t_j)-c_i e(d))$. The adjusted diagonal makes the two-direction formula valid also for $i=j$.

**Recognizing a cross block.** Let $\beta Y_i=e_i$. If a pair $F$ vanishes on $(\ker\beta)^2$ and there is a linear functional $g$ with $(F_1-t_iF_0)(Y_i,x)=(t_i-d)g(x)$ on $\ker\beta$, then $F$ is precisely a singular cross block for suitable $\alpha,\gamma$, with $\gamma=g$ on that kernel.

**Eliminating the mixed products.** Let $H$ be the restriction of $B$ to the complement via $\iota$. If $H_1-t_iH_0$ is nonsingular for every $i$, solve for $u_i$ pairing against that member as $B_1-t_iB_0$ pairs $Y_i$ against the complement. Extend $\pi|_{\ker\beta}$ to a linear map $w$ taking $Y_i$ to $u_i$. Then $B-w^*H$ has the required vanishing mixed members.

**Product identities after subtraction.** With the chosen $w$ set $F=B-w^*H$. For $x,y\in\ker\beta$ one has $B(x,y)=H(\pi x,\pi y)$, so $F(x,y)=0$. For $x\in\ker\beta$, the value $(F_1-t_iF_0)(Y_i,x)$ is $(t_i-d)(Px)_*$.

**Splitting off the singular block.** If the complementary pencil is regular at the selected slopes, $B$ is a sum of a singular cross block and a pullback of that complementary pencil. No canonical form of the complementary pencil is required.

**Replacing the complement.** Put $G=B-\pi^*\iota^*B$. Every pair $G+\pi^*D$ has the same selected rows, and its restriction to the complement is $D$. In particular the regularity assumptions of the splitting step can be arranged on a line through any singular target.

**All singular targets in the ordered closure.** Let $A$ be cyclic with invertible first member. If $\det(sB_0+tB_1)$ vanishes identically and $A,B$ have the same size, then $B$ lies in the Zariski closure of the congruence orbit of $A$, with both outputs fixed. This includes pencils with zero common radical and those with dependent outputs.

**Determinant line in a fixed chart.** The determinant is identically zero exactly for entirely singular pencils, without any independence hypothesis on the two members. If the determinant line of $B$ is contained in that of a pencil $A$ with invertible first member, either $B$ is entirely singular or both first members are invertible and all multiplicities agree.

**The determinant test for the ordered closure of a cyclic pencil.** For a cyclic pencil $A$ with invertible first member and any pencil $B$ of the same size, $B$ is an ordered limit of $A$ if and only if $\det B=c\det A$ for some $c\in\mathbb C$, including zero. Equivalently it is enough to test inclusion of the top minor systems.

**Independence of the chart.** Call an ordered pair cyclic if an invertible change of the two outputs puts it into a regular chart whose ratio has one block at each root. For such a source, the determinant test holds in the original output coordinates.

**Full lower set of a cyclic algebra class.** The specializations of a cyclic source with record $L$ are exactly all singular classes of the same size together with the regular classes admitting the multiplicity assignment of the cyclic regular criterion. Thus the full ideal is the disjoint union of the singular locus and the finite regular ideal.

**The unique first arrow, with no restriction on the target.** For $n\ge3$ and $x$ with $n$ distinct roots, $y<x$ if and only if $y\le B_{n,1}$, for every algebra class $y$. Consequently $y\lessdot x$ if and only if $y=B_{n,1}$.

**Common strict boundary and polarity.** Distinct simple spectra give incomparable vertices with the same strict lower set. The intersection of their principal ideals is the principal ideal of $B_{n,1}$. Under the polar order isomorphism the same vertex gives the unique first step for every simple dual class.

**Maximality at fixed support size.** A cyclic pencil cannot be obtained by a strict specialization that preserves the number of roots. A cyclic class with at least three distinct roots is therefore maximal. The same holds for any simple spectrum, including size two.

**Cyclic representative over a fixed multiset.** Packing all blocks at each root of a regular class $x$ gives an admissible cyclic representative with the same total multiplicities, lying above $x$. This inclusion is strict unless the original record was already cyclic.

**Choosing a mass to keep.** For $n\ge3$ and one or two distinct roots, the determinant multiplicities can be written $m,n-m$ at two possibly coincident points, with $0<m$ and $m+2\le n$. For two distinct roots use the smaller mass.

**A maximal source with three roots.** If $n\ge3$ and a regular target has at most two roots, then it is strictly below a cyclic class with three roots. The multiplicities $m,1,n-m-1$ suffice. Isolate the first root and merge the other two.

**Maximal vertices.** In every size $n\ge2$, a class is maximal exactly when it is regular and cyclic with at least $\min(3,n)$ distinct roots. Thus in size two the maximal class is simple. In every larger size three distinct roots are enough, regardless of their multiplicities.

**Rectangular minor obstruction.** For any number of outputs a closed restriction from $A$ to $C$ forces $M_k(C)\subseteq M_k(A)$ for every $k$, even when the input dimensions differ.

**A single separated test.** If any $m$-variable target in the ordered restriction closure is regular at the first member and avoids every source root, then at every source root the number of blocks is at most $n-m$. Indeed $M_m(A)$ has zero common order there, so the minimum formula bounds the first nullity.

**Geometric multiplicity one.** A valid record over any field is cyclic precisely when every first profile value is at most one. Conversely a repeated label contributes at least two to that profile.

**A codimension-one witness.** For any regular first chart and $m=n-1$ with $n>0$, fix just one $m$-variable pencil having disjoint spectrum and regular first member. It lies in the closed restrictions of the source if and only if the source is cyclic. Such witnesses always exist. Thus density of the codimension-one restrictions also characterizes cyclicity.

**Removing a common radical.** If the ordered closure of a system contains every equal-size target with a nonzero common radical, it fills every smaller space by restriction. For a smaller target, pull back along a split surjection and restrict to its section.

**Four equivalent tests.** For a pencil with invertible first member, the following are equivalent. The ratio is cyclic. Its ordered closure contains every pair with a nonzero common radical. It contains every entirely singular pair. It is defined set-theoretically by proportionality of determinants, including zero. The statements also hold in size zero, using the empty determinant.

**Cyclicity is intrinsic.** For any regular source, without prescribing the first member, cyclicity is equivalent both to the determinant test for all ordered targets and to the containment of every entirely singular pencil. In every regular output chart one obtains the same cyclicity decision.

**Equal determinant alone suffices for recognition.** With an invertible first member, $A$ is cyclic if and only if every pair with the same nonzero determinant line is an ordered limit of $A$. In the converse it suffices to use its packed cyclic model as the only test.

**Unordered determinant roots.** A tuple $u$ gives the roots of the normalized determinant of $L$ precisely when its list is a permutation of the expanded blocks. Two expansions agree up to permutation precisely when every total multiplicity agrees. Both statements allow repeated entries and arbitrary block lengths.

**Projective determinant comparison.** Let $n\ge 2$, let $x$ be cyclic, and let $y$ be regular. In either binary diagram of degree $n$, $y\le x$ is equivalent to $\det(y)\le\det(x)$. The reverse implication lifts the unordered limit to an ordered one and uses the very same assignment on every block of the source.

**The cyclic representative above an arbitrary binary form.** Let $\mathcal C_n$ be the set of regular classes with a single block at each root. For every binary class of degree $n\ge2$, including a pure power, packing the degree-one factors produces a member of $\mathcal C_n$ with that determinant. The scalar record excluded by surjectivity never occurs in the packed construction.

**Determinant adjunction.** On regular algebra classes the determinant map $d$ to either degree-$n$ binary diagram has a right adjoint $c$. One has $d(c(v))=v$ and $x\le c(v)$ if and only if $d(x)\le v$. In particular every fibre has a unique greatest member, and the equality $c(d(x))=x$ characterizes cyclicity.

**Profiles do not decrease along individual roots.** Every regular specialization has a single allowed assignment $f$ satisfying $h_{L,t}(j)\le h_{M,f(t)}(j)$ for each source label $t$ and every $j$. This remains true across collisions, where more than one source root can have the same image. In particular the largest geometric multiplicity cannot decrease.

**The upper set of cyclic classes.** In the whole order on Hilbert function $(1,n,2)$ the cyclic classes form an upper set. With the inherited order this set is isomorphic to either degree-$n$ binary diagram via the cyclic section. A regular class belongs to it exactly when any chosen representative has at most one block at each root.

**Every incoming Hasse arrow.** Write $c(v)$ for the cyclic pencil with binary class $v$. For an arbitrary algebra class $x$, $c(v)\lessdot x$ if and only if $x=c(w)$ for a binary cover $v\lessdot w$. Thus the binary Hasse diagram occurs with all its arrows in the full pencil diagram, and no arrow enters it from outside.

**The full lower sets and determinant fibres.** Below $c(v)$ one finds the entire singular locus and exactly the regular classes whose binary determinants lie below $v$. The fibre of $d$ at $v$ is finite, has greatest member $c(v)$ and is order convex. Each regular pencil has a least cyclic generalization. All singular pencils have the same least cyclic generalization, namely the cyclic pencil over the pure power.

**Extending the adjunction over the singular locus.** Sending every singular pencil to the bottom binary class, and every regular pencil to its determinant, gives a Galois insertion on the full order. The assignment on singular pencils is forced by the adjunction and does not assign a nonzero determinant to them. A fibre is infinite precisely over the bottom class in size at least five.

**Incoming numbers at every cyclic pencil.** The one-root class has $\lfloor n/2\rfloor$ upper covers. For two roots of masses $j,n-j$ with $1\le j\le n/2$ the number is zero, one, or the continuum according as $n-j$ is one, two, or at least three. With three or more roots there are no upper covers. These are counts in the full algebra order.

**Compatibility with the actual two-root pencils.** The cyclic lift of the binary vertex with roots of masses $j,n-j$ is the class $B_{n,j}$ used for the partition computation. The statement holds for every $0<j<n$ and agrees with the existing class of the first cover for $j=1$.

**Simultaneous incoming arrows.** For any nonempty set $J\subseteq\{1,\ldots,\lfloor n/2\rfloor\}$, the classes with an arrow to every $B_{n,j}$ for $j\in J$ are precisely the cyclic lifts of the corresponding common binary sources. No regularity or cyclicity condition is placed on the candidate class.

**Exact common-source counts.** For a nonempty label set $J$, put $s=\sum_{j\in J}j$ and $r=|J|+n-s$ when $s\le n$. There is no common incoming source if $s>n$ or $r<3$, exactly one if $r=3$, and a continuum if $r\ge4$. The bound $r$ on the number of distinct roots is attained in every nonempty case.

**Conjugating the determinant polynomial.** For any automorphism $\sigma$ of $\mathbb C$, any ordered pencil $A$, and any $r,s$, one has $\Delta_{\sigma A}(\sigma r,\sigma s)=\sigma(\Delta_A(r,s))$. The same identity holds for the leading coefficient. This calculation uses the conjugated projection in the original algebra orbit convention.

**Conjugating the multiset.** If $L$ represents a regular class $x$ with tuple $u$, some record of $\sigma x$ has tuple $\sigma\circ u$. Hence the regular and singular loci are both preserved, and the determinant of a regular class commutes with conjugation in either binary diagram.

**Equivariance of the full adjunction.** An automorphism of $\mathbb C$ takes the least binary value and the cyclic lift to those for the conjugate class. The proof uses the uniqueness of the greatest member of each determinant fibre, so the arbitrary choice of cyclic normal form is immaterial.

**Fields of moduli for cyclic lifts.** For every subfield $k\subseteq\mathbb C$, the cyclic lift of a binary class has precisely the same stabilizer under conjugation, the same field of moduli over $k$, the same least algebraically closed field of definition containing $k$, and the same number of independent parameters over $k$. This assertion concerns the field of moduli and makes no descent assumption at that field.

**Every regular pencil has the parameter count of its determinant.** For any $k\subseteq\mathbb C$, the least algebraically closed field of definition of a regular pencil containing $k$ equals that of its binary determinant. The two classes have equal parameter counts over $k$. Moreover every regular specialization is defined over that closed field. The stronger equality of fields of moduli asserted for cyclic classes is not needed here.

**Preserving every Jordan partition.** If the tuple $u$ represents the determinant of $L$ and $v$ has the same unordered multiplicity profile, one may assign new labels injectively on the support of $L$ to obtain determinant tuple $v$. No Jordan block is cut, joined, or reordered within a partition. Thus every determinant with those multiplicities is realized within the given Segre type.

**Parameter spectrum of a fixed regular Segre type.** Suppose a regular class realizes $L$, with $s$ distinct roots. Among all relabelings that leave the attached Jordan partitions intact, a count $r$ occurs over $k$ if and only if $r\le\max(0,s-3)$ and $k$ admits $r$ algebraically independent complex numbers. This includes all noncyclic types.

**A dichotomy for every regular specialization.** Let $y\le x$ with $y$ regular, over any base $k$. If their determinant classes agree then their closed class fields and parameter counts agree. If the determinant specializes strictly, the target has at most two distinct roots and is defined over the algebraic closure of $k$ in $\mathbb C$. In particular a positive intermediate parameter loss is impossible.

**Reading dimension from a uniform spectrum.** If a constructible family has every available parameter count up to $r$, and no higher count, over each countable base field, its constructible set of isomorphism codes has dimension $r$. One chooses a countable field of definition of the family. This avoids any additional invariance hypothesis over the prime field.

**Dimension and all parameter counts of common incoming sources.** For nonempty valid $J$ with $s\le n$ and $r=|J|+n-s\ge3$, the family in the full pencil diagram is constructible of dimension $r-3$. Over any $k$, exactly the available counts at most $r-3$ occur. The dimension is taken on the algebra isomorphism codes.

**Polynomial families of representatives.** Suppose $T$ is constructible and $F$ is a polynomial map into laws of the right dimension. If its values on $T$ represent exactly the members of a set $S$ of algebra classes, then $S$ is constructible. The argument applies the constructible table-to-code map directly to $F(T)$ and requires no canonical representative in each orbit.

**An open set of labelings.** Choose one coordinate for each distinct source root from a tuple of its determinant. Requiring these coordinates to be pairwise distinct is a finite intersection of complements of linear equalities. Every injective relabeling is represented on that domain, and agreement on the support suffices for equality of block lists.

**Constructibility of a regular Segre type.** For every realized type $L$ the set of algebra classes with that type is constructible. The polynomial family obtained by summing cyclic rows has exactly the relabeled record on the open domain. Every class in that type is represented there, including cases with several unequal partitions at roots of the same total multiplicity.

**Dimension and size of every regular Segre type.** For a realized type with $s$ distinct roots the family of algebra classes has dimension $\max(0,s-3)$. It consists of a single class for $s\le3$ and has cardinality $|\mathbb C|$ for $s\ge4$. This is a statement on the isomorphism classes themselves, using their constructible codes.

**Relabeling is reversible.** Assignments injective on the support compose and admit inverses on the image. Therefore relabeling does not change the family of a fixed Segre type. Permuting the list of blocks does not change that family either.

**Distinct regular types are disjoint.** A pencil class represented by two records identifies their entire relabeling families. In particular two realized types either coincide as sets of classes or have no member in common. The proof uses the projectivity inducing the equivalence of records.

**A finite list of types.** Every realized size-$n$ type has a record on the grid $\{0,\ldots,n-1\}$. The finite word representation thus enumerates all nonempty regular types. Enumeration may repeat a type, and the argument only uses the bound $n(n+1)^{n-1}$.

**Finite, disjoint stratification.** Viewing each nonempty type as a set of algebra classes removes all repetitions in the enumeration. These sets form a finite pairwise disjoint cover of the regular locus, with at most $n(n+1)^{n-1}$ members. Every member is constructible.

**Uniform constructibility.** Every union of regular Segre types in a fixed size is constructible. In particular any condition on records preserved by injective relabeling gives a constructible locus of algebra classes. This includes the whole regular locus and the cyclic locus.

**Size test for any union of types.** Such a locus is finite if and only if every permitted realized record has at most three roots. One permitted record with four or more roots already yields a continuum. For a nonempty family whose maximum number of roots is $s$, its dimension is $\max(0,s-3)$ and its attainable parameter counts over each $k$ are exactly the available counts through that bound.

**Every support size occurs.** For $2\le n$ and $1\le s\le n$, the tuple $u_i=i\bmod s$ has exactly $s$ distinct entries. Packing its factors gives a cyclic pencil of size $n$ with $s$ roots, including the cases $s=1$ and $s=n$. No other support sizes occur for regular pencils.

**Exact support strata.** The set $\mathcal R_{n,s}$ of regular classes with precisely $s$ distinct determinant roots is constructible. It is nonempty exactly for $1\le s\le n$ in sizes $n\ge2$. On that range its dimension is $\max(0,s-3)$, with every available parameter count up to this value. It is finite for $s\le3$ and has cardinality $|\mathbb C|$ otherwise.

**Dimensions at the top.** The regular locus, its cyclic upper set, and the set of maximal classes are all constructible. Each has dimension $\max(0,n-3)$ for $n\ge2$. Each bound is attained on the simple spectra, and no larger parameter count occurs for a regular pencil.

**Full support and the first noncyclic examples.** A regular pencil has $n$ roots exactly when it admits a diagonal record with pairwise distinct slopes. Such a class is maximal. For every $2\le s<n$, the diagonal tuple $i\bmod s$ instead gives a noncyclic class with exactly $s$ roots. Thus $n-1$ is the largest possible support of a noncyclic class for $n\ge3$.

**Dimension of the noncyclic regular locus.** For $n\ge3$ this locus is constructible of dimension $n-4$ truncated at zero. It is finite exactly for $n\le4$. The parameter spectrum contains all available counts up to that dimension. In size two every regular class is cyclic.

**Nonmaximal regular classes.** For every $n\ge2$ the nonmaximal regular locus has maximum support $n-1$ and dimension $\max(0,n-4)$. The upper bound is attained by a repeated slope in size at least three and by the one-root cyclic class in size two. All available parameter counts through this bound occur.

**When do finitely many nonmaximal classes suffice?** In the full order for $(1,n,2)$ with $n\ge2$, the set of nonmaximal classes is finite exactly for $n\le4$. For $n\ge5$ there is already a continuum of nonmaximal regular classes. This argument uses finiteness of the small singular loci and makes no dimension assertion about the larger singular loci.

## Singular pencils and ranks

### Classification of singular pencils

The [class criterion](../../lean/FiniteHilbert/KroneckerClassCriterion.lean) uses the list of singular indices and the regular residual. The steps below explain how to split off the singular blocks and recover these data.

**Independent kernel rows.** Write $H_s=B_1-sB_0$ and $\phi(x)=B_0(x,-)$. At a list $t$ of slopes require that $x_i\in\ker H_{t_i}$ and $\sum_i\phi(x_i)=0$ force all $x_i=0$. This implies independence of the rows of any choice of nonzero $x_i$ in the indicated kernels. For a singular pencil this condition must fail once the number of slopes exceeds the dimension of the dual space.

**First dependence at integral slopes.** For a singular pair take the least $k+1$ for which the kernel rows at $0,\ldots,k$ are dependent. The relation consists of vectors $\xi_i$ at $i<k$ and a nonzero vector $z$ at $k$, with $\phi(z+\sum_i\xi_i)=0$. The same construction applies to any pair admitting a dependence at an integral prefix. This choice includes $k=0$ when the pair has a common radical.

**Changing the slope in a kernel equation.** For $x\in\ker H_a$ one has $H_b(x,-)=(a-b)\phi(x)$. If $\xi_j=0$ in the relation at distinct $t_i,d$, then $y=z+\sum_i((d-t_j)/(t_i-t_j))\xi_i$ belongs to $\ker H_{t_j}$, taking the irrelevant coefficient at $i=j$ to be zero.

**No missing node.** If the rows at the $k$ distinct slopes are independent and a relation uses one further slope $d$, each of the first $k$ vectors is nonzero. Otherwise replacing that missing vector by the divided difference and adjusting the other coefficients would give a nontrivial relation on the first $k$ slopes.

**A minimal singular frame.** Every singular pencil admits a frame of the form used in the cyclic limit theorem with $t_i=i$ and $d=k$, whose first $k$ kernel rows are independent even when the vectors in those kernels are allowed to vary. The coordinates $\beta_i=\phi(\xi_i)$ are jointly surjective.

**Solving on the selected rows.** For the chosen frame and any slope $s$ the map $(a,c)\mapsto ((t_i-s)a_i-(d-s)c)_i$ is onto. At a node $s=t_j$ solve for $c$ first. Hence the rows of $H_s$ on the span of the frame vectors give all functionals vanishing on $\ker\beta$.

**Lifting residual kernels.** Put $H=\iota^*B$ on the complement in $\ker\beta$ of the selected span and let $\pi$ be its coordinate projection. Every kernel vector $u$ of $H_1-sH_0$ lifts to a vector $y$ of $\ker(B_1-sB_0)\cap\ker\beta$ with $\pi y=u$, at every slope $s$.

**Independence with a spare slope.** Suppose the kernel rows at $t_i$ are independent and $d$ is distinct from them. If $y_i\in\ker H_{t_i}$ and $\sum_i y_i\in\ker H_d$, all $y_i$ vanish. Indeed applying $H_d$ gives a relation with nonzero coefficients $t_i-d$.

**Independence after removing the selected span.** In a minimal frame the residual kernels at the first $k$ nodes are independent under summation. A vanishing sum lifts to a sum in the selected span. Subtracting multiples of the corresponding $\xi_i$ leaves a sum proportional to $z$, so the spare-slope argument applies.

**Simultaneous linear extension.** Over a field let $U_i\subset E$ be finitely many subspaces independent under summation. For linear maps $f_i:E\to F$ a single linear map $g:E\to F$ agrees with each $f_i$ on $U_i$. Neither ambient space has to be finite dimensional.

**Realizing the remaining rows.** For a symmetric bilinear form on a finite-dimensional vector space over any field, a linear functional is a row of the form exactly when it vanishes on the radical. This includes degenerate forms.

**One correction for all mixed products.** If the kernels of symmetric forms $D_i$ are independent under summation, then for arbitrary rows $f_i$ and nonzero scalars $a_i$ there are vectors $v_i$ and a common functional $g$ with $f_i=D_i(v_i,-)+a_i g$. This works over any field in finite dimension.

**Extending the residual projection.** Choose lifts $Y_i$ of the coordinate vectors for $\beta$. There are a linear map $w$ agreeing with $\pi$ on $\ker\beta$ and a functional $g$ on the residual space such that $H_{t_i}(Y_i,\iota u)-H_{t_i}(\iota wY_i,\iota u)=(t_i-d)g(u)$ for every $i,u$.

**Corrected cross term.** Subtract the pullback of the residual pair along $w$. On $\ker\beta$ the resulting pair vanishes, and its mixed products with $Y_i$ have $H_{t_i}$-component $(t_i-d)((Px)_2+g(\pi x))$. This last factor gives the spare coordinate on $\ker\beta$.

**Exact cross products for a minimal frame.** For the residual pair $H$ there are $\alpha,\gamma,w$ with $B=K(\alpha,\beta,\gamma)+w^*H$, where $w|_{\ker\beta}=\pi$ and $\gamma(x)=(Px)_2$ when both $\beta x$ and $\pi x$ vanish. These identities impose no regularity condition on $H$.

**Separation by the new coordinates.** The common kernel of $\alpha,\gamma,\beta,w$ is zero. A vector in it lies in the selected span with spare coordinate zero. Its products with lifts of the basis vectors of $\beta$ recover each remaining coordinate.

**The coordinate change is invertible.** The selected block has coordinate space $C_k=(\mathbb C^k\times\mathbb C)\times\mathbb C^k$ of dimension $2k+1$. Together with the residual coordinates, the map $x\mapsto(((\alpha x,\gamma x),\beta x),wx)$ is a linear isomorphism.

**Splitting a minimal frame.** With any distinct slopes $t_1,\ldots,t_k,d$ and independent kernel rows in the frame, the ordered pair is congruent to the orthogonal sum of the symmetric cross block $K_{t,d}$ and the original restriction to the chosen complement. The complement may contain further singular blocks.

**A singular block over a fixed grid.** Every entirely singular symmetric pair $B$ in $n$ variables splits, by input congruence alone, as $K_k\perp H$ with $K_k$ the block at $0,\ldots,k$, $H$ a symmetric pair in $r$ variables and $n=2k+1+r$. The rows of $B$ on the first $k$ nodes are independent. This applies also to dependent pairs and the zero pair.

**Existence of a singular decomposition.** Repeated splitting gives a finite list of indices $k_i\ge0$ and a regular residual pair $R$ of size $r$, possibly zero, with $n=r+\sum_i(2k_i+1)$. This assertion is about exact congruence of ordered pairs. Uniqueness is a separate statement.

**The block as a bilinear map.** On $C_k$ the ordered symmetric pair $K_k$ is the symmetrization of $(x,y)\mapsto\sum_i b_i(x)(a_i(y)e(i)-c(y)e(k))$, where $e(s)=(1,s)$. In particular, $K_0$ is the zero pair on a line. Orthogonal sums use the original output coordinates.

**Ordered congruence.** For pairs on possibly different vector spaces, congruence means an invertible input change carrying both components at once, with no change of output. This equivalence respects orthogonal sums. The splitting of a block is precisely congruence to its sum with the residual pair.

**Rectangular part of a member.** For $0\ne l\in(\mathbb C^2)^*$ the map $T_l:(a,c)\mapsto(a_i l(e(i))-c l(e(k)))_{i<k}$ is surjective. Indeed $l$ is proportional to the first coordinate or to evaluation of $B_1-sB_0$ at some finite slope $s$.

**Kernel of a singular block.** A vector $((a,c),b)$ lies in the kernel of the member $l\ne0$ of $K_k$ exactly when $b=0$ and $T_l(a,c)=0$. The independent equations for the two parts follow by pairing separately with each factor of $C_k$.

**Constant corank one.** The kernel of any nonzero member of $K_k$ has dimension one. This follows from rank-nullity on the rectangular part. The statement includes the zero block of size one.

**Transport of member nullities.** Under an ordered congruence the kernel of the member $l$ is carried to that of the same member. Consequently all nullities are unchanged, with the output covector held fixed.

**Nullities add under orthogonal sums.** The kernel of a member of $F\perp G$ is the product of the two kernels. In particular every split singular block contributes one to the nullity at every projective member. With indices $L$ and regular residual $R$, the total is $|L|+\operatorname{nullity}_l(R)$.

**Recognizing the singular locus by nullities.** An ordered symmetric pair is singular if and only if every nonzero member has positive nullity. A decomposition has no singular blocks exactly when the original pair is regular.

**Constant rank.** For every decomposition the smallest nullity of a projective member equals the number of singular blocks. The nullity is constant exactly when the regular residual has size zero. Indeed a nonempty regular pair has at least one projective eigenvalue over $\mathbb C$.

**Recognition of one block.** A pair of symmetric forms has corank one at every projective member if and only if it is congruent to a single $K_k$. Its size then forces $n=2k+1$. This characterization uses neither a choice of slope nor a regularity assumption.

**Coordinate-free recognition.** On any complex vector space of dimension $2k+1$, every symmetric pair of constant corank one is ordered-congruent to $K_k$. Pullback along a basis equivalence identifies arbitrary symmetric pairs with projections from the symmetric square.

**Absorbing the output action.** An arbitrary invertible linear change $w$ of the two outputs of a singular block can be undone by an input congruence. Indeed the changed block is symmetric of the same size with constant corank one. This holds for each $k$, including zero.

**Changing outputs after splitting.** The same index list gives a decomposition of $wB$ with residual $wR$. In particular no relative output coordinates between distinct singular blocks are needed, even if their indices coincide.

**Realization of arbitrary lists.** For a symmetric pair $H$ and any $k$ a pair in $r+2k+1$ variables realizes $K_k\perp H$. Iterating realizes any finite list of indices with any regular residual of compatible size, without an independence assumption on the two output forms.

**Permuting the singular summands.** Interchanging two adjacent singular blocks induces an ordered congruence, by swapping the two product factors. Every permutation of an index list is therefore a decomposition of the same pair with the very same residual.

**Sufficiency of the block data.** Two decomposed pairs are ordered-congruent if their lists agree up to permutation and their regular residuals are congruent. Allowing one common invertible change of outputs on the regular residuals suffices for equivalence of the full pairs under input and output changes.

**Genuine pencils.** For a projection $A:\operatorname{Sym}^2(\mathbb C^n)\to\mathbb C^2$, the two output forms are independent if and only if every nonzero linear combination has nullity strictly smaller than $n$. This includes the empty pair and dependent pairs.

**Which decompositions give Hilbert function $(1,n,2)$?** The projection is surjective exactly when at least one singular index is positive or the regular residual itself has two independent outputs. A zero index simply adds an inactive direction. The criterion is exact even when the regular residual has size zero.

**Realization on algebra classes.** A list $L$ and a residual pair $H$ of size $r$ represent an algebra class of type $(1,n,2)$ precisely when $n=r+\sum_{k\in L}(2k+1)$, $H$ is regular, and either some $k>0$ or $H$ has independent outputs. Every algebra class has such a presentation, and its pencil is singular exactly when $L$ is nonempty.

**Passing to isomorphism classes.** Matching index multisets and equivalent residual pairs force equality of the corresponding algebra classes. Equivalence here allows precisely a common invertible linear change of the two residual outputs followed by input congruence. It is meaningful also for residuals that fail to be genuine pencils.

**Regularity detected by integral slopes.** The rows of a pair in the kernels at $0,\ldots,j-1$ are independent for every $j$ if and only if the pair has a nonsingular member. A first dependence would produce an exact singular summand. For a singular pair independence already fails at $j=n+1$.

**The space of relations.** At the first $j$ integral slopes let $D_j(F)$ consist of tuples $x_i\in\ker(F_1-iF_0)$ with $F_0(\sum_i x_i,-)=0$. This is a vector space. Its dimension $a_j(F)$ vanishes for every $j$ on the regular locus, and $a_{n+1}(F)=0$ alone suffices to detect regularity.

**Relations are intrinsic for ordered pairs.** A congruence $e:U\to V$ acts on each $D_j$ by applying $e$ to all entries of a tuple. This is an isomorphism, hence the numbers $a_j$ are invariant under ordered congruence.

**Additivity of relations.** A tuple in an orthogonal sum is a relation if and only if both projections are relations. Thus $D_j(F\perp G)\simeq D_j(F)\times D_j(G)$ and $a_j(F\perp G)=a_j(F)+a_j(G)$.

**Summing the selected halves.** On a single $K_k$, choose one vector from each kernel of $T_{l_i}$ for $i<j$, with $l_i=B_1-iB_0$ in output notation. This product of lines has dimension $j$. Define $b_{k,j}$ by applying $T_{\rm first}$ to the sum of these vectors in $\mathbb C^k\times\mathbb C$.

**Kernel of the row sum.** On $K_k$ the relation space $D_j(K_k)$ is isomorphic to the kernel of $b_{k,j}$. The vanishing of the other coordinate in each member kernel lets one discard it without loss.

**The $k+1$ distinguished vectors.** At the $i$-th node the rectangular kernel contains $(e_i,0)$, whose first row is the coordinate vector $e_i$. At the spare node $k$ it contains $(0,1)$, whose first row is minus the sum of the coordinate vectors. In particular all first $\min(j,k)$ coordinate vectors occur in the image of $b_{k,j}$.

**Rank on a single singular summand.** The row-sum map $b_{k,j}$ has rank $\min(j,k)$, since this many coordinate rows lie in its image and the domain and codomain have dimensions $j$ and $k$. Hence $a_j(K_k)=\max(0,j-k)$, with $a_j(K_0)=j$.

**Recovering singular multiplicities.** For a decomposition with index list $L$, the relation dimensions are $a_j=\sum_{k\in L}\max(0,j-k)$. At $k=0$ the multiplicity is $a_1$. At $k>0$ it is $a_{k+1}+a_{k-1}-2a_k$. Neither formula depends on the regular summand.

**A finite test for the singular indices.** In size $n$ the values $a_j$ with $1\le j\le\lfloor(n+1)/2\rfloor$ suffice to determine the full multiset of singular indices. For two pairs of that size these values agree exactly when the multisets agree. In particular two decompositions of a fixed pair have the same list up to permutation.

**The first nonzero relation on a block.** The vectors $((e_i,0),0)$ for $i<k$, followed by $((0,1),0)$, form a relation at $0,\ldots,k$. They span the entire $(k+1)$-dimensional side of $K_k$, including when $k=0$.

**The common orthogonal complement.** Let $W_p(F)$ consist of vectors orthogonal for both forms to every entry of every relation of length $j\le p$. This subspace is intrinsic under ordered congruence. It equals the full space on a regular pair.

**Orthogonal complements of sums.** For an orthogonal sum, $W_p(F\perp G)=W_p(F)\times W_p(G)$. To separate the two conditions, extend a relation on either summand by zero on the other.

**Orthogonal complement on a block.** For $p\ge k+1$, $W_p(K_k)$ is precisely the subspace with $b=0$. This is totally isotropic for both forms. The result includes the zero block, where $W_p$ is the whole line.

**Residual presentations.** Say that $G$ is recovered on $W_p(F)$ if a linear map from the ambient space to the space of $G$ admits a section with image in $W_p(F)$ and pulls $G$ back to $F$ on this subspace. This property is preserved by ordered congruence and by adjoining a summand whose restriction to its own $W_p$ vanishes.

**Recovery of the regular residual.** Whenever $2p\ge n$, a decomposition with residual $R$ recovers $R$ on $W_p(F)$. Equivalently the restricted forms on this subspace are the pullbacks of the regular residual along a split surjection. One may take $p=\lfloor(n+1)/2\rfloor$.

**Cancellation without a choice of basis.** If two residual pairs recovered on $W_p(F)$ have zero common radical, they are ordered-congruent. Compose the section of each with the projection of the other. The two resulting maps are inverse, as can be checked by pairing against every vector of the residual space.

**Uniqueness of the regular residual.** An ordered congruence of decomposed symmetric pairs induces an ordered congruence of the regular residuals. Taking a common bound for the two test lengths lets one compare them without presupposing that the decompositions have residuals of the same dimension.

**Classification of all ordered symmetric pairs.** Two decomposed pairs are congruent exactly when their singular indices agree with multiplicity and their residuals are congruent. The same assertion holds when a common change of outputs is allowed, with equivalence of residuals replacing ordered congruence. In particular the finite relation tests are unchanged by an output change.

**Classification on the quotient of algebras.** For two classes of Hilbert function $(1,n,2)$ with presentations $(L,H)$ and $(M,R)$ one has $x=y$ if and only if $L=M$ as multisets and the regular residual pairs are equivalent. The presentation theorem and the admissibility criterion give existence in both directions. In particular the size of the residual and all singular multiplicities are class invariants.

### Residual fields and constructible families

**Conjugating an arbitrary residual pair.** For every automorphism $\sigma$ of $\mathbb C$ and every projection $A$, simultaneous application of $\sigma$ to the inputs gives the conjugated product tensor. Both singularity and surjectivity are invariant. No independence of the two forms is required.

**Rational coordinates for every singular block.** Coordinate conjugation is semilinear on $C_k$ and on its product with any residual space. Since all slopes are integers, it conjugates the values of $K_k$ while keeping the ordered block itself fixed.

**Equivariance of the decomposition.** A conjugate of a pair with data $(L,R)$ has data $(L,\sigma R)$. The same formula holds for the underlying algebra class. Consequently the stabilizer of the class under field automorphisms is exactly the stabilizer of the equivalence class of the regular residual.

**Fields for an independent residual.** Suppose $(L,H)$ presents $x$ and $H$ is itself a pair representing an algebra class $u$ in size $r$. Then $x$ and $u$ have the same field of moduli over every base, the same least algebraically closed field of definition containing it, and the same parameter count.

**Equivalence of pairs.** On arbitrary coordinate spaces the relation allowing one common change of basis and an invertible output map is reflexive, symmetric and transitive. Both regularity and output independence are invariants of this relation, including dimension zero.

**A regular chart without independence.** Every nonsingular pair can be put in a chart with invertible first member, even if it does not define a class with final Hilbert entry two. In this chart, dependence is equivalent to the ratio being a scalar operator.

**Dependent regular pairs.** At each size $r\ge0$ any two dependent nonsingular pairs are equivalent. A translation of the ratio by $b-a$ identifies the scalar operators $aI$ and $bI$. After the singular list is fixed these residuals thus contribute at most one class.

**No moduli in the dependent case.** If $x$ has a dependent regular residual, every automorphism of $\mathbb C$ fixes $x$. Its field of moduli over $K$ is $K$, its least algebraically closed field of definition is the algebraic closure of $K$ in $\mathbb C$, and its parameter count is zero.

**The independent residual as an algebra.** For a presentation $(L,H)$ of $x$, the residual defines an algebra of Hilbert function $(1,r,2)$ exactly when its two outputs are independent. The class of this algebra is regular and independent of the presentation (in the same residual dimension).

**Adjoining a list of singular blocks.** Given a fixed list $L$ and $n=r+\sum_{i\in L}(2i+1)$, each regular class of size $r$ has exactly one extension of size $n$ by $L$. Two such extensions agree exactly when their lists are permutations and the original classes agree. The moduli field and the parameter count are preserved.

**Family transfer.** Adjoining $L$ gives a bijection from any set of regular classes of size $r$ to its extension in the prescribed size. In particular it preserves the entire spectrum of parameter counts, for an arbitrary base subfield and without a constructibility hypothesis.

**Regular and residual bounds.** A regular pair of size $r$ has parameter count at most $(r-3)_+$. For any presentation of a class of size $n$ with singular list $L$, this gives the sharper bound $(n-\sum_{i\in L}(2i+1)-3)_+$, with no independence assumption on the residual.

**Realizing the residual bound.** For $r\ge2$, regular classes of size $r$ realize each available parameter count up to $(r-3)_+$. Each such value can be realized after adjoining any prescribed list of blocks, with the residual determinant having $r$ distinct roots.

**Singular pencils.** For $n\ge3$ the singular locus in $(1,n,2)$ is constructible, has code dimension $n-4$ truncated below at zero, and realizes every available parameter count up to that value. Equality already occurs with one zero index and a simple residual of size $n-1$.

**The nonmaximal locus.** For all $n\ge2$ the full complement of the maximal classes is constructible and has dimension $(n-4)_+$. Its spectrum over any subfield consists of the available counts through this bound. This includes all singular classes.

**Cost of the singular indices.** Write $c$ for the number of singular blocks and $z$ for the number of zero indices. The cost is $c+2\sum i\ge3c-2z$, with equality precisely when the indices are all zero or one. In particular the only list of cost one is $[0]$.

**Equality in the residual estimate.** A class with positive parameter count attaining the bound $r-3$ has an independent residual with $r$ distinct roots. A positive count $n-4$ on the singular locus forces exactly one zero block and no other singular block.

**All pencils.** For $n\ge2$ the dimension and largest possible parameter count (over a countable base) on all classes of Hilbert function $(1,n,2)$ are $(n-3)_+$. Every available smaller value also occurs. For a positive maximum every maximizer has a simple determinant.

**Failure of simple spectrum.** The complement of the simple determinant stratum in the full space has dimension $(n-4)_+$ for $n\ge2$. The available counts through this value are all attained with precisely $n-1$ distinct roots of a regular determinant.

**Positive extremal classes outside the simple stratum.** If a nonsimple class attains $n-4>0$, it is either regular with exactly $n-1$ distinct determinant roots or has one zero block and a residual with $n-1$ distinct roots. The same alternatives apply to every nonmaximal class attaining this bound.

**Adjoining a fixed symmetric pair in coordinates.** Fix $V_n\simeq U\oplus V_r$ and a symmetric pair $F$ on $U$. The operation $H\mapsto F\perp H$ on symmetric pairs is induced by an affine map of the ambient multiplication law spaces. It respects ordered congruence, whether or not the pairs have independent outputs.

**Simultaneous realization.** With $n=r+\sum_{i\in L}(2i+1)$ there is a single polynomial map of law spaces adjoining all the indicated singular blocks to every regular residual of size $r$. No choice of bases varies with the residual.

**Polynomial representatives for a relation.** The pairs of classes represented by a polynomial family of pairs of multiplication tables on a constructible domain form a constructible relation. It suffices to have at least one pair of representatives for each related pair.

**Restricted quadratic tables.** Coefficients of all quadratic presentations of a constructible set of classes form a constructible subset of affine coefficient space. Every coefficient vector defines a projection, so the test works directly with the multiplication laws of the companion library.

**The extension graph.** On algebra isomorphism classes the graph of adjoining a fixed singular list to an independent regular residual is constructible. Hence extension sends every constructible family to a constructible family and the inverse relation preserves constructibility too.

**Dimension preservation.** For any constructible family of regular classes, extension by a prescribed singular list preserves the dimension of its code image. This also holds for the empty family. The same countable field of invariance works for both families.

**Fixed Kronecker and Segre data.** Fix the singular indices, and the regular block partitions up to injective relabeling of the support. For an independent residual with $s$ roots the resulting stratum is constructible of dimension $(s-3)_+$. It consists of one class for $s\le3$ and continuum many otherwise, and it realizes the entire available spectrum through its dimension.

**One dependent residual for every admissible list.** In each dimension $r\ge0$, the pair $(I_r,0)$ is regular and dependent. For prescribed singular indices and compatible total size, a dependent residual contributes one class if there is a positive singular index, and none otherwise.

**All classes with prescribed indices.** The locus with a fixed list and residual size is the disjoint union of the extended regular classes and the possible single class with dependent residual. Both parts and their union are constructible.

**Admissible index lists.** Fix a total size $n$ and a residual size $r$. A singular list occurs if and only if the sizes add up and either $r\ge2$ or some index is positive. Each admissible locus has full spectrum through $(r-3)_+$ and this is its dimension.

**Cardinality for a prescribed list.** At compatible sizes, the whole locus for $L$ is finite precisely for $r\le3$. In this range its class count is the number of regular classes of size $r$ plus one if some index in $L$ is positive. For $r\ge4$ it has continuum cardinality.

**The first singular lists.** No genuine pencil in at most two variables is singular. For three variables every singular class is either a zero extension of a regular class in two variables or the single positive block $K_1$. These two possibilities are disjoint.

**Small regular counts.** In residual sizes $0,1,2,3$ the numbers of independent regular classes are respectively $0,0,2,5$. The last value follows by subtracting the three singular classes from the eight classes for $(1,3,2)$.

### Normal rank, active dimension and limits

The two stable diagrams below describe lower sets defined by an upper bound on normal rank. Their arrows are covers in the full algebra order.

**Linear tests under specialization.** If a linear system depends linearly on the structure constants of a law, an upper bound on its rank throughout a set holds on the Zariski closure of the set. This applies to any finite-dimensional target, and to the symmetric pair read by compression from a law.

**Rank under arbitrary rectangular restriction.** For a system of any number of quadrics, an upper bound on the rank of every linear combination persists under rectangular restriction and its closure, even when the numbers of inputs and outputs change.

**Normal rank on the quotient.** The largest member rank is a well-defined function on the algebra classes of $(1,n,q)$ for any $q$. It is monotone for specialization, never exceeds the active dimension, and is unchanged by adding inactive generators.

**Rank from the list.** If $L$ presents a pencil in size $n$, its normal rank is $n-|L|$. The number is attained at a nonzero combination on every representative. The singular locus is exactly the locus of normal rank strictly below $n$.

**Active dimension from the first test.** The first relation space of a pair is its common radical. Thus in a presentation with list $L$ the number of inactive variables is exactly the multiplicity of zero in $L$.

**A sharp bound on the number of active variables.** If a pencil has normal rank $b$, active dimension $m$ and regular residual dimension $r$, then $2m+r\le3b$, with equality precisely for indices at most one. In particular $m\le\lfloor3b/2\rfloor$. The normal rank of an independent pencil is at least two.

**Stabilization of rank ideals.** Let $I_{n,b}$ consist of classes whose pencil has normal rank at most $b$. This is a lower set. For any $m\ge n>0$ with $n\ge\lfloor3b/2\rfloor$, adjoining inactive variables gives an order isomorphism $I_{n,b}\simeq I_{m,b}$. It preserves and reflects covers in the ambient class orders.

**The nine-class diagram in all sizes.** For every $n\ge4$ the lower ideal of pencils of normal rank at most three has exactly nine classes and ten covers. The diagram is the size-four singular diagram, with every vertex extended by $n-4$ inactive variables. Its arrows are covers in the full class order.

**Rank of a bilinear form.** A bilinear form has rank at least $k$ exactly when some choice of $k$ left and $k$ right vectors gives an invertible pairing matrix. The vectors can be chosen to give the identity matrix. This includes $k=0$.

**Reading normal rank from minors.** For any $(1,n,q)$ class the normal rank is at most $b$ if and only if the entire system of $(b+1)$-minors vanishes. Equivalently this system has width zero. One may test this on any quadratic presentation.

**Rank labels on the nine vertices.** In the order $D,O_1,O_2,O_3,O_4,O_5,O_7,O_6,O_8$, the first six classes have normal rank three and the last three have normal rank two. The labels are read directly from the integral table of cubic minor widths.

**Rank two in three variables.** The singular ternary pencils are exactly $O_7=(xy,xz)$, $O_6=(x^2,y^2)$ and $O_8=(x^2,xy)$. The only strict comparisons are the two covers from $O_7$ and $O_6$ to $O_8$.

**Rank two in any size.** For every $n\ge3$ the rank-at-most-two ideal has three vertices and two covers in the full order, with the same labels after adjoining inactive variables. There are no independent pencils of rank less than two.

**Closure in quadratic coordinates.** For any set $S$ of classes of type $(1,n,q)$ and any quadratic representative $A$ of $x$, the condition $x\in\overline S$ is equivalent to $\operatorname{law}(A)$ lying in the affine closure of the quadratic representatives of $S$. One may discard all other changes of basis, even for infinite $S$.

**Simultaneous rank conditions.** A condition on quadratic classes defined in every representative by simultaneous upper rank bounds on linear maps of its tensor is Zariski closed. The testing family may be infinite. This applies to the ranks of all scalar members and to the rank of contraction in one argument.

**Limits of rectangular restrictions.** Let $S,T$ be families of quadratic classes, possibly with different dimensions. If every class in $S$ is a rectangular restriction in the closure sense of some member of $T$, every restriction of a point of $\overline S$ of the size of $T$ lies in $\overline T$. No uniform choice of the source or of the restricting maps is required.

**Adding inactive variables is a closed embedding.** For all $0<n\le m$ and $q>0$, adjoining $m-n$ zero variables commutes with closure of every subset of the quotient of type $(1,n,q)$. It is a closed topological embedding with image exactly the locus with at most $n$ active variables. This strengthens the comparison of orders and individual covers.

### Counting at fixed ranks

Lean truncates subtraction of natural numbers at zero.

**Rank strata.** For type $(1,n,q)$ the locus of prescribed normal rank and active dimension is locally closed in the quotient. In the pencil case write $R_n(b,m)$ for the locus with normal rank $b$ and active dimension $m$. It is constructible, including when empty.

**The largest residual size.** At ranks $(b,m)$ a presentation has $n-m$ zero indices and $m-b$ positive indices. The list $0^{n-m}1^{m-b}$ minimizes their total block size. If $2\le b\le m\le n$ and $2m\le 3b$, it gives residual size $3b-2m$, and its whole locus lies in $R_n(b,m)$.

**Exact existence and parameter spectrum.** The stratum $R_n(b,m)$ is nonempty exactly for $2\le b\le m\le n$ and $2m\le3b$. Its dimension is $(3b-2m-3)_+$, and over any subfield it realizes precisely the available parameter counts up to this number.

**Finiteness of a joint rank stratum.** A constructible family whose parameter counts over every countable subfield are exactly $0,\ldots,d$ is finite if and only if $d=0$. Over an arbitrary subfield a positive count may be unavailable even for an infinite family. Hence an admissible $R_n(b,m)$ is finite exactly when $3b-2m\le3$, and has continuum cardinality otherwise.

**Sharp stabilization.** For $b\ge2$ and $0<n<m$, adjoining $m-n$ inactive variables carries the rank-at-most-$b$ ideal onto the entire corresponding ideal in size $m$ exactly when $n\ge\lfloor3b/2\rfloor$. Below the threshold one can already find a missed class with $n+1$ active variables. At and above it the order isomorphism is a homeomorphism.

**Ordering the indices.** Reordering the singular indices does not change the presented class, even with the residual representative fixed. If $\sum_{k\in L,\,k>0}(k-1)\le1$, the multiset consists only of zeros and ones, with at most one extra two.

**Two possible lists in the finite range.** Put $t=3b-2m$ and $a=m-b$. If $t\le3$, a pencil in $R_n(b,m)$ has list $0^{n-m}1^a$ and residual size $t$, or, only if $a>0$ and $t\ge2$, list $0^{n-m}1^{a-1}2$ and residual size $t-2$. Both descriptions are up to permutation.

**Class count for joint ranks.** For an admissible finite stratum let $t=3b-2m$. If $m=b$, the count is $2$ at $t=2$ and $5$ at $t=3$. If $m>b$, the counts at $t=0,1,2,3$ are respectively $1,1,4,7$. The second list, when available, always contributes exactly one additional class.

**Strata of maximum dimension.** In $R_n(b,m)$, a class with $p_k(x)=3b-2m-3>0$ has precisely the minimal list of indices and a regular residual of size $3b-2m$ with simple spectrum. Enlarging a positive index by one costs two residual variables.

**All pencils of a given normal rank.** The locus of exact rank $b$ is nonempty precisely for $2\le b\le n$. Every family between the rank stratum $R_n(b,b)$ and the closed ideal of rank at most $b$ has the full available spectrum through $b-3$ (truncated at zero). In particular the exact rank locus has dimension $(b-3)_+$.

**Closed rank ideals.** Put $c=\min(n,b)$. The rank-at-most-$b$ ideal is empty for $c<2$. Otherwise it has dimension $(c-3)_+$ and realizes every available parameter count up to that value. It is finite exactly for $c\le3$ and has continuum many classes for $c\ge4$.

**Counts at exact normal rank.** When $2\le b\le n$, the rank-$b$ stratum is finite precisely for $b\le3$. For $b=2$ it has two classes if $n=2$ and three otherwise. For $b=3$ it has five if $n=3$ and six otherwise. The extra class in each case has one more active variable.

**Upper semicontinuity of nullity.** Suppose an invariant of quadratic classes, in every quadratic representative, is the nullity of a linear map depending linearly on the tensor. Then the lower bounds on this invariant are Zariski closed, including bounds larger than the dimension of the source.

**Relation matrix.** The ordered relations on $j$ nodes are the kernel of a single linear map with $jn$ columns and $(j+1)n$ rows. Its coefficients depend linearly on the quadratic system, including for $j=0$.

**Index obstruction to degeneration.** For every $j$, the function $a_j(x)=\sum_{k\in L}(j-k)_+$ on pencil classes has closed superlevel sets. In particular a specialization from list $L$ to list $M$ forces $a_j(L)\le a_j(M)$ for every $j$, with no restriction on the residual pairs.

**Ambient covers of locally closed families.** For every Hilbert function, every locally closed subset of the class space is order-convex. Its Hasse arrows are exactly the ambient Hasse arrows with both ends in it. In particular one may compute covers within a fixed joint rank stratum.

**Fixed singular indices form a locally closed family.** Equality of the first $\lfloor(n+1)/2\rfloor$ relation dimensions cuts out the multiset of indices. Thus each prescribed list defines a locally closed locus and every arrow inside it is an ambient arrow. Empty loci are allowed.

**A finite test and a parity constraint.** For rank-compatible specializations the row-defect inequalities need only be tested through $\lfloor(n+1)/2\rfloor$. At constant normal rank the sum of the singular indices cannot increase. The residual dimension can only increase by an even integer, twice the drop in that sum.

**Residual dimension on the rank stratum.** At fixed normal rank $b$, let $c=n-b$ and $p=\lfloor(n+1)/2\rfloor$. The residual size is $r=b+2a_p-2pc$. Its superlevel sets are relatively closed. Fixing both $b$ and $r$ defines a locally closed subset, with the induced ambient arrows.

### Counts by residual size

The [rank commands](../../lean/README.md#pencil-counts-by-rank-and-residual-size) use restricted partitions to compute exact counts and dimensions.

**Partitions of the index sum.** Unordered lists of $c$ nonnegative indices with sum $d$ are in bijection with partitions of $d$ into at most $c$ positive parts. The inverse pads with zeros. The implementation reuses the enumerator for binary-form weights.

**Feasible rank and residual size.** The possible data $(n,b,r,d)$ satisfy $2\le b\le n$, $b=r+2d$, and either $d=0$ or $b<n$. Here $d$ is the sum of the indices. Conversely every partition of $d$ of length at most $n-b$ yields a nonempty family with precisely these data.

**Decomposition by padded partitions.** At fixed $(n,b,r)$ the class space is a disjoint union indexed by the bounded-length partitions of $(b-r)/2$. On the piece indexed by $P$ the active dimension equals $b+\ell(P)$. Thus fixing the active dimension selects the partitions of one given length.

**Uniform contributions.** A finite disjoint union of finite loci of equal cardinality $w$ has cardinality $w$ times the size of the index set. In particular at fixed compatible $(n,b,r,d)$ with $r\le3$ every allowed index partition contributes $u(r)+[d>0]$ classes, where $u(0),u(1),u(2),u(3)=0,0,2,5$.

**Closed formula for fixed normal rank and residual size.** For compatible data the spectrum consists of all available counts through $(r-3)_+$, which is the dimension. If $r\le3$ there are $p_{\le n-b}(d)(u(r)+[d>0])$ classes, where $p_{\le c}(d)$ counts partitions into at most $c$ parts. If $r\ge4$ there are continuum many.

**The further refinement by active dimension.** If $m$ is fixed as well as $b$ and $r$, restrict to partitions of $d$ of length $a$ with $b+a=m$. The locus is locally closed. If nonempty, its dimension and infinite alternative are unchanged. In the finite range the same formula uses the number of these partitions.

**Removing a column.** Partitions of $d$ with exactly $c$ positive parts correspond to partitions of $d-c$ with at most $c$ parts when $c\le d$. Pad the shorter partition with zeros and increase every entry by one. This includes the empty partition.

**A recurrence for bounded lengths.** Write $P(c,d)$ for the number of partitions of $d$ into at most $c$ parts. Then $P(0,d)=[d=0]$ and $P(c+1,d)=P(c,d)+[d\ge c+1]P(c+1,d-c-1)$.

**Table evaluation.** The array update used for regular-pencil counts works for any two adjacent rows with the same additive recurrence. Starting at length zero and processing lengths in increasing order computes $P(c,d)$ from at most $\min(c,d)$ noninitial rows of length $d+1$.

**Counting the selected partitions.** Assume $b\le n$. For $b\le m\le n$ the number of partitions retained by the active dimension filter is the exact-length count with length $m-b$. Outside this interval it is zero. These statements include $m=b$ and empty positive-part lists.

**Meaning of an answer.** A query reports one of three alternatives. The empty case means no class exists. A finite answer gives the exact positive number of classes, of dimension zero. An infinite answer records the dimension, asserts continuum cardinality and specifies the full spectrum over every subfield.

**Rank queries on algebra classes.** Given $n,b$ and optionally $m$, the executable test returns the exact report for the rank-$b$ locus, imposing active dimension $m$ if supplied. No decomposition or orbit representatives are input.

**Arithmetic test for existence.** At compatible $(n,b,r,d)$, the further condition $m$ on the active dimension can be imposed precisely when $b\le m\le n$, $m-b\le d$, and $m=b$ forces $d=0$. Consequently every infinite case can be detected before computing partition numbers.

**Residual queries on algebra classes.** For given $n,b,r$ and optionally $m$, the executable test handles impossible index sums, the length bound, and missing output directions. In the infinite range it reports dimension as well as cardinality.

**Interpreting rank requests.** The rank command reads $[n,b]$ or $[n,b,m]$, and the residual command reads $[n,b,r]$ or $[n,b,r,m]$. The parser round-trips these data. Each accepted request specifies its locus of algebra classes and the corresponding proven report.

### Cancellation at fixed singular indices

**Continuity of adjoining singular blocks.** Fix an unordered list \(L\) of minimal indices. If a regular class \(u\) lies in the closure of a family \(S\) of regular classes of the same size, then the extension of \(u\) by \(L\) lies in the closure of the extensions of \(S\). The coordinate family is polynomial and the statement allows arbitrary subsets. More generally, a dependent regular residual in the closure of the coordinate laws of \(S\) also gives a limit whenever the extended pair has independent outputs.

**Moving a kernel subject to a dimension bound.** For a polynomial family \(F_z:U\to V\) with finite-dimensional source and any base point \(c\), there is a polynomial choice \(Q_z(u)\) fixing every \(u\in\ker F_c\) at \(c\). At each \(z\) all its values belong to every subspace \(W\subseteq\ker F_z\) with \(\dim W\ge\dim\ker F_c\). Project onto the image at \(c\), clear denominators in a right inverse and multiply by the pivot determinant once more to force vanishing off the chart.

**Simultaneous linear constraints.** Even for an infinite set of polynomially varying scalar equations, it suffices to retain finitely many realizing the smallest kernel at the base point. The preceding lift then lands in any specified common solution space of at least that dimension.

**Dimension of the recovered subspace.** In a decomposition of size \(n\) with indices \(L\), take all row relations at depths \(j\le p\), with \(2p\ge n\). The simultaneous orthogonal complement \(W_p\) of their entries has codimension \(\sum_{k\in L}k\). Each \(K_k\) contributes its isotropic side of dimension \(k+1\), and the entire regular part remains.

**Transport of row relations.** For each length \(j\), the linear system of row relations has kernel dimension \(\sum_{k\in L}(j-k)_+\). At a chosen base pencil with indices \(L\), there are polynomial families realizing every relation there and satisfying the row equations at every pencil with those same indices.

**Moving inputs.** Restricting both generator slots of a quadratic law along a polynomial family of linear maps is polynomial in the law. The same holds for testing one moving vector against a fixed input, in any number of outputs.

**Motion of the common orthogonal complement.** Fix a decomposition of \(A\) with indices \(L\) and \(2p\ge n\). There are polynomial choices \(Q_z(v)\) which fix every vector of \(W_p(A)\) at the law of \(A\) and take all values in \(W_p(Z)\) at the law of every pencil \(Z\) with the same indices. No choice of a distinguished nonsingular pencil member is needed.

**Moving a residual section.** A linear section of the recovered residual space at a base pencil extends to polynomial linear maps into the moving complements on the same index locus. Move its basis vectors separately and extend by linearity. Injectivity away from the base is unnecessary.

**Polynomial recovery at a chosen pencil.** For any decomposition \(A=K_L\perp H\) of size \(n\), there is a polynomial map on laws with value \(\operatorname{law}(H)\) at \(\operatorname{law}(A)\). At every other decomposition \(Z=K_L\perp R\) of the same size it gives the law of a linear pullback of \(R\), possibly by a singular input map. This works also for dependent residual pairs.

**Independence of the representative.** For every quadratic representative of a class presented by \((L,H)\), one may take exactly \(L\), in its chosen order, in a decomposition of that representative. Its residual is equivalent to \(H\), and belongs to the same regular algebra orbit if \(H\) has independent outputs.

**Topological cancellation.** For \(x\) extending a regular class \(u\) by a fixed list \(L\), and any family \(S\) in size \(r\),
\[
 x\in\overline{\operatorname{Ext}_L(S)}\quad\Longleftrightarrow\quad u\in\overline S.
\]
Only regular members of \(S\) are extended. Since regularity is open, removing the singular members of \(S\) leaves the closure unchanged at \(u\). The reverse implication from the extension to the residual uses polynomial recovery and closedness under singular pullbacks.

**Topology of every extended family.** The canonical bijection from an arbitrary family of regular classes to its extensions by \(L\) is a homeomorphism for the quotient subspace topologies.

**Order cancellation.** If \(x,y\) extend \(u,v\) respectively by the same \(L\), then \(y\le x\) exactly when \(v\le u\). This gives an order isomorphism on every regular subfamily and identifies its relative Hasse diagram with that of its extensions.

**Projection onto a nonsingular member.** Every regular pair, in any size including zero, can be sent by a linear change of outputs of rank one to a dependent regular pair. Take a functional \(\ell\) selecting a nonsingular member and use \(w\mapsto\ell(w)(1,0)\).

**The dependent residual is a bottom element.** If \(L\) contains a positive index, the unique class of a dependent regular residual lies below every class with indices \(L\) and the same residual size. It is strictly below every extension of a regular algebra class. This applies to an arbitrary residual size, including the empty residual.

**The independent part is locally closed.** Within the fixed-index locus delete the closure of the dependent class, when it exists. Its only point inside this locus is the dependent class itself by antisymmetry. The independent extensions therefore form an open subspace of the index locus and a locally closed subspace of the whole quotient.

**Ambient Hasse edges.** Two extensions of regular algebra classes by a common list of indices are joined by an ambient Hasse arrow exactly when their residual algebra classes are joined by an ambient Hasse arrow in the smaller size. Both comparisons are in the full algebra posets. This follows from the order isomorphism and the local closedness of both loci.

**Largest geometric multiplicity.** For a ranked record the number of rows equals the maximum first kernel dimension over all labels. In particular, rowwise merging along any map on labels preserves the largest geometric multiplicity and preserves admissibility. This assertion does not require the map to be a projective limit.

**Greatest one-root specialization.** For every regular algebra class \(x\) there is a unique greatest one-root class below it. If the Jordan blocks at all roots are aligned in decreasing order, the partition of that greatest specialization consists of the row sums. Every one-root comparison with \(x\) factors through this class.

**Least regular class in every size.** For \(n\ge2\) the least element of the regular locus has a single root and partition \((2,1^{n-2})\). Every one-root specialization lies above it by the dominance order on noncolumn partitions.

**Unique arrow to the dependent class.** For residual size \(r\ge2\), the dependent class, when present, is covered by precisely one class with the same minimal indices. Its residual is the least regular class. This is a cover in the ambient order. For \(r\le1\), a nonempty index locus consists only of its dependent class.

**The complete fixed-index order.** If \(n=r+\sum_{k\in L}(2k+1)\) and \(L\) contains a positive index, the index locus is order isomorphic to the regular class poset in size \(r\) with one formal bottom adjoined. With zero indices only it is order isomorphic to the regular class poset itself. These identifications also handle empty and singleton loci.

**Regular diagrams in sizes two and three.** The regular pair order in size two is a two-element chain. In size three it is the five vertices \(O_1,\ldots,O_5\) of the ternary diagram, with \(1\to2,\ 2\to3,4,\ 3,4\to5\). These are diagrams of actual regular algebra classes.

**Counts of fixed-index arrows.** The regular diagrams in sizes \(r=0,1,2,3\) have \(0,0,1,5\) edges respectively. Adjoining a bottom adds one edge exactly when \(r\ge2\). Only covers with both ends in the index locus are counted. All are ambient covers.

**Adjoining a new bottom.** For a finite partial order with a least element, adjoining a new bottom preserves every old cover and gives exactly one new cover. For the empty order the new order is a singleton with zero edges.

**Ambient edge formula for each finite index locus.** Assume the size equation and \(r\le3\). Write \(e_0=e_1=0,\ e_2=1,\ e_3=5\). The number of ambient arrows with both ends in this index locus is \(e_r+[\,r\ge2\text{ and }L\text{ has a positive element}\,]\).

### Balanced singular indices

**Two tests for balanced indices.** Write \(e_L(j)=\sum_{i\in L}(j-i)_+\). Then \(e_L(j)=0\) iff all entries are at least \(j\). Also \(j|L|\le e_L(j)+\sum L\), with equality iff all entries are at most \(j\). Thus the tests at \(k,k+1\) detect whether all entries are in \(\{k,k+1\}\).

**Rigidity of the two minimal defects.** Suppose \(L\) has entries in \(\{k,k+1\}\) and residual size \(r\le1\). For another decomposition in the same dimension with at least as many indices, upper bounds by \(e_L(k)\) and \(e_L(k+1)\) at these two lengths force the same multiset and the same residual size. This includes the one-dimensional residual case.

**Row equations on an orthogonal subspace.** Given \(a:V\to U\), a subspace \(I\subset U\), and a pair \(F\) with \(F(aV,I)=0\), all the \(j+1\) equations of a length-\(j\) row relation on \(aV\) take values in the annihilator of \(I\). This remains true at length zero.

**Lower bound from a radical.** Suppose \(I\) has codimension \(d\) and its orthogonal space contains a subspace of dimension \(c+d\). Then the space of length-\(j\) relations supported on this subspace has dimension at least \((jc-d)_+\), since at most \((j+1)d\) scalar conditions are imposed on \(j(c+d)\) coefficients.

**Equality and the position of all row entries.** For a balanced list \(L\) one has \(e_L(j)=(j|L|-\sum L)_+\). With \(c=|L|\) and \(d=\sum L\), any upper bound by \(e_L(j)\) in the preceding setting forces equality, and every entry of every length-\(j\) relation then lies in the chosen orthogonal subspace.

**Radical on the recovered subspace.** For any decomposition \(A=K_L\perp H\) let \(I\) be the common orthogonal complement of the bounded row relations. There is a subspace \(J\subset I\) of dimension at least \(|L|+\sum L\) with \(A(J,I)=0\). It is the kernel on \(I\) of the projection recovering \(H\).

**Rigidity in an affine space of pencils.** Let \(A\) have balanced indices \(L\), and let \(I\) be its recovered space. If \(Z|_{I\times I}=A|_{I\times I}\) and the bounded defects of \(Z\) are at most those of \(A\), then \(Z\) has the same indices and the identical recovered subspace \(I\).

**Congruence of the general member.** Under the preceding hypotheses the recovered restrictions coincide, so uniqueness of the regular residual implies input congruence of the full pencils. This uses no output change and places no bound on the size of the regular residual.

**Generic nullity on a polynomial curve.** On a polynomial curve of multiplication laws the kernel dimension of a fixed linear test is at most its value at any chosen point for all but finitely many parameters. This follows by separating that point from the closed higher-nullity condition.

**Simultaneous generic defect bounds.** For any polynomial curve of pencils, all bounded row defects are simultaneously at most their values at a prescribed member for cofinitely many parameters. The bound on the lengths may be chosen arbitrarily.

**Affine spaces in ordered orbit closures.** Suppose that \(A\) has balanced indices and \(I\) is the orthogonal complement of all entries of its bounded row relations. Every pencil \(Z\) agreeing with \(A\) on \(I\times I\) lies in the closure of its input-congruence orbit. More precisely, on the line \(A+t(Z-A)\) all but finitely many pairs are input-congruent to \(A\). The entire statement holds with dependent or independent outputs.

**Transport of the restriction.** In the affine degeneration criterion it is enough to embed the recovered subspace into the target by an arbitrary linear injection preserving both restricted forms. A linear extension to an ambient invertible input change reduces this to the affine case.

**Lifting a limit through one restriction.** Let \(b:\mathbb C^m\hookrightarrow\mathbb C^n\) be injective. If every completion of every input-congruent copy of \(D\) on \(b\) belongs to the ordered closure of \(A\), the same is true of every completion of an ordered limit of \(D\). Fix a retraction of \(b\) and vary just the restricted pair by an affine map of law spaces.

**Balanced source criterion.** Let \(A=K_L\perp H\) have balanced indices and regular residual \(H\) (possibly empty), and write \(d=\sum L\). If a restriction of \(Z\) to a codimension-\(d\) subspace is in the closure of the linear pullbacks of \(H\), then \(Z\) is an ordered degeneration of \(A\). The residual may have any size and the input map of a pullback need not be injective.

**Adding a constant summand to an ordered limit.** If \(Z\) is an ordered degeneration of \(A\), then \(F\perp Z\) is an ordered degeneration of \(F\perp A\) for any fixed symmetric pair \(F\). The family of laws is affine in the second summand and an input change extends by the identity.

**A common list of blocks.** Any uniform ordered degeneration from \(K_L\perp H\) to \(K_M\perp R\) lifts after adjoining an arbitrary common list \(P\) of singular blocks. The decompositions may use unrelated bases.

**Codimension of a linear inverse image.** The inverse image of a subspace has codimension at most that of the subspace, with equality for a surjective map. This applies both to arbitrary compressions and to the surjective projection recovering a regular residual.

**Lifting a subspace of the target residual.** Suppose \(Z=K_M\perp R\) with \(R\) of size \(s\). A restriction of \(R\) to an \(m\)-plane induces a restriction of \(Z\) of codimension \(\sum M+s-m\) which is a pullback of that restricted pair. Take the inverse image of the plane under the recovered projection.

**A degeneration test on the residuals alone.** Let \(A=K_L\perp H\), \(Z=K_M\perp R\) with \(L\) balanced and \(H,R\) regular. If \(\sum L-\sum M=d\ge0\) and \(R\) has a codimension-\(d\) restriction in the closure of the pullbacks of \(H\), then \(Z\) is an ordered degeneration of \(A\). The same implication holds for algebra classes after adjoining any common list on both sides.

**Balancing a sublist.** With a common residual, the balanced list dominates every other list of the same sum and length, even after adjoining arbitrary common blocks. More generally an ordered limit between the residuals can be made at the same time. In particular, replace \((i,j)\) by \((\lfloor(i+j)/2\rfloor,\lceil(i+j)/2\rceil)\) to move upwards.

**An isotropic direction.** A symmetric complex bilinear form on a finite-dimensional space of dimension at least two has a nonzero isotropic vector. Choose a nonzero vector and a nonzero vector in its orthogonal hyperplane. If needed, solve one square-root equation on their span.

**Isotropic eigenvectors for a self-adjoint operator.** If \(\dim\ker (T-t)^j\ge2\) and \(T\) is self-adjoint for a symmetric complex form, the eigenspace at \(t\) contains a nonzero isotropic vector. Indeed every eigenvector in the image of \(T-t\) is isotropic. If there is no such nonzero vector, all higher kernels equal the first kernel.

**A multiple root of the regular residual.** For a regular pair \(R=(B,C)\) with \(B\) invertible, fewer distinct determinant roots than the size of \(R\) give \(t\in\mathbb C\) and \(v\ne0\) with \(C(v,-)=tB(v,-)\) and \(B(v,v)=0\). The proof works for simultaneous Jordan blocks and for repeated blocks of size one.

**Removing the radical of the hyperplane.** For a nonsingular symmetric form \(B\) and an isotropic vector \(v\ne0\), put \(Y=v^\perp\). Choose \(u\) with \(B(v,u)=1\). Then \(Y\cap u^\perp\) is a complement to \(\mathbb C v\) in \(Y\), and \(B\) is nonsingular on it.

**Factoring a restricted pair through a complement.** If a line \(\mathbb C w\) lies in the common radical on \(Y\) and \(g(w)=1\), projection \(y\mapsto y-g(y)w\) expresses the pair on \(Y\) as a pullback of its restriction to \(\ker g\). This factorization preserves the output basis.

**Ordered reduction at an isotropic eigenline.** If a pencil \(R\) on \(s=r+2\) variables is regular at the first member and \(v\) is an isotropic eigenvector, the restriction to \(v^\perp\) is a pullback of a pair on \(r\) variables regular at the same member. In particular one can take this restriction inside the ordered cut relation.

**Realizing a residual in prescribed coordinates.** For any extension of an independent algebra class, every quadratic representative of the residual class can be used in a presentation of the extension. If the residual has size at most one, its index locus contains at most one class.

**Trading a repeated root for an increase of one index.** Let \(y\) have singular list \(P\cup\{k\}\) and a regular residual of size \(r+2\) with a repeated determinant root. Then there exists \(x>y\) with list \(P\cup\{k+1\}\) and regular residual of size \(r\). This is a strict specialization, with no assertion yet that it is a cover.

**The repeated-root relation on classes.** If the independent residual class \(u\) is outside the simple stratum in size \(r+2\), every extension by \(P\cup\{k\}\) is strictly below some class with indices \(P\cup\{k+1\}\) and residual size \(r\). When \(r=0,1\) that upper class is unique in its index locus.

**A dimension bound for an orthogonal pair.** Let \(I,J\) be subspaces of a finite-dimensional vector space and let \(B(I,J)=0\). If the map \(x\mapsto B(x,-)\) is injective on \(I\), then \(\dim I+\dim J\le\dim V\). For a symmetric form this holds with \(J\) enlarged by the radical of \(B\).

**Locating a kernel vector.** Suppose \(J\subseteq I\), \(\dim I+\dim J\ge\dim V\), and a symmetric bilinear form \(B\) vanishes on \(I\times J\). Then every nonzero radical meets \(I\) nontrivially. Otherwise \(B\) is injective on \(I\), and the dimension bound forces \(J+\ker B=J\).

**A support bound for regular pencils with an orthogonal flag.** Assume \(J\subseteq I\), \(\dim I+\dim J\ge m\), and the regular pencil on \(\mathbb C^m\) vanishes on \(I\times J\). Then its determinant has at most \(\dim I\) distinct roots. Each root has an eigenvector in \(I\), and those vectors are linearly independent.

**Restricting to the normal rank.** Suppose \(A=K_L\perp H\) has normal rank \(m=n-|L|\) and let \(d=\sum L\). Any pullback to \(m\) variables contains orthogonal subspaces \(J\subset I\) of dimensions at least \(d,m-d\) respectively. They are inverse images of the recovered space and its radical subspace.

**Distinct roots in a compression of normal-rank size.** Let \(m=n-|L|\) be the normal rank of a pencil with singular indices \(L\). Every regular compression to \(m\) variables has at most \(m-\sum L\) distinct projective determinant roots. This bound uses only the indices, even when the original residual has dependent outputs.

**No splitting of coincidences in a limit of tuples.** For a tuple \(v\) in the affine closure of a set \(S\) of ordered tuples there is some \(u\in S\) with \(u_i=u_j\Rightarrow v_i=v_j\) for every pair of indices. Use the product of the differences which are nonzero at \(v\). Hence the number of distinct values cannot exceed a common upper bound on \(S\), also for limits in elementary symmetric coordinates.

**Limits of normalized coordinates.** Let a law \(b\) lie in the closure of a family \(S\), with a polynomial \(D\) nonzero at \(b\). For a polynomial vector \(F\), the value \(F(b)/D(b)\) lies in the closure of the values \(F(z)/D(z)\) on \(z\in S\) with \(D(z)\ne0\). There is no orbit or surjectivity hypothesis.

**Closed support bounds for regular members of a family.** Suppose the determinant of every pair in a family that is regular at the first member has at most \(k\) distinct roots. This bound persists at every limit regular at that member. Pairs with identically zero determinant are allowed in the family.

**A closed lower set of the algebra order.** For \(m\ge2\), the condition that every regular pullback to \(m\) variables has at most \(k\) determinant roots is closed on the entire class space. One tests every representative and uses the polynomial restriction map on the coordinate laws. This works for families with rank jumps.

**An obstruction for all specializations.** For any specialization \(x\rightsquigarrow y\), let \(m\) be the normal rank of \(x\) and \(d\) its sum of singular indices. Every regular \(m\)-dimensional restriction of any representative of \(y\) has at most \(m-d\) distinct determinant roots. The result applies directly in the algebra quotient.

**A regular hyperplane of the singular block.** In the interpolation coordinates of \(K_k\), omit its spare coordinate. This yields a regular pencil on \(2k\) variables whose determinant vanishes at the \(k\) interpolation nodes. The construction includes the empty restriction of \(K_0\).

**Translating the block roots independently.** For every \(c\in\mathbb C\) there is a restriction of \(K_k\) of size \(2k\), nonsingular at the first member, with roots \(t_i+c\) for all its interpolation nodes \(t_i\). Indeed a translation in the output coordinates of a singular block is induced by changing its input basis.

**Adding disjoint sets of roots.** A translate of the \(k\) nodes can avoid any finite subset of \(\mathbb C\). The lower bound on determinant support given by a specified set is invariant under input congruence and respects orthogonal sum by union of the sets.

**One step in the construction of the compression.** Given a regular restriction displaying \(q\) specified roots, adjoining \(K_k\) allows a regular restriction with \(2k\) more variables displaying \(q+k\) specified roots, including all the original ones.

**All the blocks at once.** If \(K_L\perp H\) has normal rank \(m\) and the determinant of \(H\) has \(s\) distinct roots, there is a regular restriction to \(m\) variables with at least \(s+\sum L\) distinct roots. The construction works for arbitrary index multisets and includes an empty residual.

**A necessary loss of simple roots.** Suppose \(x\rightsquigarrow y\) has fixed normal rank, singular lists \(L,M\), and residual sizes \(r,s\). If the target residual has \(q\) distinct determinant roots then \(q+\sum L\le s+\sum M\). In particular, if the target residual has simple spectrum then \(s=r\) and the sums of the indices are equal.

**Exactly when a single index can grow upstairs.** Suppose \(y\) is an extension of an independent regular class \(u\) of size \(r+2\) by the list \(P\cup\{k\}\). Then \(y\) is strictly below a class with list \(P\cup\{k+1\}\) and residual size \(r\) if and only if \(u\) has a repeated determinant root. This holds in every size. For \(r\le1\) the comparison is against the unique class of the upper list.

**The rank of a factored restriction.** Suppose \(B|_I=q^*H\) for a map \(q:I\to\mathbb C^r\), and \(B\) is regular at a member \(\ell\). The dimension of \(\ker(H_\ell q)\) plus \(\dim I\) is at most the ambient dimension. The member \(B_\ell\) sends this kernel injectively into \(I^\circ\).

**Equality forces the whole residual.** Suppose \(m=r+2d\) and \(\operatorname{codim} I\le d\) in the preceding situation. Then \(q\) is surjective, \(H\) is regular at \(\ell\), \(\dim\ker q=d\), and \(I\) has codimension exactly \(d\). All inequalities in the rank bound are forced to be equalities.

**Eigenvectors at additional roots.** Write \(J=\ker q\subset I\) inside the ambient space. For every determinant root of \(B\) away from the support of \(H\) there is an eigenvector in \(J\). Indeed \(I\) and \(J\) are orthogonal for both forms, and their dimensions add up to \(m\). An eigenvector in \(I\) has zero image under \(q\) by surjectivity and regularity at that slope.

**Two-sided control of the support.** Let \(N,D\) record the regular restriction \(B\) and its residual \(H\) in one chart. Then \(\operatorname{supp}D\subseteq\operatorname{supp}N\) and at most \(d\) points of \(\operatorname{supp}N\) lie outside \(\operatorname{supp}D\). Apply the rank equality at each nonsingular member for the inclusion. Distinct eigenvalues give independent eigenvectors in the \(d\)-dimensional kernel for the bound.

**Pullback of the recovered space.** For any map \(f\) into the pencil \(A=K_L\perp H\), take \(I=f^{-1}W(A)\) and compose \(f|_I\) with the residual projection. The resulting map gives a factorisation of the restricted forms, and \(\operatorname{codim}I\le \sum L\). No injectivity is assumed.

**Root count under change of coordinates.** Equivalent regular residual pairs have the same number of distinct projective determinant roots. This includes dependent pairs and dimension zero. The pencil classification gives projectively matching records, and the induced bijection on their root sets preserves cardinalities.

**Sharp support bound on the entire orbit.** If \(x\) is represented by \(K_L\perp H\) and \(H\) has \(s\) distinct roots, every regular restriction of normal-rank size of every representative of \(x\) has at most \(\sum L+s\) distinct roots.

**The maximum is attained.** Fix \(m=n-|L|\) and a residual record \(D\). The least bound \(k\) for which \(x\) belongs to the closed support condition on \(m\)-variable restrictions is exactly \(\sum L+|\operatorname{supp}D|\). The same number is attained by an actual restriction of the displayed pencil.

**A regular chart for any presentation.** Every class with specified singular indices and residual size admits a presentation with the same indices and a residual recorded in a regular chart. This also works when the residual alone does not define an algebra class.

**An intrinsic maximum.** Define \(c(x)\) by taking the least upper bound on the number of distinct roots of regular restrictions of normal-rank size over the class \(x\). With singular list \(L\) and residual record \(D\), \(c(x)=\sum L+|\operatorname{supp}D|\), independently of the chosen representative or chart.

**Closed bounds including rank drops.** The pair consisting of normal rank and \(c(x)\), ordered lexicographically, has closed lower level sets. Below a bound \((m,k)\) one takes all ranks below \(m\), together with the rank-\(m\) classes satisfying the universal support bound. In particular \(c(y)\le c(x)\) for a specialization \(x\rightsquigarrow y\) at fixed normal rank.

**An obstruction for nonsimple residuals.** Let \(x\rightsquigarrow y\) have fixed normal rank, residual sizes \(r,s\), and \(a,b\) distinct residual roots, respectively. Put \(e=\sum L_x-\sum L_y\). Then \(s=r+2e\), \(b\le a+e\), and \(s-b\ge(r-a)+e\). Thus even if the target already has repeated roots, the source can still rule out the comparison.

## Named diagrams

The [diagram command](../../lean/README.md#hasse-diagrams-at-fixed-normal-rank) fixes the normal rank and optionally the active dimension. It returns a table exactly for finite strata, including the empty stratum.

**Recognizing the greatest regular class.** Whenever the order on the regular classes in size \(s\) has a greatest element, it is the unique simple-spectrum class. Indeed the simple locus is nonempty for \(s\ge2\), and each simple class is maximal in the whole order. A greatest regular class exists in sizes two and three.

**One index with arbitrary regular residual.** Suppose \(y\) has indices \(P\cup\{k\}\) and residual size \(s=r+2\). There is a strictly larger class with indices \(P\cup\{k+1\}\) precisely when the residual has fewer than \(s\) distinct roots. This formulation also includes dependent residuals. Furthermore no comparison in the reverse direction is possible.

**The extra dependent point also specializes.** If \(y\) has a dependent regular residual of size \(r+2\), then it is strictly below some class obtained by increasing one specified index. For \(r\le1\) this gives a comparison with the unique such upper class. The proof uses that a regular pair with two distinct roots must have independent outputs.

**Three kinds of vertex.** For a pair of lists \(P\cup\{k\},P\cup\{k+1\}\) with lower residual size \(s=r+2\) and \(r\le1\), label the old vertices by their regular classes, together with a scalar vertex when the list contains a positive index. Give the unique vertex of the second list a separate label. The proposed comparison table retains the regular order, puts the scalar vertex below all, and puts the raised vertex strictly above just the scalar vertex and the nonsimple regular vertices.

**Comparison of all labels.** Suppose \(s=r+2\) and \(r\le1\). In a presentation of the regular order with greatest element \(t\), the proposed table gives exactly the ambient specialization relation for two labelled classes. The raised vertex and the old greatest vertex are incomparable and have the same strict lower set within the union of the two lists.

**Realization of the finite labels.** Assume the size equation for the lower list and \(s=r+2\). Every class with either index list gets a label. A label is realized exactly when it is nonscalar or the lower list contains a positive index. When \(r\le1\), a label determines a unique class.

**From the comparison table to the algebra order.** Assume \(s=r+2\) and \(r\le1\). Let a finite partial order have a list exhausting exactly the realized labels and the indicated comparison table. Realization and uniqueness give an order isomorphism to the union of the two index loci. Each displayed vertex maps to the class specified by its label.

**The two lists at fixed ranks.** Assume \(2\le b\le m\le n\) and \(2m\le3b\). Put \(a=m-b>0\), \(t=3b-2m\in\{2,3\}\), and \(P=0^{n-m}1^{a-1}\). The joint rank stratum is the union of the list \(P\cup\{1\}\) with residual size \(t\) and the list \(P\cup\{2\}\) with residual size \(t-2\). The order of the entries in a list is irrelevant.

**The four-vertex diagram.** Assume \(2\le b\le m\le n\) and \(2m\le3b\). For \(a=m-b>0\) and \(t=3b-2m=2\), both the simple vertex and the raised vertex cover the double-root vertex, which covers the dependent vertex. The two upper vertices are incomparable. These are all three covers.

**The seven-vertex diagram.** Assume \(2\le b\le m\le n\) and \(2m\le3b\). At \(m>b\) and \(3b-2m=3\) the vertices in order are \(O_1\), the raised vertex, \(O_2,O_3,O_4,O_5\), and the scalar vertex. Both maxima cover \(O_2\). The fork \(O_2\to O_3,O_4\to O_5\) is followed by the scalar minimum. There are seven covers.

**Equal ranks in every size.** If the normal rank and active dimension both equal \(b\le n\), every singular index is zero. The entire stratum is order-isomorphic to the regular class order in size \(b\), by adjoining exactly \(n-b\) inactive variables. This includes infinite strata.

**A unique short list.** If \(t=3b-2m\le1\) and the joint rank stratum is feasible, it has only the minimal list \(0^{n-m}1^{m-b}\) and the dependent residual is forced. This gives a unique class and no ambient edge between points of the stratum.

**All finite joint-rank cover counts.** For a feasible joint stratum with \(t=3b-2m\le3\), the number of covers is \(e_t+2[\,b<m,\ t\ge2\,]\) where \(e_0=e_1=0\), \(e_2=1\), \(e_3=5\). Every edge between vertices of this stratum is an ambient Hasse edge. The two additional covers are the edge from the raised vertex and the edge to the scalar vertex.

**Forgetting the active dimension at small normal rank.** In ranks two and three the inequality \(b\le m\le\lfloor3b/2\rfloor\) leaves only \(m=b,b+1\). If \(n=b\) only the regular order remains. Otherwise there are two lists \(P\cup\{0\}\) and \(P\cup\{1\}\) with \(P=0^{n-b-1}\), of residual sizes \(b\) and \(b-2\), respectively.

**The exact-rank label test.** With \(P=0^{n-b-1}\), every regular label and the raised label occur, and the scalar label cannot occur. Thus deleting the scalar vertex from the comparison table suffices for the exact-rank order when \(2\le b\le3\) and \(n>b\).

**Exact rank two.** In each size \(n\ge3\) the exact rank two order has two maximal classes, both covering the third class. They are the extensions of a simple binary pair and of \(K_1\), respectively. Their common specialization has a double binary root.

**Exact rank three.** In every size \(n\ge4\) the exact rank three order has six classes and six arrows. Higher than \(O_2\) are the two incomparable classes \(O_1\) and the extension of \(K_1\) with a one-dimensional residual. Below \(O_2\) are \(O_3,O_4\), both covering \(O_5\).

**Exact-rank ambient edges.** At fixed normal rank \(b=2,3\) with \(b\le n\) there are \(e_b+[b<n]\) covers, all ambient. The local closedness of the exact rank level also gives the ambient cover equivalence without a size bound.

**Transport of an executable diagram.** A finite labelled order models an algebra stratum if an order isomorphism identifies its vertices with the algebra classes. Composing with another order isomorphism preserves the actual adjacency list, including every vertex name. This formulation allows the two orders to be in different Lean universes.

**Seven finite rank tables.** For nonempty finite normal-rank strata, with or without the active dimension fixed, each cardinality \(1,\ldots,7\) has just one possible diagram up to order isomorphism. Use the chain tables for sizes one and two, the comparison tables for three, four, six and seven, and the five regular ternary labels in size five. The respective edge counts are \(0,1,2,3,5,6,7\).

**The base tables.** The one-vertex table lists any singleton stratum. The two- and five-vertex tables list the full regular orders in sizes two and three, with the general class printed first.

**The table selected by the joint-rank count.** Whenever the rank conditions are feasible and \(3b-2m\le3\), the table indexed by the computed vertex count models the entire joint rank stratum. This holds uniformly for all ambient sizes.

**The table selected by the exact-rank count.** For \(2\le b\le\min(3,n)\), the table with \(u_b+[b<n]\) vertices models the exact normal-rank order, where \(u_2=2,u_3=5\). There are no restrictions on \(n\) beyond feasibility.

**What the printed diagram certifies.** A model of a locally closed stratum gives a table with no repeated keys or edges, exact vertex and ambient arrow counts, and a bijective labeling of the classes. Listed edges are precisely ambient covers with both endpoints in the stratum. Directed paths, including empty paths, recover exactly the order on its classes.

**When a table is available.** For a report with correct counting semantics the table flag detects finiteness. An empty report returns the empty table. The seven nonempty templates apply to normal rank with or without active dimension. Fixing residual size is a different counting problem.

**Rank diagram query.** For every \(n,b\) and optional active dimension \(m\), the algorithm returns a table exactly when the corresponding normal-rank stratum is finite. The empty stratum gives an empty table. Every returned table gives the exact counts, ambient covers and specialization relation on the quotient by algebra isomorphism.

**Why the names need a separate proof.** [`TableCorrect`](../../lean/FiniteHilbert/RankTableCorrectness.lean) gives the existence of a bijection with the printed keys. An order automorphism can exchange the two maxima in the seven-vertex diagram. The witnesses for [`RankLabel.Marks`](../../lean/FiniteHilbert/JointRankLabels.lean) distinguish regular extensions, the dependent residual and the raised list. [`rankQuery_certificate`](../../lean/FiniteHilbert/NamedRankQuery.lean) proves both table correctness and agreement with the [prescribed interpretation](../../lean/FiniteHilbert/MarkedRankListings.lean) of every key.

**Preserving the interpretation of keys.** Let \(R(k,x)\) prescribe the class denoted by a key. If an order isomorphism from the table's vertices to a stratum has this interpretation, then each key occurs exactly when it denotes a unique class there. For any two such classes the printed edge and path tests use these same names.

**Determining the label from the class.** At residual sizes \(s=r+2,\ r\le1\), a class in the two lists can carry only one of the regular, scalar and raised labels, including the regular index when applicable. The two implications of the comparison test recover the label by antisymmetry.

**Names at one list.** The binary keys “double” and “simple” have one and two distinct determinant roots, respectively. The ternary keys \(O_1,\ldots,O_5\) denote the first five slots of the ternary pencil classification. Padding at equal ranks preserves the specified residual. In the one-class case the scalar key has a dependent residual at the minimal list.

**Names at two lists.** Within the requested finite stratum, the regular names describe extensions at the first list. The scalar key selects its dependent point, and the raised key selects the unique class at the second list. For free active dimension there is no scalar key. For feasible \(m>b\) the two additional keys occur together at \(t=2,3\). At \(t=0,1\) the scalar key occurs alone.

**Reading a named specialization.** For any returned table and any printed key there is exactly one algebra class in the stratum with the indicated residual and indices. For keys denoting \(x,y\), an edge from the first to the second means \(y\lessdot x\), and a path means \(y\le x\), each in both directions. These identifications distinguish the two maxima and the two arms of the ternary fork.

**Written rows.** For the normal-rank command, converting every name and child to a string and reading it back recovers the entire table. The numeric parser, class count, cover count and lists of strings satisfy their specifications. The byte-level interface is tested separately.

**Classification by cardinality.** Every finite normal-rank stratum has at most seven classes. Two such strata, possibly in different ambient sizes and with different choices of filters, are order-isomorphic if and only if their cardinalities agree. In this case exactly one order isomorphism preserves all the indicated names. Other isomorphisms may interchange the two maxima or the two arms of the ternary fork.
