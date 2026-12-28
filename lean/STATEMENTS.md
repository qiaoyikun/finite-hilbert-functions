# Mathematical statements for the Lean 4 formalisation

For the current two papers open [Orders.lean](FiniteHilbert/Orders.lean) and
[Geometry.lean](FiniteHilbert/Geometry.lean). The [result index](../VERIFICATION.md)
matches the numbered statements, guide pages and declarations. Both modules are
imported by the library root and included in the axiom audit and kernel replay.

Numbered references in this guide follow [Finite degeneration orders of local Artinian algebras](../paper/main.pdf).
For closed classes, fields of definition and binary diagrams, see
[Closed orbits and fields of definition of local Artinian algebras](../paper/geometry.pdf).
The [proof guide](README.md) links the statements to Lean declarations
and gives the verification commands.

The software documentation uses a common notation across five topics.

- [Finite-type background](../topics/finite-type/) and [orders](../topics/finite-orders/) · Sections 1–5 of this guide
- [Closed classes, parameters and fields](../topics/geometry/STATEMENTS.md)
- [Linear systems and binary forms](../topics/forms/STATEMENTS.md)
- [Symmetric pencils and rank diagrams](../topics/pencils/STATEMENTS.md)

## 1. Objects, order and exact classification

Let $H=(1,h_1,\ldots,h_e)$ have positive entries. An object is a
finite-dimensional commutative associative unital local $\mathbb C$-algebra
$A$ with residue field $\mathbb C$ and radical $\mathfrak m$ such that
$\mathfrak m^{e+1}=0$ and
$\dim_\mathbb C\mathfrak m^i/\mathfrak m^{i+1}=h_i$ for $1\le i\le e$.
Write $X_H$ for the quotient by $\mathbb C$-algebra isomorphism. There is
no choice of generators, basis or grading in an element of $X_H$.
Admissibility means $X_H$ is nonempty. The companion's `HasHilbert` and
`IsomorphismClasses` give these definitions, with trailing zeroes excluded.

Choose radical coordinates of dimension $d=\sum_{i=1}^e h_i$. Each class
$A$ gives a $\mathrm{GL}_d$-orbit $O_A$ of products. Put
$B\le_H A$ if $O_B\subseteq\overline{O_A}$ in the Zariski topology on
product tensors. Equivalently take the closure in the fixed-function
locus $\mathcal L_H=\bigcup_{C\in X_H}O_C$. An arrow $A\to B$ means
$B<_H A$ with no strictly intermediate class.

**Theorem 1.1.** The nonempty finite $X_H$ occur exactly in the table.
For each row there is a bijection $X_H\simeq V_H$ under which
$B\le_H A$ holds exactly when there is a directed path of length
$\ge 0$ from the label of $A$ to that of $B$. The prescribed edges
are precisely the covers. The last three columns give $|V_H|$, the number
of covers and the possible lengths of maximal chains, counted in arrows. Here $N_i(n)=\binom{n+i-1}{i}$, $b^{[s]}$ is a
block of $s$ copies of $b$, and $s$ may be zero when indicated.

|Row|Function|Indices|Vertices|Edges|Chain lengths|
|---|---|---|---:|---:|---:|
|Field|$(1)$| |1|0|$0$|
|F1|$(1,N_1(n),\ldots,N_e(n))$|$n,e\ge 1$|1|0|$0$|
|F2|$(1,n,1^{[s]})$|$n\ge2,\ s\ge1$|$n$|$n-1$|$n-1$|
|F3|$(1,n,N_2(n)-1)$|$n\ge3$|$n$|$n-1$|$n-1$|
|F4|$(1,2^{[a]},1^{[s]})$|$a\ge2,\ s=0$|$a$|$a-1$|$a-1$|
| | |$a\ge2,\ s=1$|$2a+1$|$3a-1$|$a+1$|
| | |$a\ge2,\ s\ge2a-2$|$a(a+3)/2$|$a^2+a-1$|$2a-1$|
|F5|$(1,2,3,1^{[s]})$|$s\ge1$|3|2|$2$|
|F6|$(1,2,3,4,1^{[s]})$|$s\ge2$|5|5|$3$|
|F7|$(1,2,3,2,1^{[s]})$|$s=2$|13|22|$5$|
| | |$s\ge4$|14|24|$5$|
|F8|$(1,2,3,3^{[u]})$|$1\le u\le3$|$3u$|$4u-2$|$2u$|
|F9|$(1,3,2,1^{[s]})$|$s=0$|8|9|$4,5$|
| | |$s\ge1$|18|31|$5,6$|
|F10|$(1,3,2^{[k-1]})$|$k\ge3,\ k\not\equiv2\bmod 3$|$6k-2$|$12k-11$|$k+3$|
|F11a|$(1,3,4)$| |8|9|$4,5$|
|F11b|$(1,3,5,7)$| |7|6|$6$|
|F12|$(1,3,6,1^{[s]})$|$s\ge2$|10|13|$6$|

For every other admissible $H$ both the set of classes and the set of
covers have cardinality $|\mathbb C|$. See the separate result on
[infinite diagrams](../topics/geometry/STATEMENTS.md#shifted-diagrams-and-dimensions).

Sections 3–6 of the finite orders paper specify the diagrams. The verified calculator
constructs the adjacency lists directly from these finite orders. The two
unbounded indices in F4 and F10 are $a=t+1$ and $k=t+1$ in the
companion's notation. For example, the long F4 diagram consists of
$(r,j)$ with $1\le r\le a$ and $1\le j\le r+1$. A cover increases
one coordinate by one, keeping the other fixed and staying in the set.
F10 has $k-2$ six-element layers and one ten-element terminal layer.

**Corollary 1.2.** For each row the orbit poset has exactly one minimum.
There are two maximal classes in F9 with $s\ge1$, and one otherwise.
The closed orbits in $\mathcal L_H$ are the minimal orbits and the
irreducible components are precisely the closures of maximal orbits.
The same assertions hold in the presentation space.

For F9 with $s\ge 1$ write $C_A$ for the relative orbit closure of $A$.
Then, in either model,
$$
C_{R_2}\cup C_{S_1}=\text{whole locus},\qquad
C_{R_2}\cap C_{S_1}=C_{B_2}.
$$
The three closures contain respectively 14, 12 and 8 classes and their
induced orders have 23, 18 and 10 covers. In particular the intersection
is irreducible. These are equalities of sets of complex points.

**Ranks.** A rank is a function to $\mathbb N$ that is zero at the
minimum and increases by one along each upward cover. Such a function
exists exactly outside the two pencil cases $(1,3,2)$ and $(1,3,4)$,
among the finite rows. In each pencil there are two paths with the same
extreme endpoints of lengths four and five. In contrast, the positive-tail
F9 diagrams admit ranks 6 and 5 at their respective maxima $R_2,S_1$.
In all other rows every maximal chain has the same length.
In either pencil the two-step path $O_4\to O_7\to O_8$ has the same
endpoints as $O_4\to O_5\to O_6\to O_8$. The drop of two occurs on
$O_4\to O_7$ in both geometric models.

### Multiplicities of maximal chains

Write $M_H(d)$ for the number of maximal chains with $d+1$
vertices in $X_H$. A chain means an inclusion-maximal totally ordered
**subset** of classes. Read in order, it is a saturated path from a
maximal class to a minimal class. The single-vertex path has length
zero. For every row of the finite classification the following
entries give exactly the nonzero multiplicities. The notation $d:c$
means $c$ chains of length $d$.

|Family|Length and multiplicity|
|---|---|
|Field, F1|$0:1$|
|F2, F3|$n-1:1$|
|F4, $s=0$|$a-1:1$|
|F4, $s=1$|$a+1:a$|
|F4, $s\ge 2a-2$|$2a-1:\operatorname{Cat}_a$|
|F5|$2:1$|
|F6|$3:2$|
|F7, $e=5$|$5:13$|
|F7, $e\ge 7$|$5:15$|
|F8|$2u:u$|
|F9 without a tail, F11a|$4:1,\ 5:2$|
|F9 with a positive tail|$5:10,\ 6:20$|
|F10|$k+3:2\binom{k+3}{4}-\binom{k+2}{2}+4$|
|F11b|$6:1$|
|F12|$6:8$|

Here $\operatorname{Cat}_a=\binom{2a}a/(a+1)$. For example the two
maximal classes in F9 with a tail give ten chains of length five and
twenty of length six. In F10 the first three admissible values
$k=3,4,6$ give respectively $24,59,228$ chains.

The proof partitions the flags of a nonempty poset with no infinite
strict ascent by their greatest member $x$. Removing $x$ gives a
flag of the strict lower interval. In a finite diagram, the number
of paths starting at a nonminimal vertex is therefore the sum over
its immediate specializations. A minimal vertex contributes one.
For the binary rows, start at position $i$ from the bottom of a row
with $m$ more rows to cross. Crossing to the next row increases the
position by one and moving within a row decreases it by one. The
number of legal paths is
$\binom{2m+i}m-\binom{2m+i}{m-1}$, with second term zero for $m=0$.
In F10 the same recurrence on the six entries of a layer gives
successive partial sums of binomial coefficients.

## 2. The two geometric models and local parameters

For $n=h_1$ let $Y_H$ be the space of ideals giving the prescribed
quotient in $\mathbb C[x_1,\ldots,x_n]/(x_1,\ldots,x_n)^{e+1}$.
Use all substitutions with invertible linear part. For the field,
take $n=d=0$. Use the Zariski topology in law coordinates and the
topology generated by principal opens in the quotient charts on $Y_H$.

**Lemma 2.1 and extension.** Both maps $q:\mathcal L_H\to X_H$
and $p:Y_H\to X_H$ are open quotient maps for the same $T_0$
topology. For any set $S\subseteq X_H$, preimages by either map
commute with closure and preserve and reflect irreducibility.
Irreducible components correspond. For the dimensions of the closures,
with $\dim\varnothing=-\infty$,
$$
\dim q^{-1}(S)+nd=\dim p^{-1}(S)+d^2.
$$
For a finite $S$, its closure in $X_H$ is its downward closure, and
$S$ is irreducible exactly when it contains a greatest element.
All these assertions allow $X_H$ to be infinite.

For a continuous family $F:P\to\mathcal L_H$, suppose a choice
$\sigma$ of parameters is continuous at $b$ and $F(\sigma(z))$
is isomorphic to $z$ for all $z$ near $b$. Then
$$
b\in\overline{q^{-1}(S)}
\quad\Longleftrightarrow\quad
\sigma(b)\in\overline{(qF)^{-1}(S)}.
$$
For a single class the right side can also be stated as the existence
of some parameter of $b$ in that closure.

**Without a finite-type assumption.** If $B\le_H A$, there is a saturated
chain from $A$ to $B$ of length at most $\dim O_A-\dim O_B$.
The dimension drop agrees in the two models. Every intermediate law of
the same vector-space dimension has function $H$.

**Dimension formula.** For any complex bilinear law $\beta$
on a $d$-dimensional vector space $V$ let
$$
\partial_\beta(T)(u,v) = T\beta(u,v)-\beta(Tu,v)-\beta(u,Tv).
$$
Its kernel consists of the derivations of $\beta$. The orbit has
dimension $\operatorname{rank}(\partial_\beta)=d^2-\dim\ker\partial_\beta$.
For a local algebra $A$ modelled by $\beta$, restriction to the radical
identifies $\operatorname{Der}_{\mathbb C}(A,A)$ with $\ker\partial_\beta$.
The inverse extends a radical derivation by zero on the scalars. This
gives presentation-orbit dimension
$nd-\dim\ker\partial_\beta$. In particular the dimension drop of any
specialization equals the increase in derivation dimension.

**Automorphism groups and spaces of isomorphisms.** For any two
bilinear products $\beta,\gamma$ on $\mathbb C^d$ define
$$
I(\beta,\gamma)=\{T\in\mathrm{GL}_d:T\beta(u,v)=\gamma(Tu,Tv)
\text{ for all }u,v\}.
$$
This is locally closed in the affine space of matrices. It is
empty off the orbit and otherwise has dimension
$$
\dim I(\beta,\gamma)=d^2-\dim(\mathrm{GL}_d\beta)
 =\dim\operatorname{Der}(\beta).
$$
All nonempty fibres over the orbit are linearly isomorphic by
composition with any fixed isomorphism. In the reverse projection,
each invertible matrix specifies exactly one transported product.
The two fibre dimension calculations therefore give the first
equality. The orbit rank formula gives the second. This works
without commutativity, associativity or nilpotence, including $d=0$.

If the products describe the radicals of local algebras $A,B$ with
residue field $\mathbb C$, the matrices in $I(\beta,\gamma)$
correspond bijectively to actual unital $\mathbb C$-algebra
isomorphisms $A\longrightarrow B$ by fixing the scalar summand.
In particular the automorphism group has dimension equal to
$\dim_\mathbb C\operatorname{Der}_\mathbb C(A,A)$ in any radical
frame. The same dimension is obtained by using the full matrix on
$A$ in arbitrary bases, including bases unrelated to the filtration.

**First-order lifts.** At $T\in I(\beta,\gamma)$, work over the dual
numbers, writing $u+\epsilon v$ as the pair $(u,v)$. Every linear
lift reducing to $T$ and commuting with multiplication by $\epsilon$
has a unique expression $T+\epsilon D$. All such lifts are invertible.
The lift preserves the products precisely when
$$
D\beta(u,v)=\gamma(Du,Tv)+\gamma(Tu,Dv).
$$
Equivalently $D=T\delta$ for a unique derivation $\delta$ of $\beta$.
Thus the space of first-order solutions has dimension equal to the
geometric dimension of the isomorphism locus at every point.

**Quadratic stabilizers.** For $H=(1,n,q)$, write
$V=\mathfrak m/\mathfrak m^2$, $W=\mathfrak m^2$ and let
$K\subseteq\operatorname{Sym}^2 V$ be the kernel of the product.
Let $S_K$ consist of the $T\in\operatorname{End}(V)$ for which
$uv\mapsto (Tu)v+u(Tv)$ preserves $K$. After splitting the radical
as a vector space, derivations correspond to
$S_K\oplus\operatorname{Hom}(V,W)$. The presentation orbit therefore
has dimension $n^2-\dim S_K$. If $K$ is spanned by monomials, this dimension
counts ordered pairs $(i,j)$ for which some $x_i x_k$ lies in $K$
and $x_j x_k$ does not. Passing to the complementary set transposes these
pairs. In both pencil diagrams the presentation dimensions in the
order $O_1,\ldots,O_8$ are $8,7,6,6,5,4,4,3$. The only cover with drop
two is $O_4\to O_7$. All eight other covers drop by one. This holds for
both orbit models, and the dimension of the derivation space increases
by the same amount. Indeed the monomial count gives 4 for $O_7$ and 3
for $O_8$. The five strict steps on either long chain exhaust the gap
between 3 and the upper bound $3^2-1=8$ from the scalar stabilizer.

**Quadratic duality.** Let $q,r>0$ and $q+r=N_2(n)$. The perfect
pairing of $\operatorname{Sym}^2 V$ with $\operatorname{Sym}^2 V^*$
is determined by $\langle xy,\lambda^2\rangle=\lambda(x)\lambda(y)$.
Taking the annihilator of the relation space $K$ defines an involutive
correspondence
$$
X_{(1,n,q)}\longleftrightarrow X_{(1,n,r)}.
$$
It is a homeomorphism for the class topologies above, hence an order
isomorphism. In particular it preserves the closures of arbitrary
unions of classes, covers, minimal classes and maximal classes.
It preserves presentation-orbit dimensions. If $A^\vee$ corresponds
to $A$, then
$\dim\operatorname{Der}(A^\vee)+nq=\dim\operatorname{Der}(A)+nr$.
Consequently all dimension drops agree under duality. The assertions
include infinite-type functions. The positivity assumptions keep the
last entry nonzero on both sides.

For $n=3$ the duality from $q=2$ to $r=4$ sends each output pencil
$O_i$ to the relation pencil $O_i$. For $q=1$ and $n\ge2$, it sends
the stretched algebra labelled $i$ at $s=1$ to the single relation
of rank $i+1$. These identities specify the representatives in the
two resulting diagrams.

**Local comparison of dimensions.** Let $f:X_H\to X_{H'}$ be
injective. Suppose that, around each radical law with function $H$,
a polynomial map on structure constants induces $f$ on a Zariski
neighbourhood inside the locus. Suppose that
$\dim O_{f(a)}+c=\dim O_a+c'$ for two fixed nonnegative integers
$c,c'$ and every class $a$. Then $f$ is continuous and, for any
set $S\subseteq X_H$,
$$
\dim q_H^{-1}(S)+c'\le\dim q_{H'}^{-1}(f(S))+c.
$$
In particular $\mu(H)\ge k$ implies $\mu(H')\ge k$. The proof uses
the constructible correspondence of parameters and orbits on each
stratum and works with all components. It does not assume that
the general orbit has maximal modality.

**Dimensions of families under duality.** For any set $S$ of classes,
let $p(S)$ be the dimension of the closure of all their presentations,
and let $l(S)$ be the corresponding dimension for radical laws. Put
$d_q=n+q$ and $c_q=qd_q$. For complementary positive $q,r$ one has
$$
p(S^\vee)=p(S),\qquad l(S^\vee)+c_q=l(S)+c_r.
$$
Here $S^\vee$ is the image of $S$ and the empty set has dimension
$-\infty$. No constructibility hypothesis is imposed on $S$.
Taking the sets with a fixed orbit dimension gives
$\mu(1,n,q)\ge k\iff\mu(1,n,r)\ge k$ for every $k\ge0$.
In particular $(1,4,2)$ and $(1,4,8)$ have the same modality.

**Fields under quadratic duality.** The correspondence commutes
with every field automorphism of $\mathbb C$. The symmetric square
pairing is defined over the prime field. The splitting chosen to
write its radical law need not be defined there, so conjugation
commutes with this construction up to a change of radical basis.
In particular complementary classes have the same field of moduli,
least algebraically closed field of definition and parameter count
$d_k$ over any subfield $k\subseteq\mathbb C$. Their diagrams on the classes with a $\bar k$-form are
order isomorphic. This includes the modality-one pair $(1,4,2)$ and
$(1,4,8)$ and identifies the individual parameter levels. These
statements concern the actual classes, independently of any numerical
comparison of the two modalities.

**Comparing modality by conjugation.** Let $R\subseteq X_H\times
X_{H'}$ be preserved by all automorphisms over one countable
subfield $k\subset\mathbb C$. Suppose each $a\in X_H$ is related
to some $b\in X_{H'}$, and only finitely many $a$ are related to
any fixed $b$. Then $K_a\subseteq K_b$ for every such pair. Hence
$d_k(a)\le d_k(b)$ and every modality lower bound on $H$ also holds
on $H'$. No constructibility or dimension hypothesis on $R$ is
needed. Apply the two directions to the graph of an equivariant
bijection. Applied to the annihilator correspondence, this gives a
second proof of the equality of complementary quadratic modalities,
using neither a dimension shift calculation nor local charts.

**A single quadratic relation.** For $n\ge2$ and
$H=(1,n,\binom{n+1}{2}-1)$ let $O_r$ be the class whose relation is
a sum of $r$ independent squares, $1\le r\le n$. Then
$$
\dim O_r^{\mathrm{pres}}=\binom{n+1}{2}-\binom{n-r+1}{2}-1.
$$
Thus the cover $O_r\to O_{r-1}$ drops by $n-r+1$ for $2\le r\le n$.
Every integer from 1 through $n-1$ occurs exactly once.

**Stretched algebras.** For $H=(1,n,1^{[s]})$, $n,s\ge 1$, write $m=n-1$.
The normal form has $x^{s+2}=0$, $xU=0$ for an $m$-dimensional space $U$,
and $uv=Q_r(u,v)x^{s+1}$ on $U$ for the diagonal form $Q_r$ of rank $r$,
$0\le r\le m$. Its presentation dimension is
$$
ms+\binom{m+1}{2}-\binom{m-r+1}{2}.
$$
From rank $r$ to $r-1$ the drop is $n-r$. The dimensions therefore
differ from those of the single-relation chain at corresponding labels by
the constant $(n-1)(s-1)$.

**Two strings (F4).** Let $a\ge2$, $H=(1,2^{[a]},1^{[s]})$ and
$d=2a+s$. Write $p$ for the dimension in the presentation model. The
law orbit has dimension $p+d(d-2)$ and the derivation space has
dimension $2d-p$. The dimensions at the paper's labels are

|Tail|Label|$p$|
|---|---|---:|
|$s=0$|$2\le k\le a+1$|$2a-k$|
|$s=1$|$U_i$, $2\le i\le a+1$|$2a+2-i$|
|$s=1$|$V_i$, $2\le i\le a+2$|$2a+1-i$|
|$s\ge 2a-2$|$(r,k)$, $1\le r\le a$, $1\le k\le r+1$|$2a+s+1-r-k$|

In particular every cover drops dimension by one in either model.
It suffices to bound the top from above and the bottom from below.
Indeed the differences of the bounds are $a-1,a+1,2a-1$, exactly
the respective chain lengths. For the endpoint bounds use the basis
$x,\ldots,x^e,y,\ldots,x^{b-1}y$ with relations $x^{e+1}=x^by=0$,
$y^2=F(x,y)$. A choice $(Dx,Dy)$ extends to a derivation precisely
when the three differentiated relations vanish. Their combined rank
equals $p$. At the long top $F=xy+x^{s+1}$, multiplication by $x^b$
on the differentiated square equation gives $xD(x^by)=0$. This leaves
at most one extra independent equation after the square equation.

**Differentiating defining relations.** Suppose $A$ has radical
$V$, generated by $x_1,\ldots,x_n$ as a nonunital algebra, with a
basis of monomials. Write $W(m)=x^m$ for a nonconstant word of exponent
$m\in\mathbb N^n$. For $u\in V^n$ set
\[
 \delta_u(m)=\sum_{m_i>0} m_i x^{m-\epsilon_i}u_i.
\]
Define $D_u$ linearly on the chosen basis by this formula. Then $u$
is the restriction of a derivation iff $D_u W(m)=\delta_u(m)$ for
all nonconstant words. If a linear system on $u$ is equivalent to
these identities, its rank is the presentation-orbit dimension.
When $\mathfrak m^{e+1}=0$, words of degree greater than $e$
satisfy the identity automatically.

**The remaining binary scalar tails, F8 and the ternary hypersurface.** Measure
ranks from the closed class. With $s$ the number of trailing ones
in the table, F5 and F6 have $p=s+\operatorname{rank}$. In F8
one has $p=u+\operatorname{rank}$ for the length $u$ of the block
of threes. In F11b the dimensions in decreasing order are
$12,11,10,9,8,7,5$. The final edge of F11b has drop two.

**F12.** Add $2s$ to the dimension of the
pair orbit, that is $7,6,5,4,3,2,0$ down the levels. The final
edge has drop two.

**F7.** Let $e$ be the last degree and let $\rho$ be the rank
measured from the bottom. Then $p=e-3+\rho$. The open class has
$y^3=x^2y$ and $xy^2=x^{e-1}$. These equations imply $x^3y=0$
since $x^3y=x^{e-1}y$ and $e\ge5$. The first differential takes
values in $\mathfrak m^3$ and the second in
$\langle x^2y,x^{e-1},x^e\rangle$. Their combined rank is at most
$e+2$, matching the closed lower bound plus the height.

**Positive-tail F9.** We have $p=2(e-1)+\rho$. The maximal
orbits $R_2,S_1$ have ranks six and five. For $R_2$ take $w=yz$.
The relations $xy=xz=0$, $y^2=z^2=x^e$ impose at most $e,e,2,2$
conditions. For $S_1$ take $w=y^2$. The relations $xy=xz=yz=0$,
$z^2=y^3=x^e$ impose at most $e,e-1,2,1,1$ conditions. In $C_0$,
where $w=xy$, differentiating $xz=x^2y=0$ fills
$\mathfrak m^2\oplus\mathfrak m^3$, of dimension $2(e-1)$.
Thus the two components have presentation dimensions $2e+4$ and
$2e+3$. Their intersection is the relative closure of $B_2$, of
dimension $2e+2$. It has codimension two in the first and one in
the second. These dimension differences are the same for laws.
In general, taking the relative closure of any family of classes
preserves its presentation and law dimensions.

**F10.** We have $p=3(e-1)+\rho$. At the open class the
equation $y^2=x^2$ takes values in $\mathfrak m^2$ on differentiation.
The two products $xz=yz=0$ are tested jointly since they share the
variation of $z$. In the kernel of the first equation one has
$x^2\delta z=-xz\delta x=0$. As
$\mathfrak m\operatorname{ann}(x^2)\subseteq\mathfrak m^e$,
the second equation then takes values in the last plane. The same
is true for the differential of $z^2=x^e$. Altogether one obtains
at most $2(e-1)+2(e-1)+2+2=4e$ conditions. In the bottom class
$y^2=xz=0$ yields $e-1$ and $2(e-1)$ independent conditions. Each
ordinary layer indexed by $j=2,\ldots,e-1$ has ranks
$e+1-j+(4,3,2,2,1,0)$, and the last has
$(5,4,4,3,3,2,2,1,1,0)$ in table order.

**The dimension table on a finite Hasse diagram.** For every
nonempty finite row, assign to a listed vertex $v$ its presentation
dimension $p(v)$ as above. For the field and F1 take $p=0$. The
three integers printed beside its label are exactly
\[
   \left(p(v),\ p(v)+d(d-n),\ nd-p(v)\right),
   \qquad n=h_1,\quad d=\sum_{i\ge1} h_i,
\]
with $n=0$ for the field. They give the dimensions of the presentation
orbit, the law orbit and the space of complex derivations. The label
list has no repetitions and agrees, in order, with the vertex list
of the Hasse diagram. Every cover has the same dimension drop in
both models. The list of labelled arrows with these drops projects
to the original list of arrows in order. The drops are all one except in the two chains F2 and
F3 and the specified edges in F9 without a tail, F11a, F11b and F12.

**Dimension of a locus.** For a finite nonempty set $S$ of classes
in any fixed Hilbert function, $p(S)$ and $l(S)$ are the respective
maxima of the orbit dimensions. In a finite-type row there is a unique
class $G$ of maximal orbit dimension. It has the least derivation
dimension. A family has the dimension of the full locus, in either
model, if and only if it contains $G$. The presentation locus has
dimension $P=p(G)$ and the law locus has dimension $P+d(d-n)$.

|Function|$P$|
|---|---:|
|Field or F1|$0$|
|F2|$(n-1)s+\binom n2$|
|F3|$\binom{n+1}2-1$|
|F4, $s=0,1,\ge2a-2$ respectively|$2a-2,\ 2a,\ 2a+s-1$|
|F5, F6, F7 respectively|$s+2,\ s+3,\ s+5$|
|F8|$3u$|
|F9 without a tail or F11a|$8$|
|F9 with a positive tail|$2e+4$|
|F10|$4e$|
|F11b|$12$|
|F12|$2s+7$|

Here $G$ is open. It is dense except in F9 with a positive tail,
where it is $R_2$. The open class $S_1$ in the smaller component
has dimension one less.

**Distribution of drops.** Put $b=n-2$ on F2 and F3. Put $b=1$
on the two pencils, on F11b and on F12, and $b=0$ elsewhere.
On the set of arrows of dimension drop greater than one,
$A\to B\mapsto\dim O_A-\dim O_B$ is a bijection onto
$\{2,\ldots,b+1\}$. In particular exactly $b$ arrows have drop
greater than one, and all the other arrows have drop one. The
orbit dimension increases by one on all upward covers if and only
if $b=0$. This is stronger than the existence of some rank function.

The quotient is Noetherian. Every orbit is open in its closure, and
the whole boundary $\partial O_A=\overline{O_A}\setminus O_A$ has
dimension strictly smaller than $\dim O_A$ in either model. For any
subset of classes the set of its maximal elements is finite if and
only if every irreducible component contains a dense orbit. In that
case taking the relative orbit closure gives a bijection from the
maxima onto the components. In particular, if $A$ has finitely many
immediate degenerations, then $A\to B$ labels the component
$\overline{O_B}$ of $\partial O_A$. Thus the edges column in the table
also counts pairs consisting of a source orbit and a component of its
boundary. In both models this component has dimension $\dim O_B$,
so the drop of the arrow is its codimension in $\overline{O_A}$.

**Equidimensional boundaries and ranks.** For every finite-type $H$
the following are equivalent.

1. The degeneration order admits a grading by natural numbers, with
   unit increments along all covers.
2. Each orbit has an equidimensional boundary in $\mathcal L_H$.
3. Each orbit has an equidimensional boundary in $Y_H$.
4. $H$ is neither $(1,3,2)$ nor $(1,3,4)$.

The empty boundary satisfies the condition. The dimension may vary with
the source. In either exceptional diagram $O_4$ is the unique failure.
Its boundary has exactly two components, the closures of $O_5$ and
$O_7$, of presentation dimensions $5$ and $4$. The two codimensions
in $\overline{O_4}$ are $1$ and $2$.

## 3. Counting by algebra length

Let $F_\ell$ count nonempty finite $X_H$ with $\sum h_i=\ell$ (including
$h_0=1$). Let $M_\ell,E_\ell$ be the sums of $|X_H|$ and of the numbers
of covers over these distinct $H$. Let $D_\ell$ count all admissible
functions of that length. No edges between different functions are counted.

**Theorem 7.1.** For $m=\lfloor(\ell+1)/4\rfloor$, as $\ell\to\infty$,

$$F_\ell=\tfrac54\ell+O(\log\ell),\qquad F_\ell/D_\ell\to0,$$
$$M_\ell=\tfrac{m(m+1)(m+5)}6+\binom{\ell-1}2+O(\ell),\qquad
E_\ell=\tfrac{m(m+1)(m+2)}3+\binom{\ell-2}2+O(\ell).$$

The limits of $M_\ell/\ell^3$, $E_\ell/\ell^3$ and
$M_\ell/(F_\ell\ell^2)$ are respectively $1/384$, $1/192$ and $1/480$.

**Density among all admissible functions.** Let $G_\ell$ count
functions of modality exactly one and $A_\ell=F_\ell+G_\ell$.
For $t\ge1$ and $\binom{t+2}2\le\ell$ one has $D_\ell\ge 2^t$.
For every fixed integer $r\ge0$,
$$
\ell^r F_\ell/D_\ell\to0,\qquad
\ell^r G_\ell/D_\ell\to0,\qquad
\ell^r A_\ell/D_\ell\to0 .
$$
This uses a different denominator from the conditional proportion
$F_\ell/A_\ell\to 5/8$ in the companion paper.

Over the finite rows the sum of the numbers of closed orbits is $F_\ell$. The component
sum is $F_\ell+\mathbf 1_{\ell\ge7}$. The executable formula returns
$(F_\ell,G_\ell,A_\ell,M_\ell,E_\ell,F_\ell+\mathbf1_{\ell\ge7})$
at every length. Up to length six every admissible function is finite
type. At length six there are eight functions, 25 classes and 20 covers.
At length seven $(1,4,2)$ has continuum many classes.

**Largest diagrams at fixed length.** The maxima here range over
finite-type functions only. For $\ell\ge7$ put $m=\lfloor(\ell+1)/4\rfloor$.
Only three possible functions are needed.

|Name|Function|Classes|Covers|
|---|---|---:|---:|
|$A$|$(1,3,2,1^{[\ell-6]})$|18|31|
|$B$|$(1,3,2^{[(\ell-4)/2]})$|$3\ell-8$|$6\ell-23$|
|$C$|$(1,2^{[m]},1^{[\ell-1-2m]})$|$m(m+3)/2$|$m^2+m-1$|

Use $B$ only when $\ell\equiv2,4\bmod6$. It maximizes the number
of classes for $10\le\ell\le82$ subject to this congruence. In all
other cases $A$ wins through length 18 and $C$ thereafter. The
maximizer is unique. For covers apply the same rule with 82 and 18
replaced by 88 and 22. At 88 both $B$ and $C$ attain 505 covers.
These are the only two maximizers at that length, and the cover
maximizer is unique at every other length $\ell\ge7$.

For lengths $1,2,3$ all diagrams have one class and no covers.
The respective lists of maximizing functions are $\{(1)\}$,
$\{(1,1)\}$ and $\{(1,1,1),(1,2)\}$. At lengths $4,5,6$ the
unique maximizers for both counts are respectively $(1,2,1)$,
$(1,3,1)$ and $(1,3,2)$, giving $(2,1),(3,2),(8,9)$.
Thus a class maximizer fails to maximize covers exactly at lengths
$19,21,86$. At each of these lengths the cover maximizer has exactly
two fewer classes. Its advantage in covers is respectively 2, 2 and 32.
The two sets of maximizers differ also at length $88$.

### Recognizing and counting unlabelled orders

**Theorem 7.2.**
For any two admissible Hilbert functions of finite type, their
orders of complex isomorphism classes are isomorphic exactly when
three integers agree, the number of vertices, the number of covers,
and the number of maximal chains.

In fact the first two counts suffice except at $(9,11)$. The two
orders there are F4 with $(a,s)=(4,1)$ and F4 with $a=3$, $s\ge4$.
They have four and five maximal chains, respectively. The coincidence
at $(5,5)$ is an actual isomorphism. Both F4 rows at $a=2$ with
positive tail and F6 give the same diamond with one extra minimum.
The two eight-vertex pencil diagrams have the same order. After identifying rows that differ only by a tail length with
no effect on the order, the remaining coincidences are chains
with the same number of vertices.

A proof can first replace chains and the five-vertex order by
canonical representatives, retaining only the parameter that affects
the order in every other row. For the numerical comparison, the
difference $2V-E$ equals $a+3$ in the short F4 family, $2a+1$ in
the long family and $7$ in F10. Comparing a long F4 order with a
short one forces the short index to be $2a-2$, and equality of
vertex counts then gives $(a-2)(a-3)=0$. The isolated cases
are settled by their two counts. The maximal chain count
separates the sole exception. The criterion concerns unlabelled
orders, with no orbit-dimension requirement.

The first two counts suffice at any fixed algebra length. The
short exceptional Hilbert function is $(1,2,2,2,2,1)$ of length
ten. The long ones are $(1,2,2,2,1^s)$ of length $7+s\ge11$.
The same reasoning applies at fixed socle degree, since these
functions have last nonzero degrees five and $3+s\ge7$.

**Counting distinct Hasse orders at fixed length.** Let $U(L)$
count unlabelled nonempty finite specialization orders represented
by algebras of length $L$. At $L=0$ the result is zero. For $L>0$
the following are disjoint contributions, with natural-number
subtraction truncated at zero.

| Order | Contribution |
|---|---:|
| Chains | $1+(L-3)$ |
| Five-vertex order | $[L\ge6]$ |
| Other short F4 | $[L\ge8,\ 2\mid L]$ |
| Other long F4 | $\lfloor(L-7)/4\rfloor$ |
| F7 | $[L=10]+[L\ge12]$ |
| Non-chain F8 | $[L=12]+[L=15]$ |
| Pencil and F9 with a tail | $[L\in\{6,8\}]+[L\ge7]$ |
| F10 | $[L\ge8,\ L\bmod6\in\{2,4\}]$ |
| F12 | $[L\ge12]$ |

Indeed, F1 and F2 already give all possible chains. The small
five-vertex order occurs from length six onwards, and the long
F4 index $t\ge2$ occurs exactly for $4t+3\le L$. The other terms
follow by solving the row lengths. From $L=16$ onward this gives
$$
U(L)=L+\lfloor (L+1)/4\rfloor+[2\mid L]+[L\bmod 6\in\{2,4\}],
\qquad U(L+12)=U(L)+15.
$$
The threshold is sharp since $U(15)=20$ and $U(27)=34$.
At fixed length this also counts the distinct pairs of vertex
and cover counts directly on the orders of classes.

### Automorphisms of the Hasse order

**Symmetries of a finite degeneration order.** Let $X(H)$ be
nonempty and finite. Its group of order automorphisms is elementary
abelian of order $2^j$. These are symmetries of the order of classes,
distinct from the automorphism groups of individual algebras.
* $j=3$ for F12. The exchanges $(S_0,D_1)$, $(D_0,T_2)$ and
  $(T_0,O_2)$ are independent.
* $j=1$ for F4 with $a=2$ and $s>0$, F6, F7, and F8 with $u=2$.
  On each five-vertex order exchange the middle pair. In F7
  simultaneously exchange the three $C$ and $R$ vertices at the
  matching indices. In F8 exchange $D_5$ and $T_4$.
* $j=0$ otherwise.

Every order automorphism preserves all three dimension labels.
Thus the number of isomorphisms between two nonempty finite orders is
zero for unequal order types and $2^j$ for equal types.
For the orders labelled by the three dimensions the count is
$2^j$ if $H=K$ and zero otherwise, by Theorem 7.4. In fact an
isomorphism preserving just the law and automorphism dimensions of
the closed class preserves all the labels.

The exponent $j$ is three at $(V,E)=(10,13)$ and one at $(5,5)$,
$(13,22)$, $(14,24)$ and $(6,6)$. It is zero for both orders at
the ambiguous pair $(9,11)$ and for every remaining pair.

In a binary grid a first moved vertex, descending from the top,
would have to share its strict upper set with its image.
Only the two points immediately below the top can do this.
They have different numbers of children except on the five-vertex
order. In F10 the two points just below the top have two and three
children. Fixing the first preserves the entire lower stack. Induct
there and use the matching covers to fix the top layer.

For a fixed table weight each vertex $x$ by the number of vertices
weakly above it. The total weights of the principal ideal and
principal filter separate vertices except for the indicated pairs.
In F7 the image of $C_*$ determines all three exchanges by comparing
with that vertex. In F12 the three choices are independent. In every
case the certified action on printed names sends the sum of two bit
vectors modulo two to the composition of their permutations.

### Counting all order isomorphisms at a given length

**Symmetry totals.** Fix $L\ge 0$. Let $F_L$ count finite-type
Hilbert functions, $U_L$ their distinct orders and $m_L$ the
number of these functions giving a single vertex. Thus $m_1=1$
and otherwise $m_L=P_L+[L\ge2]+[L\ge3]$, where $P_L$ counts ordered
solutions $\binom{n+e}{n}=L$ with $n,e\ge2$. Let $M_L$ count ordered
pairs of functions with isomorphic orders, including the diagonal.
Then
$$
M_L=3F_L-2U_L+(m_L-1)_+(m_L-2)_+ + 2[L=7]+6[L=9],
\qquad x_+=\max(x,0).
$$
Each order of multiplicity $m>0$ contributes $m^2$ pairs, which
equals $3m-2$ for $m=1,2$. Apart from the one-point order, only
the three-vertex chain can have higher multiplicity. It occurs
three times at length 7 and four times at length 9.

Write $c_L(a)=[L\ge6]+[L=10]+[L=12]+a[L\ge12]$.
There are $c_L(2)$ functions with two order automorphisms and
$[L\ge12]$ with eight. All others have a rigid order.

|Sum|All lengths|$L\ge13$|
|---|---:|---:|
|Automorphisms, once per order|$U_L+c_L(8)$|$U_L+9$|
|Automorphisms, once per function|$F_L+c_L(9)$|$F_L+10$|
|Order isomorphisms, over all ordered pairs|$M_L+c_L(11)$|$M_L+12$|

The middle row also counts all isomorphisms preserving the
dimension labels over all ordered pairs. For the three rows,
weight the excess of the group size over one by $1,m,m^2$
respectively. The five-vertex order occurs once for $6\le L<12$
and twice from length 12 on. Each other nonrigid order occurs
at most once per length. This gives all three corrections.

At $L=13$ the 20 functions give 16 orders and 28 matching
ordered pairs. The respective sums are 25, 30 and 40.

### Recovering the Hilbert function

**Recovering Hilbert functions from the counts.** For any proposed
algebra length $L$ and pair $(v,e)$ of numbers of vertices and covers,
one can list exactly the Hilbert functions giving those data, with no
repetitions. The list is empty for impossible triples. In particular
the inversion does not assume the input is realized. It works with
compressed Hilbert functions.

For a one-vertex order the field occurs at length one. At higher
lengths the solutions are the full truncations with positive parameters
$n,r$ satisfying $\binom{n+r}{r}=L$. For a chain of $n\ge2$ vertices
the length must satisfy $L\ge n+2$. For these lengths F2 is
always a solution, with the following possible additions.

| Family | Condition |
|---|---|
| F3 | $n\ge3,\ L=n+\binom{n+1}2$ |
| F4 without tail | $L=2n+1$ |
| F5 | $n=3,\ L\ge7$ |
| First F8 | $n=3,\ L=9$ |
| Second F11 | $n=7,\ L=16$ |

The five-vertex non-chain has the F4 solution at every length $L\ge6$
and the F6 solution at $L\ge12$. Every other occurring non-chain order
at a given length has exactly one solution. All parameters in the table
are determined by the length and the indicated order.

Outside the one-vertex case the sharp maximum is four functions, attained
only for $(L,v,e)=(9,3,2)$. The only triple with three solutions is $(7,3,2)$. In all other cases outside the
one-vertex order there are at most two solutions. The maximum is
two at every length from ten onwards. For $L\ge17$ the
ambiguous orders on more than one vertex are exactly
the three-vertex chain, the five-vertex non-chain, the chain of
$(L-1)/2$ vertices when $L$ is odd, and the F3 chain when F3 occurs.
Thus only logarithmically many finite-type functions can fail to be
determined by $(L,v,e)$, and the proportion determined tends to one.

**Corollary 7.3.** At length $L$
write $U$ for the number of finite unlabelled orders and $F$ for
the number of finite-type Hilbert functions. Let $R$ count functions
determined among these by their order and $B$ count orders represented
by two or more functions. Write $P$ for the number of ordered pairs
$n,r\ge2$ with $\binom{n+r}r=L$, and put
$\delta=[L=7]+2[L=9]$. Then
$$
R+B=U,\qquad F=U+B+P+\delta .
$$
Indeed the one-vertex order has $P+2$ preimages from length three
onwards. The other excesses beyond two are exactly the two small
exceptions. Each unique order accounts for one function.

For $L\ge17$, put $q=[8L+9\text{ is a square}]$. Then
$$
B=3+[L\text{ odd}]+q,\qquad F-R=P+2B.
$$
In particular only three to five orders can be ambiguous at any
such length. Both bounds occur. Since $P\le 2\log_2 L$ and $F$ is
asymptotic to $5L/4$, the proportion $R/F$ tends to one.
The exact equality for $R$ also eliminates the Pascal-pair term.
Consequently the number of recoverable functions can be evaluated
by divisions with remainder and a single perfect-square test.

More sharply $5L-21\le4R\le5L-4$ for $L\ge17$. The two
endpoints occur at lengths 65 and 28 respectively.

**A direct formula for the modality-one count.** Write
$m=\lfloor(L+1)/4\rfloor$, $o=[L\text{ odd}]$, $d_j=[j\mid L]$.
For $L\ge31$ the number $g_L$ of Hilbert functions of modality one
satisfies
$$
g_L+m=L+3+2o+d_3+d_6.
$$
The seven rows A–G give eleven unit progressions, $2+o$ terms of
period two, $d_3+d_6$, and $[L\equiv3\bmod4]$. The three double
denominators contribute $2\lfloor(L-1)/4\rfloor+\lfloor L/4\rfloor-8$.
Combine the last floor with the period-four indicator to get $m$,
then use $\lfloor(L-1)/4\rfloor+m=\lfloor(L-1)/2\rfloor$.
The correction $4g_L-3L$ is
$$
11+((L+1)\bmod4)+8o+4d_3+4d_6.
$$
It equals 20 precisely on multiples of 12. This proves the least
eventual period without enumerating subgroups or initial residues.
Adding the plain finite count also gives the companion's combined
formula without another table.

The finite order count and the companion's modality-one count have
an exact cancellation. For all
$L\ge31$ the number $U_L$ of nonempty finite *orders* and the number
$g_L$ of modality-one *functions* satisfy
$$
U_L+g_L=2L+5+[3\mid L].
$$
The result fails by one at length 30. These are counts of two
different sets and this numerical identity makes no assertion about
any degeneration from one Hilbert function to another.

In fact the two corrections $4U_L-5L$ and $4g_L-3L$ each
have least eventual period twelve, whereas $U_L+g_L-2L$ has
least eventual period three. The first correction equals four
at exactly the multiples of twelve from length sixteen onwards.

### Recognition from one count and two dimensions

**Theorem 7.4.** Suppose
$0<|X(H)|<\infty$. Set $d=L-1$ and let $A_0$ be the unique closed
class. Write $r=\dim\operatorname{Aut}(A_0)$ and $o=\dim O_{A_0}$
in law coordinates. These are the largest automorphism dimension
and the smallest law-orbit dimension on $X(H)$. Then **each** of
$$
(L,V,r),\quad (L,E,r),\quad (L,V,o),\quad (L,E,o),\quad
(V,o,r),\quad (E,o,r)
$$
determines $H$. Here $V$ and $E$ are the numbers of classes and
covers. The last two triples use $d^2=o+r$ to recover the length.
The proof gives an inverse on arbitrary nonnegative integer data and a rejection
test. In particular an isomorphism of Hasse orders preserving just
the two intrinsic dimensions at the closed orbit forces $H=K$.

Use $i=V$ or $i=E+1$, and $k=r-d$. The field and F1 are picked out by
$i=1$, and $r=nd$ determines $n$ if $d>0$. For $i>1$ the test
$k=i(i-1)$ recovers F2. The test $k\ge i(i-1)+2$ recovers F3.
In the other rows the only variable-parameter comparisons involving
$d$ are F4 and F10. Their values of $d-2k$ are $-2,-3,\ge-2,-9$
in order. In the first F4 case $i=k-1$, in the last $i>k$.
The remaining rows have a fixed pair $(i,k)$ for each count, with
the possible overlap of F11a and F4 with no final ones at $(E+1,k)=(10,11)$ separated
by length. The proposed answer must reproduce all three inputs.

This is sharp even when the presentation dimension $p$ of $A_0$ is
available. A subset of $\{L,V,E,o,r,p\}$ determines every finite-type
Hilbert function if and only if it contains a count ($V$ or $E$)
and at least two of $L,o,r$. The four pairs below agree on each
maximal insufficient subset.

|Functions|Common data|
|---|---|
|$(1,2,2,2)$ and $(1,2,2,1,1)$|$(L,o,r,p)=(7,26,10,2)$|
|$(1,1,1)$ and $(1,2)$|$(V,E,L,p)=(1,0,3,0)$|
|$(1,1)$ and $(1,2)$|$(V,E,o,p)=(1,0,0,0)$|
|$(1,2)$ and $(1,1,1,1,1)$|$(V,E,r,p)=(1,0,4,0)$|

Even excluding singletons, each of $L,o,r$ alone can be insufficient
given the entire order. Two-vertex chains occur twice at length five.
The three-vertex chains of $(1,3,1)$ and $(1,2,2,2)$ both have $r=10$
and $p=2$. The four-vertex chains of the stretched function with four
generators and eight trailing ones and of $(1,4,9)$ both have $o=120$.

## 4. A common lemma for a one-dimensional layer

Suppose $h_d=1$ for $1\le d\le e$, where in this section $d$ denotes a
degree. There exists $x\in\mathfrak m$ with $x^d\notin\mathfrak m^{d+1}$.
Every such $x$ gives $\mathfrak m^i=(x^i)$ and $h_i=1$ for $d\le i\le e$.
With $K=\mathfrak m\cap\operatorname{Ann}(x^{d-1})$ one has
$$
\mathfrak m=(x)+K,\qquad K\mathfrak m^d=0,\qquad
K\mathfrak m^{d-1}\subseteq\mathbb C x^e.
$$
The functional $\lambda$ defined by $x^{e-1}y=\lambda(y)x^e$
on $\mathfrak m$ has kernel $K+\mathfrak m^2$. If $d<e$, then
for every $i\ge d$ and every $y_j\in\mathfrak m$,
$$
y_1\cdots y_i\equiv\lambda(y_1)\cdots\lambda(y_i)x^i
   \pmod{\mathfrak m^{i+1}}.
$$
The hypothesis $d<e$ is essential for this last assertion.

**Generalisation to local rings.** Let $(R,\mathfrak m,\kappa)$ be
any commutative local ring. If $I$ is an ideal, $d\ge 1$, $I^d$
is principal and $I^{d+1}\ne0$, there exists $x\in I$ with
$I^i=(x^i)$ simultaneously for every $i\ge d$.

Take $I=\mathfrak m$ and write $G_i=\mathfrak m^i/\mathfrak m^{i+1}$.
Assume only that $\mathfrak m^d$ is finitely generated,
$\dim_\kappa G_d=1$ and $\mathfrak m^{d+1}\ne0$. There is a nonzero
$\kappa$-linear form $L$ on $G_1$ with $L(\bar x)=1$. The simultaneous
generators are exactly the $y\in\mathfrak m$ with $L(\bar y)\ne0$.
For $i\ge d$ with $\mathfrak m^i\ne0$, $[x^i]$ is a basis of $G_i$
and the symmetric multiplication map on $G_1$ is
$$
\mu_i(v_1,\ldots,v_i)=\left(\prod_j L(v_j)\right)[x^i].
$$
The kernel is intrinsic, given by
$\{\,\bar y:y\mathfrak m^{i-1}\subseteq\mathfrak m^{i+1}\,\}$.
This requires neither a coefficient field nor a characteristic
assumption. In $\kappa[u,v]/(u^2,v^2)$ the terminal product of
type $(1,2,1)$ is never pure, and in characteristic two every
element of the maximal ideal has square zero.

## 5. Executable guarantees

For an arbitrary list of natural numbers the calculator distinguishes
the empty, continuum and nonempty finite cases. In the last case the
displayed labels biject with unmarked classes. The displayed edges
are exactly the covers and their reflexive transitive closure gives
degeneration. The two lists have no duplicates. The lengths query
returns exactly the possible maximal chain lengths in increasing order
and the rankability flag. Classification uses actual algebras, their
representatives and both directions of the orbit-closure calculation.

**Multiplication tables.** The calculator recovers an algebra
from every vertex, including vertices distinguished by more than their
dimensions. For $d=\sum_{j\ge1}H_j$ use an ordered basis
$e_0,\ldots,e_{d-1}$ of the radical. A table consists of $d$ and the
nonzero integer coefficients $c_{ijk}$ for $0\le i\le j<d$, $0\le k<d$,
with
$e_i e_j=\sum_k c_{ijk}e_k.$
Products in reverse order follow by commutativity. Adjoin a unit to
obtain the full algebra. A table represents a class if **some** basis
of its radical realizes every one of these identities simultaneously.
The finite-diagram labels admit computable tables
representing their specified classes, with distinct labels giving
nonisomorphic algebras. The sparse data are sufficient on their own.
To read a product, order the two indices, look up each coefficient in
the list, and use zero for a missing triple. The resulting full table
realizes the same class. Every closed class for an arbitrary function
also admits such a table by its monomial description. These statements
concern isomorphism over $\mathbb C$. More precisely, if $S$ is a table representing $A$, then $A$ contains
a unital $\mathbb Z$-subalgebra $L$ with basis $1,e_0,\ldots,e_{d-1}$
and products read from $S$. Multiplication induces an isomorphism of
$\mathbb C$-algebras
$\mathbb C\otimes_{\mathbb Z} L \longrightarrow A,\qquad
c\otimes x\longmapsto cx.$
No assertion about uniqueness of
integral forms or preservation of the Hilbert function after reduction
modulo a prime is required.

For a finite-type function, the least orbit dimension occurs precisely
at the unique closed class. Its derivation space has the largest
dimension. The query `summary? H` gives the labels and three dimensions
of this class and of the unique class of largest orbit dimension,
together with the vertex, edge and component counts, the number of
drops greater than one, the maximal chain lengths and whether the
boundaries are equidimensional. It does not enumerate the intermediate
classes. It returns `none` for all other inputs.

The query `dimensions? H` returns a table exactly in the nonempty
finite case. Its vertices carry the three dimensions described above
and its arrows carry the orbit-dimension differences. Forgetting the
numbers gives exactly the printed lists of vertices and arrows.

At length $\ell$ the queries `Length.Maxima.answer .classes` and
`Length.Maxima.answer .covers` give the maximum and all attaining
functions for the chosen statistic, without duplicates. A form
stores a prefix followed by the indicated numbers of twos and ones.
At length zero the maximizing list is empty and the value is zero.

For **every** input, `closedCount H` is the cardinality of the set of
closed classes and `closedList H` lists them without repetition. The
list is empty for an invalid function. Each entry is a lexicographically
sorted list of distinct standard monomials, represented as sorted
lists of variable indices starting at zero. In particular the empty
word is the unit. The proof gives an isomorphism between the quotient
by the complementary monomial ideal and a representative of the
corresponding unmarked class. For every input, `closedDimensions H`
adds the presentation-orbit dimension, the law-orbit dimension and
the dimension of the derivation space to each entry. Removing those
three numbers gives precisely `closedList H`, in the same order.

For every list $H$, `closedProfile H` is the strictly increasing list
in $p$ of pairs $(p,k)$ for which exactly $k>0$ closed classes have
presentation dimension $p$. Thus the multiplicities sum to
`closedCount H`. Finite-type inputs use the single minimal class.
For a quadratic layer of size $q$, the word calculation merges equal
quadruples of weight, dimension and initial run lengths for the two
bits. Complementing bits preserves the dimension, so one can compute
with the smaller of $q$ and $N_2(n)-q$. If that weight is $r<n$,
the first $n-r$ bits are forced zeros. Their entire contribution is
$(n-r)(r-z)$, where $z$ is the initial zero run of the remaining word.

For every list $H$, `sharpCount H` gives the finite number of classes
with presentation dimension $n-1$ using truncated subtraction. It uses
the two threshold tests above when $n\ge2$ and the function is not full.
The count is zero for invalid input and for full truncations with
$n\ge2$. The field and one-variable truncations contribute one apiece.

The text parser, JSON and CSV encoding, Python programs and rendered
figures are outside the Lean proofs.
