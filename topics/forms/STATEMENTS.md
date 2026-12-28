# Linear systems in Lean

[Paper II](../../paper/geometry.pdf) · [Topic guide](README.md) · [Notation and classification](../../lean/STATEMENTS.md) · [Proof locations](../../lean/README.md)

- [Full prefixes and orbit dimensions](#full-prefixes-and-orbit-dimensions)
- [Incidence estimates](#incidence-estimates)
- [Stabilizers and finite tests](#stabilizers-and-finite-tests)
- [Binary diagrams](#binary-diagrams)
- [Markings and descent](#markings-and-descent)
- [Order reconstruction](#order-reconstruction)
- [Quartic calculations](#quartic-calculations)

## Full prefixes and orbit dimensions

**Dimension of a full terminal layer.** For a full-growth profile with
$q$ surviving dimensions and $r$ relations in the final layer,
every nonempty normalized presentation chart of the entire locus
is an affine linear image of an affine space of dimension $qr$, with
an affine linear inverse on its image. In particular the presentation
dimension of the locus itself is $qr$. Given one point $a$ in the
chart, its top layer $W$ splits as $R\oplus K$, with $R$ the plane of
relations at $a$ and $K$ the kernel of projection onto $R$ along the
marked lifts. The other points in the chart are exactly the graphs
of linear maps from $R$ to $K$.

**A bound on every terminal orbit.** For any $n\ge1$, $d\ge2$,
$q\ge1$ and $r\ge0$ with $q+r=N_d(n)$, write $D=\dim\mathfrak m$.
These profiles are exactly the well-formed sequences with last
degree at least two for which each positive power of the maximal
ideal of the full truncation has dimension $r$ more than the
corresponding tail sum through degree $d$. For every class $A$,
\[
 p(A)\le\min(qr,n^2-1),\qquad
 \dim\operatorname{Aut}(A)\ge n(D-n)+1,\qquad
 \mu(H_q)\ge\max(0,qr+1-n^2).
\]
Here $p(A)$ is its presentation orbit dimension. On the last layer
only the linear part of a generator change acts. Rescaling it by
$s\ne0$ multiplies its action by $s^d$, leaving the plane invariant.
The matrices having one entry equal to $1$ thus suffice. On pure
powers the action is polynomial in the entries. Extending the action
by the identity on a fixed complement of the last layer gives a
linear map pulling back the correct ideal. On a quotient chart its
coordinates only require inverting the frame determinant. This gives
the bound $n^2-1$ on each chart. The second assertion uses
$p(A)+\dim\operatorname{Aut}(A)=nD$. For the third, a level of
constant $p$ has the full dimension $qr$ because the locus is a
finite union of such levels. In particular finite type requires
$qr<n^2$. For $(1,4,10,1)$ this gives $p\le15$, automorphism
dimension at least $45$ and modality at least $4$.

**The terminal trichotomy.** With the same hypotheses,
including $r=0$, the first two positive thresholds are exact. Thus
\[
\begin{array}{c|ccc}
 &qr<n^2&qr=n^2&qr>n^2\\ \hline
 \mu&0&1&\ge2
\end{array}
\]
In particular the numerical criterion for finite type is an
equivalence. Up to exchanging $q,r$, the complete lookup is

| Range | $(n,d,\min(q,r))$ | Diagram | Classes | Covers |
|---|---|---|---:|---:|
| $qr<n^2$ | $(n,d,0)$ | point | 1 | 0 |
| | $(n,2,1)$ | rank chain | $n$ | $n-1$ |
| | $(2,3,1)$ | binary cubic chain | 3 | 2 |
| | $(3,2,2)$ | ternary pencil | 8 | 9 |
| $qr=n^2$ | $(3,2,3),(4,2,2),(2,3,2),(2,4,1),(3,3,1)$ | infinite | continuum | continuum |

To check exhaustiveness take $1\le q\le r$ and use
$kN_d(n)\le qr+k^2$ for $k\le q$, obtained by multiplying
$(q-k)(r-k)\ge0$. For $d=2$ and $q\ge2$, setting $k=2$
forces $n\le4$. The case $n=4$ admits only $q=2$ by $k=3$.
For $d\ge3$, $k=1$ gives $N_3(n)\le n^2+1$, hence $n\le3$.
For $n=3$ this forces $d=3$ and $q=1$. For $n=2$ use $q+r=d+1$.

First construct the finite diagrams by the one-sided diagrams and
the annihilator correspondence. This proves the strict cases.
The two binary equalities follow from the orbit calculation below.
The three remaining inputs at equality are the upper estimates for
a net of ternary quadrics, a pencil in four variables and a ternary
cubic. Duality transfers them to the complementary last entries.

**Greatest and maximal classes.** For any $H$ with
irreducible nonempty class space of presentation dimension $b$, put
$P=\max_A p(A)$. The classes with $p(A)=P$ form a dense open set.
They are all maximal. A class is greatest if and only if $p(A)=b$.
For any subfield $k\subseteq\mathbb C$ the parameter counts on this
open set are exactly the integers $m$ with
$$
0\le m\le b-P,\qquad m\le\operatorname{trdeg}_k\mathbb C.
$$
Each positive value occurs on continuum many classes. If $P<b$,
exactly $|k|$ classes on the open set have count zero. This count
tests algebraicity over $k$ and does not force descent to $k$.

Indeed, the Leibniz operator is polynomial in a bilinear law. Its
rank gives the orbit dimension, so lower bounds on the orbit
dimension are open conditions. The dense open set has full family
dimension. A subset of an irreducible family is dense there exactly
when the two dimensions agree, by strict dimension drop for a
proper closed subset. Apply this to singletons to obtain the
greatest-class criterion and apply Theorem 3.1 on the open stratum
to compute the counts.

For $H_q$ the presentation locus is irreducible. Two points admit a
common quotient chart by simultaneous nonvanishing of two determinants.
The line through their coordinates stays in the chart by its affine
description. Hence any two nonempty open sets intersect.

**Largest orbit.** Write $D=\dim\mathfrak m$. Then
$b=qr$ and
$$
P=\min(qr,n^2-1),\qquad b-P=\max(0,qr+1-n^2).
$$
On this open set the dimensions of the automorphism group and the
law orbit are respectively
$$
n(D-n)+\max(1,n^2-qr),\qquad D(D-n)+P.
$$
Consequently $H_q$ has a greatest class exactly for $qr<n^2$.
For $qr\ge n^2$ there are continuum many maximal classes, already
on the open stratum. Over a countable $k$ every $1\le m\le qr+1-n^2$
occurs continuum many times there. In general the availability test
above is exact. Any class using more than $b-P$ parameters lies
outside this open set. The calculation alone does not bound the
modality contribution from smaller orbits.

**Proof of sharpness.** For $qr\le n^2$ use the preceding modality
upper bound. For $qr>n^2$ assume $1\le r\le q$ by annihilator duality,
so $q>n$. Choose an $r$-plane of relations $S$ in the top layer.
Write $T_i=\sum_j t_{ij}x_j$ for the linear part of $D'(x_i)$ for a
derivation $D'$ of the quotient. Necessarily
$$
\sum_i c_i x_i^d\in S\quad\Longrightarrow\quad
\sum_i c_i x_i^{d-1}T_i\in S.
$$
The corrections of order at least two disappear above the cutoff,
and $d$ is invertible. We force $t_{ij}=a\delta_{ij}$ using only
these implications. A derivation is determined by the generator
images, now in a space of dimension at most $1+n(D-n)$. Subtracting
from $nD$ gives $P\ge n^2-1$.

* **A line or two generators.** If $r=1$ or $n=2$, then $d\ge3$
  and $q\ge n^2-1$. Include $F=\sum_i x_i^d$ and choose the other
  $r-1$ independent relations vanishing on all $e_i$ and
  $e_i+2e_j$ for $i\ne j$. At most $n^2$ linear conditions are
  imposed and $F$ lies outside their common kernel. The variation
  of $F$ must be proportional to $F$ on these samples. On the axes
  all diagonal entries must agree. Subtract the two pure terms at
  each remaining sample to obtain
  $2t_{ij}+2^{d-1}t_{ji}=0$. Exchange $i,j$ to force both entries
  to vanish.
* **$2\le r<n$.** Use diagonal forms with coefficient matrix
  $[I_r\mid B]$. In $B$ take columns $(b,1,\ldots,1)^t$ with
  distinct nonzero $b$. Testing at $e_i+e_j$ and subtracting the
  pure terms gives $c_i t_{ij}+c_j t_{ji}=0$ for every row $c$.
  Distinct columns are independent in pairs. Multiplying each
  column by $t_{ii}$ must preserve the row space. The identity
  block makes each row an eigenvector, and the common nonzero
  final column equates their eigenvalues.
* **$r\ge n\ge3$.** Start with the $(n-1)$-plane spanned by all
  $x_i^d-x_j^d$. Enlarge it inside the common kernel of the $n+1$
  tests $\sum_i G(e_i)=0$ and $G(\mathbf1-e_j)+G(e_j)=0$. The
  kernel has dimension at least $N_d(n)-n-1\ge r$. Apply the tests
  to $G=x_i^{d-1}T_i-x_j^{d-1}T_j$. The first equates the diagonal
  entries. The test omitting $j$ gives $\sum_{k\ne i,j}t_{ik}=0$.
  Thus all off-diagonal entries in each row are equal and their
  common value times $n-2$ is zero.

**Moving a hyperplane.** Write $R=N_{d-1}(n)$, $N=N_d(n)=q+r$,
$m=\min(q,r)$, and $g=\max(0,qr+1-n^2)$. For any subfield
$k\subseteq\mathbb C$ and any class $a$ outside the open set of
largest orbits,
$$
  d_k(a)\le m(N-R).
$$
Consequently
$$
  g\le\mu(H_q)\le\max\{g,m(N-R)\}.
$$
Thus $m(R-m)\ge n^2-1$ implies $\mu(H_q)=g$. With strict
inequality, $d_k(a)=g$ is equivalent to density of the conjugacy
orbit of $a$ over $k$. For example $H=(1,4,10,20,17)$ has
$\mu=291$, while every smaller orbit contributes at most $255$.

Here are ranges obtained directly from this test.

* For $d\ge4$ it suffices that $m<R$. This always holds for
  $d\ge n$, since $dN=(n+d-1)R$. It also holds for one relation
  or one output in any embedding dimension. Indeed $R\ge n^2$
  for $n\ge2$ and $m(R-m)\ge R-1$ for $1\le m<R$.
  The full truncation $m=0$ has one class.
* For cubics in $n\ge3$ variables it suffices that $2\le m\le R-2$.
  Then $m(R-m)\ge 2R-4=n^2+n-4$. This test is strict for $n\ge4$.

**Proof.** We may enlarge the count by taking the prime field as base.
Use duality to put $r=m$. Let $p$ be the presentation orbit dimension.
A presentation ideal of rank $c+p$ exists for $c=d_k(a)$. Its
$r$-plane of relations $S$ has a linear stabilizer of dimension
$s\ge n^2-p\ge2$. Indeed every derivation induces such a linear
field on the generators, with at most $n(D-n)$ additional coefficients
in the square of the radical. All higher corrections disappear on $S$.

Choose a basis $F$ of $S$ with $r^2$ further independent entries,
and a linear field $T$ in the stabilizer contributing another $s$.
In each case independent coordinate projections exist by linear
algebra. A scalar contributes at most one parameter. Write
$\delta_T F=B F$ for the induced derivation on forms. For fixed
$T,B$ the space of solutions has dimension $u\le r(N-R)$. In fact,
choose a linear form $L$ with $L\nmid\delta_T L$, which exists since
$T$ is nonscalar. If every component of a solution is divisible by
$L^i$ for $i\ge1$, the same holds for its derivative. The product
rule and primality of $L$ force divisibility by $L^{i+1}$.
Restriction to $L=0$ is therefore injective.

Select $u$ coefficients determining any solution. Every field
automorphism fixing $T,B$ and these coefficients fixes $F$, hence
the ideal and all its word coordinates. Counting the two descriptions
of the same data gives
$$
 c+p+r^2+s\le n^2+r^2+u,\qquad c\le u.
$$
This proves the bound. The lower estimate for modality is the open
stratum contribution. The strict case follows from the criterion for
dense conjugates.

**Invariant images.** A second bound covers the middle dimensions.
For every integer $l\ge1$ with $2l\le R+1$, a class $a$ off the
open stratum of largest orbits satisfies
$$
  d_k(a)+lm\le qr+\lfloor l^2/2\rfloor.
$$
In particular, $\mu(H_q)=g$ if $lm-\lfloor l^2/2\rfloor\ge n^2-1$.
Together the two bounds give the following cases.

|Degree|Sufficient condition for $\mu=g$|Sufficient condition for $d_k(a)=g$ to imply dense conjugates|
|---|---|---|
|$d\ge4$|All $q,r$|$n\ge3$|
|$d=3$|$n\ge3,\ m\ge2$|$n\ge4,\ m\ge2$|
|$d=2$|$4m\ge9n$|$4m\ge9n$|

For $d\ge4$, use $l=1$ when $m\ge R$. For cubics use $l=2$ when
$m\ge R-1$, since $2m-2\ge n^2+n-4$. For quadrics choose
$l=\lceil n/2\rceil$. The last row is a sufficient range. The
binary theorem below is independent of all three rows.

**Proof.** Use the same maximum-rank presentation and choose a
stabilizing field $T$ with $s$ independent entries over it. On
degree-$d$ forms, $D=\delta_T$ has every eigenspace of codimension
at least $R$ by the one-component hyperplane argument. Starting
with the identity, compose with factors $D-t$ until the nullity
first reaches $l$, taking $t$ an eigenvalue on the current image.
At each step the rank strictly decreases by at most $N-R$, so the
last rank is at least $R-l+1\ge l$. The eigenvalues are algebraic
over the entries of $T$ by finiteness of the spectrum.

Write $A$ for the resulting operator, $W$ for the invariant plane of
dimension $m$, and
$$
 x=\dim AW,\quad y=\dim(W\cap\ker A),\quad
 a'=\operatorname{rank}A-x,\quad b'=\dim\ker A-y .
$$
Thus $x+y=m$ and $a'+b'=N-m\ge m$. First choose $AW$ in
$\operatorname{im} A$. Then choose $W$ between $AW$ and $A^{-1}(AW)$.
These choices cost at most $xa'+yb'$ parameters over the algebraic
closure of the field generated by the entries of $T$. For the second
choice, lift a coordinate basis of the quotient by $AW$ using
normalized generators. Each lift needs just $b'$ further entries.
All automorphisms fixing these data preserve $W$ and therefore the
ideal.

The saving from $m(N-m)$ is $xb'+ya'$. Assume $x\le y$ by
interchanging the two summands. Then
$$
 xb'+ya'\ge xm+(y-x)\max(0,l-x)\ge lm-\lfloor l^2/2\rfloor.
$$
Here $x+a'\ge l$, and $2x(l-x)\le\lfloor l^2/2\rfloor$. As
before the orbit and stabilizer parameters cancel the cost of $T$.
The argument requires neither a classification of nilpotent orbits
nor a normal form for the invariant plane.

**Exact modality in all terminal degrees at least three.** In the
notation above,
$$
 d\ge3\quad\Longrightarrow\quad
 \mu(H_q)=\max(0,qr+1-n^2).
$$
For $d=3$ and $n\ge4$, equality $d_k(a)=g$ characterizes classes
whose conjugates are dense, for every subfield $k$ of $\mathbb C$.
For instance the dual pair $(1,4,10,1)$ and $(1,4,10,19)$ has
modality four. The pair $(1,6,21,1)$ and $(1,6,21,55)$ has
modality twenty.

The extra case in the proof is a single cubic equation in $n\ge4$
letters. The cubic in three letters uses the plane cubic estimate
at $qr=n^2$. Binary subspaces have their own proof below. Write
$N_j(b)=\binom{b+j-1}{j}$. For a nonscalar matrix $T$ on the
letters, write $D$ for its derivation on cubics, $u=\dim\ker(D-tI)$,
and $c_T$ for the transcendence degree of its entries over the
prime field. We prove
$$
                      c_T+u\le N_3(n).
$$
Indeed, choose $T$ generic in the linear stabilizer of a presentation
ideal of maximal rank. A line fixed by $D$ lies in a single
eigenspace. Its eigenvalue is algebraic over the matrix entries and
the line costs at most $u-1$ further parameters. As the stabilizer
dimension is at least $n^2-p$, the count of a class off the open
stratum satisfies
$$
                 d_k(a)+n^2+1\le c_T+u.
$$
Thus $d_k(a)<N_3(n)-n^2=g$. Duality gives the same conclusion
for one output. On the open stratum the maximum count over the
prime field equals $g$.

**Moving pairs.** For an endomorphism $A$ of an $n$-dimensional
complex vector space, there are $b$ vectors which together with
their images give $2b$ independent vectors if and only if
$$
  2b\le n,\qquad \operatorname{rank}(A-sI)\ge b\quad\text{for every }s.
$$
Necessity follows by shifting the images. For sufficiency take
a maximum plane $U$ with $U\oplus AU=S$, $\dim S=2\dim U$.
If $\dim U<b$, the quotient by $S$ has dimension at least two.
The quotient map and its composition with $A$ have pointwise
dependent values by maximality. They are proportional, so after
a scalar shift we have $\operatorname{im} A\subset S$.

For any coordinate hyperplane $L\subset U$, set $R=L+AL$. If the
image is not contained in $R$, pick $z\notin S$ with $Az\notin R$.
The plane $L+\langle z\rangle$ has the same maximal property.
Its span with its image lies in $S+\langle z\rangle\ne V$, so the
scalar shift the second application gives must be zero. Hence
$\operatorname{im} A\subset R+\langle Az\rangle$ by intersecting
with $S$. Thus the image costs at most one coordinate per pair.
The intersection of the spaces $L+AL$ is zero, which gives
$\operatorname{rank} A\le\dim U$ and the required contradiction.

**Cubic coefficients.** Dualizing preserves eigenspace dimensions.
A dual eigenvector evaluated on products of three linear forms is
a symmetric trilinear form $C$ with
$$
 C(Ax,y,z)+C(x,Ay,z)+C(x,y,Az)=tC(x,y,z).
$$
The diagonal determines the eigenvector by pure-power spanning.
For $b$ moving pairs write $V=W\oplus AU$ with
$W=U\oplus Z$ and $AZ\subset W$. This follows by taking
$W$ complementary to $AU$ and containing $U$, then $Z=W\cap A^{-1}W$.
Prescribe the restriction to $W$, the alternating entries on
$AU\times U\times Z$ and the entries $C(Au_i,u_j,u_l)$ with
$j<i$ and $j\le l$. For $b=2,3$ these use respectively
$$
 N_3(n-2)+n-2,\qquad N_3(n-3)+3(n-6)+8
$$
values. To check uniqueness, subtract two solutions. Apply the
equation to triples in $U$ and to triples with one or two entries
from $Z$ to deduce $C(V,W,W)=0$. Now $C(Ax,y,Az)$ on $W^3$ is
skew in the first two arguments and symmetric in the outer two.
It vanishes, giving $C(V,V,W)=0$. The equation finishes the proof.

Three pairs already save $n^2$ coefficients. With two pairs one
saves $n^2-n+2$. An eigenspace of $A$ of dimension $h$ gives
$c_T+h^2\le n^2+1$ by recording the image of a scalar shift and
the images of the basis vectors. In the absence of three pairs
with $n\ge6$, one has $h\ge n-2$ for some eigenvalue. If two
pairs are impossible, one has $h\ge n-1$ and hyperplane restriction
saves $N_2(n)$ coefficients. These estimates suffice except for
$n=4,5$ with all eigenspaces of dimension at most one.

In that case normalize one dual eigenvector for each eigenvalue
to take value one on a common vector $v$. The annihilator of a
proper invariant span would contain an eigenvector, so $v$ is
cyclic. Put $v_i=A^iv$. Prescribe just $C(v,v_i,v_j)$ for even
$i$ and $i\le j<n$ with $j\ne i+1$. If earlier rows vanish then
$C(v_a,v_b,y)=(-1)^a C(v,v_i,y)$ for $a+b=i$. This kills odd
rows. For even $i$ with zero diagonal entry, $C(v_a,v_b,v_i)$
for $a+b=i+1$ equals $(-1)^a(a+1)C(v,v_i,v_{i+1})$.
The two endpoints agree by symmetry, so the omitted adjacent entry
vanishes as well. This uses four coefficients for $n=4$ and seven
for $n=5$.

**A direct proof by successive images.** There is a second proof
of the formula in all degrees $d\ge3$. It also gives the strict
boundary estimate for **every** infinite terminal locus in these
degrees, including the plane cubic and binary cubic pencil.
For $qr\ge n^2$ and every subfield $k\subseteq\mathbb C$,
$$
 a\notin\mathrm{topLevel}\ \Longrightarrow\ d_k(a)<g,
 \qquad
 \overline{\mathrm{Aut}(\mathbb C/k)\cdot a}
    =\mathrm{Classes}(H_q)\ \Longleftrightarrow\ d_k(a)=g.
$$
This equivalence does not assume the existence of a class with
$d_k(a)=g$. Existence requires that many algebraically independent
elements over $k$. The proof of `Terminal.Shape.higher_formula`
uses neither the previous peak formula nor the upper bounds of
the modality-one classification. For $qr<n^2$ it uses the
finite terminal orders.

Here is the stronger estimate. Write $N=q+r$. If $a$ has
presentation orbit dimension $p<n^2-1$, there is a nonscalar $T$
and an eigenspace of its induced operator $D$ of dimension $u$ such
that **simultaneously** for $1\le j\le m$,
$$
 d_k(a)+n^2 + j(N-u)-j(j-1)\le qr+c_T .
$$
Thus a uniform inequality $c_T\le j(N-u)-j(j-1)+b$ gives exact
modality for $b\le1$ and strictness for $b=0$. For $p=n^2-1$ use
$d_k(a)+p\le qr$ directly. Equality in this last inequality is
equivalent to density by irreducibility and the dimension of the
family of conjugates. This avoids using the largest-orbit formula
to establish the upper bound.

To prove the estimate, start with the relation plane inside the
space of forms. Repeatedly apply $D-t$ to both spaces, choosing
an eigenvalue of the current ambient restriction. The ambient
dimension drops strictly. Suppose the plane loses $a_i$ dimensions
and its codimension drops by $b_i$. Then $a_i+b_i\le u$ for the
largest eigenspace dimension $u$. Once the new plane is known,
the old plane lies between that image and its inverse image in the
old ambient space. Hence $a_i b_i$ parameters suffice to lift it.
All eigenvalues are algebraic over the matrix field. The sum
$c=\sum_i a_i b_i$ therefore bounds the additional parameters
of the relation plane.

Now $\sum a_i=r$ and $\sum b_i=q$. The difference $rq-c$ is
symmetric in these columns. When $0<r\le q$, there exists an
$i$ with $a_i>0$ and $b_i-a_i\le q-r$. Moving one unit from
$a_i$ to $b_i$ cannot increase that difference. Stop when the
smaller sum is $j$. The remaining cost is at most $j(u-1)$,
so $rq-c\ge j(N-u)-j(j-1)$. Finally, count the parameters
of a maximum-rank ideal and a generic stabilizing matrix as above.

For $d\ge4$, take $j=1$. Hyperplane restriction saves at least
$N_{d-1}(n)\ge n^2$ for $n\ge2$. For cubics with $m\ge2$,
take $j=2$. The saving is at least $2N_2(n)-2=n^2+n-2$.
For a single cubic in $n\ge4$ letters take $j=1$ and use the
moving pairs estimate. The plane cubic takes the same $j$ with
the following three cases.

* An eigenspace of dimension at least two on the letters gives
  $c_T\le6$ and hyperplane restriction gives $u\le4$.
* For a cyclic operator $u\le2$. In the cyclic basis, after the
  first row vanishes, so does $C(v,Av,-)$. Apply the equation at
  $(v,Av,Av)$, $(Av,Av,Av)$ and $(v,Av,A^2v)$ in that order.
  This kills $C(v,A^2v,A^2v)$ as well. Thus $c_T\le8$ suffices.
* If $c_T=9$, the matrix has algebraically independent eigenvalues.
  To see this in any size, take a basis with independent entries
  and assign the diagonal entries as its eigenvalues. Each
  eigenvector is recovered over the algebraic closure of the
  operator entries by prescribing its diagonal coordinate. The
  constructed operator has independent entries and is conjugate
  over the prime field to any other such tuple by a field
  automorphism. A cubic weight determines the unordered triple of
  indices with multiplicity, giving $u\le1$.

In each case $c_T+u\le10$. In particular `[1,3,6,1]` and `[1,3,6,9]`
have modality one directly by this parameter estimate.

## Incidence estimates

**Exact modality for every terminal layer.** Suppose $n>0$ and
$d\ge2$. Up to degree $d-1$ take all monomials on $n$ letters,
then take a nonzero quotient of dimension $q$ in degree $d$, and
zero above it. Put $N=\binom{n+d-1}{d}$ and $r=N-q$. Then
$$
  \mu(H_q)=g=\max\{0,qr+1-n^2\}.
$$
This includes $r=0$. For any field $k\subseteq\mathbb C$ and any
nonempty open $U$ in the quotient topology on classes, the possible counts
$d_k(x)$ with $x\in U$ are exactly the integers $0\le m\le g$
with $m\le\operatorname{trdeg}_k\mathbb C$. The earlier proof on
the largest orbits supplies existence. The new upper bound includes
**all** orbits in $U$.

The Lean statements are `Terminal.Shape.formula`, `atLeast_iff`,
`exact_iff` and `all_open_counts`. For $d=2$ and $qr\le n^2$ the
proof uses `small_exact`, including the ternary net and the
quaternary pencil at equality. Above the square the following
argument proves the bound independently of those upper bounds.
For $d\ge3$ use the preceding proof.

**Quadratic operator estimate.** On the letters let $A=T-(t/2)I$,
$p=\operatorname{rank} A$, $z=n-p$ and
$j=\dim(\operatorname{im} A\cap\ker A)$. Let $D$ be the induced
derivation on quadratic forms, $u=\dim\ker(D-tI)$ and $c_T$ the
transcendence degree of the matrix entries over the prime field.
Then
$$
 2(c_T+2u)+p+j\le 4N+2.
$$
Indeed, evaluating a dual eigenvector on products of letters gives
a symmetric form $B$ satisfying
$B(Ax,y)=-B(x,Ay)$. Squares span, so this evaluation is injective.
For either sign of symmetry let $w$ be the solution dimension.
One can record the operator on a given invariant space with $a$
scalars satisfying
$$
 2(a+2w)\le 2(n^2+n)-
 \begin{cases}
    n-z&\text{for symmetric forms},\\
    n+z&\text{for alternating forms}.
 \end{cases}
$$
Here recording means that an automorphism preserving the space and
fixing the scalars commutes with the restricted operator.

* If $z>0$, record the image and the values on a complement, at a
  cost of at most $2pz$ beyond the operator on the image. Transfer
  $B$ by $(Ax,Ay)\mapsto B(Ax,y)$. This reverses the sign of symmetry.
  The kernel factors through the cokernel and has dimension at most
  $z(z+1)/2$ or $z(z-1)/2$, respectively. The nullity on the image
  is $j\le z$. Applying the symmetric step once more directly at the
  initial space, even for $z=0$, retains the extra $j$ in the estimate.
* If $A$ is invertible and the space is nonzero, take an eigenvalue
  $\alpha$ with multiplicity $h=\dim\ker(A-\alpha I)>0$. Write
  $\ell=\dim\ker(A+\alpha I)$. Pass through the two images using
  $A-\alpha I$ and then $A+\alpha I$. The cost is at most
  $2(n-h)h+2(n-h-\ell)\ell+1$ beyond the final restriction. With
  $P=A^2-\alpha^2 I$ transfer by $(Px,Py)\mapsto B(Px,y)$.
  Its kernel factors through the two opposite quotients, vanishes
  on each separately and has dimension at most $h\ell$.
  The induction inequality uses
  $4h\ell+2\le2h^2+2\ell^2+h+\ell$.

The extra scalar $t/2$ recovers $T$. This proves the estimate.
In particular $c_T+2u\le2N$ for nonscalar $T$.

**Last two dimensions.** Start the successive images with a
largest eigenspace at $t$. Put
$v=\dim(\operatorname{im}(D-tI)\cap\ker(D-sI))$ with $s$ chosen
to maximize this dimension. The proof gives
$$
 4(c_T+u+v)+n\le8N+4.
$$
For $s\ne t$, add the operator estimates. The two centered ranks
sum to at least $n$. For $s=t$, multiplication by a letter
$x\in\ker A\setminus\operatorname{im}A$ induces an injection from
$\ker A/(\ker A\cap\operatorname{im}A)$ into
$\ker(D-tI)/(\ker(D-tI)\cap\operatorname{im}(D-tI))$.
Indeed, substitution modulo $\operatorname{im}A$ kills the shifted
quadratic image and the surviving factor $x$ is a nonzero divisor.
If there is no such $x$ the source is zero. Thus $v+z\le u+j$
and already $2(c_T+u+v)+n\le4N+2$.

For $\min(r,q)=2$, the plane cost is at most
$\max(2u-4,u+v-2)$. The two selected directions either occur
together or in separate layers. For $n\ge5$ this gives
$c_T+c\le qr+1$ where $c$ is the plane cost. For $n\ge9$ it
gives $c_T+c\le qr$. For $\min(r,q)\ge3$, $n\ge4$, reduce to
three directions. If some layer contributes twice then the sum
of the squares of the three multiplicities is at least five,
giving cost at most $3u-5$. Otherwise their cost is at most
$N-3$ and also at most $3u-3$. Since $u+n\le N$, these bounds
give $c_T+c\le qr$ in the original dimensions. As above, a bound
by $qr$ forces a strict parameter drop off the largest orbits.
For example the two complementary five-letter pencils have
modality two and $[1,6,10]$ has modality $75$.

**Removing the two small quadratic upper bounds.** A second Lean
proof, `Terminal.Shape.direct_formula`, now proves the entire
terminal formula independently of the companion modality-one
bounds. The finite side uses finite orders. For $qr\ge n^2$ all
the estimates are by linear operators. In addition to the cases
above, the strict estimate off the largest orbits now includes the
ternary net and all pencils in at least five letters.

For a quadratic operator let $p_t=\operatorname{rank}(T-(t/2)I)$,
$u_t=\dim\ker(D-tI)$, $m_s=n-p_s$ and $k=c_T$. The sharpened bound is
$$
 2(k+u_t+v)+n\le4N+2.
$$
The case $s=t$ was already proved. Suppose $s\ne t$. In the signed
induction, start with the pair $(s-t)/2$ and $(t-s)/2$, even if the
operator also has kernel. With $h=m_s$, $\ell=m_{2t-s}$ and
$F_t=2(k+2u_t)+p_t$, this gives
$$
 F_t + 2(h-\ell)^2 + h+\ell \le 4N+4.
$$
As $h,\ell$ are integers, $2(h-\ell)^2+h+\ell\ge 2h$.
Add $F_t\le4N+2$ and $F_t+2m_s\le4N+4$ to their versions with $s,t$
exchanged. The result is $2(k+u_t+u_s)+n\le4N+3$.
Equality would force $F_t=F_s=4N+2$. For every other letter weight
$w$ with $m_w>0$, the original inequality at $t$ now gives
$m_w=m_{2t-w}=1$. Thus the finite nonempty set of doubled letter
eigenvalues is invariant under reflection about both $t$ and $s$,
hence under a nonzero translation. This is impossible. Use
$v\le u_s$ to finish.

For a ternary net, $N=6$ and $u_t\le3$. The plane cost $c$ satisfies
$c+2\le u_t+v$ except possibly at $u_t=v=2$, when $c\le3$.
Indeed, if the first step removes $a$ and $b$ from the two columns,
then $a+b=u_t$ and
$c\le ab+\min(3-a,3-b)(v-1)$ when $v>0$.
The exceptional case can only cause a problem for $k\ge7$.
But a two-dimensional letter eigenspace implies $k\le6$.
The operator is therefore cyclic, so the next lemma gives
$u_t+v\le3$, a contradiction. Hence $k+c\le9$ and every smaller
orbit has parameter count zero.

**Two shifts of a cyclic operator.** On any number $n$ of letters
a cyclic $T$ satisfies
$$
 \dim\ker((D-sI)(D-tI))=u_t+v\le n.
$$
Take a cyclic vector $x$ and a dual functional vanishing on the
twice shifted image. Its table $P_{ij}$ on the products
$(T^ix)(T^jx)$ is symmetric and determined by its first row.
If that row vanishes and all shorter diagonals have vanished, then
$P_{i+2,j}+2P_{i+1,j+1}+P_{i,j+2}=0$. After alternating signs
the diagonal is an arithmetic progression with both endpoints zero.
The row is a functional on the letters, giving the bound. Neither
argument needs diagonalizability.

**Unique maximizing stratum.** Suppose $qr\ge n^2$. Then
`Terminal.Shape.strict_saving` and `full_dense` give, for all
$d\ge2$ with no exception,
$$
 x\notin\mathrm{topLevel}\ \Longrightarrow\ d_k(x)<g,\qquad
 d_k(x)=g\ \Longleftrightarrow\
 \overline{\mathrm{Aut}(\mathbb C/k)\cdot x}=\mathrm{Classes}(H_q).
$$
The class must have presentation-orbit dimension $n^2-1$ to reach
$g$. Consequently for $D=\dim\mathfrak m$ the dimension inequality
$$
 \dim X_j\ge j+g
 \quad\Longleftrightarrow\quad j=n^2-1+(D-n)D
$$
picks out one law-orbit stratum (`unique_stratum`). In modality one
the complement of this stratum in the set of classes is finite
(`smaller_finite`). Otherwise some smaller stratum would contain
infinitely many classes and have strictly positive excess.

**The four-letter pencil.** This is the last case in the strict
estimate. Write $u=u_t$, $v\le u$ for the second drop at $s$,
and $k=c_T$ for the matrix parameter count. Here $N=10$.
We need $k+u+v\le18$.

* For a cyclic operator, $u+v\le4$. Suppose $k\ge15$. Once the
  doubled letter eigenvalues $S$ are recorded, the matrix needs
  at most twelve more scalars. Indeed the step with kernel dimension
  $h$ saves $h^2$ against the dimension difference of two matrix
  spaces, and the savings sum to at least four. Thus $S$ has at
  least three elements. If $u\ge2$, the weight $t$ has two distinct
  representations as a sum of letter eigenvalues. To see this, peel
  any unmatched nonzero eigenvalue of the centered operator. This
  costs no form coefficients. On the remaining space of dimension
  at most three, two solutions require a nontrivial centered kernel.
  A second unmatched eigenvalue would leave dimension at most two,
  admitting at most one solution by cyclicity. So besides the center
  itself a matched pair must occur. If there were no unmatched
  eigenvalue, the three distinct letter eigenvalues already give
  two pairs.
* The subset of $S$ paired under reflection about $t$ now has
  at least three elements. Fixing all but one member determines
  the remaining one via the midpoint, so $k\le15$ and $|S|=4$.
  The letters have an eigenbasis and a second drop at $t$ is zero.
  Two different weights with two representations each would determine
  $S$ from only two members. Indeed the two reflected subsets cannot
  coincide, so one has exactly three members, determined by two.
  The second contains the remaining member and determines it as well.
  Thus $k\le14$ in that case. These inequalities imply the desired
  bound.
* For a noncyclic operator, any weight with $k+2u\ge19$ has
  $m_t\ge2$ by the opposite-pair inequality. No other center can
  satisfy this bound. Two such centers would exhaust all four
  letters and the opposite of the second about the first would
  be missing, contradicting that same inequality. At $s=t$,
  $k+u+v\ge19$ forces both kernel and image of the centered
  operator to coincide in dimension two. The image plane and
  the map from the quotient to that plane give $k\le9$, and
  $u\le4$.
* For $s\ne t$, a failure forces $k+2u=20$. If $m_t=3$ then
  $k\le8$, $u\le6$, $v\le3$. If $m_t=2$, then $k\le13$, $u\le4$,
  hence $u=4$ and $k=12$. Equality reflects the doubled spectrum
  about $t$. Removing the pair with multiplicities $m_t$ and
  $m_{2s-t}$ in the estimate at $s$ shows that $u_s\ge3$ would
  require both $s$ and $2s-t$ to be doubled letter eigenvalues.
  Together with $t$ and their reflections that would require five
  distinct letters. Thus $v\le2$, completing the strict bound.

**The Hasse diagram in terminal modality one.** Let $qr=n^2$ and let
$P$ be the set of classes. Define, using only the order,
$$
 J=\{b:\#\{a:b<a\}=\infty\},\qquad
 T=\{a:a\ \text{maximal},\ P_{<a}=J\},\qquad E=P\setminus T .
$$
Here infinite includes every uncountable cardinal. The marked
subposet $(E,J)$ determines $P$. Both $E$ and $J$ are finite lower
sets, $J\subseteq E$, and $T$ has the cardinality of $\mathbb C$.
Keep every arrow of $E$. Add $|\mathbb C|$ mutually incomparable
vertices, each with arrows exactly to $\max J$. A vertex has
infinitely many incoming arrows iff it lies in $\max J$. In this
case the sources are cofinite. Every vertex has a finite strict
lower set. See `Terminal.Shape.finite_exceptional`, `one_incoming`,
`CofiniteDiagram.cover_iff`.

The proof uses the unique maximizing stratum. Every infinite
subset of $P$ meets one stratum in infinitely many points,
hence has dimension at least that stratum's orbit dimension
plus one in law space. This forces the largest stratum and
full dimension. Irreducibility gives density. Thus the proper
closed subsets are exactly the finite lower sets. A constructible
set is finite or cofinite. Only finitely many $b$ have any class
strictly above them. For each such $b$ the strict upper set is
constructible. Outside the union of the finitely many exceptions
to the respective finite or cofinite alternatives, the strict
lower set of every maximal class is $J$.

Every isomorphism between two such orders consists uniquely of a
marked isomorphism of the finite parts and a bijection of the
remaining vertices. These are exactly the homeomorphisms of the
quotient spaces. If any exist, their number is $2^{|\mathbb C|}$
(`CofiniteDiagram.allIsos`, `Terminal.Shape.one_classification`,
`one_equiv`, `one_isos`).

For labelled diagrams use $T^*=T\cap\mathrm{topLevel}$ and
$E^*=P\setminus T^*$. Again $E^*$ is finite. All its classes,
including every arrow target, have models over a single finite
extension of any chosen $k\subseteq\mathbb C$. Indeed the set is
stable under all field automorphisms, so all its classes have
parameter count zero. Take the compositum of fields of definition
of finitely many algebraic tables. In contrast $|k|$ members of
$T^*$ already have a $k$-model. For every $a$ with positive
parameter count over $k$,
$$
 a\longrightarrow b \quad\Longleftrightarrow\quad
 \text{infinitely many classes have an arrow to }b .
$$
See `regular_models`, `irregular_field` and `generic_arrows`.

**Elementary subdiagrams and finite tests.** Continue with $qr=n^2$.
Use the language with the partial order, directed covers, and one
predicate for each law-orbit dimension. A subset $S\subseteq P$
with the induced structure is elementary exactly when
$$
 E^*\subseteq S\qquad\text{and}\qquad S\text{ is infinite}.
$$
Indeed $T^*$ is a single family of interchangeable vertices.
An omitted witness can be exchanged with a fresh vertex of $T^*\cap S$,
fixing finitely many parameters. Conversely an elementary subdiagram is
infinite, so it contains some $y\in T^*$. A vertex belongs to $T^*$ iff
its orbit dimension and strict lower set agree with those of $y$.
Thus $E^*$ is a finite set definable over $y$ and lies in $S$.
In particular the classes with a $k$-model give an elementary
subdiagram iff all the exceptions have $k$-models. A single finite
extension of $k$ works even for every subset containing its model
classes.

For sentences of quantifier depth at most $m$, keep $E^*$ and
**any $m$ distinct vertices of $T^*$**. This is a finite lower
set, so its actual Hasse diagram is the induced one. The added
classes may all have $k$-models. For a finite tuple naming a set
$B\supseteq E^*$ and a finite $S\supseteq B$, agreement for all
formulas of depth at most $m$ with that tuple is equivalent to
$|S|\ge |B|+m$. One fresh vertex per quantifier suffices. Necessity
uses only equality, by asking for $m$ pairwise distinct vertices
outside $B$. The sharpness claim is for **named** exceptions.

See `Terminal.Shape.elementary_iff`, `models_elementary`,
`elementary_field`, `finite_sample`, `sample_iff` and the general
transfer lemma `Diagrams.bounded_transfer`.

**Minimum tests for both binary quartics.** For $H=(1,2,3,4,q)$
with $q=1,4$, the two remainders coincide. They form the diamond
on $P,T,D,R(-27/64)$ with $P$ at the bottom. The marked lower set
is $\{P,T\}$. All other $R(t)$ cover only $T$. The minimum number
of vertices of an induced subdiagram agreeing on **every sentence**
of quantifier depth at most $m$ is
$$
 0\quad(m=0),\qquad 3\quad(m=1),\qquad m+3\quad(m\ge2).
$$
We allow the empty induced substructure, as in Lean. At depth
one use $P,T,R(\infty)$. From depth two on, take the diamond
and $R(0),\ldots,R(m-2)$. At the last quantifier, if all $m-1$
ordinary vertices have already been selected, the tuple consists
entirely of maximal-dimensional classes. The remaining formula
has depth zero, so it sees only equalities among the entries.
The top of the diamond can supply the last distinct class.
Conversely the three dimension predicates force at least
$1,2,m$ distinct vertices at their respective dimensions as
soon as $m\ge2$. The lower bound holds even for subsets that
are not lower sets.

With the four vertices of the diamond named, use it together
with $R(0),\ldots,R(m-1)$, omitting the extra list at $m=0$.
The sharp bound becomes $m+4$. All these samples are lower
sets with explicit integral tables. See `TerminalQuartic.test_spec`,
`named_iff`, `panel_optimal`, `both_panels` and `panel_row`.

**Compressed terminal reports.** Give either $(n,d,q)$ with
$n>0,d\ge2,1\le q\le N_d(n)$ or the full coefficient list $H$.
The compressed input requires no expansion. The length is
$L=\binom{n+d-1}{d-1}+q$, and $r=N_d(n)-q$. Write $D=L-1$.
The largest presentation and law orbits and the smallest dimension
of the unital automorphism group occur on the same dense open set.
Their respective dimensions are
$$
 P=\min(qr,n^2-1),\qquad P+(D-n)D,\qquad nD-P.
$$
For the first equality there is now a direct deduction from
the exact modality. The inequality $qr-P\le\mu$ combined with
$P\le\min(qr,n^2-1)$ forces equality. This argument does not need
the explicit construction of a plane with scalar stabilizer.

The report counts classes and covers. In the infinite cases both
cardinalities equal $|\mathbb C|$. Otherwise it uses the terminal
orders from the finite proof. At positive modality only the reported
law dimension can attain the maximum excess. See
`Terminal.Shape.direct_peak`, `Terminal.Query.accepts_iff`, `agreement`,
`ask_correct`, `read_correct`, `Correct.automorphism` and `Correct.attainment`.

**Two distinct quadratic weights.** Let $T$ act on the $n$
letters and $D$ on quadrics by the product rule. Put
$k_T=\operatorname{trdeg}_k k(T)$ and $u_t=\dim\ker(D-t)$.
For every pair $s\ne t$,
$$
 k_T+u_t+u_s\le n^2+2.
$$
No assumption on the size, spectrum or diagonalizability of $T$
is needed. The proof in `Terminal.Quadrics.distinct_cost` uses
only successive images and two reflections.

Let $m(z)=\dim\ker(T-z/2)$, $S=\{z:m(z)>0\}$ and
$L_c=\sum_{z\in S}(m(z)-m(2c-z))_+$. The unmatched points of
a finite set under either reflection have the parity of its size
minus the indicator of the center. A nonempty set cannot be
invariant under both reflections since their product is a nonzero
translation. Consequently the sum of the two gap counts is at
least the number of centers present, and at least two if neither
center is present.

First record $s,t$. If some point is still undetermined, record
it and remove all the newly determined points. Both reflections
respect this partition, and the removed part has at least two
gaps. Apply the parity bound to each higher level set of $m$.
Summation gives a set $Z$ of scalars fixing $s,t$ and the spectrum,
with $2|Z|+m(t)+m(s)\le L_t+L_s+4$.

For $c=t,s$, the image induction for symmetric and alternating
balanced forms gives $k_T+2u_c+L_c\le n^2+|Z|+m(c)$.
At opposite shifts with nullities $a,b$, specifying the operator
saves $a^2+b^2$ scalars, twice the form dimension costs at most
$2ab$, and the loss changes by at most $|a-b|\le(a-b)^2$ in
the required direction. At the center the sign alternates and
the nullities decrease. Add the two estimates. See
`loss_record`, `pinned_budget` and `pinned_cost`.

**Repeated weights and a uniform terminal proof.**
Write $D$ for the product-rule action of $T$ on quadrics. Set
$u=\dim\ker(D-t)$ and $v=\dim(\ker(D-s)\cap\operatorname{im}(D-t))$.
For every $n$, every subfield $k$ and all $T,t,s$,
$$
  \operatorname{trdeg}_k k(T)+u+v\le n^2+1+[s\ne t].
$$
The distinct-weight proof is above. For $s=t$ center the letter
operator at $t/2$, calling the resulting operator $A$. The second
dual kernel, of dimension $u+v$, injects into pairs of symmetric
bilinear forms $P,Q$ with
$$
 P(Ax,y)+P(x,Ay)=Q(x,y),\qquad Q(Ax,y)+Q(x,Ay)=0 .
$$
Generate the space by chains of $A$ of lengths $l_i$ and roots
$a_i$. Only opposite roots contribute. For distinct chains one
needs at most $2\min(l_i,l_j)$ initial values, with one fewer
for equal lengths at nonzero roots. One chain of root zero needs
only $l_i$ values on its diagonal block.

Indeed set $x_i=(A-a)^ix$, $y_j=(A+a)^jy$ on opposite chains.
If $P(x_i,y)=0$ for all $i$, the recurrence gives
$P(x,y_{j+1})=(j+1)Q(x,y_j)$. At equal lengths this determines
the last $Q$-value. On the diagonal symmetry determines all of
them. The other rows follow by the equations. The bound uses
an injection into these initial values.

Lift generators of a shifted image by extending its chains at
the chosen root by one. Add a basis of the missing part of the
kernel. This gives the required generating family with the correct
geometric multiplicities. A zero-root step with $h$ chains adds
$h^2$ initial values. A pair step with $a,b$ chains adds at most
$2ab$ and saves $a^2+b^2$ scalar entries for the matrix. The two
roots require only one scalar and only when neither survives.
In this last case, if $a=b>0$ the length-one pairs save at least
one value. Otherwise $(a-b)^2\ge1$. Recording the original center
costs one more scalar. This proves the repeated-weight bound.

**Reduction to two directions.** With the largest drop first and
the largest remaining drop second, the transfer of units in the
two columns above preserves both bounds. For $q,r\ge2$ it gives
$$
 c+2N\le qr+\max(2u,u+v+2).
$$
For $n\ge4$ the two-weight bound and $k_T+2u\le2N$ now give
$k_T+c\le qr$ in one step. For the ternary net retain the
cyclic estimate when $k_T\ge7$. This gives a common proof of
the exact terminal modality and the strict boundary. See
`Terminal.Quadrics.two_drops`, `Coordinates.Leading.plane`,
`Terminal.Shape.uniform_formula`, `uniform_boundary` and
`uniform_dense`. The dependency test excludes the earlier special
proofs for pencils and triples as well as the companion upper bounds.

**The cubic pencil $H=(1,2,3,2)$.**
For a generating pair $x,y$ take the four columns of $x^3,x^2y,xy^2,y^3$
in a basis of $\mathfrak m^3$. Write $p_{ij}$ for the minors, numbered
from zero. Combine them into a signed binary quartic
$$
 (a,2b,3(c+k),c-k,2d,e)=(p_{01},p_{02},p_{03},p_{12},p_{13},p_{23}).
$$
The coordinates $Q=(a,b,c,d,e)$ are in binomial notation and
$I=ae-4bd+3c^2=3k^2$. A substitution $g$ on the two generators
acts on the pair by $(Q\circ g,(\det g)^2 k)$ up to a common scalar.
For $a=1$ the coefficient pairs of $xy^2$ and $y^3$ on $x^3,x^2y$
are $(k-c,2b)$ and $(-2d,3(c+k))$. Every valid nonzero point gives
exactly one complex isomorphism class. Every class occurs.

| Vertex | $(a,b,c,d,e;k)$ | Immediate specializations | Presentation dimension |
| --- | --- | --- | --- |
| $P$ | $(1,0,0,0,0;0)$ | none | 1 |
| $T$ | $(0,0,0,1,0;0)$ | $P$ | 2 |
| $D_\pm$ | $(0,0,\pm1,0,0;1)$ | $P$ | 2 |
| $R_\infty$ | $(1,0,0,1,0;0)$ | $T$ | 3 |
| $R_t$, $t\in\mathbb C$ | $(t,-3/4,0,1,0;1)$ | $T$ and, for $t=\pm1$, $D_\pm$ | 3 |

The law dimension is $35+p$ and the automorphism dimension is
$14-p$ at presentation dimension $p$. The incoming valencies in the
five rows are $3,|\mathbb C|,1,0,0$. The arrow relation has parameter
dimension one. The four classes outside the family and $R_\infty$ all
have integral models. The field of moduli of $R_t$ over $K\subseteq
\mathbb C$ is $K(t)$ and it admits a model over that field. It admits
an integral model precisely if $t$ is rational. In this case the
formulas give a sparse integral table. Uniqueness concerns the label
for the complex class, without classifying its different integral forms.

The proof uses arbitrary pairs in the radical and two arbitrary linear
observations on their products. Thus the four closed tests on
$k$, $J+tk^3$, $ce-d^2$ and $e^2b-3edc+2d^3$ apply to radical-law
specializations, where $J=ace+2bcd-ad^2-b^2e-c^3$. Conversely the
polynomial arcs use one fixed shear and the normalization
$(1,b,ac,a^2d,a^3e;ak)$. See `BinaryPencil.diagram`, `covers`,
`law_dimensions`, `hasForm_iff` and `integral_labels`.

**The quartic quotient of the cubic pencils.**
For a pencil $A$ as above let $A^\vee$ be its complement under the
canonical last-layer polar pairing. Forgetting $k$ gives a
continuous open and closed surjection $\pi$ to the classes with
profile $(1,2,3,4,1)$. Its fibers are precisely $\{A,A^\vee\}$.
For both $\diamond=\le$ and $\diamond=\lessdot$,
$$
 \pi(B)\diamond\pi(A)\iff B\diamond A\ \text{or}\ B\diamond A^\vee.
$$
Indeed, if the two coefficient pairs of $xy^2,y^3$ are $(u,v)$
and $(w,z)$, in the dual generators $y,-x$ the new pairs are
$(-z/3,v)$ and $(w,-3u)$. Thus $k$ changes sign, interchanging
$D_+$ and $D_-$ and sending $R_t$ to $R_{-t}$. The fixed classes
are $P,T,R_0,R_\infty$. The parameter on the quartic is
$s=-27/(64t^2)$, with $0$ and $\infty$ interchanged. The map
preserves the transcendence degree of a class. For $s\in K^\times$
a lift has a model over $K$ precisely if $-27/(64s)$ is a square
in $K$. For instance $R_{27/64}$ has an integral model while neither
of its lifts $R_i,R_{-i}$ has a real model.

The exceptional set upstairs is the inverse image of the
quartic diamond, namely $P,T,D_\pm,R_{\pm1}$. The common strict
lower set is $\{P,T\}$. In the language with order, covers and
orbit dimension labels an induced substructure is elementary
exactly when it is infinite and contains the six exceptions.
With all six named, a finite substructure containing them agrees
on every formula of quantifier depth at most $m$ precisely when
it has at least $m+6$ elements.

The rational calculator takes the two rows of the actual product
matrix. Its answer exists exactly at rank two. Equal labels mean
the same complex algebra, and every accepted answer realizes both
input rows in suitable coordinates. The normal form, its dual, the
unsigned class, the dimensions and both sets of neighbours are
certified by the theorems in `CubicPencilClassifier.lean`,
`CubicPencilReport.lean`, `CubicPencilOutputs.lean` and `CubicPencilDual.lean`.

**Plane cubics.**
For $H=(1,3,6,9)$ one cubic relation determines a class. For
$H^\vee=(1,3,6,1)$ the same labels apply to the cubic product by
polarity. Up to a linear change of variables and a nonzero scalar
the complete list is
$$
 \begin{array}{llll}
 P=z^3,&D=x^2z,&L=x^2z+z^3,&F=xyz,\\
 G=x^2z+yz^2,&S=xyz+z^3,&C=x^2z+y^3,&
 W_t=C+Ayz^2+Bz^3 .
 \end{array}
$$
Here $(A,B)\ne(0,0)$, $t=[A^3:B^2]\in\mathbb P^1$. Use $(1,0)$
at infinity, $(0,1)$ at zero, and $(t,t)$ elsewhere. The nodal
member $N=W_{-27/4}$ is equivalent to $xyz+y^3+z^3$.
The seven fixed labels and $N$ are precisely the singular cubics.

For a cubic $f$ put $h=H(f)=\det(\partial^2 f)/24$. The identity
$$
 H(f+sh)=h-si f+s^2(i h-3j f)+s^3(i^2 f/3+j h)
$$
has $(i,j)=(A,B)$ on $W_t$, $(-1/48,-1/864)$ on $F,S$, and
$(0,0)$ otherwise. Under $f\mapsto c f\circ g$ the pair acquires
the factors $(c\det g)^4,(c\det g)^6$. On comparing the coefficients
of $s,s^2$, the functions $i f$ and $j f^2$ are polynomial in
evaluations of $f$. Thus a target with nonzero pair requires a
source with the same projective invariant $[i^3:j^2]$. Among the
three labels of invariant $-27/4$, the triangle is proportional
to its Hessian and the node has a unique singular point. In the
zero fiber $H(G)$ is a triple line and $H(C)$ a double line with
a transverse line. The remaining three Hessians vanish. Their
polar ranks and singular sets separate the three binary types.

See `TernaryCubic.unique_normal_form`, `eight_singular`, `classes`,
`outputs` and `specialization_key`.

## Stabilizers and finite tests

**Stabilizers of terminal relation spaces.**
Let $R\subseteq\operatorname{Sym}^d V$ be the degree-$d$ relations,
$A$ the corresponding algebra, $\dim V=n$, and let $D_T$ extend
$T\in\operatorname{End}V$ by the Leibniz rule. With a presentation fixed,
$$
 \operatorname{Der}_{\mathbb C} A\simeq
 \mathfrak s_R\oplus\operatorname{Hom}(V,\mathfrak m_A^2),\qquad
 \mathfrak s_R=\{T:D_TR\subseteq R\},\qquad
 p=n^2-\dim\mathfrak s_R.
$$
Indeed every correction of order at least two raises the filtration
by one, so it acts trivially on the last power. Lifting the assignments
to the polynomial ring and descending through the kernel realizes all
choices independently. For $R$ spanned by monomials with exponent set
$B$, the presentation dimension $p$ counts the ordered pairs $(i,j)$
such that
$$
 \exists b\in B,\quad b_i>0,\quad b-e_i+e_j\notin B.
$$
Each such external coefficient of the derivative of $x^b$ is exactly
$b_i T_{ij}$ in the convention $T(x_i)=\sum_j T_{ij}x_j$. A single
monomial involving $m$ distinct variables gives $p=m(n-1)$.
See `Terminal.Flow.derivationCoordinates`, `stabilizer_dimension`,
`monomial_dimension` and `single_monomial`.

**The plane cubic order.**
The full specialization order is the same on the two sets of
classes. List the levels from bottom to top as
$$
 \{P\},\quad\{D\},\quad\{L\},\quad\{G,F\},\quad\{C,S\},\quad W_t\quad(t\in\mathbb P^1).
$$
For distinct vertices there is a specialization exactly when the
level strictly decreases and the target either has zero invariant
pair or retains the source parameter. The covers are
$$
 W_t\to C,\quad N\to S,\quad C\to G,\quad S\to G,F,\quad
 G,F\to L,\quad L\to D,\quad D\to P .
$$
The presentation dimensions by level are $2,4,5,6,7,8$. In the
relation profile the law and automorphism dimensions are
$270+p,54-p$. In the output profile they are $70+p,30-p$.
The unique cover with drop two is $D\to P$. The five common
specializations are $P,D,L,G,C$. The order recognizes smoothness
as maximality with precisely this strict lower set. Thus
$E^*=E$ is the set of all eight singular types. An induced
subdiagram is elementary precisely when infinite and containing
the eight. With these named, a finite subdiagram containing them
is exact at depth $m$ precisely when its size is at least $8+m$.

The Lean proofs are `TernaryCubic.diagram`,
`dualDiagram`, `edge_list`, `Panel.drop`, `Panel.elementary_iff` and
`Panel.named_test`.

**Plane cubic descent and recovery.** Over a subfield $k\subseteq\mathbb C$,
put $t(v)=t$ on $W_t$ with $t$ finite, including the node, and put
$t(v)=0$ elsewhere. This convention only records the field.
For either profile the field of moduli is $k(t(v))$, and the class
has a model over that field. It has a $k$-model exactly when
$t(v)\in k$. The parameter count is one precisely for transcendental
$t(v)$ and zero otherwise. The eight singular classes admit integral
models. The classes admitting a $k$-model form an elementary
subdiagram. These statements concern complex isomorphism classes.
They do not classify the forms of a fixed object over $k$.

For a nonzero rational cubic $f$, sample the three coordinate vectors,
the sums and differences $e_i\pm e_j$ for $i<j$, and $(1,1,1)$.
These ten values determine every ternary cubic. At each point $x$
use the exact identity
$$
  x_j\partial_i f(x)=
  \tfrac{x_j}2\bigl(f(x+e_i)-f(x-e_i)-2f(e_i)\bigr).
$$
The row rank of $f$ and the nine infinitesimal changes, evaluated
on this grid, equals the projective orbit dimension plus one.
More generally this holds for a single relation in any degree
with any injective linear sampling map. The elimination proof
computes over $\mathbb Q$ and identifies the result with the rank
over $\mathbb C$.

At the first nonzero sample let $z=f(x)$, $h=H(f)(x)$ and
$P(s)=H(f+sH(f))(x)$, with $H$ the Hessian determinant divided
by $24$. The relative invariants in the preceding identity are
$$
  i=\frac{P(2)-P(-2)-8(P(1)-P(-1))}{12z},
  \qquad
  j=\frac{2izh-z(P(1)+P(-1)-2h)}{6z^2}.
$$
The dimension and $[i^3:j^2]$ (undefined if both vanish)
recover the label, even on every singular stratum. The rank
alone distinguishes $P,D,L$ and detects the regular family.
At projective ranks six and seven the undefined invariant
distinguishes $G$ from $F$ and $C$ from $S$, respectively.

The calculator rejects exactly zero and is complete for the
classes admitting integral models. Every rational label has a
canonical input that returns the same label. The certified report
includes the dimensions, smoothness, both valencies and the full
sets of complex neighbours. Comparing labels decides isomorphism,
specialization and covers on both profiles. See
`TernaryCubic.definition_fields`, `Input.probe_spec`, `Input.answer`,
`Input.Label.readback`, `Input.same_class` and `Input.Reports.compare`.

**Integral tables from a ternary cubic.** Take any nonzero rational
coefficient vector $c$ in the order $x^3,x^2y,x^2z,xy^2,xyz,xz^2,
y^3,y^2z,yz^2,z^3$. Clear denominators to obtain $d=Dc$ with
$D>0$. Write $p$ for the first nonzero coefficient index and $u_i$
for the cubic monomials. Start both radical bases with $x,y,z$
and $x^2,xy,xz,y^2,yz,z^2$.

* For the relation profile $(1,3,6,9)$ append $u_i/d_p$ for $i\ne p$.
  A product giving $u_i$ for $i\ne p$ has coefficient $d_p$ in
  that position. A product giving $u_p$ has the nine coefficients
  $-d_i$.
* For the output profile $(1,3,6,1)$ append one vector $w$.
  The product giving $u_i$ is $(6/m_i)d_iw$, where $m_i=1,3,6$
  is the multinomial coefficient of $u_i$. In particular the cube
  of $ax+by+cz$ has coordinate $6D f(a,b,c)$.
* Products of total degree at least four vanish. The two tables
  have ranks $18$ and $10$ and represent the two reported classes.

The underlying basis criterion works in any embedding dimension.
A family of $\dim\mathfrak m$ radical vectors containing the generators
and closed under multiplication up to linear combinations spans the
radical. This follows by induction on positive monomials, so there
is no separate independence calculation.

For any single relation $z$ in degree $d$, its polar quotient
admits a nonzero $w\in\mathfrak m^d$ satisfying
$L_y^d=z(y)w$ for every linear form $L_y$ with coefficients $y$.
The proof uses the annihilator of the relation and works in any
embedding dimension. See `Terminal.Paired.powers_coordinate`,
`IntegralTable.of_quotient`, `TernaryCubic.Input.tables_iff`,
`Input.Label.all_relations` and `Input.Label.all_outputs`.

**Eventual minimum without parameters.** Take any terminal profile
of modality one. In the same language of order, covers and predicates
for each law orbit dimension, put $e=|E^*|$ and let $b$ count the
members of $E^*$ of largest orbit dimension. Call that dimension the
top level. Assume $m\ge b+2$ and that each other dimension occurs at
most $m$ times. For any finite induced substructure $S$, agreement on
all sentences of depth at most $m$ is equivalent to
$$
 E^*\subseteq S,\qquad |S|\ge e+m-[b>0].
$$
This is sharp among arbitrary subsets. A minimizing lower set can
use ordinary classes defined over any prescribed subfield of $\mathbb C$.

Indeed, counting up to $m$ at each dimension forces every lower
level and at least one ordinary top. Write $L(x)=\{z:z<x\}$.
The full diagram satisfies “for every top $x$ there are $b$ distinct
tops $y$ with $L(y)\ne L(x)$”, of depth at most $b+2$. Applied to
an ordinary top in $S$, it forces all exceptional tops. At depth $m$
one can ask for $m-1$ distinct tops with identical strict lower sets.
There are more than $b$ of them, so one is ordinary, and then all
are ordinary since $S$ contains every lower level. When $b=0$ use
the count of $m$ tops directly. Conversely, if $b>0$, the last
unused ordinary top can be replaced by an exceptional top whenever
the preceding $m-1$ choices exhausted the ordinary sample. At this
point only atomic comparisons among tops remain.

See `Terminal.Shape.depth_iff`, `minimum_depth`, `bounded_models`,
`Diagrams.Tests.avoid` and `Diagrams.Tests.repetitions`.

**Sharp plane cubic tests.** For each of $H=(1,3,6,1),(1,3,6,9)$
the minimum is $0$ at depth zero, $6$ at depth one and $m+7$
at depth $m\ge2$. At depth one use the chain $P,D,L,G,C,W_0$,
one class per dimension. From depth two on, a finite set works
iff it contains the eight singular classes and at least $m-1$
smooth classes. Each lower dimension has at most two classes.
At depth two the assertion that every vertex of presentation
dimension seven lies strictly below another vertex forces the
node, the unique vertex above the secant. Counting two tops now
requires a smooth class too. Higher depths follow from the general
theorem with $b=1$. With all singular classes named, the minimum
is $m+8$ for every $m$. Use consecutive smooth parameters starting
at zero in both constructions. The samples are lower sets and carry
both integral multiplication tables.

See `TernaryCubic.Panel.tests_iff`, `TernaryCubic.Input.optimal`,
`named` and `integral_sample`.

**Sharp cubic pencil tests.** For $H=(1,2,3,2)$ the minimum
is $0,3,6$ at depths $0,1,2$ and $m+5$ at depth $m\ge3$.
Use $P,T,R_\infty$ at depth one. A subset agrees at depth two
iff it contains $P,T,D_+,D_-,R_1,R_{-1}$. Indeed two tops are
required, and $T$ is the only middle class that can lie below
both. Each top misses some middle class, and each middle class
needs a strict upper bound. Starting with one missed $D$ forces
its matching $R$, which misses only the other $D$. Conversely
all tops admit the same atomic comparisons with a second class.
After a fixed first choice, either $R_1$ or $R_{-1}$ can replace
a missing ordinary top in the second move, preserving all relations.

For $m\ge3$ a finite test must also contain at least $m-1$
ordinary tops. Ask for $m-1$ distinct tops with identical strict
lower sets. As both $D$'s are present, no exceptional top can
occur among two or more such vertices. This bound suffices by
the last-move argument. With the six named, the sharp bound
is $m+6$ at all depths. For the additional classes use $R_t$
with consecutive integers starting at two.

See `BinaryPencil.tests_two_iff`, `tests_many_iff`, `Sample.optimal`,
`Sample.named` and `Sample.integral`.

**Reading the cubic samples.** `BinaryPencil.Sample.panel_row` and
`TernaryCubic.Input.panel_row` verify that every printed label has all
of its ambient targets in the sample, exactly once. They verify the
orbit dimensions, derivation dimensions and integral models at the
same labels. In the plane case the same sample serves both profiles.

## Binary diagrams

**Forms on terminal loci.** For every terminal $H_q$, the largest
orbits admitting a finite free $\mathbb Z$-model are dense. If $qr\ge n^2$,
every nonempty open contains, already among the largest orbits,
exactly $|k|$ complex classes admitting a $k$-model and countably
infinitely many admitting an integral model. More generally the same
$k$-model count holds in the intersection of fewer than $|k|$ nonempty
open sets. In a word chart project its affine graph onto independent
coordinates. The inverse commutes with field automorphisms, so inputs
from $k$ give a presentation over $k$. Choose a common input by fixing
one coordinate at a time, avoiding finitely many values per polynomial.
Individual class closures are proper. If fewer than $|k|$ classes
occurred one could add the open complements of all their closures.
The upper bound follows from the count-zero level. For integral models
use the equivalence with rational descent by clearing the radical table.

**Exact binary modality.** For any irreducible $X(H)$, outside the
open set of largest orbits one has $d_k(A)+p(A)<b$. Positive count
forces a nonclosed orbit, so $p(A)\ge n$ by the monomial lower bound.
Consequently
$$
 b-P\le\mu(H)\le b-\min(P,n+1)
$$
with natural-number subtraction, and equality with $b-P$ whenever
$P\le n+1$. In particular
$$
 \mu(1,2,3,\ldots,d,q)=\max(0,q(d+1-q)-3)
 \qquad(1\le q\le d+1,\ d\ge2).
$$
There is also a proof using just orbit dimensions. More generally,
suppose there are finitely many classes in each dimension $j<m$.
The stratum of dimension $P$ orbits contributes $b-P$. Every other
nonempty stratum has dimension at most $b-1$ and contributes zero if
$j<m$. Hence
$$
  b-P\le\mu(H)\le b-\min(P,m+1).
$$
In particular we need no finiteness assertion at $j=P-1$. Here we
may set $m=n$ since there are only finitely many closed classes and
nonclosed orbits have dimension at least $n$.

For the binary calculation choose $r\le q$ by duality. When $qr<4$
the finite diagrams suffice. For $qr\ge4$ it remains to produce one
orbit of dimension three. If $q\ge3$ the Fermat construction above
applies even at $qr=4$. Otherwise $q=r=2$ and $d=3$. Take
$$
 S=\langle x^3-y^3,\ x^2y\rangle.
$$
Write $Tx=ax+by$ and $Ty=cx+ey$. Reduction of $T(x^2y)$
gives $cx^3+2bxy^2=0$ in the quotient. The two monomials are a
basis, so $b=c=0$. Then $T(x^3-y^3)$ gives $a=e$. Thus $P=3$ and
the two bounds coincide. This proves the binary formula without any
modality-one estimate.

For $(1,2,3,4,5,3)$ this gives $P=3$, $b=9$ and $\mu=6$. Over a
countable field there is one dense orbit of six-parameter classes
under field automorphisms. At every smaller parameter count there
are countably infinitely many such orbits meeting every nonempty
open subset of the largest-orbit stratum.

**The Hasse diagram of binary forms in every degree (Theorem 5.1).** Fix
$d\ge 2$. The two Hilbert functions are
$$
 (1,2,3,\ldots,d,d),\qquad (1,2,3,\ldots,d,1).
$$
The first has a single relation of degree $d$ and no lower relations,
the second is its last-degree dual. Work in the first presentation.
After a change of generators and rescaling, the relation is
$\prod_{i=1}^d(X+u_iY)$ with each $u_i\in\mathbb C$.
Two lists give the same algebra exactly when the corresponding
unordered multisets of points of $\mathbb P^1$ agree after a
projective linear change of variables.

There is a unique closed class $P$ with one distinct factor and
one class $B_k$ with two multiplicities $(k,d-k)$ for each
$1\le k\le\lfloor d/2\rfloor$. The remaining classes have at least
three distinct factors. For $d\ge 3$ these are precisely the maximal
classes. The complete list of directed covers is
$$
 B_k\longrightarrow P,\qquad
 A\longrightarrow B_k\quad\Longleftrightarrow\quad
 A\text{ has at least three distinct factors and a factor of
 multiplicity }k\text{ or }d-k.
$$
Every maximal chain has two covers when $d\ge 3$ and one for $d=2$.
The presentation orbit dimension is the number of distinct factors
capped at three. The modality is $\max(0,d-3)$. Degrees two and three give chains of two and three vertices, respectively. From degree four on there are continuum many classes of presentation dimension three. At a vertex with at least three distinct factors and multiplicities $m_i$, the number of immediate specializations is the cardinality of $\{\min(m_i,d-m_i)\}_i$. Repetition of a label contributes only once.

For the closure test, work first with ordered factors. The equalities
of coincident points have to persist. The condition that some nonzero
linear endomorphism sends each source vector into the line of the
corresponding target vector is closed by a rank test. An invertible
endomorphism identifies the configurations. A singular one sends all
vectors outside its kernel to a single point. At most one source
point can lie in the kernel and its copies must stay together. To
pass these obstructions to unordered configurations, separate the
finitely many orderings of the proposed target, multiply over the
permutation group and express the symmetric polynomial in elementary
symmetric functions. These are regular in a normalized monic chart.
For the converse, contract all points except one in a diagonal
one-parameter family, or contract every point to get $P$.

For the dimension calculation, the two-generator lemma supplies a
generator with nonzero $d$-th power on the single-output side. The
rank of the first-order relations there is at least one and at most
three. The scalar direction on the two-dimensional tangent space
acts trivially on projective forms. The ambient bound also gives
an upper bound of $d$. Since each proper specialization strictly
lowers dimension, every value on a maximal chain of $\min(3,d)$
vertices is forced. The classes below the top dimension are
finite in number, so the top dimension stratum has full presentation
dimension $d$. In the general argument, if the ambient dimension is
$D$ and the orbit dimensions are bounded by $m\le D$, finiteness
of the classes of dimension $<m$ implies modality $D-m$.

**All valencies for terminal binary forms.** In the two diagrams
of Theorem 5.1 the pure power has $\lfloor d/2\rfloor$ incoming
arrows and no outgoing arrow. At $B_k$ the only outgoing arrow
goes to the pure power. The number of incoming arrows at $B_k$ is
$$
\begin{cases}
0 & d-k=1,\\
1 & d-k=2,\\
|\mathbb C| & d-k\ge3.
\end{cases}
$$
Indeed if a block of size $k$ leaves two factors, they must
represent two more distinct points. Any such ordered triple
is projectively equivalent to any other. A block of size
$d-k=2$ cannot give an extra source when $k<2$.
If at least three factors remain, fix points $0,1,2$ of the
projective line and vary the fourth point with multiplicities
$k,1,1,d-k-2$. A fixed projective orbit meets this family only
finitely often because an ordering fixes the first three images.
At a vertex with three or more distinct points there is no incoming
arrow. The number of outgoing arrows is the number of distinct
smaller block sizes.

We will also use a finite test for projective matching. Given an
ordered triple of pairwise distinct entries $a,b,c$, put
$$
  [F_{a,b,c}(t)]=[(t-b)(c-a):(t-a)(c-b)].
$$
This sends the triple to $[1:0],[0:1],[1:1]$. Two ordered
lists with such a triple are projectively equivalent exactly
when the normalized pairs agree projectively at every index.
For fewer than three points matching the partition of the
indices into equal blocks suffices. For unordered lists we can avoid a search through all
permutations. Fix a source triple, and for each ordered triple of
distinct values in the target compare the multisets of the normalized
coordinates, including the point at infinity. A match is equivalent
to isomorphism of the complex algebras for either of the two Hilbert
functions. This works over *any* coefficient field embedded in
$\mathbb C$. If two such split multisets
are projectively equivalent over $\mathbb C$, they admit an
equivalence over the coefficient field. With at least three distinct
points, each particular projectivity matching the lists is already
defined over that field. A target with $s$ distinct roots requires
at most $s(s-1)(s-2)$ multiset comparisons. For two or fewer roots
the multiplicities alone suffice.

For a multiset with at least three distinct roots, the number of
successful ordered target triples with target equal to source
counts its projective symmetries. Here a symmetry is a permutation
of the **distinct** points, induced by a projectivity and preserving
multiplicities. Three images determine such a permutation, so the
count ignores permutations of repeated copies. It need not equal
the order of the automorphism group of the local algebra.

We recover all matched tuples, including those with fewer than three
distinct roots. With a source triple $a,b,c$ and a matching target
triple $x,y,z$, put $U=(t-b)(c-a)(z-y)$, $V=(t-a)(c-b)(z-x)$.
The corresponding target value is $(xU-yV)/(U-V)$. Its denominator
cannot vanish at any entry. With at most two distinct values, assign
one target value to the first block and one to its complement,
retaining just the assignments with the right equality pattern and
target multiset. Thus comparing the two lists returns all permutations
of the support induced by projectivities with multiplicities respected.
For repeated points the method never enumerates all relabellings of copies.

**From projective to affine configurations by marking one factor.**
Take a terminal relation $\prod_{i=1}^d(X+u_iY)$ or its dual,
with $d\ge2$. For each distinct value $a$ among the $u_i$ set
$$
  G_a(z)=\prod_i(1+(u_i-a)z).
$$
Its degree is $d-m_a$ where $m_a$ is the multiplicity of $a$. In
homogeneous coordinates this is the substitution $(X,Y)=(1-az,z)$.
Apply the affine normalization of the long scalar tails to $G_a$,
retaining a list of $d+1$ ordinary coefficients with zero padding.
Denote the resulting vector by $C_a$. For any fixed multiplicity
$m$, the finite set of these vectors for $m_a=m$ is an invariant,
possibly empty. The same holds for the set obtained using all
distinct values.

Two classes are equal exactly when their sets using all values
intersect. In fact, one may choose any single source point. The
test is whether its vector occurs on the target side. Only points
of the same multiplicity need be tried. A projectivity taking the
marked points to each other becomes affine after moving the marks
to infinity. Conversely, homogenizing the same normalized polynomial
to degree $d$ recovers both original classes. This includes zero
remaining degree, when the relation is a pure power.

The vectors commute with field automorphisms. Every field containing
the coordinates of one vector is a field of definition, for both
the relation and the output algebra. If a multiplicity is attained
at just one distinct point, its vector generates the exact relative
field of moduli over every base field and both algebras descend to
it. The same conclusion holds if all the points of some occurring
multiplicity yield the same vector.

**Degree bounds and coefficients of the invariant.** Choose any
predicate on multiplicities that is satisfied by at least one
point, and let $S$ be the set of resulting normalized vectors.
Write $M$ for the relative field of moduli. For each $x\in S$,
$M(x)$ is a common field of definition of degree at most $|S|$
over $M$. Indeed its degree is exactly the number of conjugates of
$x$ over $M$, all of which are among the vectors of $S$.
For multiplicity $m$ the bound is at most the number of distinct
points of that multiplicity, hence at most $\lfloor d/m\rfloor$.
Two choices give the same vector exactly when a projective symmetry
of the multiset sends one mark to the other.

Encode each vector as $x(Z)=\sum_j x_j Z^{\nu(j)}$ for any fixed
ordering $\nu$ of the $d+1$ coefficient positions. Put
$$
   R(T,Z)=\prod_{x\in S}(T-x(Z)).
$$
The degree in $T$ is $|S|$ and that in $Z$ is at most $d|S|$.
These coefficients generate $M$ over the base field, even if no
mark is distinguished. They determine the algebra on either side
of the duality. Indeed $R$ recovers $S$, and an automorphism
preserves the class if and only if it fixes every coefficient of
$R$. Descent to $M$ itself follows when $|S|=1$.


**One equation over the field of moduli.** Let $N=|S|$. Choose the
first nonnegative integer $a$ for which the $x(a)$ are distinct.
Such an $a$ exists with $a\le dN^2$. Put
$$
   D(T)=\prod_{x\in S}(T-x(a)).
$$
This monic separable polynomial of degree $N$ is defined over $M$.
For each coefficient position $j$ interpolate the polynomial $L_j$
of degree less than $N$ with $L_j(x(a))=x_j$. It too is defined over
$M$. Each root $t$ recovers one marked vector $(L_j(t))_j$. Its
field is exactly $M(t)$, so adjoining any root gives a model for both
dual diagrams. A root in $M$ suffices for descent to $M$. This
is a sufficient test on marked models. Unmarked descent does not
require preserving a particular mark.

**Forgetting the mark in the two binary diagrams.** Fix $d\ge2$,
$0\le n<d$, and $e>n+2$. Delete the zero polynomial $O$ from
the long-tail diagram of $(1,2,\ldots,n+2,1^{[e-n-1]})$.
Homogenize a nonzero polynomial to degree $d$, thereby adding the
point at infinity with multiplicity $d-\deg F$. Forget which
point was added. The result is a well-defined map to either terminal
binary diagram in degree $d$.

The image consists precisely of configurations with a point of
multiplicity at least $d-n$. Over a configuration, the fibre is the
set of such choices of mark modulo the projective symmetries of the
configuration. Thus the map is surjective for $n=d-1$.
It sends $B_0$ to the pure power. For $1\le j\le n$ it sends $B_j$
to the two-point class indexed by $\min(j,d-j)$. An affine class
of degree $r$ with at least two distinct finite roots has outgoing
indices $r$ and the multiplicities of its finite roots. Folding
these indices by $j\mapsto\min(j,d-j)$ gives precisely the outgoing
indices of the image, since the added point has multiplicity $d-r$.

In particular every cover between nonzero affine classes maps to a
cover. Conversely **every** cover out of the image lifts to a cover
out of the specified affine source. The same is true for arbitrary
specializations. For $n=d-1$ the entire terminal diagram is recovered
in this way, including its order. A choice of lifts for a comparable
pair is needed. Two independently chosen lifts need not be comparable.

The presentation dimension of the affine source exceeds that of
the terminal image by the constant $e-(n+2)+1$. Proper specialization
is thus preserved. Field automorphisms commute with the construction.
The relative field of moduli of the unmarked class sits inside that
of its lift with finite degree bounded by the size of the fibre.
Their algebraically closed fields of definition and their parameter
counts are equal over every base.

**Simultaneous incoming arrows in a terminal binary diagram.**
Let $D$ be either diagram of degree $d\ge2$. Use the complex
order or retain any intermediate set of vertices containing
those split over $k$ and contained in the algebraic vertices over
$k$. Prescribe a subset $J\subseteq\{1,\dots,\lfloor d/2\rfloor\}$.
Count classes with at least three support points covering every
$B_j$ for $j\in J$. For $J\ne\varnothing$ the support condition
is automatic. Put $w=\sum_{j\in J}j$ and $s=|J|+d-w$.

* There are no such classes if $w>d$ or $s<3$.
* For $w\le d$ and $s=3$ there is exactly one. It splits over
  the prime field and admits an integral model.
* For $w\le d$ and $s\ge4$ the number is exactly $|k|$.
  In both nonempty cases the dimension of the family of complex
  classes in class coordinates is $s-3$, and the realizable
  parameter counts are precisely the available ranks up to $s-3$.

Indeed choose one block for each label. These are distinct, each
costing at least its label. Every other block costs at least one.
This proves the bound $s$ on support. Take one block of size $j$
per label and $d-w$ singleton blocks. Equality of the bound forces
this very pattern, so triple transitivity proves uniqueness at
$s=3$. For four or more points, moving one coordinate with the other
points fixed gives the cardinality. Normalizing three points accounts
for the three parameters lost to projectivity.

**The order determines the terminal binary degree.**
The two terminal binary diagrams in degrees $d,e\ge2$ over
$k,L\subseteq\mathbb C$ are order-isomorphic exactly when
$d=e$ and either $d\le3$ or $|k|=|L|$. This holds for any of the
intermediate subdiagrams above. In the full complex diagrams
take $k=L=\mathbb C$.

The least vertex has $m=\lfloor d/2\rfloor$ upper covers.
If $m\ge2$, in degree $2m$ their last two labels have a unique
common upper cover. In degree $2m+1$ every distinct pair has
infinitely many. For $m=1$ the two orders are chains of lengths
two and three in vertices. Once the degree is known, profile
cardinalities give the rest.

**Comparing a terminal binary order with a long scalar order.**
Let $d\ge2$, $n\ge0$, $e>n+2$. A terminal binary diagram of degree $d$
is order-isomorphic to the scalar diagram of degree bound $n$
exactly for $(d,n)=(2,0)$ or $(3,1)$. This holds over arbitrary,
possibly different base fields. There is one upper cover of the
scalar bottom, forcing $\lfloor d/2\rfloor=1$. Its number of upper
covers then gives $n=d-2$. Conversely both orders are chains on $d$
vertices in those cases.

**The sharp degree threshold.** The forgetful map is surjective
exactly for $d=n+1$, and injective exactly for $d\ge2n$.
Simple roots test surjectivity. If $d<2n$, $z^n$ and $z^{d-n}$
have the same image. If $d\ge2n$ two eligible points must be
equal halves, interchangeable by a projectivity. Thus for
$d\ge2n$ the map gives an order isomorphism onto the indicated
lower set. It preserves arrows, drops of presentation dimension,
fields of moduli over every base, and existence of models over
each subfield and over the integers.

**The field carried by a mark.** Without the threshold assumption,
each eligible chart has field of moduli over $k$ exactly
$k(v_i)$, where $v_i$ is the normalized marking vector. Over
any subfield $L$ the chart has a model precisely when all entries
of $v_i$ lie in $L$. A model of the chart therefore gives both
unmarked models over the same field, with no extension. At or
above the threshold the stabilizers for the field action agree
in both directions, so the unmarked model also gives the chart.

**Incoming parameter counts for binary forms.** For $1\le j\le d/2$
and $d-j\ge2$, the possible numbers of parameters of an immediate
source of the two-point class $B_j$ over a subfield $k$ are exactly
the integers $r\le d-j-2$ for which $\mathbb C$ contains $r$ elements
algebraically independent over $k$. The dimension of this family
in the class coordinates is $d-j-2$. For $d-j=1$ it is empty.

Indeed take $n=d-j$. Every source has a mark of multiplicity at least
$j$, so the affine bound $n-2$ applies. Conversely the affine sources
of $[z^n]$ realize every available parameter count up to $n-2$.
Forgetting the mark maps them to sources of $B_j$. Finite fibres and
equivariance preserve the parameter counts. The constructible set of
sources is stable under every automorphism of $\mathbb C$, so its
dimension is the largest parameter count over the prime field.

**Computing with the values at all roots, without splitting.**
Write $P(T)=\prod_i(T-u_i)$ for a monic polynomial of degree $d$,
allowing repetitions. Set $C(Z)=\prod_i(1-u_iZ)=\sum c_j Z^j$ and
$s_j=\sum_i u_i^j$. The two lists determine each other by $c_0=1$,
$s_0=d$ and
$$
  s_{k+1}+\sum_{i=0}^{k-1}c_{i+1}s_{k-i}=-(k+1)c_{k+1}.
$$
Indeed
$-C'=\sum_i u_i\prod_{j\ne i}(1-u_j Z)$.
Compare coefficients after expanding $C/(1-u_i Z)$.

Represent a function on the list by a rational polynomial $v(T)$
reduced modulo $P$. Its sum over the list is the scalar product of
its coefficients with the first $d$ power sums. Apply the recurrence
in reverse to the sums of $v^j$ to compute
$W(Z)=\prod_i(1-v(u_i)Z)$. Let $r=\deg W$. At every nonzero value
$x=v(u_i)$,
$$
 x^{-1}=-\frac{\sum_{j<r}W_j x^{r-1-j}}{W_r}.
$$
Multiplying the square of this expression by $x$ gives the total
inverse, including zero. Hence $1-vv^{-1}$ tests vanishing at each
root simultaneously. All calculations use the coefficients of $P$.
They remain valid at multiple roots, since the assertions are about
values and require no inversion in a nonreduced algebra.

**Simultaneous normalization at all marks.**
For $f(X,Y)=\prod_{j=1}^d(X+u_jY)$ put $q(T)=f(T,1)$.
On the root list of $q$, the coordinate is $V=-u_i$.
Write $U=-V$. The coefficient of $Z^j$ in
$\prod_k(1+(u_k-U)Z)$ is the coefficient of $T^{d-j}$ in $q(T-U)$.
At a mark with multiplicity $m$ the polynomial in $Z$ has degree $d-m$.

To compute its affine canonical vector at every mark, first split the
list according to the last nonzero coefficient. On the piece of degree
$r$ use the centering formula with this value of $r$. During the
weighted normalization split again at each weight according to whether
its coefficient vanishes. On the zero piece the pivot stays unchanged.
On the complementary piece use the ordinary Bézout update.
A test on a function $v$ has selector $E=1-vv^{-1}$, so an active
indicator $M$ gives child indicators $ME,M-ME$. Combine their answers
as $E b_0+(1-E)b_1$. Empty pieces may be discarded. Pointwise induction
on the number of remaining tests proves that the resulting coefficient
arrays read exactly the marked canonical vectors $C_i$.
All branches are computed over the coefficient field, including for
nonsplit forms and coincident marks.

**A finite test over the coefficient field.**
For a nonzero degree-$d$ form with $d\ge2$, make the leading coefficient
one in a direction where the form is nonzero. For each mark $i$, write
$P_i(Z)$ for the polynomial with its normalized coefficient vector.
It has degree at most $d-1$. At an integer $a$ compute
$$
 W_a(T)=\prod_{i=1}^{d}(1-P_i(a)T)
$$
by the preceding root calculations. Keep repetitions. Equality of
the coefficients of $W_a$ at $a=0,\ldots,d(d-1)$ is equivalent to
isomorphism, both for the single relation and for the single output.
These tests work across any two fields embedded in $\mathbb C$,
after transporting coefficients to $\mathbb C$.

Indeed a projectivity permutes all the marked vectors. Conversely,
the known length $d$ and $W_a$ recover the multiset of values, including
zeros. Fix one source mark with polynomial $P$. As $Q$ runs over the
target's distinct marked polynomials, the product
$\prod_Q(P(Z)-Q(Z))$ vanishes at all tested integers. Its degree is
at most $(d-1)$ times the number of distinct target vectors. Hence one
factor is zero and the marked comparison gives an isomorphism.
In particular $s(d-1)+1$ tests suffice if the target has at most $s$
distinct points. No squarefree or separability assumption on the form
is needed.

**Order and neighbours directly from a binary form.**
Use the successful monic chart and let $P$ be its univariate
polynomial. Put $P_0=P$ and $P_{j+1}=\gcd(P_j,P_j')$. The successive
degree differences count points of multiplicity at least $j+1$.
A second difference is the exact number $h_m$ of points of
multiplicity $m$. Thus the coefficient list supplies
$$
 s=\sum_{m=1}^d h_m,\qquad
 J=\{\min(m,d-m):h_m>0\}.
$$
The presentation orbits have dimension $\min(3,s)$ and are maximal precisely
when this is $\min(3,d)$. The outgoing labels are empty at $s=1$,
the pure power alone at $s=2$, and exactly $B_j$ for $j\in J$ at
$s\ge3$. The pure power has $\lfloor d/2\rfloor$ immediate sources.
For a two-point orbit $B_j$, the number of immediate sources is
zero, one or continuum according as $d-j$ is $1$, $2$ or at least
$3$. A class with at least three points has none.

For two forms $F,G$ the first specializes to the second precisely
when they agree by the grid test, or $s_G=1$, or $s_G=2$ and their
sets $J$ intersect. In a cover, $(s_F,s_G)=(2,1)$ or
$s_F\ge3,s_G=2$ with intersecting sets. In particular one may
omit the grid test whenever the point counts or $J$ differ.
If the data agree and $s_G\le2$, they already determine the class. The identical
tests hold on both terminal diagrams.

**A complete invariant with arithmetic meaning.**
Store the preceding grid of characteristic coefficients in order,
including the constant $1$ of each row. The result is a finite list
over the original field. A field embedding carries it entry by entry
to the list of the embedded form. Two nonzero forms of degree $d$
give the same list if and only if their complex algebras are
isomorphic. Thus the list is independent of the shear and of scaling.

For either algebra $A$, let $B$ be the set of entries, viewed in
$\mathbb C$. For every base subfield $k$,
$$
 M_k(A)=k(B),\quad
 K_k(A)=\overline{k(B)}\cap\mathbb C,\quad
 c_k(A)=\operatorname{trdeg}_k k(B).
$$
Indeed the list of the conjugate is the conjugate list. Hence the
stabilizer of the algebra fixes exactly the same data as pointwise
fixation of $B$. This is a computation of the field of moduli.
Existence of a model over that field is a separate descent question.

**Dimension of the immediate sources.**
A nonempty finite source family has dimension zero, and an empty
one has dimension $-\infty$. The only infinite case is $B_j$
with $d-j\ge3$. Its source family has dimension $d-j-2$ by the
marked lift. Here dimension is taken in the constructible coding
of the algebra classes. The calculator reports the empty family
as a missing value and distinguishes it from dimension zero.

**An effective polynomial for the distinct values.**
For a monic polynomial $P(T)$ with root list $(x_i)$, put
$G=\gcd(P,P')$, with any nonzero leading coefficient $g$. Then
$$
  G Q=gP,\qquad
  Q(T)=\prod_{x\in\{x_i\}}(T-x).
$$
Indeed the root multiplicities of $G$ are those of $P$ decreased
by one, down to zero. The two sides have the same leading coefficient.
In particular $Q$ is monic, separable, of degree the number $N$ of
distinct roots, even if $P$ was a power.
Write $P_j,G_j,Q_j$ for the descending coefficients, with zero padding
and $G_0=g$. Then $Q_0=1$ and
$$
 Q_j=P_j-\frac1g\sum_{i<j} Q_i G_{j-i}\qquad(1\le j\le N).
$$
This computes the equation over the coefficient field. It also applies
to the characteristic polynomial of a function on the roots.

**Computing a separating evaluation.**
Let $E$ be the set of distinct marked polynomials of degree at most
$d-1$ and let $s$ bound its cardinality. At most
$\binom{s}{2}(d-1)$ arguments identify any two members of $E$.
One proof uses the product of one difference per unordered pair.
It is a nonzero polynomial of at most that degree.

For $a=0,\ldots,\binom{s}{2}(d-1)$ count the distinct roots of
$\prod_i(T-P_i(a))$ by the gcd degree formula. Choose the first
argument maximizing this count. One can stop when the bound $s$
is reached. The maximum is exactly $|E|$ and the selected evaluation
separates $E$. Thus the squarefree part computed above gives a monic
separable polynomial of degree $|E|$ with one root for each different
marked class. We may take $s$ to be the number of distinct points.

**Recovering a marked model from one root.**
Take the first separating argument $a$ above. Write $x_i=P_i(a)$,
$Q(Z)=\prod_{x\in\{x_i\}}(Z-x)=\sum q_r Z^r$, and $N=\deg Q$.
For a list $(v_i)$ of weights constant on the fibres of $i\mapsto x_i$,
compute the $N$ mixed traces
$$
  M_k(v)=\sum_i x_i^k v_i\qquad (0\le k<N).
$$
For a root $z=x_i$ the coefficients of $Q(X)/(X-z)$ are
$b_k(z)=\sum_{r=k+1}^N z^{r-k-1}q_r$. Thus
$$
  D_v(z)=\sum_{k=0}^{N-1} b_k(z)M_k(v)
        =\#\{l:x_l=z\}\,Q'(z)\,v_i.
$$
Indeed all terms off that fibre vanish. The denominator $D_1(z)$
is nonzero even when several original roots represent the same mark.
With $v_i=[T^j]P_i(T)$ the quotient $D_v(z)/D_1(z)$ recovers the
$j$th coordinate of that mark for every $0\le j<d$. The $d$th
coordinate is zero. All these traces can be computed in the original
degree-$d$ quotient using multiplication and the ordinary trace on the
root list, which retains repetitions.

Consequently the integer $a$, the $N+1$ coefficients of $Q$ and the
$N(d+1)$ trace entries determine the unmarked projective orbit.
They are invariant, since changing projective coordinates merely
permutes the marked vectors, and commute with field automorphisms.
They therefore generate the field of moduli $M$ over any base
subfield. For each root $z$ the field $M(z)$ equals the field
obtained by adjoining all entries of the corresponding marked vector.
Both complementary algebras have models over $M(z)$ and
$[M(z):M]\le N$. Over any subfield containing $M$, a root is equivalent
to a rational marked vector. This tests marked descent. The absence
of such a vector does not rule out an unmarked model.

The first row of the returned array gives the $q_r$ in ascending order.
Each remaining row, indexed by $k=0,\ldots,N-1$, gives $M_k(1)$ followed
by the $d$ coordinate traces. The integer $a$ can be discarded when
testing equality. In fact the roots of the first row correspond
bijectively to all possible normalized marked vectors for the given
algebra, independently of the chart. For any two inputs of the same
positive degree, even one common recovered vector implies
projective equivalence. When $N=1$ the root is $-q_0$, so a model
over the field of moduli follows without solving an equation.

**Returning actual algebras.**
Over any coefficient field $F$ embedded in $\mathbb C$, a supplied
root $z\in F$ of the first row gives the marked vector $v$ by the
formula above. Use the binomial coordinates
$$
    c_j=\frac{v_{d-j}}{\binom d j}\qquad(0\le j\le d).
$$
This full binary form is nonzero and represents exactly the initial
class on the relation side and its dual on the output side. In
particular a rational root gives integral multiplication tables for
both classes by applying the preceding denominator-clearing construction.
When the first row is linear the root, vector, normalized form and the
two resulting tables are uniquely determined by the unmarked class
and the fixed coordinate conventions. In higher degree a chosen root
is part of this construction. The procedure rejects a supplied nonroot.

**Splitting the equation by the multiplicity of the mark.**
For $Y$ as above, let $Q(T)=\sum q_r T^r$ have degree $N$. Put
$$
  D_j(Z)=\sum_{k<N}M_k(v_j)
      \sum_{r=k+1}^N q_r Z^{r-k-1}\qquad(0\le j<d),
$$
where $v_j$ is the weight $[T^j]P_i(T)$ at index $i$. These have
degree less than $N$ when nonzero. At a root of $Q$ their values
are the coordinates of the marked vector multiplied by the same
nonzero denominator. A mark of multiplicity $m$ gives a normalized
polynomial of degree exactly $d-m$. Start at $G_0=Q$ and take monic
gcds and quotients
$$
 G_m=\gcd(G_{m-1},D_{d-m}),\qquad Q_m=G_{m-1}/G_m
 \qquad(1\le m\le d).
$$
Inductively $G_m$ retains exactly the marks of multiplicity greater
than $m$. Thus $G_d=1$, and $Q=\prod_{m=1}^d Q_m$ is a factorization
by multiplicity over the field of moduli. All factors are monic,
separable and pairwise coprime. An absent multiplicity gives $Q_m=1$.
This uses only the table $Y$, independently of the input polynomial.

The degree $N_m$ of $Q_m$ counts marked projective classes with this
multiplicity. It is at most the number of distinct points of that
multiplicity, hence at most $\lfloor d/m\rfloor$. Any root gives
models of both algebras after a simple extension of degree at most
$N_m$. If one $Q_m$ is linear, its root and the resulting model are
already over the field of moduli. Several distinct points can
constitute one marked class.

**At most four support points, with arbitrary multiplicities.**
If the support has at most three points, all markings with a given
multiplicity are equivalent by triple transitivity. For four distinct
points, exchanging two pairs at once preserves the cross ratio,
so this exchange is projective. If some multiplicity occurs at only
one point, it gives one marked class. Otherwise any two points of
equal multiplicity have complementary points of equal multiplicity.
The double exchange shows that every occurring multiplicity then
gives one marked class.

Consequently every nonempty configuration with at most four support
points has a linear multiplicity factor, in every degree. In degree
at most four every occurring multiplicity has this property. Both
terminal algebras descend to their field of moduli over any base
subfield. The linear factors supply explicit representatives, even
when none of the marked points is rational in the original coordinates.
In particular one can obtain integral multiplication tables from
a rational input without adjoining a root.

More generally, if any multiplicity gives a single marked class,
the compact invariant yields an exact test over every subfield $L$.
Either algebra has an $L$-model if and only if every entry of the
table belongs to $L$. Necessity follows from invariance. For
sufficiency apply descent to the field of moduli with base $L$.
The hypothesis on entries says that this field is $L$ itself.
When $L=\mathbb Q$, the linear factor also gives integral models.

**The degree cost of a marking, for any form.**
Let $t$ be the first separating argument, $x_i=v_i(t)$ and let
$L$ contain the field of moduli. The conjugates of $v_i$ over
$L$ are among the vectors of the same multiplicity. The marked
equation has the same action on its roots as on the vectors.
For any two indices
$$
\operatorname{minpoly}_L(x_i)=\operatorname{minpoly}_L(x_j)
\quad\Longleftrightarrow\quad
v_j=\sigma(v_i)\text{ for some }\sigma\in\operatorname{Aut}(\mathbb C/L).
$$
Thus the irreducible factors over $L$ correspond to the orbits
of marked classes, globally or restricted to any collection of multiplicities. The
product for such a collection has coefficients in $L$, even at
an argument that does not separate the markings. The
degree of the factor through $x_i$ is the size of the orbit of
$v_i$. Indeed $L(x_i)=L(v_i)$ and the extension is separable.
This degree divides the degree of every finite extension of $L$
over which that marked representative is defined. It is attained
by $L(x_i)$, which gives both terminal algebras. The least degree
needed for *some* marking is the least degree of an irreducible
factor. These assertions concern markings. A model of the unmarked
algebra may exist over a smaller field.

**Sharpness at five support points.**
Suppose $s\ge5$ distinct affine support coordinates are algebraically
independent over $k$. The multiplicities are arbitrary positive
integers. No nonidentity permutation of the support comes from a
projectivity. Indeed, suppose a point $a$ moves. Choose three other
points avoiding both $a$ and its preimage. Under the permutation all
four images then avoid $a$. Cross-ratio equality is a polynomial
identity after clearing denominators. Independence lets us specialize
$a$ to any of the three other points while leaving the right-hand
quadruple unchanged. This contradicts the equality.

It follows that different support points give different marked
classes. The compact equation has degree $s$ and the factor of
multiplicity $m$ has degree $s_m$, the actual number of points
of multiplicity $m$. In the squarefree case this gives $d$ marked
classes for every $d\ge5$, as against one in degrees two through four.

**Conjugacy and optimality.**
In the same independent configuration let $K$ be the extension of $k$
generated by the coefficients of the monic binary form. Let $M$ be the
field of moduli of either terminal algebra over $k$. We have $M\subseteq K$,
and the displayed form gives both algebras over $K$. A permutation
of the support preserving multiplicities extends to a field automorphism
of $\mathbb C$ over $k$, since the coordinates are independent. It fixes
$K$ and acts by the corresponding permutation of the roots of the
compact equation.

In particular the $s_m$ different roots of any nonconstant multiplicity
factor form a single orbit already over $K$. For any such root $z$ and
any $M\subseteq L\subseteq K$, $[L(z):L]=s_m$. This proves irreducibility
over both $K$ and $M$. Adjoining one root of the smallest nonconstant
factor attains the least possible extension degree for a marked
representative. If every occurring $s_m>1$, neither $M$ nor $K$ contains
a rational marked vector. For $d\ge5$ simple independent points, the
two algebras have models over $K$ but every marked model there requires
an extension of degree at least $d$. Thus the four-point bound for
guaranteed marked descent is sharp.

**A sharp criterion for every multiplicity pattern.**
Fix a nonempty list of weights, of total degree $d\ge 2$, and a
base $k$ admitting as many algebraically independent elements as
there are distinct points. Let $s$ be the number of support points
and $s_m$ the number having weight $m$. The largest possible least
degree for a marking, as the support varies with those weights, is
$$
 \begin{cases}1 & s\le4,\\
 \min\{s_m:s_m>0\}&s\ge5.\end{cases}
$$
The same bound is optimal over the field of moduli and over the
coefficient field. Indeed an orbit of marks of multiplicity $m$ has at
most $s_m$ members. For $s\le4$ one orbit is a singleton. For
$s\ge5$ choose independent coordinates for the distinct points
and repeat each as prescribed. Every orbit attains its bound.

Consequently the pattern guarantees a rational marking if and
only if the support has at most four points or some weight occurs
at exactly one point. In the other cases there is an example where
both terminal algebras are already defined over the coefficient
field and no marked representative is defined there. This is a
criterion for the whole pattern. Special configurations may have
additional symmetries and a smaller minimum.

**When a particular multiplicity is required.**
Fix an occurring multiplicity $m$ and require the mark to have
this multiplicity. For support size at most three the worst-case
least degree is one. It is also one for four points when every
weight has a partner, meaning that no weight occurs just once.
In every other case it is $s_m$. As before these are sharp bounds
over any field between the field of moduli and the coefficient
field, and independent support realizes them simultaneously.

Only four points with a unique weight need an extra argument.
Any projectivity respecting the multiplicities fixes the unique
point. A permutation of four independent points fixing one of
them is projective only if it fixes all four. Otherwise label the
fixed point $a$ and choose $b$ moved to $c$, leaving $d$ as the
fourth point. The other images are either $(b,d)$ or $(d,b)$.
The cleared cross-ratio identity specializes to one on
$(0,1,2,4)$ and neither permutation satisfies it.
For weights $(2,1,1,1)$ the least degree for some marking is
therefore one, whereas prescribing a simple point can cost three.

## Markings and descent

**Sharpness over the rational numbers.**

For every multiplicity pattern and every nonempty choice of
weights to allow as marks, the same sharp bounds are attained
by a monic form with rational coefficients. In fact one example
simultaneously attains each of the individual bounds. The base,
field of moduli and coefficient field are all $\mathbb Q$.
The two terminal algebras have integral models. In the simple
case of every degree $d\ge5$ a marking still needs degree $d$.

Here is the construction. For each occurring $m$ start with the
$s_m$ distinct roots of an irreducible polynomial over the base
field of that degree. Over the rationals take $X^{s_m}-2$ by
Eisenstein. Apply a polynomial $h_m$ with integer coefficients to
these roots and use the results as the support of weight $m$.
The field automorphisms over the base act transitively within each
group and preserve the divisor, so the monic product is defined
over the base.

The $h_m$ can meet any nonempty polynomial open condition on
the ordered support. Allow complex coefficients first. Lagrange
interpolation makes the evaluation map onto. Pull back the
nonvanishing polynomial and use the fact that a nonzero polynomial
cannot vanish on the entire grid of natural numbers. Require all
points to be distinct and every failed cross-ratio identity on
an independent configuration to continue to fail. Hence no new
projective symmetries occur. The orbit degrees are therefore
the same as for independent support. This argument works over
any subfield admitting irreducible polynomials of the required
degrees. The integral-model assertion uses rational coefficients.

**Simultaneous choices of marks.** Work over a field $L$ containing
the field of moduli. Let $N_m$ be the number of marked classes of
multiplicity $m$. For an ordered collection of distinct marked
classes let $r_m$ be the number selected with that multiplicity.
The field generated by their normalized vectors equals the field
generated by the corresponding roots of any separating equation.
Its degree is at most
$$
 \prod_{m=1}^d N_m (N_m-1)\cdots (N_m-r_m+1).
$$
This degree divides that of every finite extension on which the
specified classes are all individually defined. The field has
models of both algebras if the collection is nonempty.

Suppose the support is algebraically independent over $k$ and
$M\subseteq L\subseteq K$ as above. Every exchange of two distinct
marks of the same weight can be made by an automorphism over $K$
fixing every other mark. Indeed swap any two representing support
points. The field automorphism acts through this exchange, and
every other marked class has a representative untouched by the swap.
By induction one can therefore send an ordered collection to any
other with the same sequence of weights. Thus the upper bound
is attained. This assertion uses independence. Transitivity at
each individual weight alone need not imply joint transitivity.

For any set $P$ of allowed multiplicities, the degree of the splitting
field of their product divides $\prod_{m\in P} N_m!$ without independence.
Indeed the Galois action on these roots embeds the group into the
product of their symmetric groups. Under independence, taking every
allowed root in the formula above gives equality. The action identifies
the group with the full product. In particular the group for
a simple independent configuration of degree $d\ge5$ is $S_d$.

**A direct construction for distinguished points.**
Let $d\ge2$, let $u$ be a split list in an affine chart and let
$M$ be its projective field of moduli over $k$. Choose a set $S$
of distinct support points of odd size, cut out by a condition on
the multiplicities. Suppose that the normalized markings at these
points are pairwise different. Then **both unmarked algebras have
models over $M$**. More generally one may choose a stable family of marked classes over
any field $L$ containing $M$, as long as each selected marking uniquely
determines its support point. A singleton
is the ordinary distinguished-point argument. In particular
a simple independent configuration of odd size $d\ge5$ has both
models over $M$ even though a marking there costs degree $d$ and
all $d$ markings together cost degree $d!$.

Here is an elementary construction for $|S|=2r+1\ge3$. Use a
separating evaluation of the marked vectors as distinct labels
$a_i$ of the points of $S$. For each ordering $\pi$ of $S$ take
a scalar $t_\pi$ separating the ordered tuples of labels, using
one integral linear form. Put
$$
 D_\pi(Z)=(Z-u_{\pi(0)})
   \prod_{j=1}^r(u_{\pi(2j-1)}-u_{\pi(2j)}),\qquad
 L_T(Z)=\sum_\pi D_\pi(Z)\prod_{\rho\ne\pi}(T-t_\rho).
$$
At $T=t_\pi$ the result is a nonzero multiple of $D_\pi$.
Thus one can choose an integer $b$ such that $L_b$ vanishes
at no support point and then an integer $a$ such that $L_a,L_b$
are linearly independent. Only finitely many choices are excluded
at either step. Replace each $u_i$ by $L_a(u_i)/L_b(u_i)$.

For any field automorphism fixing $M$, a projectivity matches the
conjugated list to the original one up to permutation. It matches
the selected labels as well. A projectivity $g$ with denominator
$\lambda$ multiplies $z-w$ by
$\det(g)/(\lambda(z)\lambda(w))$. Hence all $D_\pi(Z)$ acquire
the same factor
$$
 \det(g)^{r+1}\Big/\Big(\lambda(Z)\prod_{s\in S}\lambda(s)\Big).
$$
The factor cancels in the quotient. The new list is preserved up
to permutation by every such automorphism. Its monic polynomial
has coefficients in $M$ and gives both models.

The same proof works with *one* irreducible factor of the marked
equation over $L$. Suppose it has odd degree and a marking above one
of its roots distinguishes its point, meaning no other support point
gives that vector. All roots of the factor then have this property
by conjugacy. The corresponding points form an odd stable selection.
If the factor is linear, the distinction hypothesis can be omitted.
For example one odd-degree factor suffices on any divisor whose
projective automorphism group acts trivially on its support.
This makes a distinction between being able to mark a rational
class and finding a model of the original algebra.

When $d$ is odd the points of odd multiplicity have odd cardinality,
since the sum of all multiplicities is $d$. Distinguishing just
those points suffices. If all support points are distinguished,
any odd value of $s_m$ suffices, regardless of $d$. Thus on this
locus an odd $s_m$ makes membership of the separating table entries
in a subfield an exact criterion for descent of either algebra.
Over the rationals it is also an exact criterion for both integral
forms. In particular, on algebraically independent support, either
odd total degree or one odd $s_m$ guarantees unmarked descent, with
small support covered by the four-point result.

**Unmarked descent in all degrees (Theorem 6.2).** Work over a subfield $L$ of
$\mathbb C$ containing the field of moduli. Let $B$ be any finite
nonempty set of normalized marked classes stable under
$\operatorname{Aut}(\mathbb C/L)$. The points defining a class may
now form an arbitrary orbit of the projective stabilizer.

* Both algebras in Theorem 5.1 have models over one extension of $L$ of degree at most
  two.
* If $|B|$ is odd, both have models over $L$ itself. This holds if
  any irreducible factor of the separating equation over $L$ has
  odd degree. The same holds if $d$, $s$, any $s_m$ or any $N_m$
  is odd. The minimum degree of one marking can itself be odd
  and greater than one.

Here is the construction. A set of at most two classes is covered
by adjoining a single marking, so suppose $|B|\ge3$. Let $q=1$ for
an odd set, $q=2$ otherwise, and $|B|=q+2r$. Write $u$ for the
ordered list of affine factors, repeated with multiplicities. Choose
one slot for each class of $B$ in the list. Use $q$ of these slots
as heads and pair the remaining slots. Make a second choice with
disjoint heads.

An ordered configuration is determined up to projectivity by its
coincidences and cross ratios. Take the field conjugates of this
finite vector of invariants over $L$. Each occurs on some reordering
of $u$. Denote the set of distinct reordered lists with one fixed
invariant $t$ by $E_t$. All these sets have the same cardinality $g$
by permuting slots. For the invariant of $u$ they are the images of
$u$ under its projective stabilizer. Separate the finitely many
invariants by a single integral linear form $c$.

For a list $v$ set
$$
 D_v(Z)=\prod_{\text{heads }i}(Z-v_i)
            \prod_{\text{pairs }(j,k)}(v_j-v_k),\qquad
 F_t(Z)=\prod_{v\in E_t}D_v(Z).
$$
Define $G_t$ with the other heads. The two products at the invariant
of $u$ have disjoint zero sets, since a root at a head gives its
marked class. Their leading coefficients are nonzero.

If an automorphism over $L$ is followed by a projectivity carrying
the conjugated list back to a permutation of $u$, it bijects $E_t$
with $E_{\sigma t}$. All the products transform by the same scalar
and the usual factor in $Z$ of degree $qg$. Indeed the denominator
at each selected slot is taken once in each list. For slots with
equal marked class the product of these denominators is the same
in any two sets of lists. A permutation of slots matching those
marks bijects the two sets and preserves the value at the slot.
Each set uses each member of $B$ once, in some order.

For integers $a,b$ use
$$
 H(Z)=\sum_t (F_t(Z)+aG_t(Z))
                 \prod_{s\ne t}(b-c(s)).
$$
Choose $a$ so that the summand at the original invariant does not
vanish at any prescribed finite collection of points, including
infinity. Then choose $b$ so that $H$ also avoids them. Evaluation at
the original code shows that each excluded condition is a nonzero
polynomial condition in $b$. Avoid all coincidences between distinct chosen stabilizer maps.
There are only finitely many such exceptions, since two distinct
lists give transformations disagreeing on some support point.

The resulting $H$ has degree $qg$. Its roots form a set preserved
by the corrected field actions. Since infinity was avoided, no root
can be a pole of any of the correcting transformations. For any root, the $g$ stabilizer
images are distinct roots giving the same normalized polynomial with
that auxiliary point at infinity. Thus at most $q$ such vectors occur.
The conjugates of one vector lie among them. Its coefficients give
both models over a field of degree at most $q$.

For an odd number of support points selected by multiplicity,
partition the points by their marked classes. Every corrected
action preserves the sizes of the fibres. The classes with odd
fibre size form a stable set of odd cardinality. For odd $d$
apply this to the points of odd multiplicity. For the odd-factor
assertion take the conjugates of one root of an odd irreducible
factor. No point needs to be singled out inside a fibre.

In particular an odd degree $N_m$ of a multiplicity row gives an
exact criterion for both forms over any subfield. All entries of
the separating table must belong to that subfield. Necessity follows
from invariance and sufficiency by applying the result over the
field generated by the entries. The rational version is also
equivalent to the existence of integral multiplication tables.
The proof produces an auxiliary point of the projective line.
It need not lie on the divisor. Consequently these bounds for
the unmarked algebras can be strictly smaller than those for
choosing a marked class.

**A fixed-point test for unmarked descent.** Let $u$ be an affine
list of $d\ge2$ factors with repetitions, and $L$ a subfield of
$\mathbb C$. For each $\sigma\in\operatorname{Aut}(\mathbb C/L)$
allow any projectivity carrying $\sigma u$ to a reordering of $u$.
Call the composite with $\sigma$ a corrected action. The following
are equivalent.

1. Either of the two terminal algebras has an $L$-form.
2. There is a nonzero finite point $x$ such that for every $\sigma$
   some corrected action fixes $x$.
3. There is a nonzero finite point $x$ such that the normalized
   polynomial obtained by sending $x$ to infinity has coefficients
   in $L$.

For the first implication choose equivalent coordinates in which the
monic equation has coefficients in $L$. Each $\sigma$ permutes the
list of roots, including multiplicities. Choose a point of the
$L$-line whose image in the original coordinates avoids zero and
infinity, and transport the actions back. The second implication is
equivariance of normalization. The third uses the two multiplication
tables attached to a normalized polynomial.

Suppose the support has at least three points and its projective
stabilizer as a weighted set acts trivially. Then every corrected
action is unique for a given $\sigma$, by agreement at three points.
If one such action is $z\mapsto-1/\sigma(z)$ and
$z\sigma(z)\ne-1$ for all $z$, neither algebra descends to $L$.
In particular a divisor with trivial stabilizer preserved by
$z\mapsto-1/\bar z$ gives a real field of moduli and no real model.

**Sharpness for every multiplicity pattern (Corollary 6.3).** Let $k\subseteq\mathbb R$,
and let the $s$ distinct support coordinates be algebraically independent
over $k$. The least common degree of definition of the two unmarked
models over their field of moduli is

* one if $s\le4$ or some multiplicity occurs at an odd number of points,
* two otherwise.

The upper bounds follow from the four-point result and Theorem 6.2.
For the lower bound pair the points of each multiplicity. Assign a
different pair of algebraically independent real numbers $a,b$ to
each pair, choosing all $s$ real numbers jointly independent over
$k$. Replace each pair by $a+bi,-1/(a-bi)$. The new coordinates
remain algebraically independent, since the original real numbers
can be recovered after adjoining $i$. A field automorphism $\tau$
over $k$ carries the original support to the new one. On the original
coordinates use $\sigma=\tau^{-1}\circ\mathrm{conj}\circ\tau$.
The corrected action $z\mapsto-1/\sigma(z)$ preserves the divisor.
Hence $\sigma$ fixes the field of moduli, but this corrected action
has no fixed point. The stabilizer is trivial by independence and
$s\ge5$, so the fixed-point test applies.

In particular the bound two is attained for each of these even
patterns, including every simple even degree at least six. It is
also attained over the real field of moduli itself by the paired
coordinates. This lower bound concerns the unmarked algebras,
independently of the cost of marking a support point.

Equivalently a fixed pattern guarantees descent for every divisor
and every choice of base exactly when $s\le4$ or some $s_m$ is odd.
This is a statement about a uniform guarantee. In the remaining
patterns special divisors can still have models over their field
of moduli. For simple independent support of size $d\ge5$ over a
real subfield, zero, one and all marked points have respective
minimum costs $1$ or $2$ according to parity, $d$ and $d!$.

**Odd-degree extensions and unmarked models.** Let $u$ be an affine
list of $d\ge2$ factors with repetitions, $L$ a subfield containing
the field of moduli and $E/L$ a finite extension inside $\mathbb C$.
If $[E:L]$ is odd, either of the two algebras admits an $E$-form if
and only if it admits an $L$-form. This statement is uniform in the
projective stabilizer. Thus the least common extension degree divides
every possible degree and is already attained. It is the greatest
common divisor of all such degrees.

For at most four support points descent is known. Otherwise choose
a split list $v$ in the ordered projective class of $u$ with monic
coefficients over $E$. Take all the reindexed $L$-conjugates $w$ of
$v$ for which some projectivity takes $w$ to $u$ in order. This set
$T$ is finite by algebraicity of the roots. It contains $v$.
For each $w\in T$ the projectivity $g_w$ is unique. Choose a natural
number $n$ outside all supports and all poles and put $p_w=g_w(n)$.

For $\sigma$ over $L$, let $M$ be any projectivity correcting
$\sigma u$ to $u\circ\pi$. Then $w\mapsto(\sigma w)\circ\pi^{-1}$
permutes $T$. Under $M\circ\sigma$ the points $p_w$ move by this
same permutation, by uniqueness at three points. For $\sigma$ over
$E$ one can take the permutation for which $\sigma v=v\circ\pi$.
This correction fixes $p_v$.

Enlarge $u$ by adding each $p_w$ with multiplicity $d+1$, allowing
different $w$ to give the same point. The enlarged divisor is
invariant under every corrected action on $u$. Conversely each
correction on the enlarged divisor preserves the original part,
because its points are precisely those of multiplicity at most
$d$. The marked class of $p_v$ on the enlarged divisor is fixed
over $E$, so its orbit size over $L$ divides $[E:L]$. For odd
degree the odd-orbit theorem gives an $L$-model of the enlarged
divisor. The fixed-point test now gives both original models
over $L$ by restricting the corrections.

**Minimum over an arbitrary base.** For any complex algebra class
$A$ write $D_k(A)$ for the degrees of finite extensions of $k$
inside $\mathbb C$ over which $A$ has a model. If the field orbit
of $A$ is infinite this set is empty. Otherwise let $m$ be the
size of the field orbit and $M$ the field of moduli over $k$.
Then $D_k(A)=mD_M(A)$, since every field of definition over $k$
contains $M$ and $[M:k]=m$.

In the two terminal binary diagrams the least degree is therefore
$m$ when the class has an $M$-form and $2m$ otherwise. This degree
belongs to the set and divides every member of it. The sets for
corresponding classes coincide.

**The exact test by rational entries.** Fix the multiplicities and
let $s_m$ be the number of distinct points of weight $m$. Rational
entries of the separating table guarantee integral models for both
algebras for *every* divisor of this pattern if and only if
$s\le4$ or some $s_m$ is odd. Sufficiency follows from descent
over the field of moduli and the rational-to-integral construction.

**The same weighted Galois set with different descent.** Suppose
$s\ge5$ and all $s_m$ are even. Two divisors with that pattern
can be chosen with all support coordinates in $\mathbb Q(i)$ so that

* each has rational field of moduli, trivial projective stabilizer
  and a rational separating table,
* their separating equations have equivariantly isomorphic weighted
  root sets. Every root generates the whole splitting field
  $\mathbb Q(i)$, so all irreducible factors have degree two,
* one gives integral models for both algebras. The other has no
  real model for either. Its least degree is two and every field
  of definition of finite degree over $\mathbb Q$ has even degree.

The same examples work over every real subfield $k$, with $k(i)$
in place of $\mathbb Q(i)$. The bijection works for any choices
of separating evaluations and commutes with every field automorphism
of $\mathbb C$.

Use one pairing of the support respecting weights. In the first
family take $a+bi,a-bi$ and in the second $a+bi,-1/(a-bi)$.
Both parametrizations have rational inverses over $\mathbb Q(i)$.
Algebraically independent real inputs give trivial stabilizers.
Keeping all points nonzero and distinct and preserving all nonzero
cross-ratio differences are finitely many open conditions.
Nearby rational inputs work simultaneously for the two families.

Corrected conjugation exchanges the two marks of each pair in
both examples. All other automorphisms act on the marks through
their action on $i$. In the first example ordinary conjugation
preserves the divisor itself, and the monic presentation has
rational coefficients. In the second, the unique corrected
conjugation $z\mapsto-1/\bar z$ has no fixed point on the projective
line. This excludes a real model and proves necessity in the test.

**Degree criterion for the two diagrams.** Fix a real subfield
$k$. For $d\ge2$ every class of the terminal relation diagram
descends to its field of moduli over $k$ if and only if $d\le5$
or $d$ is odd. The identical equivalence holds for the terminal
functional diagram. Each excluded degree has a counterexample
with simple support and field of moduli $k$. The same counterexample
works simultaneously for all real subfields, with support in
$\mathbb Q(i)$. The implication for the allowed degrees holds
over arbitrary base subfields of $\mathbb C$.

**The first obstructed degree.** Every divisor of degree at most
five in the two terminal binary diagrams descends to its field
of moduli. In degree six consider the two lists of distinct points
$$
\begin{aligned}
v&=(i,-i,-1+i,-1-i,2+2i,2-2i),\\
w&=(i,-i,-1+i,(1-i)/2,2+2i,-(1+i)/4).
\end{aligned}
$$
They are the ordinary and antipodal pairings of $i,-1+i,2+2i$.
Both have field of moduli $\mathbb Q$ over $\mathbb Q$ and
isomorphic actions on all six marks. Each mark generates
$\mathbb Q(i)$. The two algebras of $v$ have integral models,
whereas neither algebra of $w$ has a real model.

For a short certificate of trivial projective stabilizers,
reduce $v$ and $4w$ in $\mathbb Z[i]$ modulo $29$ by $i\mapsto12$.
This gives the lists $(12,17,11,16,26,7)$ and $(19,10,15,7,17,16)$.
A possible image of the first three indices must have the same
cross ratios with the remaining entries. The division-free
identities survive reduction. In each reduced list only the
original triple works, and three fixed points force the identity.
For degrees at most five, five distinct points give odd support
size and all other cases have at most four points.

**Symmetry of the Hasse diagram.** In either terminal binary
diagram, two divisors with the same multiplicity profile give
vertices that may be interchanged while every other vertex stays
fixed. The transposition preserves order, covers and dimension
labels. The strict upper and lower sets depend only on the support size
and the set of values $\min(m,d-m)$ at the support points.

In particular the two explicit sextics give distinct vertices,
each with sole lower cover $B_1$. Even their positions in the
full labelled Hasse diagram, together with the permutation
action on the weighted marks, cannot distinguish which one
admits a real model.

**Subdiagrams defined over a field.** Use the actual complex
classes and specialization order in either terminal binary diagram
of degree $d\ge2$. For $k\subseteq\mathbb C$ write $S_k$ for the
vertices represented by divisors split over $k$, and $T_k$ for
those admitting an algebra model over $k$. Then $S_k\subseteq T_k$.
These are existence conditions on the complex class. Isomorphism
and closure are still taken after extension to $\mathbb C$.

1. Any subset containing $S_k$ is downward closed. Covers in the
   induced order are precisely the retained covers. Every strict
   specialization, even of a vertex outside the subset, has an
   integral model.
2. A fixed multiplicity profile with at most three distinct points
   gives a single split vertex. For every profile with at least four
   points there are $|k|$ split vertices. The same cardinality holds
   for the vertices of this profile with a $k$-model.
3. Every subset containing $S_k$ is an elementary substructure for
   the language of order, Hasse arrows and all orbit-dimension
   labels. For a missing witness, choose a new split vertex with
   the same profile, avoiding the finitely many parameters. Swapping
   the two preserves the structure and fixes the parameters.
4. For $S_k$ and $T_k$ all finite valencies are unchanged. Each
   infinite incoming family has exactly $|k|$ vertices. In degree
   at least four each of these subdiagrams has cardinality $|k|$.

To obtain the lower cardinality bound, put distinct coordinates
from $k$ on each support block. Keep all but one fixed. Three fixed
coordinates force ordered projective equivalences to be the identity.
Only finitely many permutations of the list are possible. For the
upper bound a $k$-model is algebraic over $k$ in the parameter-count
sense, and all algebraic vertices together have cardinality at most
$|k|$.

**Counting witnesses.** Let $U$ be any vertex set containing all
$k$-split vertices and contained in the classes algebraic over $k$.
For each unary first-order condition on the labelled diagram with
parameters in $U$, a finite set of solutions is entirely retained.
An infinite set of solutions has exactly $|k|$ members in $U$.
In particular this applies to the immediate sources of each vertex.

Indeed only finitely many vertices have support size at most three.
Away from the finite list of parameters, membership is unchanged
by interchanging two vertices with identical profiles. Thus an
infinite set contains an entire profile of support size at least
four up to finitely many exceptions.

**Comparison of the diagrams.** For each field $k$ the sets of
split classes, classes with a $k$-form, classes with field of moduli
$k$ over $k$, and classes algebraic over $k$ are nested. Within one diagram they have
the same labelled order up to isomorphism. More generally, for
subfields $k,L$ of equal cardinality, any two intermediate diagrams
between the respective split and algebraic classes are isomorphic
by an isomorphism preserving every multiplicity profile.
Indeed match the fibres of the profile maps. Corresponding fibres
are singletons or have the same infinite cardinality. The strict
order only uses the profiles, and equality is preserved by the
bijection. In degree at least four the cardinality of the field
is also necessary for an isomorphism.

**Equality versus isomorphism.** Over a real subfield $k$, the
vertices with a $k$-model equal the vertices whose field of moduli
over $k$ is $k$ precisely for $d\le5$ or $d$ odd. In every other
degree the first is a proper subset of the second, although their
labelled orders are isomorphic. This is strict inclusion with
equal cardinalities. Both sets still give elementary subdiagrams
of the full labelled order.

**Multiplication tables in every terminal binary degree.** Fix $d\ge2$
and $t_1,\ldots,t_d\in\mathbb C$. Put $t_0=1$ and
$$
  f_t(X,Y)=X^d+\sum_{i=1}^d\binom di t_i X^{d-i}Y^i.
$$
In the diagram for $(1,2,\ldots,d,d)$ take the class of the ideal
$(f_t)+(X,Y)^{d+1}$. In the dual diagram for $(1,2,\ldots,d,1)$
the same point is represented by the products
$x^{d-i}y^i=t_i x^d$ for $1\le i\le d$, all products of degree
$d+1$ being zero. These two assertions use the apolar pairing
normalized by $B(f,(aX+bY)^d)=f(a,b)$. In particular the ratio
between an ordinary coefficient of a relation and the associated
top product is $\binom di$ whenever the product is nonzero.

All classes admit such presentations. The monic expression is
unique in a fixed normalized coordinate chart. Different generator
choices can give the same class. For a split input
$f_t=\prod_j(X+u_jY)$, the ordinary coefficient $\binom di t_i$
is the elementary symmetric polynomial of degree $i$ in the $u_j$.

For the relation keep all positive words of degree at most $d$
except $x^d$, replacing that one product by the negative sum above.
For the functional keep all positive words of degree below $d$
and $x^d$. In both cases the identity is understood separately.

For rational $t_i$ choose a positive common denominator $M$.
Replace $t_i$ by $z_i=M^i t_i$, an integer. This gives an
integral table for each of the same complex classes. Indeed use
$y/M$ in the relation presentation and $My$ in the functional
presentation. This requires no factorization of the input.
The constructions commute with field automorphisms of $\mathbb C$,
so the two complementary binary classes have the same field of
moduli.

**Choosing the monic chart effectively.** For the general binomial
input $b_0,\ldots,b_d$ over a field embedded in $\mathbb C$, take
$$
  f=\sum_{i=0}^d\binom di b_i X^{d-i}Y^i,\qquad
  C_j(s)=\sum_{i=0}^d\binom di b_i\binom ij s^{i-j}
$$
where terms with $i<j$ are zero. These are the ordinary coefficients
of $f(X,Y+sX)$. Test $s=0,\ldots,d$ until $C_0(s)\ne0$.
Failure is equivalent to the zero input, which does not define a
point. Otherwise put
$t_j=C_j(s)/(\binom dj C_0(s))$. The monic chart above represents
the original class, and hence also its dual. Thus every nonzero
rational binary form, including a nonsplit one with vanishing pure
coefficients, gives a pair of integral multiplication tables.

**Rationality of the binary parametrization.** For either terminal
binary diagram in degree $d\ge2$, a class admits a $k$-form exactly
when it can be reached from a monic input $t_1,\ldots,t_d\in k$.
It suffices to prove this for one relation. Normalize a nonzero
coefficient of a generator of the invariant line to one. Every
automorphism over $k$ preserves the normalized generator, so its
coefficients belong to $k$. The previously proved shear search works
over $k$. In particular the integral table construction from rational
monic input reaches every class admitting an integral form.

**Long binary scalar tails.** Let $2\le d<e$ and
$H=(1,2,\ldots,d,1^{e-d+1})$, with last nonzero degree $e$.
There are generators $x,y$ with $x^e\ne0$ and $x^{d-1}y=0$.
Keep all positive monomials of degree below $d$ and $x^d,\ldots,x^e$.
For $2\le i\le d$ set
$$
  x^{d-i}y^i=t_i x^e .
$$
A monomial above degree $d$ involving $y$ is zero. Every parameter
tuple occurs and the displayed products determine the algebra.

Define
$$
  F_t(z)=\sum_{j=0}^{d-2}\binom{d-2}{j}t_{j+2}z^j,\qquad
  y^2(x+zy)^{d-2}=F_t(z)x^e .
$$
Two tuples $s,t$ give isomorphic algebras if and only if
$F_t(\tau+wz)=cF_s(z)$ for some $w,c\ne0$ and some $\tau$.
In particular $F=0$ gives one distinguished class. For $F\ne0$
the roots, with multiplicities, are taken up to affine equivalence.
The affine group fixes infinity. This distinction from the terminal
case is essential.

For necessity both transverse generators kill $\mathfrak m^d$.
An error of order two therefore contributes zero to a product
with two transverse factors and $d-2$ further radical factors.
For sufficiency prescribe $X=a(x+\tau y)$ and start with $Y=aw y$,
where $a^{e-d}=cw^2$. Add a multiple of $X^{e-d+1}$ to $Y$ to
make $X^{d-1}Y=0$. All the other rows stay unchanged.

A nonzero polynomial is represented by an ordered list of $r\le d-2$
finite roots, allowing repetitions. Equality requires equal lengths and
one invertible affine map matching the lists up to permutation. This
includes $r=0$ for constants. It is independent of $e$.

**Parameters on each class.** Fix any subfield $k\subseteq\mathbb C$.
For a list with at least two distinct entries, move two of them to $0,1$.
The number of parameters of the algebra over $k$ is precisely the
transcendence degree over $k$ of the normalized entries. Equivalently its
smallest algebraically closed field of definition containing $k$ is the
relative algebraic closure of these entries over $k$. This field is
independent of the chosen pair. Lists with at most one distinct entry
and the zero polynomial have parameter count zero.

More intrinsically let $R$ consist of all $(u_i-u_j)/(u_l-u_j)$.
Assign zero to a ratio with zero denominator. This convention agrees
with division in Lean and does not change any field. The class field
is the relative algebraic closure of $k(R)$ in $\mathbb C$, and the
parameter count is $\operatorname{trdeg}_k k(R)$. With $s$ distinct
finite roots the latter is at most $\max(0,s-2)$.

Fixing the ratios fixes the class, since one may normalize any two
distinct entries and the constant lists have rational representatives. For the lower
bound, every conjugate of a normalized root under the stabilizer of the
class lies in the finite set of ratios $(u_i-u_j)/(u_l-u_j)$ of the
original entries. A list of length $d-2$ starting with $0,1$ and
continuing with $d-4$ algebraically independent entries attains the
maximum for $d\ge4$ over a countable base. Thus the exact modality is
$\max(0,d-4)$ for every $2\le d<e$.

**Hasse diagram with a long scalar tail.** Write $O$ for the zero
polynomial and $B_j$ for the class of $z^j$, $0\le j\le n=d-2$.
In particular $B_0$ is the nonzero constant. For any other class
$A$ of degree $r$, let $m_1,\ldots,m_s$ be the multiplicities of
its distinct finite roots. Then $s\ge2$. The full list of covers
from the general class to its specialization is
$$
 A\longrightarrow B_j\quad(j\in\{r,m_1,\ldots,m_s\}),\qquad
 B_j\longrightarrow B_0\quad(1\le j\le n),\qquad
 B_0\longrightarrow O .
$$
Duplicates are removed. This order depends only on $d$ for $d<e$.
The outgoing valency of $A$ is one plus the number of different
multiplicities. Its height above $O$ is three.

To prove necessity, lift a transverse vector through the kernels of
multiplication by $x^d$. The dimension of the annihilator of
$\mathfrak m^d$ is constant. On the open set where $x^e\ne 0$,
the products $Y^2(x+zY)^n$ recover scalar multiples of the moving
polynomial evaluated at an affine argument. Translate the target
so that it does not vanish at zero and divide by the value at zero.
Writing the normalized product as $\prod_i(1+v_i z)$ pads missing
degrees by zero entries. For the source roots $u_i$ its transformed
entries are $w/(\tau-u_i)$ and the padding entries are zero.

The elementary symmetric map is finite. After reordering, the
entries of the target thus give an ordered specialization. Two
different nonzero entries recover $w,\tau$ and force equality.
If the remaining nonzero entries are all equal, either all finite
roots have coalesced or just one entire multiplicity block remains.
Conversely scaling, translation and zooming at a root yield the
listed specializations by polynomial curves.

**Dimensions and neighbours.** The presentation orbit dimensions of
$O,B_0,B_j$ for $0<j\le n$, and $A$ with at least two finite roots are,
respectively, $e-d+1$ plus $0,1,2,3$. For $n=0,1$ omit the levels
that do not occur. A first-order change of generators is tested by the
two linear coordinates of the change of $x$, the transverse coordinate
of the change of $y$ and its pure powers $x,\ldots,x^{e-d+1}$.
Together with the general rank bound this leaves no room for a jump
larger than one on any cover.

There is one arrow into $O$ and $n$ arrows into $B_0$. No arrows enter
the classes $A$. For $j>0$ the number entering $B_j$ is zero if $n=1$,
one if $n=2$, two for $(n,j)=(3,2)$ and continuum otherwise. The upper
three levels and their small-degree exceptions are taken in the full
specialization order, over $\mathbb C$.

More precisely, if $n\ge2$ and $1\le j\le n$, the family of immediate
sources of $B_j$ has exactly $\max(0,j-2,n-j-1)$ parameters. Degree
$j$ gives the first positive contribution. A block of size $j$ leaves
at most $n-j+1$ distinct roots, giving the second. Both bounds are
sharp whenever positive, by choosing the other roots independently
after affine normalization.

Over an arbitrary subfield $k\subseteq\mathbb C$, the possible
parameter counts of these immediate sources are precisely the
integers up to this bound for which $\mathbb C$ contains that many
algebraically independent elements over $k$.

For any $e,f>d$, using the same polynomial gives an order isomorphism
between the two sets of classes. It commutes with field automorphisms.
It preserves the field of moduli, the algebraically closed class field
and all parameter counts. It adds $f-e$ to every presentation orbit
dimension.

**Descent for every long scalar tail.** For $2\le d<e$ and each
class $A$ there is a polynomial $P$ of degree at most $d-2$
representing $A$ that is fixed coefficientwise by every field
automorphism of $\mathbb C$ preserving $A$. One may take $P=0$
or a monic polynomial whose finite roots sum to zero. Thus $A$ has a
form over its field of moduli relative to any $k\subseteq\mathbb C$.
It has a $k$-form exactly when every automorphism over $k$ fixes $A$,
equivalently when its relative field of moduli is $k$. For the prime
field this is also equivalent to the existence of an integral radical
multiplication table. The same criterion holds for every tail length.

Here is a simultaneous normalization argument. Let $K$ be an
algebraically closed field. Fix any set of pairs $(\sigma,w)$ of a
field automorphism and a nonzero scalar. Say $x\in K$ has weight $n$
if $\sigma x=w^n x$ for all pairs. There is a single $a\ne0$ such
that $x/a^n$ is fixed by every such automorphism for every $x$ of
weight $n$. If there is a nonzero element of positive weight, choose
one of the least possible positive weight $m$ and take an $m$-th
root $a$ of that element. Division by $a^m$ lowers the weight by $m$,
so induction proves the assertion. In the remaining case take $a=1$.

Subtract the mean from the finite root list, with the empty list
allowed. For every automorphism preserving the algebra, conjugation
of this centered list is a permutation followed by a dilation $w$.
Use all such pairs simultaneously. The coefficient of $z^{r-i}$
has weight $i$. Dividing every root by $a$ gives the claimed
polynomial. Its normalized coefficients give a multiplication table
over the same field, including at the zero polynomial. No ordering
of a pair of distinguished roots needs to descend.

For the same representative $P$ and every $k$, the field generated
over $k$ by its coefficients is precisely the relative field of moduli.
In particular, all tail lengths have the same fields of definition.

**Integral models from arbitrary rational coefficients.** Set $n=d-2$
and take $P(z)=\sum_{i=0}^n a_i z^i$ with $a_i\in\mathbb Q$, including
$P=0$. Let $m$ be the least common multiple of the denominators of
$t_i=a_i/\binom{n}{i}$. Use the basis of pure powers and mixed words
above. In degree $d$ use $x^{d-1}y=0$ and
$x^{d-2-i}y^{2+i}=(mt_i)x^e$. The table is integral and represents
the complex class of $P$, since a nonzero scalar multiple of $P$
gives the same class. Every complex class of this Hilbert function
admitting an integral form occurs by this construction.

**Canonical polynomial without finding roots.** Start with the zero
polynomial, which stays zero, or a nonzero polynomial of degree
$r\le n=d-2$. Translate by $-a_{r-1}/(r a_r)$ and divide by the
leading coefficient, taking the translation to be zero for constants.
Write the centered monic polynomial as $\sum_{i=0}^r c_i z^{r-i}$.
The residual action is $c_i\mapsto w^i c_i$ for $w\ne0$.

Process the nonzero coefficients of positive weight in increasing
order, starting from $(g,b)=(0,1)$. At weight $i$ replace the pair by
$$
  \bigl(\gcd(g,i),\, b^s c_i^t\bigr),\qquad
  sg+ti=\gcd(g,i).
$$
Use a fixed extended Euclidean algorithm. The final $g$ divides each
active weight and $b$ is nonzero of weight $g$. Return the polynomial
with nonzero coefficients $c_i/b^{i/g}$ and unchanged leading term.
When $g=0$ the result is $z^r$. This is constant on classes and
represents the original class, as seen over $\mathbb C$ by taking
a $g$-th root of $b$. Consequently two inputs are isomorphic precisely
when their returned coefficient lists agree. The operation commutes
with field embeddings. Its coefficients over any base generate the
exact relative field of moduli.

**Multiplicities without factoring.** For $P\ne0$ put $D_0=P$ and
$D_{i+1}=\gcd(D_i,D_i')$. Each step reduces every positive root
multiplicity by one. Thus $\deg D_{j-1}-\deg D_j$ counts roots of
multiplicity at least $j$. Its drop at the next step is the number
of distinct roots of multiplicity exactly $j$. Together with the
degree these numbers determine all arrows leaving a class.

**Algorithm for a point and its neighbours.** Mark the zero polynomial
by $O$, a nonzero polynomial of degree $j$ with at most one distinct
finite root by $B_j$, and all other points by their canonical coefficient
lists. For a point in the third group the degree and the set of positive
multiplicities determine its outgoing covers. The list itself is needed
for equality. The two-point order test adds to equality and covers
the relations $O\le A$ for every $A$ and $B_0\le A$ for $A\ne O$.
These tests, the two valencies, the presentation dimension and the
dimension of each nonempty family of immediate sources are computable
from the ordinary rational coefficients. The normalized list also
determines a canonical integral table. There is exactly one normalized
rational list for each complex class admitting an integral form.

**Models on the long scalar diagrams (Theorem 5.1).** For
$n\ge0$, $e>n+2$ and $k\subseteq\mathbb C$, include $O$.
The classes admitting a $k$-model coincide with those fixed by
$\operatorname{Aut}(\mathbb C/k)$. They form a downward closed
elementary subdiagram for the order, covers and orbit-dimension
predicates. Every strict specialization has an integral model.
The induced covers are exactly the ambient covers between retained
vertices. All finite unary solution sets with retained parameters
are unchanged, and each infinite one retains $|k|$ vertices.

For a nonzero polynomial, prescribe its degree and the numbers of
distinct finite roots of each multiplicity. With at most two
distinct roots, there is one class and it has an integral model.
With at least three, exactly $|k|$ classes admit a $k$-model.

Indeed choose a homogenizing degree $d>n$ with $d\ge\max(2,2n)$.
The image is a union of entire binary multiplicity patterns. The
weight at infinity is maximal. Deleting one occurrence of that
weight reverses the change of pattern, even in case of a tie.
A split replacement in the same binary pattern lifts to a
$k$-model, and the two lifts have identical strict neighbours
and equal dimensions. The argument by transpositions applies with
the extra least vertex fixed. The count follows from the binary
one since the number of distinct points has increased by one.

## Order reconstruction

**Recovering the bound from the order.** Write $P_{n,e}(k)$ for
the induced order on classes admitting $k$-models, where $n\ge0$
and $e>n+2$. Its unique least element has exactly one upper cover,
the constant class. This class has exactly $n$ upper covers, one
per monomial of degree $1,\ldots,n$. Thus
$$
P_{n,e}(k)\simeq P_{m,f}(L)
\quad\Longleftrightarrow\quad
n=m\quad\text{and}\quad(n\le2\ \text{or}\ |k|=|L|).
$$
In the positive direction the isomorphism can be chosen to match
affine multiplicity patterns. The presentation fibre dimensions
then change by $f-e$, and the arrows in the two ambient complex
diagrams between retained vertices correspond.

**Simultaneous incoming arrows on a long scalar tail.**
Let $e>n+2$ and prescribe $J\subseteq\{1,\ldots,n\}$.
Count classes of nonzero polynomials with at least two distinct
finite roots covering every $B_j$ for $j\in J$. This support
condition is automatic for nonempty $J$.
For each $0\le r\le n$ set $I_r=J\setminus\{r\}$ and
$w_r=\sum_{j\in I_r}j$. Discard degrees with $r<w_r$ or
$s_r=|I_r|+r-w_r<2$.

At every remaining degree the maximum number of distinct finite
roots is $s_r$. There is exactly one class for $s_r=2$ and it is
integral. For $s_r\ge3$ there are $|k|$ classes admitting models
over $k$. The complex parameter counts at that degree are the
available ranks through $s_r-2$. Thus the full family has zero,
one, two or $|k|$ retained classes. Its dimension when nonempty
is $\max_r s_r-2$ in complex class coordinates.

Indeed a prescribed exponent is either the degree or a root
multiplicity. Require one block of each weight in $I_r$ and
fill the remaining degree with singleton blocks. The support bound
and rigidity at equality follow as for binary forms. If a surviving
degree belongs to $J$ it is necessarily $\max J$. Else all labels
are required as weights and the capacity increases with $r$.
So in the finite case there is at most one surviving degree of
each kind.

There is no need to run through all possible degrees. Test only
$n$ and $\max J$, using $0$ for the maximum of an empty set and
removing duplicates. If a possible $r$ equals a label, it must
be the largest label. If $r<n$ is outside $J$ then all labels
are smaller than $n$, so $n$ is possible and has strictly larger
capacity. Such a family is already infinite. Thus the two tests
give the exact cardinal, including zero, and the greatest rank.

**Computing common sources.** The input is a terminal binary
degree $d\ge2$, or a long scalar bound $n\ge0$, followed by a
list of valid positive labels. Repetitions are ignored. The empty
list asks for the entire stratum with at least three support points
in the binary case or at least two finite roots in the affine case.

The answer is empty, finite of size one or two and dimension zero,
or infinite with its exact positive dimension. In the infinite
case there are continuum many complex classes and precisely $|k|$
retained vertices for a subfield $k$. All finite classes are
retained. Out-of-range labels and invalid degrees are rejected.

### Exact lower neighbourhoods

Count the classes in the same source strata as above whose
**entire** set of outgoing labels is $J$. In particular the
empty list now gives zero classes.

* For a terminal binary diagram consider partitions of $d$ with
  at least three parts. Replace each part $a$ by $\min(a,d-a)$,
  discard repetitions and require the resulting set to equal $J$.
  Put $b=3$.
* For a long scalar tail take $r=\max J$ and consider partitions
  of $r$ with at least two parts. Require the set of distinct parts
  together with $r$ to equal $J$. Put $b=2$.

If no partition qualifies the family is empty. Otherwise let $s$
be the largest number of parts of a qualifying partition. The family
is constructible and has dimension $s-b$. Its possible parameter
counts over $k$ are exactly the $t$ with $0\le t\le s-b$ and
$t\le\operatorname{trdeg}_k\mathbb C$. If $s>b$ the number of complex
classes is the continuum and exactly $|k|$ remain over $k$. If
$s=b$ there is one class, split over the prime field in the binary
case and with an integral model in the scalar case.

For two finite roots the unordered pair of multiplicities is
determined by the set of parts and their sum. For three projective
points with multiplicities $a\le b\le c$ the labels are
$\{a,b,\min(c,a+b)\}$. The smallest label determines $a$. If two
triples give the same labels but different second parts, the smaller
second part is $a$ and the other is $2a$. The triples must be
$(a,a,3a)$ and $(a,2a,2a)$. But $(a,a,a,2a)$ then gives the
same labels, so the family already has positive dimension.
For the spectrum it suffices to vary the points of a single
partition of maximum length.

For example, in degree 13 the labels $\{2,4\}$ give one class
while $\{2,3\}$ give a family of dimension three. In the affine
case with bound seven, the sets $\{2,3,5\},\{2,3,6\},\{2,3,7\}$
give one class, none and a family of dimension one respectively.

### All isomorphisms of long scalar orders

Use $n=d-2$, $e,f>d$. We consider classes having models over subfields
$k,K\subseteq\mathbb C$, with the order still taken over $\mathbb C$.
An order isomorphism requires the same $n$ on both sides. This is the
number of upper covers of the unique upper cover $B_0$ of $O$. For
$n\ge3$ it also requires $|k|=|K|$. These conditions suffice.

Write $E_J$ for the classes with two or more distinct finite roots
and exact outgoing labels $J$. The isomorphisms are in bijection with

$$
P_n\times\prod_J \operatorname{Bij}(E_J,E'_J),
\qquad P_n=\begin{cases}
\{\mathrm{id},(1\ 2)\}&n=2,\\
\{\mathrm{id}\}&n\ne2 .
\end{cases}
$$

The first factor acts on the positive powers and composition is
componentwise. The zero and constant are fixed. Each $E_J$ maps onto
the corresponding $E'_J$ even when the powers are exchanged. For
$n=2$ only $E_{\{1,2\}}$ is nonempty and it is a singleton.

**Proof.** An exact pair $\{i,j\}$ with $0<i<j\le n$ is possible
precisely for $i\mid j$, since the degree must be $j$ and all parts
must equal $i$. It has one source precisely for $j=2i$. A triple
$\{i,j,r\}$ with $j<r\le n$ has one source precisely for $r=i+j$.
Indeed the two parts $i,j$ already use the whole degree in that
case, while any pattern with at least three parts gives infinitely
many classes. These tests apply over every subfield.

For $n\ge3$, label 1 alone pairs with every other label. Each index
greater than one has a consecutive neighbour also greater than one,
and such a pair is impossible. The unique singleton pair through 1
now fixes 2. Given the labels through $j$, the only larger label
giving a singleton triple with $1,j$ is $j+1$. Conversely this
identifies all conditions on the powers. Any bijections on the
remaining families give an isomorphism by the cover description.

There is one isomorphism for $n\le1$, two for $n=2$ and, given equal
field cardinalities, $2^{|k|}$ for $n\ge3$. The last lower bound comes
from permutations of the single family $E_{\{1,3\}}$ of cubics with
three distinct roots. For the full complex diagrams take $k=K=\mathbb C$.

**Dimension labels.** Write $D_e=\dim\mathfrak m$ for the tail ending
in degree $e$. If $f\ge e$, put $\delta=f-e=D_f-D_e$. Under every
order isomorphism the increments in $p$, $\dim\operatorname{Aut}$ and
law orbit dimension are respectively
$$
\delta,\qquad\delta,\qquad \delta(D_e+D_f-1).
$$
The first follows from the four levels of Theorem 4.1. The others use
$p+\dim\operatorname{Aut}=2D$ and
$\dim\mathcal O+\dim\operatorname{Aut}=D^2$. A general permutation
within $E_J$ need not respect finer data such as fields of moduli.

### All isomorphisms of terminal binary orders

Fix a degree $d\ge2$ and either terminal binary presentation.
The one-point class is the bottom. The two-point classes $B_i$,
$1\le i\le\lfloor d/2\rfloor$, are its upper covers. Call them
atoms. For each set of indices $J$ write $E_J$ for the classes with
at least three distinct points whose exact outgoing labels are $J$.

**All isomorphisms.** For the two presentations in degree $d$, or
for either one with itself, the following choices specify an order
isomorphism uniquely.

1. Choose the identity permutation of the labels. In degree 7 one
   may instead exchange $2,3$ and in degree 8 one may exchange $3,4$.
2. For this permutation $p$, independently choose a bijection
   $E_J\longrightarrow E'_{pJ}$ for each $J$.

Every such choice works, and every isomorphism arises this way.
The same description holds for the intermediate diagrams over
subfields of equal cardinality. For $d\ge4$ the field cardinalities
must agree if the orders are isomorphic. The statement concerns
orders and allows arbitrary permutations within the indicated fibres.

**Proof.** Three distinct labels $i,a,b$ have infinitely many,
one or zero common upper covers according as $i+a+b$ is smaller
than, equal to or greater than $d$. For $d\ge14$ and each
$i<\lfloor d/2\rfloor$ one can choose $a,b$ distinct from each
other and from $i,i+1$ with $i+a+b\le d\le i+1+a+b$.
The comparison forces the image of $i$ to precede that of $i+1$.
Applying this argument to the inverse fixes all labels.

For $d\le13$, put $c(J)=\min(2,|E_J|)$. The three invariants
$c(\{i\})$, $\sum_j c(\{i,j\})$ and the number of ordered pairs
$(a,b)$ completing $i$ to a triple of distinct labels with a common
upper cover separate every pair except the two stated above.
The kernel checks the finite comparisons using the partition test.
Both exceptions preserve $c(J)$ on every subset. The three levels
of the diagram therefore give the asserted isomorphisms.

**Automorphisms.** The kernel of the action on the atoms is
$\prod_J\operatorname{Sym}(E_J)$. The action splits. Choose a
numbering of each infinite $E_J$ by the ground field and use the
number zero on a singleton. Keeping numbers fixed under a label
permutation gives lifts respecting composition. In particular each
exceptional exchange lifts to an involution fixing every vertex in
each setwise fixed $E_J$.

For $d\ge4$ there are exactly $2^{|k|}$ order automorphisms,
including $2^{|\mathbb C|}$ in the full complex diagram. Indeed
$E_{\{1\}}$ contains all simple-root classes and has cardinality
$|k|$, the same as the whole diagram. Its permutations extend
by the identity on the other classes.

**Dimensions.** Every isomorphism preserves presentation dimension.
In each fixed Hilbert function this entails preservation of all
three dimension labels. Write $f$ for any order isomorphism from
the single-output diagram to the single-relation diagram. Then
$$
\begin{aligned}
\dim\operatorname{Aut}(fA)-\dim\operatorname{Aut}(A)&=2(d-1),\\
\dim O_{fA}-\dim O_A&=(d-1)^2(d+3).
\end{aligned}
$$
Here $O_A$ is the orbit of the radical law. Indeed the radical
dimensions are $d(d+1)/2$ and $d(d+1)/2+d-1$. Thus even at one
vertex the two shifted dimensions distinguish the presentations.

**The first long tail of modality one.** Put $d=5$ and $e>5$.
Besides $O$ and $B_0,B_1,B_2,B_3$ there is one quadratic class
$Q=[z(z-1)]$ and a projective line of cubic classes $R_t$ indexed
without repetition by $t\in\mathbb P^1(\mathbb C)$. Use
$$
 F_0=z^3+1,\qquad F_\infty=z^3+z,\qquad
 F_t=z^3-3tz+2t\quad(t\ne 0,\infty).
$$
For a centered monic cubic $z^3+pz+q$ with $(p,q)\ne(0,0)$, the
parameter is $-4p^3/(27q^2)$ for $q\ne0$ and infinity otherwise.
This is well-defined under $(p,q)\mapsto(w^2p,w^3q)$. If $pq\ne0$
take $w=-2p/(3q)$ to obtain the displayed representative.
A nonzero cube or square root normalizes the two remaining cases.

All $R_t$ cover $B_1$ and $B_3$. Only $R_1$ also covers $B_2$,
since $F_1=(z-1)^2(z+2)$. The other arrows are
$Q\to B_1,B_2$, $B_j\to B_0$ for $1\le j\le 3$ and $B_0\to O$.
Every cover drops both orbit dimensions by one. Over any subfield
$k$, the field of moduli of $R_t$ is $k(t)$, interpreted as $k$ at
infinity. It admits a $k$-form exactly when $t$ is a $k$-point.
All six other vertices admit integral tables.

## Quartic calculations

**The terminal binary quartic, $H=(1,2,3,4,1)$.**
Here the whole infinite Hasse diagram has a short description.
Choose generators $x,y$ of the radical and a nonzero $z$ spanning
$\mathfrak m^4$. Write
\[
 x^4=az,\quad x^3y=bz,\quad x^2y^2=cz,\quad xy^3=dz,\quad y^4=ez.
\]
The coefficients refer to the quartic
$aX^4+4bX^3Y+6cX^2Y^2+4dXY^3+eY^4$. A nonzero tuple defines
such a local algebra by taking the free monomials through degree
three, imposing the displayed relations in degree four and
killing degree five. Multiplication by the unit is understood.
Changes of the two generators and rescaling $z$ preserve the class.

A list without repetitions is
\[
\begin{array}{c|c}
 P &(1,0,0,0,0)\\
 T &(0,0,0,1,0)\\
 D &(0,0,1,0,0)\\
 R_\infty &(0,1,0,1,0)\\
 R_0 &(1,0,0,1,0)\\
 R_t,\ t\in\mathbb C^\times &(t,t,0,1,0).
\end{array}
\]
The parameter is the value of $[-I^3:64J^2]$ described below.
The arrows are precisely
\[
 R_t\longrightarrow T\quad(t\in\mathbb P^1),\qquad
 R_{-27/64}\longrightarrow D,\qquad
 T\longrightarrow P,\qquad D\longrightarrow P.
\]
In particular $P$ is the only closed class, all maximal chains
have length two, and the arrow relation has dimension one.
The pairs (incoming, outgoing) are $(2,0)$ at $P$,
$(|\mathbb C|,1)$ at $T$, $(1,1)$ at $D$, $(0,2)$ at $R_{-27/64}$
and $(0,1)$ at all other $R_t$.

For exhaustion put a root at $y$ using the companion's terminal
quartic lemma, so $e=0$. If $d\ne0$, replace $x$ by
$x-cy/(2d)$, then arrange $d=1$. The resulting tuples
$(A,B,0,1,0)$ admit the scaling $(A,B)\mapsto(s^3 A,s^2 B)$.
When $AB\ne0$ take $s=B/A$ to obtain $t=B^3/A^2$. If $d=0$
and $c\ne0$, a shear kills $b$. The resulting $(a,0,c,0,0)$
is $D$ when $a=0$. Otherwise there is a simple root and this
case gives $R_{-27/64}$. The remaining forms give $P$ or $T$.

The closed tests use
\[
 I=ae-4bd+3c^2,\qquad J=ace+2bcd-ad^2-b^2e-c^3 .
\]
Vanishing of either invariant and of any linear combination of
$I^3,J^2$ persists under specialization. The identity
$a^2d-3abc+2b^3=0$ in every pair of coordinates holds at $D$.
It excludes both $T$ and the exceptional $R_t$ below $D$.
At $P$ one also has $ac-b^2=0$ in every pair of coordinates.
Together these tests give the necessary order. For the arrows
use the above scaling, the family $(s^2,0,1,0,0)$ and rescaling
one variable after a fixed shear. To realize a polynomial family
in a single radical basis, shear once so that $a(0)\ne0$, replace
$y$ by $ay$ and $z$ by $az$. The normalized tuple
$(1,b,ac,a^2d,a^3e)$ has polynomial entries even at the limit.

For this Hilbert function the presentation orbits have dimensions
$1,2,2,3$ at $P,T,D,R_t$ respectively. The corresponding orbits
of laws on the ten-dimensional radical have dimensions
$81,82,82,83$. The derivation dimensions are
$19,18,18,17$. In particular each arrow has codimension one.
The lower bound is given by varying $y$ by a multiple of $x$ in
a chart with $x^4\ne0$. The upper bound works more generally
for a two-generator algebra with free growth below degree $d\ge2$,
a line in degree $d$ and zero above it. Only the linear parts of
the infinitesimal generator images contribute to the degree-$d$
relations. A scalar linear part annihilates all the relations by
homogeneity. This leaves at most three independent parameters.
For quartics every class belongs to a chain of length two, so the
strict dimension increases force equality throughout each chain.

**Fields of definition for the terminal quartic.** Let $u(v)=t$
if $v=R_t$ with $t\in\mathbb C$ and $u(v)=0$ at the four other
vertices. For any subfield $k\subseteq\mathbb C$ the field of moduli
over $k$ is $k(u(v))$ and the class has a form over this very field.
In particular, for every subfield $L$ there is an $L$-form exactly
when $u(v)\in L$. This is equivalent to fixedness of the class under
$\mathrm{Aut}(\mathbb C/L)$, without an algebraic closure assumption
on $L$. The field of moduli of the regular family over the prime
field is the rational function field at a transcendental parameter.

There is an integral form exactly when $u(v)\in\mathbb Q$. To
construct an integral table at $t=n/m\ne0$, $m\ne0$, start with
$(t,t,0,1,0)$. Taking $ny$ and $tz$ in place of $y$ and $z$
gives $(1,n,0,mn^2,0)$. At $-27/64$ we use $(1,0,1,0,0)$.
At $P,T,D,R_\infty,R_0$ the corresponding choices are
$(1,0,0,0,0),(1,1,0,0,0),(1,0,1,0,9),(1,0,0,0,1),(1,0,0,1,0)$.
All integral forms here are finite free and include the unit.

**Multiplication tables for a single binary relation.** Let $d\ge 2$,
let $\mathfrak m=(x,y)$ and assume $\mathfrak m^{d+1}=0$.
Suppose the positive-degree monomials of degree at most $d$ other
than $x^d$ number $\dim\mathfrak m$, and $x^d$ is a linear
combination of those monomials. They form a basis of the radical.
To multiply basis elements, add exponents. If their sum has total
degree greater than $d$, return zero. For $x^d$ use the specified
linear combination, and in every other case return the indicated
monomial. Integral replacements give integral tables.

For $d=4$ the normalized tuple $(1,b,c,d',e)$ gives the replacement
$-4b x^3y-6c x^2y^2-4d'xy^3-e y^4$. The charts for the two
complementary quartics have the same normalized coefficients.
Thus field automorphisms act on the single-relation diagram by the
same rule as on the functional diagram. A class has a form over
$k\subseteq\mathbb C$ exactly when its parameter belongs to $k$
(with no condition at infinity or at the three other constant labels).
It has a finite free integral form exactly when it has a rational
parameter or one of these four labels. The normalized coefficients
used for the integral table of the functional give an integral
table of the complementary class by the displayed replacement.

**Recognizing a quartic from its coefficients.** This procedure
works without factoring the quartic. Try the shears
$x\mapsto x+s y$, $s=0,1,-1,2,-2$, in that order, until the
first coefficient is nonzero. Failure is equivalent to the zero
input. For the resulting tuple $(a,b,c,d,e)$ set
\[
 C=ac-b^2,\quad D=a^2d-3abc+2b^3,\quad
 E=a^3e-4a^2bd+6ab^2c-3b^4.
\]
Replacing $y,z$ by $ay,az$ and then subtracting $bx$ from the
new $y$ gives the tuple $(1,0,C,D,E)$.

* If $D=0$ and $E=9C^2$, the form is a square. Output $P$ if
  $C=0$ and the double-double vertex otherwise.
* Otherwise compute $I=E+3C^2$ and $J=CE-D^2-C^3$. Output $T$
  if both vanish, $R_\infty$ if only $J$ vanishes, and
  $R_{-I^3/(64J^2)}$ in the remaining cases.

For rational input all operations are exact over $\mathbb Q$.
The class computed is the **complex** isomorphism class. The
algorithm makes no assertion that equivalent rational tuples are
related by a rational change of basis. Each returned label gives
an integral multiplication table in that complex class.
