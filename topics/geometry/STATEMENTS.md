# Geometry and fields in Lean

[Paper II](../../paper/geometry.pdf) · [Topic guide](README.md) · [Notation and classification](../../lean/STATEMENTS.md) · [Proof locations](../../lean/README.md)

- [Shifted diagrams and dimensions](#shifted-diagrams-and-dimensions)
- [Parameters and fields](#parameters-and-fields)
- [Conjugacy and density](#conjugacy-and-density)
- [Descent and chains](#descent-and-chains)

## Shifted diagrams and dimensions

**Closed orbits.** Put $n=h_1$. Let $\mathcal D(H)$ be the set of
finite sets $D$ of monomials in $x_0,\dots,x_{n-1}$ containing $1$,
closed under taking divisors and satisfying
$$
\#D_i=h_i,\qquad x_i u\in D,\ i<j \quad\Longrightarrow\quad x_j u\in D.
$$
Here $D_i$ is the degree-$i$ part, and $h_i=0$ past the last degree.
The complementary ideal $I_D$ is strongly stable. The map
$D\mapsto\mathbb C[x_0,\ldots,x_{n-1}]/I_D$ gives a bijection
from $\mathcal D(H)$ to the relatively closed orbits of the fixed-$H$
locus. Every class specializes to such a quotient. The first weight
limit preserves the entire radical filtration in word coordinates.

In particular there are finitely many closed orbits for every $H$.
Their number is bounded above by
$\prod_{i=0}^e\binom{N_i(n)}{h_i}$, taking $N_0(0)=1$.
In at most two variables the replacement condition totally orders
the degree-$i$ monomials, so every admissible binary function has
one closed class, even when its diagram is infinite.

**Dimension for arbitrary monomial quotients.** Let $D$ be any finite
divisor-closed standard set with Hilbert function $H$, using all $n=h_1$
variables. Write $B(D)$ for the set of pairs $(i,u)$, $0\le i<n$,
$u\in D\setminus\{1\}$, for which there is a $t\in D$ with
$x_i t\notin D$ and $ut\in D$. Then
$$
\dim O_{A_D}^{\mathrm{pres}}=|B(D)|,\qquad
\dim\operatorname{Der}_{\mathbb C} A_D=n(\ell-1)-|B(D)|.
$$
In particular this counts dimensions for all closed orbits. In the
Leibniz rule for an omitted monomial, a nonzero replacement
$x_i\mapsto u$ cannot have $x_i\mid u$, by divisor closure. Its exponent
change has a unique negative coordinate, so different pairs cannot
cancel at a surviving output.

**Lower bound.** The only classes of presentation-orbit dimension zero
are the field and the full truncations. For every other admissible $H$
all orbits in $Y_H$ have dimension at least $h_1-1$, with strict
inequality for every orbit which is not closed. The bound is sharp at
every embedding dimension $n\ge2$. Closed orbits need not have equal
dimension. For $(1,3,3,1)$ there are exactly two. Their presentation,
law and derivation dimensions are $(2,30,19)$ and $(4,32,17)$.

**Equality in the lower bound.** Suppose $n=h_1\ge2$ and $H$ is
admissible and not a full truncation. Number variables from $1$ to
$n$ in increasing order. Set $N_j=\binom{n+j-1}j$. There are at most
two classes of presentation dimension $n-1$. They can be counted from
$H$ alone as follows.

Choose one of the two columns below for the whole function. In degree
$j$ choose an integer $0\le c_j\le j$. If $c_j=j$, take the entire
degree, so $h_j=N_j$. For $c_j<j$ use the following rule, with
$\alpha$ the exponent vector of a standard monomial.

| |First variable|Last variable|
|---|---|---|
|Standard degree-$j$ words|$\alpha_1\le c_j$|$j-\alpha_n\le c_j$|
|Required $h_j$|$N_j-N_{j-c_j-1}$|$N_{c_j}$|

Whenever $c_j<j$ and $j<e$, require $c_{j+1}<c_j$. Each column
satisfying all these tests contributes exactly one class, given by
its shifted monomial quotient. For $n=2$ the columns coincide, so
use only the first one. For $(1,3,3)$ the two classes are distinct
and both attain the bound. When $H$ has just a quadratic layer after
the generators, equality occurs precisely for positive
$h_2\in\{1,n,N_2-n,N_2-1\}$ below $N_2$. Among these quadratic
functions only $(1,3,3)$ gives two classes attaining the bound.

More generally, after full growth through degree $j\ge1$, a
partial last layer $0<q<N_{j+1}$ passes the last-variable test if
$q=N_k$ for some $0\le k\le j$, and only then. The first-variable
test makes the same assertion for $N_{j+1}-q$.

Both tests can pass at every embedding dimension $n\ge3$. Take
the full layers through degree $n-2$ and put $h_{n-1}=N_{n-2}$.
Here $N_{n-1}=2N_{n-2}$. The two top layers of standard monomials
either avoid $x_1$ or contain $x_n$ as a factor. Any function
attaining the bound twice has continuum many classes and covers,
because a nonempty finite diagram has just one closed class.

Here is the argument. Some word $t$ has a nonempty proper set $A$
of surviving one-letter extensions. All replacements from $A^c$ to
$A$ contribute to the dimension. Equality forces $|A|=1$ or
$|A^c|=1$, with no other blocked replacement. By shiftedness $A$
is a final segment. Thus membership in a given degree depends only
on the number of letters outside $A$ and is an initial segment in
that number. Its largest allowed value is $c_j$. A word with a
missing one-letter extension cannot have a surviving two-letter
extension, exactly the strict decrease above. Conversely these
conditions exclude all blocked replacements except the $n-1$
crossings. Distinct thresholds have distinct sizes. When $n>2$ the
two proper cuts have different sets of blocked replacements, hence
give different shifted diagrams and different classes.

**Quadratic layers.** For $n,r\ge1$ the exact count is
$$
\#\{\text{closed classes for }(1,n,r)\}
 = [t^r]\prod_{j=1}^n(1+t^j).
$$
Indeed, with indices $0,\ldots,n-1$, either $x_0x_{n-1}$ is standard
and the whole last column of $n$ quadrics is standard, or it is missing
and no standard quadric involves $x_0$. Removing the last column in the
first case and deleting $x_0$ in the second leaves a shifted set in
$n-1$ variables. The two inverse constructions give the two terms of
the recurrence. For $N=\binom{n+1}2$ the coefficients at $r$
and $N-r$ coincide for $0\le r\le N$. For $1\le r\le N$ the closed
class is unique exactly when $\min(r,N-r)\le2$. Summing the numbers
of closed classes for $r=1,\ldots,N$ gives $2^n-1$ for each $n\ge1$.
The remaining constant coefficient accounts for the square-zero
algebra, whose Hilbert function is written $(1,n)$.

**Dimension distribution for quadratic layers.** Let $n\ge1$. Encode
a shifted quadratic diagram by bits $\epsilon_1,\ldots,\epsilon_n$.
At step $i$ either insert a first variable with zero products
($\epsilon_i=0$), or append a last variable with all $i$ products
standard ($\epsilon_i=1$). Then
$$
 r=\sum_{i=1}^n i\epsilon_i,\qquad
 p=\sum_{u<v}b_u b_v=\binom n2-\sum_u\binom{b_u}2,
$$
where $b_1,\ldots,b_s$ are the lengths of the maximal constant runs
and $p$ is the presentation-orbit dimension. Thus the number of
closed classes with specified $r>0$ and $p$ is the number of words
with these two statistics. Indeed the sets of surviving partners of
the variables are nested. Distinct sets contribute one forbidden
replacement per pair. Letters in each run have identical partners,
and different runs give different sets.

In particular $p\le\binom n2$, with equality exactly for alternating
words. For $n\ge2$ the two possible values of $r$ are
$\lfloor n^2/4\rfloor$ and $\lfloor(n+1)^2/4\rfloor$.
Each gives exactly one closed class of this dimension. This bound
concerns closed classes. Larger orbits can occur on the same locus.

**Infinite diagrams.** Every constructible union of infinitely many orbits contains continuum many
classes. For every admissible $H$ outside the table there is a
continuum of pairwise incomparable classes of the same orbit dimension
with **the same finite nonempty set of strict specializations**.
Each of them covers each maximal member of this set. In particular
some vertex receives continuum many arrows, and the entire set of
edges has cardinality continuum. Equivalently, $X_H$ is finite if
and only if every vertex receives at most countably many arrows.
The continuum indexing here is a bijection of sets.

Dually there is a continuum of incomparable classes of one orbit
dimension with a common finite strict upper set. That set may be
empty. Thus there are continuum many maximal classes or a single
class with continuum many outgoing arrows. For each individual class
the outgoing set is either finite or of cardinality continuum.
An individual target gives a component exactly when its orbit is open
in the boundary. Every specialization of dimension drop one does so.
There are only finitely many such targets per class. When the outgoing
set is infinite, a constructible subset of continuum many immediate
targets has a common drop of at least two.

**Theorem 3.3 (constructible order and Hasse relation).** Let $V$ and $W$ be finite
dimensional complex vector spaces. For any fixed family of linear maps
$F_t:V\to W$, the set
$$
\{(x,y)\in V\times W:y\in\overline{\{F_t x:t\in T\}}\}
$$
is constructible. The bar denotes Zariski closure **after fixing** $x$.
There is no algebraicity requirement on the index set $T$. The action
on structure constants by any fixed change of basis is linear. Thus on
the locus of laws for any $H$, pairs representing a specialization, a
strict specialization or a cover form constructible sets. For a cover
one excludes the projection of the triples with a strict intermediate
class.

In particular both the incoming and the outgoing neighbours of every
class form constructible unions of orbits. Each of the two cardinalities
is finite or continuum. The same conclusion holds for the minimal and
maximal members of any constructible union of orbits and for either
direction of the order restricted to such a union.

Here is a method for the first assertion. Homogenize the coordinate
functions $t\mapsto F_t x$ by adjoining the constant $1$, and also
include as auxiliary functions the entries of the maps $F_t$. The span
of all products of any fixed degree is independent of $x$. Order the
monomials of that degree additively, putting those without auxiliary
variables first. At $x$ mark the monomials whose functions lie in the
span of earlier ones. The marked set is upward closed under divisibility,
so it has finitely many generators. Requiring these generators to stay
marked gives a constructible patch. On the patch no new monomial can
be marked, by constancy of the dimension of each span. Among the
monomials without auxiliary variables it is enough to test relations
for the marked generators at $(y,1)$, by multiplication and elimination.

The countably many possible finite lists of generators give a finite
subcover. Indeed a countable family of constructible sets over
$\mathbb C$ with the finite intersection property has nonempty
intersection. Project down one coordinate, then use that a countable
intersection of cofinite subsets of a complex line is nonempty.

## Parameters and fields

**Uniformity of the counts.** Let $R$ be a relation between the
classes of types $H$ and $K$ whose pullback to pairs of radical
multiplication tables is constructible. Assign to $a$ the cardinality
of $\{b:R(a,b)\}$, recording infinity separately. This function has
finite range and constructible level sets. Infinity always means
continuum. In particular for a fixed $H$ there are only finitely
many possible pairs (number of incoming arrows, number of outgoing
arrows), and each pair cuts out a constructible union of orbits.
The bound on the finite entries may depend on $H$.

Indeed, in an orbit stratum of dimension $j$ for the individual
orbits, a fibre contains finitely many classes exactly when its
tables form an empty set or a set of dimension $j$. Both conditions
are constructible in the source. Asking for $n$ distinct classes
in a fibre is also constructible, by quantifying $n$ tables and
excluding isomorphisms for distinct indices. Thus the level sets
give a countable constructible partition, hence a finite one after
discarding empty pieces.

**Fields of definition.** Let $K$ be any fixed countable commutative
ring equipped with a homomorphism $K\to\mathbb C$. A finite free
$K$-form of $A$ is a commutative $K$-algebra $B$, free of finite rank,
with $\mathbb C\otimes_K B\simeq A$ as complex algebras. For every $H$
the following conditions are equivalent.

1. There are finitely many complex isomorphism classes.
2. Every class admits a finite free $\mathbb Z$-form.
3. Every class admits a finite free $K$-form.

If there are infinitely many classes, only countably many admit a
$K$-form and continuum many do not. Every closed class still admits
a finite free integral form. The forward implication uses the explicit
multiplication tables. The converse counts finite arrays of coefficients,
so no uniqueness hypothesis on forms is involved.

In the infinite case fix any countable subfield $k\subseteq\mathbb C$.
There is a finitely generated field extension $k\subseteq K\subseteq
\mathbb C$ and an antichain of continuum many classes of one orbit
dimension, none with a $K$-form. All have the same finite nonempty set
of strict specializations. Each of these specializations has a $K$-form,
and one of them is covered by every member of the antichain.
Indeed, take the common boundary above, adjoin the coefficients of
bases for its finitely many algebras and remove the at most countably
many sources admitting descent.

**Theorem 3.1 (parameters of definition).** Fix a countable
subfield $k\subset\mathbb C$. For a class $a$ let $d_k(a)$ be the least $m$
for which the algebra has a form over the algebraic closure in $\mathbb C$
of $k(t_1,\dots,t_m)$ for some complex numbers $t_i$. Thus algebraic
extensions cost no parameters. This is a question about existence of a
form up to isomorphism. The entries of any one marked table can use
more parameters.

Consider a nonempty stratum of laws of orbit dimension $j$, of
dimension $j+s$. On its unmarked classes $d_k$ takes **exactly** the values $0,1,\ldots,s$. Each positive
value occurs on continuum many classes. If $s>0$, the zero value
occurs on countably infinitely many classes. Indeed a section of
positive dimension has infinitely many points of rank zero. Otherwise
deleting that finite, invariant set would give a nonempty constructible
set with no point of rank zero. In particular for every $r$,
modality at least $r$ is equivalent to the existence of a class requiring
exactly $r$ parameters. This convention also handles the empty locus.

The proof first compares the dimension of a constructible set stable
under field automorphisms fixing $k$ with the transcendence degrees of
its points. A coordinate slice over $k$ meeting an orbit in finitely
many points detects the minimum number of parameters for that orbit.
Taking the slice through an orbit containing a point of maximal
transcendence degree gives the full range of minima.

**Corollary 3.2 (an algebraic boundary).** For any fixed countable subfield $k$ the
sources in the infinite case can be chosen with $d_k=1$. A single finite
extension of $k$ defines all their proper specializations. Take the
least orbit dimension with infinitely many classes. Every lower
stratum is finite, so all its classes have parameter count zero. The
classes with parameter count one in the chosen stratum form a set of
cardinality continuum. Partition them by their strict lower sets.
The same argument at the largest infinite stratum gives a common
finite strict upper set, possibly empty, defined over a finite
extension of $k$.

**Corollary 3.4. Parameters along the arrows.** If $d_k(b)>d_k(a)$, there are
continuum many conjugates of $b$ under field automorphisms fixing
$k$ and the class $a$. They have the orbit dimension and parameter
count of $b$, and the same order and cover relations with $a$.
Take a minimum-rank table of $a$ and an isolated representative
of $b$ on a finite section. Some coordinate of the latter must be
transcendental over the former. Conjugation of that coordinate gives
continuum many tables on the section and each class occurs only
finitely often.

Thus a finite set of outgoing neighbours has parameter counts at most
that of the source. For a finite incoming set the analogous assertion
holds relative to the target. Any increase of $d_k$ in a specialization
requires a drop of at least two in orbit dimension. Along a cover with
finitely many outgoing choices at its source and finitely many incoming
choices at its target, the parameter count is constant.

The same common-boundary and common-upper-set conclusions hold over
any base admitting at least one transcendental element in $\mathbb C$.
Finiteness of an orbit-dimension stratum forces all its counts to be
zero over every base. The assumption on transcendence degree only
enters to realize the one-parameter sources.

**Parameters over an arbitrary subfield.** For a subfield
$k\subseteq\mathbb C$ with $\tau=\operatorname{trdeg}_k\mathbb C$,
the parameter counts on a nonempty stratum of dimension $j+s$ and
orbit dimension $j$ are exactly the nonnegative integers $r$ satisfying
$r\le s$ and $r\le\tau$. Every positive level attained has cardinality
continuum. Equivalently the existence of a class of count $r$ means
that the modality is at least $r$ and that $\tau\ge r$. On the orbit
of a class $a$, individual table ranks over $k$ are the integers
between $d_k(a)$ and $d_k(a)+\dim O_a$ that are at most $\tau$.
This explains the extra restriction when $k$ is large. For $k=\mathbb C$
the only possible count on a nonempty locus is zero.

For the underlying statement on constructible sets preserved by
automorphisms fixing $k$ and a finite parameter set $B$, a point of
relative coordinate rank $r$ exists exactly when the dimension is at
least $r$ and $\operatorname{trdeg}_k k(B)+r\le\tau$. In the projection
along one coordinate, a finite fibre adds no rank. A cofinite fibre
can always preserve rank. It can add a new parameter whenever the
available transcendence degree permits it.

The same bound applies to a tuple of tables. If the joint minimum
of the classes is $p$ and the sum of their orbit dimensions is $J$,
the attainable values are exactly $p\le r\le p+J$ with $r\le\tau$.
It also follows that, for $\tau\ge n+1$, modality exactly $n$ is
equivalent to the maximum parameter count being $n$. Without that
hypothesis the maximum may be truncated at $\tau$.

**Sizes over an arbitrary base.** Let $S$ be an infinite
constructible family of classes preserved by field automorphisms
over $k$. The classes in $S$ of parameter count zero have cardinality
**exactly** $|k|$. Each nonempty positive level has cardinality
$|\mathbb C|$. This applies to the full diagram, individual strata
and also the families of tuples below. At a vertex defined over
$\bar k$, an infinite side of the Hasse diagram therefore has
$|k|$ neighbours in the induced subdiagram over $\bar k$.

For the upper bound at zero, the coefficients of the invariant belong
to the algebraic closure of $k$, of the same cardinality as $k$.
For the lower bound, project the code image to a coordinate with
cofinite image. Each value in $k$ outside the finite exceptional
set has a stable nonempty constructible fibre. Cutting down this fibre
over $k$ gives an algebraic point. At any positive level, one
transcendental coordinate already has continuum many conjugates.

**The ranks of all tables of a single class.** Keep the countable
base $k$. For each $a\in X_H$ write $j(a)=\dim O_a$ and
$\rho_k(a)=d_k(a)+j(a)$. As the basis of its radical varies, the
transcendence degrees over $k$ of the multiplication tables of $a$
fill the entire integer interval
\[
  [\,d_k(a),\,\rho_k(a)\,].
\]
In fact a table chosen on a finite section is algebraic over the
entries of every other table of that class. It therefore minimizes
the rank even after adjoining arbitrary finitely many fixed entries.
Apply the relative
point spectrum to its orbit with that one table fixed.

If $b<a$ is any proper specialization, then
\[
  \rho_k(b)<\rho_k(a),\qquad
  d_k(b)-d_k(a)\le j(a)-j(b)-1.
\]
Indeed the orbit boundary is constructible, is preserved by
automorphisms fixing a minimum table of $a$ and has dimension
strictly below $j(a)$. The upper bound follows by taking a table
of $b$ of maximum rank. Thus in any chain from $a$ to $b$ each
strict step uses at least one unit of this combined dimension.

**Relative parameters.** Let $B\subset\mathbb C$ be finite and
$K=\overline{k(B)}$ inside $\mathbb C$. For any finite coordinate
set $C$ the rank over $K$ is
$\operatorname{trdeg}_k(B\cup C)-\operatorname{trdeg}_k B$.
Consequently every table chosen on a finite section over $k$ also
minimizes the rank over $K$. For a class $a$ put $K_a$ equal to the
relative algebraic closure of $k$ with the entries of such a table
adjoined. This field is independent of the choice. It is the least
algebraically closed subfield of $\mathbb C$ containing $k$ over
which $a$ has a form. This characterization holds over any subfield
$k$. If $k$ is countable, then so is $K_a$.

For a constructible set $S$ of classes stable under the field
automorphisms fixing a countable subfield $K$, the dimension of the
union of its radical law orbits is
$\max_{b\in S}(j(b)+d_K(b))$ if $S$ is nonempty. In particular
for a proper specialization $b<a$,
\[
 d_{K_a}(b)+j(b)<j(a),\qquad
 d_k(b)\le d_k(a)+d_{K_a}(b).
\]
This bounds the number of genuinely new parameters, even when
some parameters of the source disappear.

**One finite list of coordinate cuts.** Fix a radical dimension $D$.
There are finitely many coordinate planes in the space of bilinear
multiplication tables on $\mathbb C^D$, each given by fixing some
entries to rational numbers, and an integer $B_D$. In each orbit,
take the union of its **finite** intersections with these planes.
The result is nonempty, has at most $B_D$ elements, and is unchanged
by changing the input basis. The set of all selected tables is
constructible and commutes with every field automorphism of $\mathbb C$.
The planes and $B_D$ can be chosen independently of $H$ and $k$.
This gives a finite set of representatives, with no distinguished
choice of one table.

Every selected table of a class $a$ simultaneously realizes its
minimum coordinate rank over every $k$. Its entries
generate $K_a$ after adjoining $k$ and taking algebraic closure.
If $a$ has a form over a subfield $F\subseteq\mathbb C$, these
entries are algebraic over $F$.

The same finite list argument works for any constructible
equivalence relation in finite-dimensional complex affine space.
Projection to all but the last coordinate and the finite/cofinite
alternative on a line produce a rational plane meeting any given
nonempty constructible set in a finite nonempty set. For each plane
the locus of inputs for which it works is constructible. There are
only countably many rational planes, so the constructible cover
admits a finite subcover. Discarding infinite intersections is a
constructible condition. The number of points in the resulting
finite fibres is uniformly bounded.

**A polynomial invariant and the field of moduli.** Fix an ordering
of the $D^3$ entries of a table, where $D=\dim\mathfrak m$. For each
class $a$ let $S_a$ be the finite set of tables just constructed. Set
\[
 f_x(T)=\sum_{i=0}^{D^3-1}x_i T^i,\qquad
 P_a(T,Z)=\prod_{x\in S_a}(Z-f_x(T)).
\]
The polynomial is monic in $Z$, of $Z$-degree between $1$ and $B_D$,
and of $T$-degree at most $D^3 B_D$. It is a complete invariant for
classes with fixed $H$. Indeed its polynomial roots recover the entire
set $S_a$. Applying a field automorphism to the coefficients gives the
polynomial of the conjugate class.

For an arbitrary subfield $k\subseteq\mathbb C$, let $M_k(a)$ be the
field generated by $k$ and the finitely many coefficients of $P_a$.
It is the fixed field in $\mathbb C$ of all automorphisms over $k$
preserving the isomorphism class of $a$. Hence it is independent of the
choices in this construction. Every field of definition containing
$k$ contains $M_k(a)$. The algebraic closure of $M_k(a)$ inside
$\mathbb C$ is the least algebraically closed field of definition
containing $k$.

One need not assume that the field of moduli is itself a field of
definition. Adjoining the entries of **any one** selected table to
$M_k(a)$ gives a field of definition of degree at most $B_D$.
Indeed, every automorphism over the coefficient field permutes $S_a$.
An element of $\mathbb C$ with only finitely many conjugates over a
subfield is algebraic over it, by the conjugacy argument below.
Every embedding of the finite extension generated by the entries
extends to an automorphism of $\mathbb C$. Distinct embeddings yield
distinct selected tables. Separability gives the asserted degree
bound, including over uncountable $k$.
More precisely, the degree of this particular extension equals the
number of conjugates of the chosen table over $M_k(a)$. For a finite
tuple with finite orbit over any subfield of $\mathbb C$, restriction
to the generators identifies the embeddings of the generated field
with its orbit. The case of a singleton orbit gives the fixed-field
assertion.

Consequently, the parameter count of $a$ over any $k$ is the
transcendence degree over $k$ of the coefficients of $P_a$. For
algebraically closed $L$ containing $k$, the following are equivalent.

* The unital algebra has an $L$-form.
* All coefficients of $P_a$ belong to $L$.
* Every automorphism of $\mathbb C$ over $L$ fixes $a$.

Thus the parameter count, the least algebraically closed field of
definition, the minimum table statements, and the joint rank
identities need no countability hypothesis. Over countable fields
the ambient bound on ranks is automatic, and the algebraic level
is at most countable.

**The image of the classes in affine space.** With the polynomial
invariant above, the map from multiplication tables to coefficient
tuples has constructible graph. For a family of classes, the set
of its codes is constructible if and only if its full inverse
image on the space of laws is constructible. This also holds for
relations on two classes, including the order and the Hasse graph.
In particular the quotient is represented by a constructible subset
of a fixed affine space. No claim of a geometric quotient or a
regular quotient morphism is needed. The dimension of the code
image is the modality of $H$ when the law locus is nonempty.
Over the stratum of $j$-dimensional orbits the image has dimension
$s$ when the law stratum has dimension $j+s$. The equivalent
lower-bound statements include empty loci.

For a fixed number of selected tables, first list the tables in any
order. Distinctness and membership are constructible. The assertion
that there is no further selected table follows by projection and
complement. On this locus every coefficient of the product is a
polynomial in the entries of the listed tables. Project away the
listing, and take the finite union over the possible cardinalities.
The resulting coefficient tuple is independent of the listing.

**Linear coordinates for modality.** Let $S\subseteq\mathbb C^I$
be constructible, with $I$ finite. For $m\ge0$ the following
conditions are equivalent, including for $S=\varnothing$.

1. $\dim S\le m$.
2. There exists a matrix $P\in\mathbb Q^{m\times I}$ such that
   the fibres of $P|_S$ are finite.
3. Such a matrix exists with a uniform finite bound on all the
   fibre sizes.

Indeed if $\dim S<|I|$, choose a nonzero polynomial vanishing on
$S$. Its highest nonzero homogeneous part is nonzero at a direction
$v$ with positive integer coordinates. Each line parallel to $v$
therefore meets $S$ in a finite set. Project along that direction.
The image is constructible and has dimension at most $\dim S$.
Repeat until only $m$ coordinates remain. The converse is the
dimension bound for maps with finite fibres. Uniformity follows
from constructibility of the graph.

Apply this to the coefficient image of the classes. **Modality at
most $m$ is equivalent to the existence of $m$ rational linear
combinations of the coefficients with uniformly finite fibres on
isomorphism classes.** In modality one this gives a single complex
number $t(A)$ per class, with cofinite image. The coefficient
tuple is algebraic over $k(t(A))$ for every subfield $k$ and
has extension degree at most the fibre size. In general the same
holds with $m$ values $t_1(A),\ldots,t_m(A)$. In particular the
parameter count of $A$ over any $k$ is the transcendence degree of
these $m$ values. The bound concerns all classes simultaneously,
including the exceptional fibres.

There is also a bound on fields of **definition**. If the fibre has
$b$ classes and the rational table cuts have bound $C_D$, the class
has a form over an extension of $k(t_1(A),\ldots,t_m(A))$ of degree at
most $bC_D$. Indeed the conjugates of one selected table above this
field belong to the union of the selected tables of those $b$ classes.

**Reading a top level from one fibre.** More generally let $f$ be any
map from classes to $\mathbb C^m$ with finite fibres that commutes
with $\Gamma_k$. No constructibility of $f$ is required here.
Then the coordinates of $f(A)$ have rank $d_k(A)$. If $m$ is
available over $k$, the existence of such a map is equivalent to
modality at most $m$. To see this, choose any $m$-tuple $u$ of
algebraically independent complex numbers over $k$. Then
$$
 \{\Gamma_k A : d_k(A)=m\} =
 \{\Gamma_k A : f(A)=u\}.
$$
Indeed all independent $m$-tuples over $k$ are conjugate.
Consequently the one finite fibre meets every top orbit. Its
partition by $\Gamma_k$-orbits is the orbit partition under
$\operatorname{Aut}(\mathbb C/k(u))$ within that fibre. Each part
has size $[M_k(A):k(u)]$ for any of its members $A$. Thus choosing
one representative $A_O$ in the fibre for each top orbit $O$
gives the exact count
$$
  |f^{-1}(u)|=\sum_{O}[M_k(A_O):k(u)].
$$
The fibre is nonempty exactly in modality $m$ under these hypotheses.

For $m=1$ a rational linear form on the code has finite fibres and
cofinite image if and only if it witnesses modality one in this
sense. In precise existential terms, such a form exists exactly in
modality one. Every such form takes transcendental values over $k$
precisely at the classes of parameter count one over $k$.

**Separating linear coordinates.** If $\dim S\le m$ there is
a rational matrix with $2m+1$ rows whose restriction to $S$ is
injective. Apply the finite-fibre result to the set of all
$\lambda(x-y)$ with $x,y\in S$ and $\lambda\in\mathbb C$. This
has dimension at most $2m+1$. Its intersection with the kernel
is finite, hence contains no nonzero vector by scaling. Applied
to the classes, these $2m+1$ values determine a class uniquely
and generate its field of moduli over every base. The results are
existence statements. They do not specify a matrix of minimal
height.

**One extra algebraic value.** Let $f$ be a rational linear
projection of the coefficient image to $\mathbb C^m$ with all
fibres of cardinality at most $B$. Number the $d$ coordinates of
the invariant $c(A)$ from $0$ to $d-1$. Write
$$
 h_a(x)=\sum_{i=0}^{d-1} x_i a^i\quad(a\in\mathbb N).
$$
For each $u\in\mathbb C^m$ choose the least nonnegative integer
$a=a(u)$ such that $h_a$ separates all points in the fibre above
$u$. This integer is at most $B^2(d-1)$ for $d\ge1$. With $d=0$
choose zero. Indeed every pair of unequal points forbids at most
$d-1$ values. For a fixed integer the existence of a collision is
constructible. Therefore $a$ is a constructible finite-valued
function, invariant under every field automorphism of $\mathbb C$.

The pair
$$
             (u,t)=(f(c(A)), h_{a(u)}(c(A)))
$$
is a complete invariant with constructible graph and constructible
image in $\mathbb C^{m+1}$. For every subfield $k$ its entries
generate $M_k(A)$. Hence the additional scalar $t$ generates the
finite extension of the field $k(u)$ and its degree is at most $B$.
The first $m$ values already compute all parameter counts. This
strengthens the linear separation bound by permitting the final
linear form to depend constructibly on $u$.

Above each $u$ the possible last entries are precisely the roots
of a monic polynomial of degree the size of the fibre. Its roots
are distinct, and its coefficients belong to $k(u)$ for every
base field $k$. The polynomial at an empty fibre is $1$. In
particular a modality-one locus admits a constructible injective
map into the affine plane, finite-to-one over its first coordinate,
with the second coordinate algebraic over the first.

In these coordinates a set of classes is constructible exactly when
its image is constructible. Its dimension is unchanged. The same
constructibility equivalence holds for relations, including the
specialization order and its cover relation. This does not assert
that specialization is the ambient Zariski order on the tuples.

**Factorization over the parameter field.** Set $L=k(u)$ and
write $P_u\in L[T]$ for the monic equation just constructed. For
classes $A,B$ above $u$, the following are equivalent.

* The classes are conjugate by an automorphism of $\mathbb C/k$.
* Their last coordinates have the same minimal polynomial over $L$.

Indeed an automorphism relating the two classes fixes $u$, and
every conjugacy between the last values over $L$ extends to
$\mathbb C$. The pair of coordinates separates classes. Thus the
distinct monic irreducible factors of $P_u$ are in bijection with
the conjugacy orbits meeting this fibre. The degree of each factor
is the number of classes it contributes, namely $[M_k(A):L]$.
For algebraically independent $u$ the factors are therefore in
bijection with *all* orbits of parameter count $m$. In particular
a single top orbit is equivalent to irreducibility of $P_u$.
If the fibre is empty then $P_u=1$ and there are no factors.

**Descent of the defining equations.** Let $k\subseteq\mathbb C$
be any subfield and $S$ a subset of a finite-dimensional affine
space. The following are equivalent.

* $S$ is a finite Boolean combination of polynomial equations
  with coefficients in $k$.
* $S$ is constructible over $\mathbb C$ and is preserved by every
  automorphism of $\mathbb C$ fixing $k$.

Here is a short proof of the converse. For $x$ outside the
closure choose a polynomial vanishing on $S$ but nonzero at $x$,
with the smallest possible number of monomials. Normalize one
coefficient to $1$. Subtract a conjugate. The difference vanishes
at $x$ by minimality. If it were nonzero, a multiple could be
subtracted from the original polynomial to remove another
monomial without changing its value at $x$. Thus the normalized
polynomial is fixed and has coefficients in $k$. By Noetherianity
the closure is cut out by finitely many of these equations.

Every nonempty constructible $S$ contains a nonempty relatively
open subset of its closure. Indeed write $S=\bigcup_i(C_i\setminus
D_i)$ with $C_i,D_i$ closed. Pick $x\in S$ lying in the fewest
$C_i$, and a piece $j$ containing $x$. Away from the union of the
$C_i$ missing $x$, all points of $S$ lie in $C_j$ by minimality.
This remains true on the closure. Removing also $D_j$ gives the
required open set. Apply Noetherian induction to the complement
of $S$ in its closure, whose vanishing ideal is strictly larger.

In particular the coefficient image, the shorter encoding, the
specialization relation and the Hasse relation on those coordinates
all have finite Boolean descriptions over the prime field. These
existence statements do not bound the number or degrees of the
equations.

**Finite rational descriptions.** Suppose the graph of a partial
function $F\colon\mathbb C^I\dashrightarrow\mathbb C^J$ is a finite
Boolean combination of polynomial equations over a subfield $k$.
Here $I,J$ are finite and the domain can be any constructible subset.
There is a finite partition of the domain into sets defined over
$k$ on each of which every output coordinate is a quotient of
two polynomials over $k$ in the inputs, with denominator nonzero
throughout the piece.

First shrink the field to a countable subfield containing the finitely
many coefficients used in the graph. An automorphism fixing the
inputs and those coefficients must fix the outputs by uniqueness.
Consequently each coordinate belongs to the field generated by
the inputs. Represent it by polynomials with nonzero denominator.
The resulting countably many constructible tests cover the graph,
so a finite list suffices. Project each successful test to the
domain. Disjoint pieces result by taking the first successful test.

For the shorter encoding the coefficients of its monic equation
are piecewise rational over the prime field in the $m$ parameters.
The original coefficient invariant is piecewise rational in the
$m+1$ entries consisting of the parameters and a root. No choice
of a representative algebra is involved in this inversion.

**Simultaneous interpolation over the parameters.** A finite-valued
relation $R\subseteq\mathbb C^I\times\mathbb C^J$ defined over $k$
admits a more precise description. Fix a bound $N$ on all fibre
sizes. For each input $u$, set $n=|R_u|$ and let $t$ be the first
separating form as above. One monic polynomial $P_u$ of degree
$n$ and polynomials $G_{u,j}$ of degree less than $n$ satisfy
$$
 R_u = \{(G_{u,j}(t))_{j\in J}:P_u(t)=0\}.
$$
The roots are simple and the map from roots to points is bijective.
At $n=0$ take $P_u=1$ and all $G_{u,j}=0$. All their coefficients,
padded with zeros up to bounds $N$ and $N-1$, are simultaneously
piecewise rational over $k$ in $u$. Thus the finite partition is
on the parameter space alone, before any root is chosen.

Indeed the $G_{u,j}$ exist by interpolation and are characterized
by the degree bound and the identities on all points of $R_u$.
These are constructible conditions preserved by automorphisms over
$k$. Uniqueness and the finite rational description theorem apply
to the complete tuple of coefficients.

Conversely any such array of piecewise rational coefficients
defines a relation over $k$ with finite fibres. The equations
$P_u(t)=0$ and $G_u(t)=y$ are polynomial in the array, the root
and the output. Quantifying the array and root preserves
definability over $k$. The finite fibre property follows from
monicity. Consequently this description characterizes exactly the
finite-valued relations defined over $k$.

**Equations for multiplication tables.** Fix linear parameters
$p$ with finite fibres and let $D$ be the radical dimension.
For a parameter value $u$ let $T_u$ be the union of the selected
sets of tables for all classes above $u$. This relation is defined
over the prime field. The selected sets are nonempty, finite and
pairwise disjoint, so
$$
 |p^{-1}(u)|\ \le\ |T_u|
   =\sum_{A\in p^{-1}(u)} |S_A|
   \ \le\ B_D |p^{-1}(u)|.
$$
Interpolate this relation to obtain a second equation, now for
the tables. For each $u$ its roots correspond bijectively to pairs
$(A,x)$ with $p(A)=u$ and $x\in S_A$. Evaluating the decoding
polynomials gives the entries of the actual multiplication table
$x$ of the radical. Adjoining the identity gives the algebra.
The class equation has one root for each isomorphism class.
The table equation can have several roots for the same class.

Over every subfield $k$, at a root $t$ of the table equation the
extension of $L=k(u)$ generated by $t$ is exactly the extension
generated by the resulting table entries. This is a field of
definition for its class of degree at most $|T_u|$ over $L$.
The root determines the table and conversely. No assumption of
a rational choice of one table per isomorphism class is needed.

**Optimality for families of representatives.** For any $H$ and
$m\ge0$, the following are equivalent.

1. The modality is at most $m$.
2. A constructible relation in $\mathbb C^m$ and radical tables has
   finite fibres over the parameters and covers every isomorphism
   class. Repeating classes at different parameter values is allowed.
3. A single monic separable equation in one additional variable
   and polynomial output coordinates describe such a family. The
   coefficients are piecewise rational over the prime field in the
   $m$ parameters. All outputs are valid tables. Each class occurs
   at precisely one parameter tuple, possibly at several roots.

The table construction proves the strongest existence statement.
For the converse choose a countable field containing the coefficients
of a description of the relation. At a fixed tuple every output
table has finite conjugacy orbit over the field of that tuple.
Therefore its entries are algebraic over the parameters and every
represented class has count at most $m$. The conclusion still holds
if the relation in (2) also contains extraneous outputs.

Consequently, among admissible Hilbert functions the finite
rows are exactly those admitting zero-parameter normal forms.
The modality-one list consists precisely of the functions
admitting one-parameter normal forms but no zero-parameter family.
For $H=(1,4,8)$ one parameter suffices, while for $(1,5,2)$
even the weaker covering condition (2) is impossible with one.

**Uniform formulas on an open set.** A finite-valued
constructible relation defined over $k$ has constant fibre size
on the complement of the zero set of a nonzero polynomial $g$
over $k$. Its entire array of equation and interpolation coefficients
is given there by a single tuple of rational functions over $k$.
The open set can be made common to finitely many such systems.
It contains every tuple algebraically independent over $k$.

To see this, a Boolean formula over $k$ has constant truth value
where all of its nonzero test polynomials are nonvanishing. Apply
this to the finite partition and to the finitely many cardinality
tests. Take the product of the nonzero test polynomials.
A positive integer tuple lies in the resulting open set. In one
variable only finitely many values are excluded, all algebraic
over $k$. For a modality-one function with the prime field as
base, this gives rational formulas for both the class and table
equations away from finitely many algebraic exceptions.

**Diagrams on the finite fibres.** Fix the linear parameter map
$p$. For an arbitrary parameter $u$ consider the finite partially
ordered set $p^{-1}(u)$ with its induced specialization order.
Also record which pairs are covers in the *whole* class space,
and at each vertex record its orbit dimension and its two
valencies in that space. A cover of the induced order need not
be an ambient cover, since an intermediate class may lie over
another parameter.

Outside one proper hypersurface over the prime field this entire
finite diagram is constant up to isomorphism preserving all the
recorded data. A fibre at a positive integer tuple realizes it.
In one parameter only finitely many algebraic exceptions are needed.
The same exceptional set may be used for the formulas above.

To prove this, enumerate the fibre at an algebraically independent
tuple. The condition that a fibre contains a tuple with the same
labelled comparisons, ambient covers, dimensions and valencies is
constructible. Conjugation preserves the condition, so it is defined
over the prime field. It holds at the chosen independent tuple and
therefore on a nonempty principal open set over that field. The
comparisons imply injectivity. On intersecting with the open set
of constant fibre size the tuple exhausts the fibre.

**Simultaneous diagrams, including the exceptional parameters.**
Fix a finite set of labels. For every label let $S_i(u)$ be
a finite set of classes whose graph, in the coefficient invariant,
is constructible over $k$. Write $D(u)=\bigcup_i S_i(u)$. Record
the induced order on $D(u)$, its ambient covers, orbit dimensions
and ambient valencies, and all memberships in the $S_i(u)$.

There are only finitely many isomorphism types for these data.
Each type cuts out a constructible stratum over $k$ in the
parameter space and has a representative at a tuple algebraic
over $k$. One stratum contains a principal open set over $k$
and has a representative at a positive integer tuple.

Indeed, uniform finiteness bounds the size of the union. For each
possible size, enumerate a reference union and test for a tuple
with the same comparisons, covers, numerical labels and memberships.
This is a test over $k$ by projection. Membership forces the tuple
into the union and the order detects distinctness. Equality of the
sizes forces surjectivity. There are only finitely many such finite
arrays. Use algebraic points in nonempty constructible sets and
constancy of a finite collection of tests on a common open set.

In particular, take any fixed number of parameter fibres for $p$
and also name every closed class separately. This records all
cross-fibre comparisons and covers, includes repeated and empty
fibres, and fixes each closed vertex individually. Closed classes
have integral representatives, so the tests are over the prime
field. This gives a finite partition for configurations of each
fixed size. It does not assert a finite partition of the line
whose Cartesian powers work simultaneously for all configurations.

**A common finite extension for samples.** Choose one parameter tuple
for every diagram type. The choices may be made so that all the tuples
and *every* selected table at the corresponding vertices are defined
over one finite extension of $k$. Indeed, take algebraic witnesses.
The coefficient invariant of each vertex belongs to a finite fibre
defined over its parameters, so it is algebraic over $k$. Each selected
table generates the same relative algebraic closure as this invariant.
Adjoin the union of all these finite sets of entries. This concerns
representatives of the finitely many types for a fixed family. It
does not place the original complex vertices over a single number
field.

**Pairs of one-parameter fibres.** Suppose $p$ has one parameter.
There are a symmetric nonzero polynomial $G(X,Y)$ over the prime
field, vanishing on the diagonal, and a pair of distinct positive
integers $a,b$ with $G(a,b)\ne0$ such that all ordered pairs
$(u,v)$ with $G(u,v)\ne0$ have the same labelled diagram as $(a,b)$.
This includes the ambient arrows between the two fibres in either
direction and the incidences with every closed vertex.

Let $E$ consist of the values $u$ for which $G(u,Y)$ vanishes
identically. This is a finite set of algebraic numbers. Outside
$E$ each parameter has at most a fixed number of exceptional
partners, all algebraic over the field generated by that parameter.
Thus, after deleting finitely many rows and columns, failures of
the generic comparison lie in a symmetric algebraic relation with
uniformly bounded finite fibres. This permits infinitely many
exceptional pairs.

To see this, take the open set for the simultaneous diagram
with two labels. Multiply its equation by the transpose and by
$(X-Y)^2$. A nonzero value at a positive integral pair exists.
Specialize to a line and bound the number of roots by the degree.
The exceptional rows lie among the roots on a single nonzero
slice. Conjugating shows the indicated algebraicity.

The polynomial can be chosen so that the same rational formulas
for both equations and their interpolants hold on every
nonexceptional row. Pull back the common open set along the first
coordinate and then symmetrize. Two ordered pairs off the curve
can thus be compared directly by composing through the sample.

**Cross-fibre restrictions.** Off this curve, any specialization
from a class over $x$ to a class over $y$ drops orbit dimension
by at least two. If it is an arrow, the source has continuum many
targets and the target has continuum many sources. In particular
every unit drop and every arrow incident on the relevant side to a
finite valency lies over the curve.

Indeed, compare with a good pair consisting of an integer and a
transcendental number. The two classes there have parameter counts
zero and one. Use the dimension and finite-target inequalities along
a specialization and an arrow, respectively. Reverse the sample pair
to apply the finite-source inequality. The diagram comparison
transports all the relevant numerical labels.

**Dimension of a relation on classes.** For a constructible
relation $R\subset X_H\times X_K$ use its image on pairs of
coefficient invariants to measure its dimension. If $R$ is
invariant over a countable field $k$, this dimension is at least
$r$ if and only if some $(A,B)\in R$ satisfies
\[
d_k(A)+d_{k(A)}(B)=r ,
\]
where $k(A)$ is the relative algebraic closure of the field
generated by the class invariant over $k$. The sum is symmetric
and is the minimum joint transcendence degree of two representing
tables. Over a general field the same test requires $r$ to be
available over $k$. This follows from the dimension test on the
concatenated invariant and the tower formula.

If the two modalities are bounded by $m,n$, the dimension is at
most $m+n$. With both modalities at most one, dimension two is
equivalent to infinitely many classes on the first side having
infinitely many partners. The same condition on the second side
is equivalent to it. Indeed, an infinite fibre gives a partner of
positive relative rank, and infinitely many such fibres give one
over a class of positive rank. Both ranks are bounded by one.
Conversely, a pair of joint rank two forces both infinitudes.
The set of classes with an infinite fibre is constructible.
Taking a countable field of definition removes any additional
invariance hypothesis.

**One sample tests for two-parameter arrows.** For a scalar
parameter, fix the symmetric curve and sample $(a,b)$ above.
The following conditions are equivalent.

* There is an ambient arrow from the fibre at $a$ to the fibre at $b$.
* Every ordered pair off the curve admits such an arrow.
* Infinitely many classes have infinite outgoing valency.
* Infinitely many classes have infinite incoming valency.
* The relation of ambient arrows on class invariants has dimension two.

If an arrow exists at the sample, comparison transports it to every
pair off the curve. Each nonexceptional row then supplies a class
with infinitely many targets. If there is no sample arrow, every
arrow lies on the curve. A class with infinitely many targets must
then lie over one of the finitely many entirely exceptional rows.
These rows contain only finitely many classes. The dimension test
above gives the remaining equivalences. When the modality is exactly
one the dimension in the latter case is one, since the Hasse diagram
has infinitely many arrows.

**Complementary terminal layers in arbitrary degree.** Write
$N_i(n)=\binom{n+i-1}i$, fix $n\ge 1$, $d\ge 2$ and $q,r>0$
with $q+r=N_d(n)$. Let
\[
 H_q=(1,n,N_2(n),\ldots,N_{d-1}(n),q),\qquad
 H_r=(1,n,N_2(n),\ldots,N_{d-1}(n),r).
\]
Use the same truncated polynomial algebra
$T=\mathbb C[x_1,\ldots,x_n]/(x_1,\ldots,x_n)^{d+1}$
for both presentation spaces. Set $W=\mathfrak m_T^d$.
The presentations at $H_q$ are precisely the $r$-planes in $W$,
and conversely at $H_r$. Pair $W$ with itself by the perfect
symmetric bilinear form determined by
\[
 \langle (\sum u_i x_i)^d,(\sum v_i x_i)^d\rangle=(\sum u_i v_i)^d.
\]
Taking the perpendicular gives an involutive correspondence of
presentation spaces. It intertwines the actions through inverse
transpose on the linear parts. Thus it induces a bijection on
unmarked complex isomorphism classes.

Every normalized quotient chart on either side admits a chart
on the other side in which the perpendicular map is polynomial.
Indeed, the marks fix a common complement $U$ to every kernel $J$
on the chart. The projection onto $J$ along $U$, restricted to $W$,
has a fixed kernel $U\cap W$. Its adjoint has fixed image
$(U\cap W)^\perp$ and kernel $J^\perp$. Extend that adjoint by the
identity on a fixed complement to $W$ in $T$. The extended maps
are projections with common image. Coordinates on this image
give the required normalized quotient maps.

It follows that the correspondence preserves specialization,
covers, the presentation dimensions of all unions of classes and
all modality thresholds.

Here is the change of *absolute* dimensions, also for infinite
orders. Put $D_i=\sum_{j=1}^{d-1}N_j(n)+i$ and suppose $q\le r$.
For any two classes $A,B$ on the two sides with equal presentation
orbit dimension, in particular for a dual pair, one has
\[
\begin{aligned}
 \dim\operatorname{Aut} B-\dim\operatorname{Aut} A&=n(r-q),\\
 \dim O_B-\dim O_A&=(r-q)(D_q+D_r-n).
\end{aligned}
\]
The second formula holds for every nonempty union of law orbits
and its dual. The additive version also holds for the empty set,
with dimension $-\infty$. Indeed the offsets from presentation to
law dimension are $D_i(D_i-n)$, while the sum of presentation
and automorphism dimensions is $nD_i$. Taking minima gives the
same two shifts. Consequently either minimum distinguishes the
two profiles when $q<r$. Even an arbitrary bijection of the class
sets can preserve either numerical label everywhere only if $q=r$.

For $n=2$ the terminal quartic diagram also classifies $(1,2,3,4,4)$ by the coefficients of a
single relation. The coefficient convention for the relation is
$a x^4 + 4b x^3y + 6c x^2 y^2 + 4d'xy^3 + e y^4$, with $d'$ the
fourth tuple entry.

The quotient map on $W$ in two chosen generators is pairing with
this relation, times a nonzero generator of the fourth power. This
proves the correspondence for an arbitrary tuple, including tuples
whose first and last entries vanish. For a nonzero tuple there is
exactly one class with this equation and Hilbert function
$(1,2,3,4,4)$. Its entire ideal in the truncation is generated by
the equation. The law dimensions there are $144,145,145,146$ at
$P,T,D,R_t$ and the derivation dimensions are $25,24,24,23$.

The same argument transfers modality one from $(1,4,2)$ to $(1,4,8)$,
from $(1,3,6,1)$ to $(1,3,6,9)$ and from $(1,2,3,4,1)$ to
$(1,2,3,4,4)$. The last upper estimate follows from
the uniform binary argument below.

**Fields of definition by presentations.** For a subfield $k\subseteq\mathbb C$
and a class $a$ of any Hilbert function $H$, the following are
equivalent.

1. $a$ has a finite free $k$-form.
2. Some minimal presentation $T_H/J$ of $a$ has $J$ invariant under
   every coefficient automorphism of $\mathbb C$ fixing $k$.
3. Some presentation of $a$ has a quotient chart, marked by words,
   whose coordinates on all words lie in $k$.

The action here fixes the variables of the truncated ring. In (2)
one presentation must work simultaneously for all automorphisms.
Stability of its orbit alone means that the field of moduli is
contained in $k$. The proof starts with the radical parts of a basis
defined over $k$ and chooses the generators among these by reduction
modulo the square. Conversely choose a basis of the quotient from
the images of words. The multiplication constants are fixed, hence
belong to $k$.

In every word chart of an invariant presentation, write each word
minus the combination of the marked words given by its quotient
coordinates. These differences span the ideal and are fixed
simultaneously. Thus invariance is also equivalent to the existence
of a basis of the ideal consisting of fixed vectors.

**The field and parameter spectrum of an ideal (§3, after Theorem 3.1).**
Fix an algebra class $a$, its orbit $F_a$ in the minimal presentation
space, a subfield $k\subseteq\mathbb C$, and a basis of words $w$ that
works somewhere on $F_a$. Let $U$ be any open subset of the presentation
space meeting $F_a$. Neither $U$ nor its equations have to be defined
over $k$. For $J\in F_a$, let $k(J)$ be generated over $k$ by the
quotient coordinates in any word basis valid at $J$.

For every $L\supseteq k$ one has $k(J)\subseteq L$ if and only if $J$
is fixed under $\Gamma_L$. Thus the field is independent of the word
basis. Complementary terminal ideals have equal fields, point by point.
Put $c=d_k(a)$, $p=p(a)$ and $t=\operatorname{trdeg}_k\mathbb C$.
Then
$$
\{\operatorname{trdeg}_k k(J): J\in F_a\cap U,\ w\text{ works at }J\}
=\{m\in\mathbb N:c\le m\le c+p,\ m\le t\}.
$$

Consequently, over a countable $k$, modality is at most $b$ if and
only if for each $a$ there is a nonempty open part of its orbit on
which $\operatorname{trdeg}_k k(J)\le b+p(a)$. Equivalently this holds
for every ideal of the given type.

For $p>0$, the minimum occurs $|k|$ times, and every attainable higher
value occurs $|\mathbb C|$ times. Exactly $|k|$ ideals have $k(J)=k$
if the class admits a $k$-form, and none otherwise. This counts ideals
of a single complex class. An ideal attaining the minimum may require
an algebraic extension of the field of moduli. When $p=0$, the only
ideal in the whole presentation space is zero, with rational coordinates.

To prove the formula, the chart is the image of the space of radical
laws of the class and generator data where the frame determinant is
nonzero. It is constructible. All charts meeting an irreducible family
measure its full dimension, by density of their overlaps and changing
quotient frames. The orbit is irreducible of dimension $p$. Its word
charts are stable over the field generated by the complete invariant
of $a$, which is contained in every $k(J)$. Apply the relative rank
spectrum over these invariant coordinates. For an additional open
condition choose a principal open inside it. Take the union of its
conjugates, apply the spectrum there and transport the point back.
Finitely many conjugates suffice by Noetherianity, so any coordinate
transcendental over the invariants yields continuum many solutions
even in the original open.

For descent, fix a radical multiplication table over $k$ and vary the
generator data. The conditions pull back to nonvanishing of nonzero
polynomials. Even fewer than $|k|$ such conditions, each attainable
on $F_a$, have a common solution in $k$. If $p>0$, excluding fewer
than $|k|$ individual points gives the lower count. For the upper
count, the normalized coordinates recover the ideal. The minimum
rank is equivalent to invariance over the algebraic closure of the
field of moduli in $\mathbb C$, which has cardinal $|k|$.

**Arithmetic of complementary terminal layers.** For every paired
$H,K$ and $a\in\mathrm{Classes}(H)$ the annihilator order isomorphism
commutes with every field automorphism of $\mathbb C$. It identifies
the fields of moduli and the parameter counts over every subfield.
Moreover $a$ has a $k$-form if and only if its dual does, without
assuming $k$ algebraically closed. Indeed coefficient conjugation
preserves the pairing on pure powers and hence everywhere. Orthogonal
complements carry invariant presentations to invariant presentations.
These statements also apply to the middle layer when it is self-dual.

**Radical tables, rational forms and integral orders.** For every $H$
a class $a$ has a form over a subfield $k\subseteq\mathbb C$ if and only
if its radical multiplication orbit contains a table with all entries
in $k$. A basis of the radical can be selected from the radical parts
of any defining unital table. Their products again have coordinates
fixed by all automorphisms over $k$.

In particular, for an individual complex class the existence of a
$\mathbb Q$-form, a finite free $\mathbb Z$-form and a representing
integer radical table are equivalent. If $c_{ij\ell}$ is a rational
radical table, multiply every basis vector by the same positive common
denominator $M$. The new constants are $M c_{ij\ell}$. Adjoin $1$
unchanged. This includes the zero-dimensional radical with $M=1$.
Thus complementary terminal classes admit integral forms simultaneously.

## Conjugacy and density

**Arbitrary unions and conjugacy.** If $S$ is any set of classes
with common presentation-orbit dimension $j$, then
$$
 \dim Y(S)=j+\dim c(S).
$$
Here $Y(S)$ is the union of the corresponding presentation orbits
and $c$ is the complete invariant of Theorem 3.1. The analogous
identity holds for laws with their common orbit dimension. Dimensions
are taken after closure. For a constructible family the identity follows
by taking a countable field of definition and maximizing the rank of
the coefficients of a law. For arbitrary $S$ close it in the space
of classes and restrict to the same stratum. This gives a constructible
superset with unchanged presentation dimension. Conversely, close
$c(S)$ and take its preimage on the stratum. This gives a constructible
superset with unchanged invariant dimension. The two bounds prove the
identity.

Fix a subfield $k\subseteq\mathbb C$ and write $\Gamma_k=\operatorname{Aut}(\mathbb C/k)$.
For each class $A$, with no restriction on $H$,
$$
 \dim Y(\Gamma_k A)=p(A)+d_k(A),\qquad
 \dim\mathcal L(\Gamma_k A)=o(A)+d_k(A).
$$
Indeed the dimension of the conjugates of a finite tuple $x$ is its
transcendence degree. The closure is defined over $k$, so it bounds
the rank of $x$ from above. Project the closure with rational linear
forms and finite fibres onto as many coordinates as its dimension.
A polynomial relation over $k$ on the projected tuple vanishes on the
whole projected closure, hence is zero. Apply this to $x=c(A)$.

**Local counts.** Suppose the whole class space is irreducible as
above. Write $g=b-P$ and let $U$ be any nonempty open subset. The
coefficients defining $U$ may be arbitrary complex numbers. Then
$$
 \overline{\Gamma_k A}=X(H)
 \quad\Longleftrightarrow\quad d_k(A)+p(A)=b
 \quad\Longleftrightarrow\quad p(A)=P,\ d_k(A)=g .
$$
The last equivalence uses that a dense orbit meets the invariant open
set of largest orbits. When $g>0$, the following counts refer to
$U\cap\{p=P\}$, for $0\le m\le \operatorname{trdeg}_k\mathbb C$.

| Parameter count $m$ | Complex classes | Distinct $\Gamma_k$-orbits meeting the set |
|---|---:|---:|
| $0$ | $\lvert k\rvert$ | $\lvert k\rvert$ |
| $0<m<g$ | continuum | $\lvert k\rvert$ |
| $m=g$ | continuum | $1$ |
| $m>g$ | $0$ | $0$ |

Counts beyond the transcendence degree do not occur. For $g=0$ the
largest orbits consist of a single greatest class of count zero.
To see uniqueness, two dense conjugacy orbits agree on every
$k$-polynomial test of $c(A)$. Otherwise the constructible locus
passing the test contains a dense orbit and hence a relative open,
missed by the other dense orbit. Equality of all tests implies
conjugacy of finite tuples. Match coordinates successively over the
field generated by the common entries, clearing denominators.
To count inside $U$, take the union of its conjugates. Finitely
many translates suffice by Noetherianity. This leaves the list of
conjugacy orbits unchanged and preserves infinite cardinalities of
invariant levels. The same argument works within any irreducible,
constructible, $\Gamma_k$-stable family of constant orbit dimension.

## Descent and chains

**Descent over a proper subfield.** For every proper subfield
$L\subsetneq \mathbb C$, there are finitely many isomorphism classes
at $H$ if and only if all of them have an $L$-form. If there are
infinitely many, continuum many classes even have field of moduli
over the prime field not contained in $L$. For example, continuum
many fail to descend to $\mathbb R$. More generally the action of
$\operatorname{Aut}(\mathbb C)$ on every infinite diagram is faithful.
More precisely, any two distinct automorphisms act
differently on continuum many classes in any given infinite
constructible family. Thus a coefficient ring fixed pointwise by a
nonidentity automorphism suffices for the same finite-type test.
In particular complex conjugation moves continuum many classes on
any such family, so none of those classes has a real form.
In the finite case all class polynomials have rational coefficients
because the integral forms are already known. The same holds for
every closed class, regardless of the size of the diagram.

Indeed, if the code image is infinite, some coordinate has infinite
image. By constructibility that image is cofinite in the affine line.
The complement of a proper subfield has cardinality continuum, and
deleting a finite subset does not change this. Each class defined over
$L$ has all of its coefficients in $L$. For faithfulness use the
proper fixed subfield of a nonidentity automorphism instead.

**Orbits under automorphisms of the coefficient field.** No size
assumption on $k$ is needed here. If the parameter count of $a$ is
zero, the orbit of $a$ under $\operatorname{Aut}(\mathbb C/k)$ is
finite, of cardinality $[M_k(a):k]$. If the count is positive, the
orbit has cardinality continuum, even if $k$ is uncountable.

Indeed any two elements transcendental over a given subfield are
conjugate. Extend each to a transcendence basis, match these bases
with the two elements corresponding, and extend to the algebraic
closure. If $z$ is transcendental, translation by $z$ injects the
relative algebraic closure into its complement. Thus the complement
has cardinality continuum. Apply the argument to one transcendental
coefficient of $P_a$. At rank zero the embedding count for the
coefficient tuple gives the exact degree instead.

For finite-to-one equivariant comparisons this also strengthens the
field statement. A map commuting with the action over $k$ induces
inclusion of fields of moduli. Over a finite fibre the extension
degree is at most the size of that fibre. An equivariant bijection
preserves the field of moduli exactly.

In particular fix a vertex $a$. The orbit of $b$ under the stabilizer
of $a$ over $k$ is finite if and only if $K_b\subseteq K_a$. Its
cardinality in that case is
$[M_k(a)M_k(b):M_k(a)]$. Otherwise this orbit already has cardinality
continuum. Therefore the degree is bounded by the outdegree at $a$
if $a$ covers $b$ and the outdegree is finite. The analogous bound
uses the indegree at $b$ with $a$ and $b$ exchanged. These include
classes of arbitrary parameter count over $k$.


**Complex conjugation and the real base.** Write $k$ for the
embedded copy of $\mathbb R$ in $\mathbb C$. The orbit of a class
under $\operatorname{Aut}(\mathbb C/k)$ is the pair consisting of the
class and its complex conjugate, possibly a singleton. Every class
has $d_k=0$. The degree of its field of moduli over $k$ is one if it
is fixed by conjugation and two otherwise. In any infinite
constructible family, continuum many classes have $d_k=0$ and degree
two and admit no real form. The implication from a real form to a
fixed class is all that is needed here.

**Joint parameters.** The number
$d_k(a)+d_{K_a}(b)$ is symmetric in $a,b$, even for classes
of different Hilbert functions. It is the least transcendence
degree over $k$ of a pair of tables, attained by choosing a
minimum table for each class separately. In particular
$d_{K_a}(b)=0$ exactly when $K_b\subseteq K_a$.

For a finite set $I$ of entries of a tuple of classes with fixed
$H$, let $p(I)$ be the least joint rank of tables for those entries.
The function $p$ is increasing, $p(\varnothing)=0$, and
$p(I\cup J)+p(I\cap J)\le p(I)+p(J)$. Indeed the entries of
independently minimized tables are algebraic over the corresponding
entries of every other choice. This reduces the inequality to
submodularity of algebraic rank on finite sets of complex numbers.

**Field automorphism orbits at each parameter count.** Let
$k\subseteq\mathbb C$ be any subfield, $\tau=\operatorname{trdeg}_k\mathbb C$
and $\Gamma_k=\operatorname{Aut}(\mathbb C/k)$. The group acts on the
unmarked classes by conjugating structure constants. For a nonempty
locus let $m$ be its modality. Consider the set of distinct
$\Gamma_k$-orbits of classes with $d_k=r$.

* If $r>m$ or $r>\tau$, the set is empty.
* If $r=m\le\tau$, the set is finite and nonempty.
* If $r<m$ and $r\le\tau$, the set has cardinality $|k|$.

Thus for every $r\le\tau$, **modality at most $r$ is equivalent to
finiteness of the set of field automorphism orbits at level $r$**.
The equivalence also holds for the empty locus. In particular for
countable $k$, modality one means a nonempty finite set of orbits
of one-parameter classes. Each of these orbits contains continuum
many pairwise nonisomorphic algebras. In higher modality, already
the one-parameter classes give countably infinitely many such
orbits. These are orbits on the set of isomorphism classes. They
are distinct from the change-of-basis orbits defining those classes.

In finite type, every class is fixed by every such automorphism,
since it has an integral form. Thus at rank zero the orbit set is
canonically the original set of classes. In any modality an equivariant
bijection between two class spaces identifies their orbit sets at
every rank. For example the quadratic duality between $(1,4,2)$ and
$(1,4,8)$ matches their finite nonempty sets of one-parameter orbits
over every proper algebraically closed subfield.

More generally replace the full set of classes by any constructible
family preserved by $\Gamma_k$ and $m$ by the dimension of its code
image. This includes a single orbit-dimension stratum and, with the
joint rank, a testable invariant pattern of ordered tuples.

Here is the affine statement behind the criterion. In a constructible
subset of $\mathbb C^N$ stable over $k$, the points of coordinate
rank $r$ have only finitely many conjugacy classes if the dimension
is at most $r$. Project away the last coordinate and separate finite
nonempty from cofinite fibres. On the first part the last entry is
algebraic over the preceding ones, and there are only finitely many
choices above each projected representative. On the second part the
base has dimension at most $r-1$. A rank-$r$ point projects to rank
$r-1$ and its last entry is transcendental over the earlier entries.
All such entries are conjugate under the stabilizer of those entries.

Below the dimension, provided $r\le\tau$, some coordinate of the
rank-$r$ points takes all but finitely many values of $k$. This follows
by the same projection. A finite fibre preserves rank. In the cofinite
case, at rank zero hold an algebraic base point fixed and vary the last
entry in $k$. At positive rank lift rank $r-1$ by a new transcendental.
Distinct values of a fixed coordinate in $k$ distinguish orbits.

Finally, all complex $N$-tuples together have at most $|k|$ conjugacy
classes. Choose a finite set of parameters inductively. Once the first
coordinates are in the relative algebraic closure of the chosen field,
one extra transcendental element, if available, suffices for the next
coordinate up to conjugation over the preceding coordinates. The
resulting field still has cardinality $|k|$.

**Chains with parameters.** For $a=a_m>\cdots>a_0=b$ the
least joint transcendence degree of tables of all $m+1$ classes is
at most $\rho_k(a)-j(b)-m$. The joint minimum is achieved by
minimizing each table separately. In particular if the length
equals the full orbit dimension drop, each class has a form over
$K_a$. If $\rho_k(a)=\rho_k(b)+1$, then $a$ covers $b$.

The upper bounds along specializations and chains hold over every
subfield $k$. For a stable constructible family and a member $a$,
restrict to the subfamily of orbit dimension $j(a)$ and take a
section through the orbit of $a$. Its dimension is at least $d_k(a)$
by the point bound. The fibre dimension inequality gives
$j(a)+d_k(a)$ as a lower bound for the dimension of the original
law family, even when no table of $a$ has that rank over $k$.

**Constructible correspondences between different Hilbert functions.**
Let $R\subseteq X(H)\times X(G)$ be constructible on multiplication
tables and suppose every class at $H$ is related to some class at
$G$. If every fibre over a class at $G$ has code dimension at most
$d$, then modality at least $r+d$ for $H$ implies modality at least
$r$ for $G$. In particular finite fibres give comparison at every
threshold with no equivariance assumption on the relation.
A constructible bijection of classes preserves modality.

Indeed the graph on coefficient tuples is constructible. Over a
suitable countable field $k$ it is invariant under field automorphisms.
Given $R(a,b)$, the fibre over $b$ is preserved over $K_b$, and
$d_{K_b}(a)$ is at most the dimension of that fibre. Thus
$d_k(a)\le d_k(b)+d$. For a relation known only to be equivariant
over a fixed $k$, the finite-fibre comparison still works at each
threshold $r$ with $\operatorname{trdeg}_k\mathbb C\ge r$.

**Fields and neighbours.** Assume $K_a\ne\mathbb C$, as is automatic
over countable $k$. A vertex $a$ has finitely many outgoing
arrows if and only if every target $b$ satisfies $K_b\subseteq K_a$.
The analogous criterion holds for incoming arrows. In particular
when the choices at both ends of a cover are finite, the two least
algebraically closed fields agree. The same argument applies to any
constructible fibre preserved by field automorphisms fixing $k$ and
the given class. The implication from finite valency to field
inclusion holds over every $k$. For the converse, an infinite
constructible family has a cofinite coefficient projection, so it
cannot lie over any proper algebraically closed subfield. Without
assuming constructibility, every equivariant
map of classes can only shrink the field, so an equivariant bijection
preserves it and preserves the parameter count.

**The diagram over algebraic coefficients.** For any subfield
$k\subseteq\mathbb C$, let $D_k(H)$ be the induced subposet on the
classes admitting a form over $\bar k$ inside $\mathbb C$. Isomorphisms
and specializations are still tested over $\mathbb C$. Equip $X_H$
with the order, the directed cover relation and unary predicates for
each orbit dimension. Then $D_k(H)$ is an **elementary
substructure**. When $k$ is countable the subdiagram is countable,
and countably infinite if the full diagram is infinite.
Thus a first-order formula with finitely many specified vertices from
$D_k(H)$ is true there if and only if it is true in $X_H$.

In particular any finite pattern of comparabilities, incomparabilities,
covers, noncovers and orbit dimensions occurring over $\mathbb C$ occurs
on classes defined over a common finite extension of $k$. Prescribed
algebraic vertices can be kept fixed. The incoming and outgoing
valencies in the full complex diagram can be prescribed as well,
including the value infinity. In particular, every pair from
Theorem 3.3 occurs at a class over $\bar k$.

In fact, fix a tuple length $m$ and a finite set $A\subset D_k(H)$ of
named vertices. **One finite extension and one finite set of classes
over it suffice for all such patterns** on $m$ entries together with
$A$, fixing $A$ pointwise. In particular a single extension realizes
all triples of orbit dimension, incoming valency and outgoing valency.
Here the labels and arrows are always read in the ambient diagram.
The finite witness set by itself need not compute the covers of the
ambient order. To see the uniformity, there are finitely many codes
for these data by Theorem 3.3 and boundedness of orbit dimension.
Take a witness tuple for each realized code and adjoin all the table
coefficients at once.

For an algebraic vertex the induced diagram retains all the neighbours on a finite side. A side
with continuum many neighbours has infinitely many in
$D_k(H)$, countably infinitely many if $k$ is countable. This interprets the induced diagram with the inherited
order, including the assertion that it creates no extra covers.

For the proof, pull a formula on classes back to tables. Boolean
operations and projection preserve constructibility, and field
automorphisms preserve all the named relations. After fixing
algebraic parameters a nonempty witness set therefore has an
algebraic point. Indeed a rational plane cuts the set in a finite
nonempty set. Its points have finite orbit over the algebraic
parameters, so all their coordinates are algebraic over $k$.
The Tarski–Vaught criterion gives elementarity.

**Joint parameters of a diagram pattern.** Fix $n$ and a countable
subfield $k\subset\mathbb C$. Let $P$ be a condition on $n$ classes in
$X(H)$ whose inverse image on tuples of radical multiplication tables is
constructible. Assume that $P$ is invariant under simultaneous field
automorphisms over $k$. The condition may prescribe comparisons, arrows,
orbit dimensions and the two valencies. Write $p(x)$ for the minimum
joint transcendence degree of a tuple $x$ over $k$, and put
$J(x)=\sum_i j(x_i)$.

* For each fixed tuple $x$, the ranks of its representative tuples
  of tables are exactly the integers in $[p(x),p(x)+J(x)]$.
* If $P$ is nonempty and every tuple in $P$ has $J(x)=J$, the
  dimension of the corresponding table locus is
  $J+\max_{P(x)}p(x)$.
* Even when $J(x)$ varies, the ranks $p(x)$ in a nonempty $P$ form
  an interval $[0,r]$ of integers. Every positive level that occurs
  has cardinality $|\mathbb C|$. If $P$ is infinite, then $r>0$ and
  its zero level is countably infinite. Thus a countable pattern
  family is finite.

For the upper and lower limits on table rank, start with minimum
tables for all the entries. Over their joint field, replace one table
at a time. Each replacement adds any chosen number from zero to the
orbit dimension, measured over the tables already chosen. The original
minimum entries are algebraic over the replacements. For the spectrum
of class parameters use the coordinatewise change-of-basis relation.
It has constructible graph and admits a stable constructible cut
through any given orbit, meeting every orbit finitely. Each point of
the cut realizes the minimum rank in its orbit. The rank spectrum for
points on the cut therefore descends to tuples of classes. Finally,
each coordinate projection to classes is constructible, so if all
tuples have rank zero each projection is finite.

**The coefficient tuple of a pattern.** Concatenate the codes of the
entries. This is injective on ordered tuples. The image of a pattern
is constructible if and only if the pattern is testable on tables.
The coordinate rank of this combined code is $p(x)$ over every
subfield $k$. Indeed the code of each entry and a minimum table of
that entry are algebraic over each other over $k$. This remains true
after taking the union of the finite coordinate sets.

For a testable pattern preserved over an arbitrary $k$, a tuple of
joint rank $r$ exists exactly when the code image has dimension
at least $r$ and $\operatorname{trdeg}_k\mathbb C\ge r$. In particular
there are no gaps. This dimension description is independent of the
choice of $k$. If the orbit weight is constant and the pattern is
nonempty, the code dimension is the table dimension minus that
weight. If all weights are allowed the code dimension itself still
gives the threshold before truncation.

The comparison of code dimension with table dimension for a fixed
weight does not require any field of definition for the pattern as
input. Every constructible set is stable over finitely many complex
coefficients, by induction on polynomials and Boolean combinations.
Adjoin them to the prime field to get a countable field of definition
and apply both spectrum formulas there. This also gives a countable
field over which the dimension of any constructible family of classes
is the largest parameter count in the family, provided it is nonempty.

For any preserved pattern and any member $x$,
$p(x)+J(x)$ is at most the dimension of its full table locus.
Restrict to tuples having the same individual orbit dimensions as
$x$, use the constant weight formula there and then use inclusion.
If the ambient transcendence degree is at least the dimension of
the table locus, the maximum of these sums equals that dimension.
This gives the same upper bound for every fixed base and for
weights that vary.

**Maximal chains in arbitrary diagrams.** Fix a number $d$ of arrows.
Read a maximal chain from its minimal element up to its maximal
element. Such chains are exactly the tuples of $d+1$ vertices with
minimal and maximal endpoints and a cover at every step. The
preceding conclusions apply. In particular the number at each length
is finite or $|\mathbb C|$. When there are infinitely many at this
length, exactly $|k|$ have all their entries defined over $\bar k$,
and the positive joint ranks have no gaps. Every
infinite diagram has $|\mathbb C|$ maximal chains in all, with only
finitely many possible lengths, since orbit dimension is strictly
increasing along each chain and has finite range.

For maximal chains of $d+1$ vertices, let $D_d$ be the dimension
of the code image of their increasing enumerations. The same three
alternatives apply with $m=D_d$ whenever such chains exist. Here an
orbit consists of maximal chains as **sets of vertices**, transformed
by a single element of $\Gamma_k$. Its rank is the joint parameter
count of the vertices. The unique increasing enumeration commutes
with conjugation because conjugation preserves the order.

**Chains with a fixed source.** Here one can count all saturated
paths, without requiring the first or last class to be extremal in
the whole diagram. Let $a=x_d\gtrdot\cdots\gtrdot x_0$ and
$\delta=j(a)-j(x_0)$. Over the least algebraically closed field
$K_a$ the joint parameter count of the path is at most $\delta-d$.
If $K_a\ne\mathbb C$, the set of paths at fixed $a,d,\delta$ is
finite if and only if every vertex on every such path has a form over
$K_a$. Every infinite path family has cardinality $|\mathbb C|$. In particular the paths with $\delta=d$ are finite in
number, even with variable target. For each $H$ there is a common
finite bound for the finite path counts as $a,d,\delta$ vary.

For the uniformity, let a constructible condition on $n$ vertices
be fixed and prescribe the value of one coordinate. Each possible
other coordinate is then the fibre of a constructible binary relation.
These fibres have bounded finite sizes. Their product bounds the
number of tuples whenever it is finite. Apply this with the source
prescribed and use the finite range of orbit dimension.

**Dimension of paths from a given vertex.** Encode a saturated path
by its ordered tuple of invariants. At fixed source $a$, number of
arrows $d$ and total drop $\delta$, this set of tuples is constructible.
If it is nonempty its dimension $s$ satisfies $s+d\le\delta$. Indeed
work over $K_a$ for the prime base field. This is countable and the
parameter bound for individual paths then controls the full dimension.
With any base $k$, the joint ranks of paths over $K_a$ are exactly the
integers $0\le r\le s$ with $r\le\operatorname{trdeg}_{K_a}\mathbb C$.
In particular there are only finitely many paths if $\delta=d$.
If $\delta=d+1$ and the path family is infinite, its code dimension
is one. Each infinite path family has $|K_a|$ paths defined over $K_a$.
When $K_a\ne\mathbb C$, it is infinite exactly when some path needs one
new parameter over $K_a$.

For a fixed length $d$ the same spectrum and multiplicity statements
apply to maximal chains with the base $k$ itself. Thus the maximum
rank at this length is the dimension of the corresponding code image,
truncated by the available transcendence degree. No restriction on
$k$ is needed for the statement that the ranks have no gaps.
