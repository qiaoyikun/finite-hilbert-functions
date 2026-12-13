# Part E. Higher dimensions and the general reduction

Let $A$ be a commutative local finite-dimensional unital $\mathbb C$-algebra. Write $h_j=\dim \mathfrak m^j/\mathfrak m^{j+1}$, set $n=h_1$, $e=\max\{j:h_j>0\}$, $N_j(n)=\binom{n+j-1}{j}$ and $N=N_2(n)$. Use $a^{[s]}$ for $s$ copies of $a$. All comparisons are unmarked.

**Theorem.** For $n\ge3,\ h_2\ge3$ the following are exactly the Hilbert functions with finitely many classes.

- The full truncations $h_i=N_i(n)$ through degree $e$.
- $(1,n,N-1)$, and also $(1,3,4)$.
- $(1,3,5,7)$ and $(1,3,6,1^{[s]})$ for $s\ge2$.

Every other admissible function in this range gives $|\mathbb C|$ classes.

## 1. Quotients and changes of variables

Put $V=\mathfrak m/\mathfrak m^2$, $S_i=\operatorname{Sym}^i V$ and $T=\bigoplus_{i=0}^e S_i$ with multiplication truncated above $e$. Lifting a basis of $V$ presents the algebra as a quotient of $T$, since the words span each successive quotient of powers. The leading kernels $I_i\subset S_i$ give a homogeneous ideal $I$ with $\dim S_i/I_i=h_i$. Conversely any such ideal realizes the given data. Any isomorphism lifts to a substitution in $T$ with invertible linear part, by lifting the images of the generators. This substitution is invertible by its triangular matrix in degree order. Its linear part identifies the two homogeneous ideals.

We use three observations about this presentation.

**Evaluations.** Regard $S_j$ as polynomials on $V^*$. Given $r$ distinct projective points and nonzero representatives, evaluation in degree $j\ge r-1$ has rank $r$ by multiplying linear forms separating each point from the others. At $j\ge r$ the common zeros of the kernel recover exactly the points, by the same construction. Using evaluation on nested decreasing subsets in successive degrees gives compatible kernels. Earlier kernels must vanish at the initial set of points. In dual language $M_j=I_j^\perp\subset S_j^*$ contains the corresponding pure powers. The ideal condition is contraction of $M_{j+1}$ into $M_j$. The empty set gives a zero quotient.

**Changing one set of relations.** Write $G=T/I$. For $a<b$ choose
$$
 \theta:I_a\longrightarrow \operatorname{Soc}(G)\cap G_b,
 \qquad \theta(VI_{a-1})=0.
$$
Impose $k=\widetilde\theta(k)$ for $k\in I_a$, with homogeneous lifts in $S_b$, and leave all other homogeneous rows unchanged. These rows span an ideal. Multiplication of a changed row by a generator has both parts in the unchanged rows, and multiplication up to degree $a$ from below uses $\theta(VI_{a-1})=0$. The projection to $I$ along any chosen homogeneous complement, using lifts in the complement, is an isomorphism of vector spaces on this span. The same complement words form a basis after the change. Reductions never lower degree, so words of degree at least $i$ in this basis span exactly $\mathfrak m^i$. This gives the prescribed actual Hilbert function.

Here is a necessary comparison that allows every nonlinear substitution. First transport the source by its linear part $g$. For two such changes over the same $I$, the difference of the transported and target maps on $I_a$ must be of the form
$$
 k\longmapsto D(k)\bmod I_b,\qquad D:V\longrightarrow S_{b-a+1},
 \tag{1}
$$
where $D$ acts by the product rule. Indeed after linear transport let $\sigma$ be a substitution tangent to the identity carrying one set of rows to the other. For any $k\in I_i$, the components of $\sigma(k)$ at increases $j<b-a$ lie in $I_{i+j}$, by the comparison of the rows in these degrees. For $i=a$ its component at increase $b-a$ modulo $I_b$ is the transported source value minus the target value, since the degree-$b$ part of the substituted lift is the lift itself. Put $R=\sigma-1$. In the operator
$$
 \log\sigma=\sum_{u\ge1}(-1)^{u+1}R^u/u
$$
all terms with $u\ge2$ in degree increase $b-a$ preserve $I$, as each constituent increase is positive and strictly smaller. The logarithm is a derivation. In fact $\sum_{u\ge0}\binom tu R^u$ is multiplicative on nonnegative integral $t$ and hence identically, and differentiating at zero gives the claim. Taking its homogeneous part of increase $b-a$ proves (1).

**Dimension comparisons.** If points of a rational chart with $a$ free coordinates are identified only through choices with fewer than $a$ parameters, there are continuum many classes. More precisely, all our charts and parameter actions are over a countable field. Take disjoint $a$-tuples from a transcendence basis of $\mathbb C$ over this field. No tuple can be recovered algebraically from a different one and fewer than $a$ additional scalars. This applies to open charts of a Grassmannian and to actions of algebraic groups of the indicated dimensions, since the coordinates of any group element have transcendence degree at most the dimension. Finite choices do not change the bound. The upper bound follows from finite multiplication tables.

We will also use two elementary ways to retain a lower bound after increasing the dimension.

1. A linear system of homogeneous forms determines its essential variables. For forms in $\operatorname{Sym}^j U$, their smallest common supporting subspace in $U$ is the span of their contractions by $j-1$ covectors. In coordinates a direction annihilating these contractions differentiates every form to zero, proving the assertion in characteristic zero. Thus equivalence of systems supported on a subspace implies equivalence in that subspace, by extending the induced isomorphism of their smallest supports.
2. Adjoining extra tangent generators killed by the maximal ideal reflects isomorphism. The image of the socle in the tangent space is intrinsic. If it was zero before adjoining the extra generators, projection after an isomorphism and restriction to the original algebra give an invertible tangent map, hence an isomorphism. In general one may split off **all** those directions first. Choose socle lifts of a basis of their image and complement them by a subspace of $\mathfrak m$ containing $\mathfrak m^2$. The complement plus $1$ is a subalgebra with zero tangent socle image when $\mathfrak m^2\ne0$, because anything killing its maximal ideal also kills the removed summand. The preceding projection argument makes this reduced factor independent up to isomorphism. This proves cancellation of the same number of added generators.

## 2. The last degree with $h_j\ge j+1$

Let $d\le e$ be the first degree with $h_d<N_d(n)$. If none exists, $I=0$ and the only algebra is $T$. Put
$$
 L=\max\{i:h_i\ge i+1\},\qquad r=h_{L+1}.
$$
Thus $0\le r\le L+1$. After degree $L$ the sequence is nonincreasing. To see this and to construct the examples, use [Macaulay's lex ideal theorem, Theorem 2.18(2) in Mermin–Peeva](https://pi.math.cornell.edu/~mermin/papers/Hilbert_functions_and_lex_ideals.pdf). In a suitable order the standard monomials are the first $h_i$ in increasing lexicographic order of the exponents read from $x_n$ back to $x_1$. If $h_i\le i$, the surviving words are $x_1^{i-j}x_2^j$ for $0\le j<h_i$, and at most this many words of degree $i+1$ can have all divisors surviving. For $i\le L$ all binary words in $x_1,x_2$ survive.

Keep that homogeneous ideal through degree $L$. For $i>L$ use nested evaluations on $h_i$ points on the coordinate line of $x_1^*,x_2^*$, starting with $r$ points. This is possible since every earlier relation vanishes on the line. If $r\ge4$, the $r$ points are recovered from $I_{L+1}$ and have a varying cross ratio. Their line is intrinsic and a projectivity is determined there by the images of three points. This yields continuum many classes.

Assume $r\le3$. We claim that the class set is still a continuum whenever
$$
 d<L\quad\text{and}\quad
 \bigl(L\ge4\ \text{or}\ (L=3,\ h_3\ge10)\bigr).
 \tag{2}
$$
Indeed for $i=d,L$ the intrinsic set
$$
 W_i=\{v\in V:v^i=0\text{ in }G_i\}
$$
is a linear space. If $p$ is largest with $N_i(p)\le h_i$, then $W_i=\langle x_{p+1},\ldots,x_n\rangle$. All words in the first $p$ variables survive, and no word purely in the remaining variables survives, starting with $x_{p+1}^i$ when $p<n$. In particular $0\ne W_d\subset W_L$ and projection defines $G_L\to\operatorname{Sym}^L(V/W_L)$.

Choose an $L$-form $F$ in the first two variables if $L\ge4$, or the first three if $L=3$ in (2). Require that $F$ vanish at the $r$ points, so it gives a socle element in $G_L$. In §1 take $a=d,b=L$ and $\theta(k)=\lambda(k)F$ for a functional whose restriction to $\operatorname{Sym}^d W_d$ is nonzero. There is no preceding relation. Restrict (1) to $\operatorname{Sym}^d W_d$ and project the output to $\operatorname{Sym}^L(V/W_L)$. Every derivative term contains a factor in $W_d$ since $d\ge2$, so it vanishes. The image line of this restricted map therefore recovers $[F]$ up to a linear change in $V/W_L$. Essential variables give the comparison already in the chosen two or three variables.

For $L\ge4$ the squarefree binary forms have continuum many projective equivalence classes. Any such form can be moved to vanish at the prescribed at most three points. For $L=3$ the projective space of ternary cubics has dimension nine, greater than $\dim\operatorname{PGL}_3=8$. On a nonempty open their restriction to the fixed line has three distinct roots. Again one can move the roots to include the prescribed set. This proves (2).

## 3. First relation in degree at least three

Suppose $d\ge3$. Write $m=h_d$, $q=h_{d+1}$ and $D=N_d(n)$. We have $D>n^2$ since $\binom{n+2}{3}>n^2$ for $n\ge3$. If $q\ge4$, then $h_{L+1}\ge4$ whenever $L\le d$, by nonincrease beyond $L$. If $L>d$, (2) or the point configuration in §2 applies. This settles $q\ge4$.

For $q\le3$ choose $q$ independent projective points (represented by the first $q$ coordinate covectors) and use their evaluations in degree $d+1$ and nested subsets thereafter. We have $m\ge q$, since $m<q$ would give $m\le d$ and force nonincrease. When $m>q$, vary $I_d$ in the space vanishing at these points. Its Grassmannian has dimension
$$
 (m-q)(D-m)\ \ge\ D-q-1\ >\ n^2-1-q(n-1).
$$
The last number is the dimension of the projective stabilizer of the recovered points, by the independent line conditions. Thus this case gives continuum many classes.

When $m=q\in\{2,3\}$ use the same evaluation kernel in degree $d$ as well. Choose a nonzero $w\in G_e$ and in §1 set $\theta(k)=\lambda(k)w$ on $I_d$. Restrict to the subspace $J$ of $I_d$ vanishing to order at least two at the first point. Its dimension is at least $D-m-(n-1)$. To use (1) without a marked point, first compare only within the subgroup fixing all $m$ points individually. Every derivative term at the first point vanishes on $J$. Choose this first point to survive through $e$ and choose $w$ to be its selector in $G_e$. We recover the functional on $J$ up to the action of a group of dimension $n^2-m(n-1)$, including the scalar. The dimension difference is at least
$$
 D-n^2+(m-1)(n-1)-m>0 .
$$
Indeed $(m-1)(n-1)\ge m$ for $n\ge3$ and $m\ge2$. Allowing permutations makes only finitely many additional identifications of these subgroup classes, since the subgroup has finite index. This proves the lower bound.

The case $m=q=1$ gives a chain of ones with $e\ge d+1$. With the single point dual to $x$, let $E$ be its kernel in $V$. The same deformation and (1) on $\operatorname{Sym}^d E$ recover any form of degree $d$ on $E$ up to linear equivalence and scalar. Binary forms of degree at least four and ternary cubics again suffice, except when $n=d=3$.

**The exceptional chain.** For $(1,3,6,1^{[s]})$, $s\ge2$, the cubic multiplication on the associated graded is a pure cube. Indeed multiplication from the cubic line to the quartic line uses a nonzero covector, and symmetry forces the cubic to vanish on its kernel in every input. Inductively the same direction gives the entire chain. Choose $x$ with nonzero value and let $E$ be the transverse plane. The powers $x^3,\ldots,x^e$ form a basis of $\mathfrak m^3$. Subtracting polynomials of degree at least two in $x$ from lifts of $E$ sets $x^2E=0$. Then $xE^2$ and $E^3$ are killed by $x$ and belong to $\mathfrak m^3$, so the entire table is determined by
$$
 xuv=B(u,v)x^e,\qquad uvw=C(u,v,w)x^e\qquad(u,v,w\in E).
$$
All products of length at least four involving $E$ vanish. Under the changes $x'=ax+\tau$ and $u'=Pu$ for $a\ne0,\ \tau\in E,\ P\in\operatorname{GL}(E)$, one can restore $x'^2u'=0$ by adding a multiple of $x^{e-2}$ to $u'$. That correction has no effect on the two forms because the affected cubic words still contain a transverse factor in degree at least four, or have degree greater than $e$. Thus
$$
 C'=a^{-e}P^*C,\qquad B'=a^{-e}P^*(aB+C(\tau,-,-)).
$$
If $C=0$, ranks suffice. Otherwise normalize the binary cubic according to root multiplicities. If it depends essentially on both variables, translation removes its two-dimensional polar space from $B$, leaving at most a line. The changes $P=t^e\operatorname{id},\ a=t^3$ preserve $C$ and give multiplier $t^{3-e}$ on that line, so only zero and nonzero are needed. For a cube $C=Y^3$, discard the $Y^2$ component of $B$. Modulo that component $B$ is a linear combination of $YZ,Z^2$. The changes $Z\mapsto cZ+bY$ leave only finitely many choices, by removing the mixed term if the square term is present and rescaling. These arguments prove a finite upper bound without needing uniqueness of the representatives.

## 4. First relation quadratic

Suppose $3\le m=h_2<N$. When $e=2$ the whole problem is the action on $\operatorname{Gr}(m,S_2^*)$ or, equivalently, on the complementary relation spaces in $S_2$. For $N-m=1$ there are finitely many ranks. For $N-m=2$ the ternary case is finite by the classification of pencils of ternary quadrics, equivalently the length-six case $(1,3,2)$ of [Poonen, Lemma 1.3 and §1.5](https://math.mit.edu/~poonen/papers/dimension6.pdf). For $n\ge4$ a diagonal pencil on four variables with four distinct singular members has a varying cross ratio, recovered by the determinant on the essential four-dimensional space. Finally when $m,N-m\ge3$ we have $m(N-m)\ge3(N-3)>n^2-1$ for $n\ge3$. This gives the asserted list in degree two.

Let $e\ge3$, $b=h_3$, $c=h_4$. If $c\ge4$, either $r=h_{L+1}\ge4$ or $L\ge4$, so §2 applies. If $c\le3$ but $b\ge10$, then $L=3$ and (2) applies. Hence we need only $1\le b\le9,\ 0\le c\le3$. In particular $c\le b$. All entries after the fourth are nonincreasing.

### 4.1. Six or more quadratic outputs

Here $6\le m<N$ and $n\ge4$. When $b>c$, require that $M_2$ contain all six quadratic forms on a fixed three-dimensional covector space $U\subset V^*$, and fill it arbitrarily to dimension $m$. Take $M_3\subset\operatorname{Sym}^3 U$ of dimension $b$ containing the cubes of $c$ independent points of $\mathbb P(U)$. Use their fourth powers and nested subsets thereafter. These spaces are closed under contraction into the preceding layers. The dimension
$$
 (b-c)(10-b)\ge 9-c > 8-2c
$$
exceeds that of the projective ternary stabilizer of the $c$ points. This comparison takes place inside $U$ even when $V^*$ is larger. Indeed the essential variables of $M_3$ contain the marked points and every induced equivalence extends to $U$, as in §1. The fourth layer recovers the point set whenever it is nonempty.

Suppose $b=c\in\{1,2,3\}$. Choose $b$ distinct points on the coordinate line spanned by $x_1^*,x_2^*$ and use their evaluations from degree three, with nested subsets after degree four. If $m\le N-2$, vary $M_2$ subject only to containing their squares. Its dimension of choice is
$$
 (m-b)(N-m)\ \ge\ 2(N-b-2).
$$
Indeed both factors are at least two and their sum is $N-b$. The projective stabilizer of these points has dimension $n^2-n$ for $b=1$, $(n-1)^2$ for $b=2$ and $n^2-2n$ for $b=3$. In the last case fixing the third point on the line imposes equality of the two scales. In all cases $2(N-b-2)$ is strictly larger for $n\ge4$.

For $m=N-1$ take $I_2=\langle x_1z\rangle$ with $z=x_n$, and include $x_1^*$ among the points. Write $E$ for their common kernel. The points and $I_2$ intrinsically mark the line of $z$ in $E$ as the unique factor of this quadric belonging to $E$. On $I_3$ choose a functional vanishing on $VI_2$ with arbitrary restriction $F$ to $\operatorname{Sym}^3 E$. This is possible since $x_1\notin E$, so the intersection of these two spaces is zero. Send the functional into a fixed nonzero line of $G_e$ by §1. In (1) all derivative terms vanish on $\operatorname{Sym}^3 E$ after evaluation at the surviving points. Thus $F$ is recovered up to scalar and a linear change preserving the marked line in $E$. Here $\dim E\ge n-2\ge2$. In dimension at least three use ternary cubics. In dimension two use binary cubics having three distinct roots avoiding the marked point. The four points have a varying cross ratio.

### 4.2. At most five quadratic outputs

For $m=3,4,5$ the possible maxima of $b$ are respectively $4,5,7$, by the lex ideal theorem. All these pairs can be realized on three variables with the same later ranks since $c\le3$. By §1 any infinite ternary case remains infinite after adjoining annihilating tangent directions. The relevant ternary proofs are as follows.

- For $m=3$, two or fewer cubic outputs, §5 (Part D) and three or four cubic outputs (Part F) give continuum many classes.
- For $m=4$ with $b=4,5$, and for all $m=5$, see ternary quadrics (Part G). The sole finite case here is $(1,3,5,7)$.
- For $m=4$ with $1\le b\le3$ see §5 below.

The one exception to this reduction needs a check in dimension $n\ge4$. For $m=5,\ b=7,\ e=3$, take the graded quotient on $x,y,z$ by $z^2$ through degree three, with $n-3$ extra annihilating tangent generators. Both $W_2,W_3$ of §2 equal $W=\langle z,x_4,\ldots,x_n\rangle$. With $a=2$ in §1, every map
$$
 \operatorname{Sym}^2 W\longrightarrow\operatorname{Sym}^3(V/W)
$$
can be prescribed by changing the quadratic relations in degree three. Projection kills every derivative term. Prescribe maps using only two of the variables of $W$ with zero common radical on that two-dimensional quotient. Their common radical recovers the quotient. There are twelve free coordinates in this open set and only eight parameters in $\operatorname{GL}_2\times\operatorname{GL}_2$ on the input and output variables. Hence there are continuum many classes also here.

## 5. A pencil through four points

It remains to prove infinitude for $n=3,\ m=4,\ 1\le b\le3$. Use the two quadrics
$$
 Q_1=x(y-z),\qquad Q_2=y(z-x).
$$
Their projective zeros are the three coordinate points and $(1:1:1)$, and the two gradients are independent transverse to each ray. This follows by setting one coordinate equal to one at a time. No three points are collinear. In every degree $j\ge2$ the quotient by these quadrics is exactly the space of values at the four chosen representatives. Indeed the dimension is four by coprimality of the quadrics and their single generating syzygy, and evaluation is onto already in degree two by using products of lines. In particular a projectivity preserving the pencil of relations has only finitely many possibilities, since the four points form a projective frame.

If $c<b$, vary the $(4-b)$-dimensional space of additional cubic relations in the $(4-c)$-dimensional space vanishing at $c$ prescribed points, working modulo the quadrics. Retain these $c$ points in degree four and nested subsets thereafter. The Grassmannian has dimension $(4-b)(b-c)>0$, proving the claim by the finite projective action.

If $c=b$, retain $b$ points from degree three on and drop them after their respective last degrees $\ell_i\ge4$. Write $W$ for the cubic space vanishing at these $b$ points modulo the two quadrics, of dimension $4-b$. For each $i$ take a selector $w_i$ of degree $\ell_i$ with value one at its point and zero at the other three points of the frame. Impose
$$
 f=\sum_{i=1}^b \mu_i(\bar f) w_i
 \quad\text{for every cubic }f\text{ vanishing on the }b\text{ points},\qquad
 \mu_i\in W^*,
$$
where $\bar f$ denotes its class modulo the quadrics. Keep the quadrics exact and the higher evaluation kernels unchanged. The selectors are killed by all variables in the homogeneous quotient. The graph rows therefore span an ideal with exactly the stated leading kernels and powers, as in §1 with possibly different output degrees.

A linear part preserving the flag acts on the data by transport on $W$ and permutation and scaling of the selectors, preserving their lengths. After that transport consider a substitution tangent to the identity, and fix a retained representative $P_i$. Evaluate the substituted tuple at $uP_i$, obtaining $u\,U(u)$ with $U(0)=P_i$. In degrees at least four projection onto this chain is exactly evaluation modulo $u^{\ell_i+1}$. For either quadric $Q_j$, the substituted degree-two term is $Q_j$ itself and is zero. The cubic term must vanish at all retained points, hence its replacement adds at most an order-$\ell_i$ term on this chain. Consequently
$$
 u^2 Q_j(U(u))=O(u^{\ell_i}),\qquad j=1,2.
$$
The independence of the two transverse gradients gives $U(u)=v(u)P_i+O(u^{\ell_i-2})$ with $v(0)=1$, by comparing the first nonzero transverse term. Thus $u^3 f(U(u))$ is zero modulo $u^{\ell_i+1}$ for every cubic in the graph. The contribution from replacing its degree-three term in the target is exactly $\mu_{i,\mathrm{target}}(\bar f)u^{\ell_i}$. On the source right side, all other selectors vanish to order at least $\ell_j+\ell_i-2>\ell_i$, and the $i$th contributes $\mu_{i,\mathrm{source}}(\bar f)u^{\ell_i}$. Thus tangent-identity substitutions preserve the entire tuple. The $b(4-b)\ge3$ parameters are compared by one scalar and finitely many projectivities. This proves continuum cardinality and completes the theorem.
