# Part C. Two generators with a full quadratic layer

## Result

Take unmarked finite-dimensional commutative local $\mathbb C$-algebras with ranks $h_i=\dim\mathfrak m^i/\mathfrak m^{i+1}$ and $h_1=2$, $h_2=3$. Let $n\ge3$ be the first degree with $h_n<n+1$, including a zero just past the end. Thus $H$ starts with $1,2,\ldots,n$. Write $a^{[b]}$ for $b$ repetitions of $a$.

**The finite cases are exactly the following.** Every other admissible sequence in this range gives $|\mathbb C|$ isomorphism classes.

| First defect $n$ | Remaining positive entries from degree $n$ | Restrictions |
|---|---|---|
| Any | Empty | |
| $3$ | $1^{[s]}$ | $s\ge1$ |
| $4$ | $1^{[s]}$ | $s\ge2$ |
| $3$ | $2,1^{[s]}$ | $s=2$ or $s\ge4$ |
| $3$ | $3^{[u]}$ | $1\le u\le3$ |

For example, including the full quadratic layer, the last row ends at $(1,2,3,3,3,3)$. The next constant-three case has a continuous parameter. The exceptional $s=3$ in the preceding row comes from two proportional scaling characters.

## 1. Conventions and sources

Write $S=\mathbb C[x,y]$, $S_j$ for its degree-$j$ forms, and $e$ for the last positive degree of $H$. Every ideal below includes $(x,y)^{e+1}$. Lifting a basis of the tangent space gives a presentation of this kind, since products of the chosen lifts span successive power quotients. The leading kernels $K_j\subset S_j$ have codimension $h_j$ and $S_1K_j\subset K_{j+1}$. If $K_j$ is nonzero, multiplication by $x,y$ yields at least $\dim K_j+1$ independent products by counting distinct leading monomials. Thus the tail is nonincreasing. Equality of consecutive positive ranks forces
$$
 K_j=gS_{j-h_j},\qquad K_{j+1}=gS_{j+1-h_j}
$$
for a form $g$ of degree $h_j$. Indeed when $W=K_j$ has dimension $k>1$ and $\dim S_1W=k+1$, the space $W'=\{u:xu,yu\in W\}$ has dimension $k-1$ since $xW\cap yW=xyW'$. Then $S_1W'=W$ by the same growth bound, reducing to the line case.

Every isomorphism induces a linear equivalence of these flags and is given by substitutions of arbitrary positive polynomials with invertible linear part. Conversely such substitutions respecting all relations between equal-length quotients are isomorphisms by successive generation. We use only sufficient changes for finite upper bounds. Lower bounds account for every isomorphism. When an ideal is given by filtered relations on a homogeneous basis, a reduction that never lowers degree and has independent retained words gives the asserted actual powers. Indeed their degree-$\ge j$ part both spans and belongs to $\mathfrak m^j$.

We use the following parameter observation. In a rational family whose $a$ independent parameters can be recovered up to algebraic choices, suppose the parameters of any isomorphic member are algebraic over the given ones and at most $b<a$ additional scalars. This gives continuum many classes. Over a fixed countable field of definition, partition a transcendence basis of $\mathbb C$ into disjoint tuples of length $a$. They belong to any prescribed nonempty open chart defined over that field, and no two such tuples can be related. The reverse bound follows from finite-dimensional structure constants.

K. Loginov, [Hilbert-Samuel sequences of homogeneous finite type, v3](https://arxiv.org/pdf/1410.5654v3), Theorem 1, Table 1 and §2, treats the graded question. The following proof supplies the local distinction directly.

## 2. The empty and scalar tails

If $h_n=0$ the ideal is $(x,y)^n$. If $h_n=1$ and $e=n$, the sole datum is a projective functional on $S_n$, since there is no room for corrections. This is a binary form of degree $n$ on the dual side. There are three root types for cubics, and for $n\ge4$ the projective dimension $n$ exceeds the three parameters of $\operatorname{PGL}_2$.

If $h_n=1$ and $e\ge n+1$, the repeated rank determines one common linear factor $y$ of the leading kernels. Replacing $y$ by $y$ minus the value of $x^{n-1}y$ divided by $x^{n-1}$ kills that product. This is a polynomial translation of order at least two, using the pure $x$ basis in all degrees above $n$. Multiplication by $x$ now forces successively
$$
 x^{n-i}y^i=t_i x^e,\qquad 1\le i\le n,\qquad t_1=0 .
$$
Every tuple occurs, since multiplication of these rows gives all $y$-divisible words above degree $n$ as zero. The independent remaining words are those below $n$ and the pure chain $x^n,\ldots,x^e$.

The exact polynomial invariant is
$$
 F(z)=\sum_{j=0}^{n-2}\binom{n-2}{j}t_{j+2}z^j
$$
up to affine change of argument and nonzero amplitude. Indeed an arrow has $X_1=\alpha(x+\tau y)$ and $Y_1=\alpha w y$. In $X^{n-1}Y=0$, pure $x^j$ terms of $Y$ are forced zero successively for $2\le j\le e-n$, then the coefficient of $x^{e-n+1}$ can always cancel the remaining top value. In every other row any single such replacement leaves a $y$ factor above degree $n$, and two replacements give degree at least $2e-n>e$. Hence the remaining binomial equations are precisely
$$
 F_{\rm target}(\tau+wz)=\alpha^{e-n} w^{-2} F_{\rm source}(z).
$$
Every nonzero amplitude occurs by taking a root. The finite polynomial degrees at most two have finitely many types, classified by degree and root multiplicities with zero separate. From degree three onwards three distinct finite roots up to affine equivalence give a continuum.

## 3. Every first defect $n\ge4$ with $p=h_n\ge2$

Put $q=h_{n+1}$, using zero past the end. Choose $q$ distinct projective directions, represented by nonzero vectors $P_i\in\mathbb C^2$. In degrees $j\ge n+1$ use kernels of evaluation at nested subsets of size $h_j$, starting with all $q$. In degree $n$ take any $(n+1-p)$-plane in the space of forms vanishing on the $q$ points. These choices form a homogeneous ideal since the subsets decrease. Interpolation gives the required ranks. The points are recovered up to order from $K_{n+1}$ by the common zeros, and the chosen plane is $K_n$. The number of parameters is
$$
 q+(p-q)(n+1-p).
$$
If $p\ge4$, this is at least $p$. If $p=2,3$ and $q<p$, it is at least $n$. Thus these cases have continuum many classes by §1 with $b=3$.

Suppose now $p=q\in\{2,3\}$. Fix the $p$ directions as coordinate points and, when needed, $[1:1]$. Their vanishing form $f$ is squarefree of degree $p$. Write $\ell_i\ge n+1$ for the last degree retaining $P_i$, and choose forms $w_i\in S_{\ell_i}$ with $w_i(P_j)=\delta_{ij}$ on all the points. Keep the homogeneous kernels above $n$, and replace the degree-$n$ equations by
$$
 fg=\sum_i \theta_i(g)w_i,\qquad g\in S_{n-p},
$$
with arbitrary linear functionals $\theta_i$. Each $w_i$ is killed by both variables in the quotient by the higher kernels. These rows and the higher kernels span an ideal with exactly the indicated leading flag, so every choice realizes $H$.

First consider arrows tangent to the identity. On the target, the projection at $P_i$ on the subspace of degrees $>n$ is evaluation at $zP_i$ modulo $z^{\ell_i+1}$. On a substituted degree-$n$ relation its degree-$n$ term $fg$ must first be replaced by the target correction. Write the substituted pair at $zP_i$ as $zU(z)$, where $U(0)=P_i$. The equation in this projection is
$$
 \theta_{i,\rm target}(g) z^{\ell_i}
 + z^n f(U)g(U)
 =\sum_j \theta_{j,\rm source}(g)z^{\ell_j}w_j(U)
 \pmod{z^{\ell_i+1}}.
$$
For $j\ne i$ the selector $w_j$ vanishes on the line $P_i$, hence $w_j(U)$ is divisible by $f(U)$ in $\mathbb C[[z]]$, since the other factors of $f$ are units there. Taking $g(P_i)\ne0$ forces $\operatorname{ord}_z f(U)\ge\ell_i-n$. All off-diagonal terms therefore vanish and the difference of the two $\theta_i$ belongs to the span of evaluation at $P_i$.

The tangent group permutes the points preserving their lengths. It has at most two scalar parameters for $p=2$ and one for $p=3$. Any such linear change carries the construction to itself, since each selector transforms modulo the higher kernels by permutation and scaling, and $f$ is preserved up to scale. This reduces arbitrary arrows to the preceding calculation. Choose the $\theta_i$ in fixed rational complements to the respective evaluation lines. The resulting $p(n-p)$ free parameters are then recoverable from any equivalent member and its tangent map. As $p(n-p)> 4-p$ for these two values and $n\ge4$, §1 applies.

## 4. A cubic relation followed by a drop

Suppose $n=3$ and $h_3=3$. Let $t\ge3$ be the last degree of rank three. Suppose $q=h_{t+1}\in\{1,2\}$ and write $r=h_{t+2}$, allowing zero. Up to degree $t$ take the multiples of $f=xy(x-y)$ starting in degree three. Its three simple points leave only finitely many projective choices for the tangent map.

If $r<q$, take evaluations on $r$ of these points and thereafter nested subsets from degree $t+2$ onwards. At degree $t+1$ modulo the multiples of $f$, choose a $(3-q)$-plane in the $(3-r)$-space vanishing at those $r$ points. These homogeneous choices have positive dimension, so there are continuum many classes.

If $r=q$, retain a fixed set of $q$ points from degree $d=t+1$ onwards, dropping them according to the tail. Let $W$ be the degree-$d$ space vanishing at these $q$ points. Keep $f=0$ exactly, and impose
$$
 w=\sum_{i=1}^q \theta_i(w) w_i \quad(w\in W),\qquad
 \theta_i\in (W/fS_{d-3})^*
$$
using the selectors at the last degrees $\ell_i\ge d+1$ as in §3 and homogeneous evaluation kernels in degrees $>d$. Multiples of $f$ are respected in every degree, and the selectors are killed by both variables. This again gives the asserted ideal and powers.

For an arrow tangent to the identity, write $H_j$ for the degree-$j$ part of $f(X,Y)$. The source has $f=0$ exactly. In the target ideal, parts below $d$ must be multiples of $f$, and $H_d\in W$. Before projecting on ray $i$ one must replace $H_d$ by its target correction. Thus
$$
 0=z^3 f(U)+\theta_{i,\rm target}(H_d)z^{\ell_i}\pmod{z^{\ell_i+1}},
$$
since the uncorrected parts through $d$ all vanish on that ray. Consequently $f(U)=O(z^{\ell_i-3})$. Each $w(U)$ for $w\in W$ is divisible by $f(U)$ along that ray, so $z^d w(U)$ vanishes modulo $z^{\ell_i+1}$ because $d\ge4$. The off-diagonal selector terms vanish as well. The $\theta_i$ are unchanged. There are $q(3-q)=2$ free parameters and only scalar times finitely many tangent choices. This proves the lower bound also for unequal branch lengths.

## 5. A single cubic equation through the last degree

Here $H=(1,2,3,3,\ldots,3)$ with $3\le e=t$. Every ideal is generated through degree $e$ by a single lift $F=f+F_4+\cdots+F_e$ of its cubic relation. Indeed the multiples of $f$ have exactly the required dimensions, and subtracting multiples of $F$ successively exhausts the ideal. Conversely each lift gives these ranks by the leading form of a product.

For $e\le5$, a change of generators of order $j-2$ changes the degree-$j$ part by $f_x A+f_y B$ after earlier parts have been fixed, for $j=4,5$ and $A,B\in S_{j-2}$. If $f$ has three distinct factors, its two quadratic derivatives are coprime and these images span $S_j$ by the elementary two-generator syzygy. If $f=xy^2$ the only surviving terms are pure $x^4,x^5$, and diagonal changes scale their coefficients independently. Here and below two independent integer characters give arbitrary nonzero scalings over $\mathbb C$ by root extraction.

For $f=y^3$ we are left with
$$
 y^3+b x^4+c x^3y+d x^4y+a x^5 ,
$$
omitting degrees beyond the cutoff. If $b\ne0$ a shear in $x$ kills $c$, and a quadratic change of $y$ removes terms divisible by $y^2$ in the fourth part. The remaining fifth part is removable by quadratic changes of $x$ using $4b x^3$, and cubic changes of $y$ using $3y^2$. If $b=0,c\ne0$, a change $x\mapsto x+kx^2$ kills $d$, and the weights of $c,a$ under $x\mapsto \alpha x,\ y\mapsto\beta y$ are $(3,-2),(5,-3)$. If $b=c=0$, the weights of $d,a$ are $(4,-2),(5,-3)$. Both pairs are independent. This proves finiteness.

For $e\ge6$ take
$$
 F_h=y^3+h x^4 y+x^6 .
$$
Every arrow lifts to a substitution carrying the source equation to a unit times the target equation modulo the cutoff, by comparison of the cubic terms. With weights $1,2$ on $x,y$, the leading substituted pair is $\alpha x,\ \beta y+k x^2$, since the cubic fixes the tangent line. Weight six survives the ordinary cutoff. Its $x^2y^2$ term forces $k=0$, and the pure terms give $\alpha^6=\beta^3$. The remaining comparison fixes $h^3$, giving continuum many classes.

## 6. A repeated two-dimensional layer beginning in degree three

Put $h_3=\cdots=h_t=2$, $t\ge4$, followed by $s\ge0$ ones, and $e=t+s$. For each $h\in\mathbb C$ use
$$
 x^t y=0,\qquad xy^2=x(cy+d),\qquad y^3=Uy+W
$$
with these polynomials in $x$.

| Range | $c$ | $d$ | $U$ | $W$ |
|---|---|---|---|---|
| $0\le s\le t-2$ | $0$ | $x^{t-1}$ | $h x^{t-1}$ | $0$ |
| $s\ge t-1$ | $x^{t-2}$ | $x^{e-2}$ | $0$ | $h x^e$ |

The basis is $1,x,\ldots,x^e,y,xy,\ldots,x^{t-1}y,y^2$. The cubic reductions increase ordinary degree and decrease $y$-degree. For independence take the $\mathbb C[x]$-module
$$
 \mathbb C[x]/(x^{e+1})\ \oplus\ (\mathbb C[x]/(x^t))y\ \oplus\ \mathbb C w,\quad xw=0.
$$
Define an $x$-linear operator $Y$ by $Y1=y$, $Yy=w+cy+d$, $Yw=Uy+W-cYy-dy$. This is well-defined because $x^td=0$ and
$$
 x((U-c^2-d)y+W-cd)=0.
$$
The first row uses $2t-1>e$. The second uses $t\ge4$ and $e\ge2t-1$. The relations hold on $1$, and all words above the cutoff kill $1$ by the same degree-increasing reductions and the truncations in $x$. The asserted basis maps to a basis of this module. Hence the actual powers have the desired ranks.

In both rows the leading cubic kernel has gcd $y^2$, so $X_1=\alpha x+\gamma y$, $Y_1=\beta y$ for any arrow. Write $Y=u y+D(x)$ with $u$ a unit, $D$ of order at least two.

* In the first row pass to the intrinsic quotient through degree $t$. Every word of degree at least four containing two or more $y$'s vanishes there. From $XY^2=X^t$ the coefficients of $x^{j+1}y$ force $[x^j]D=0$ successively for $2\le j\le t-3$. The new multiplier is $2\alpha\beta$, and the square of the remaining pure part starts too late. Thus $D$ starts at least at $t-2$ even when $t=4$. In either cubic, terms using two pure replacements have degree at least $2t-3>t$. Comparing $x^t$ in $XY^2$ and $x^{t-1}y$ in $Y^3=h_{\rm source}X^{t-1}Y$ yields
$$
 \alpha\beta^2=\alpha^t,\qquad
 \beta^3 h_{\rm target}=\alpha^{t-1}\beta h_{\rm source}.
$$
Thus $h$ is fixed.
* In the second row $\mathfrak m^t y=0$, $\mathfrak m^2 y^2\subset\mathbb C x^e$, and $\mathfrak m^3 y^2=0$ by the relations. Hence $X^tY=0$ forces $D$ to start at least at $s+1\ge t$. Indeed the first pure product of $X^tD$ cannot cancel with a mixed one. In $XY^2=X^{t-1}Y+X^{e-1}$ compare modulo $\mathfrak m^e$. The only surviving terms on the two sides are
$$
 \alpha\beta^2(x^{t-1}y+x^{e-1})
 =\alpha^{t-1}\beta x^{t-1}y+\alpha^{e-1}x^{e-1}.
$$
Here $X^{t-1}D$ starts in degree $e$, and corrections involving $Y^2$ or $y^2$ in degrees at least four vanish modulo $\mathfrak m^e$ by the bounds just obtained. Thus $\beta=\alpha^{t-2}$ and $\alpha^{e-2t+2}=1$. In the top equation $\beta^3 h_{\rm target}=\alpha^e h_{\rm source}$, all corrections vanish since $\mathfrak m^3 y^2=0$ and $D$ starts at $s+1$. This permits just finitely many values equivalent to any given $h$.

Both ranges therefore give continuum many classes.

## 7. A single two-dimensional layer in degree three

If $H=(1,2,3,2)$ the cubic kernel is an arbitrary plane, with four parameters. If $H=(1,2,3,2,1)$ take the degree-four kernel of a general projective functional on $S_4$, and the degree-three kernel of both its contractions by $x,y$. These contractions are independent on a nonempty open set, for example for the sum of the two pure coefficient functionals. Again the four parameters exceed the dimension of $\operatorname{PGL}_2$.

It remains to treat $e=3+s\ge5$ with $s$ scalar layers. Their common kernel factor is $y$ after a change of coordinates. Thus $K_3=yP$ with $P$ a plane of quadrics. The symmetric form annihilating $P$ up to scalar has rank one or two. If its value on $(y,y)$ is nonzero, shift $x$ to remove the cross value, then scale the diagonal. Otherwise distinguish whether the cross value vanishes, eliminating the first diagonal entry when it does not. The four resulting cubic planes are the leading cubic pairs in this table, with variables exchanged in the last row.

| Plane | Relations |
|---|---|
| R | $x^2y=0,\quad y^3=b x^{e-1}+c x^e$ |
| O | $x^2y+y^3=0,\quad xy^2=b x^{e-1}+c x^e$ |
| C | $x^2y=0,\quad xy^2=B x^e,\quad y^4=C x^e$ |
| D | $x^3=a y^e,\quad x^2y=b y^{e-1}+c y^e,\quad xy^3=0$ |

Here are the filtered reductions giving the table. In R and C translate $y$ by a polynomial in $x$ of order at least two to kill the full value of $x^2y$. Then $x^2y^3=0$ in R leaves only the last two coefficients. In C, $x(xy^2)=0$ and $xy^4=0$ leave the top coefficients. In D translate $x$ by a polynomial in $y$ of order at least two to kill $xy^3$. Then $y^2(x^2y)=0$ and $yx^3=0$ give the asserted values.

In O eliminate each coefficient of $x^2y+y^3$ in degree $j=4,\ldots,e$ by subtracting the corresponding multiple of $x^{j-2}$ from $y$. The other linear contribution is divisible by $y^2$ in degree $j$ and has zero leading value. Higher contributions start later. For $P_0=xy^2$ we now have $x^3y=-yP_0$, $x^2y^2=xP_0$ and $y^4=-xP_0$. The two evaluations of $xy^4$ give
$$
 x^2P_0+P_0^2/x=0 .
$$
Since $P_0$ starts at least in degree four, the factor $1+P_0/x^3$ is a unit. Thus $x^2P_0=0$ and $x^3y=0$. All divisions here are shifts of pure polynomial coefficients.

In every row keep all words below degree three, the pure chain from degree three on, and one further cubic, $xy^2$ in R and D or $y^3$ in O and C. The only possibly nonzero fourth words outside this basis are
$$
 {\rm R}:\ xy^3=bx^e,\qquad
 {\rm O}:\ x^2y^2=-y^4=bx^e,\qquad
 {\rm C}:\ y^4=Cx^e,\qquad
 {\rm D}:\ x^2y^2=by^e .
$$
These values follow by multiplication of the displayed relations. All excluded words of higher degree vanish. Conversely the indicated cubic, fourth and higher rows span an ideal, since the two multiples of each cubic row reduce to zero by the fourth rules and the fourth corrections are terminal. Thus there are no further dependencies, and the listed words are a basis for all choices, including $e=5$.

For R the weights of $b,c$ under diagonal substitutions are $(1-e,3),(-e,3)$ and for C those of $B,C$ are $(1-e,2),(-e,4)$. Each pair is independent. In O the simultaneous scaling weights are $4-e,3-e$, both nonzero. When $b\ne0$, taking $X=x+kx^2$, $Y=y$ preserves the first equation and changes the second coefficient $c$ to $c-(e-2)kb$ while retaining $b$. This gives finite choices in all three planes.

In D and $b\ne0$, the change $X=x+vxy$, $Y=y$ shifts $c$ by $2vb$ and leaves $a,b$ unchanged. Diagonal weights of $a,b$ are $(3,-e),(2,2-e)$ with determinant $6-e$. For $b=0$ the weights of $a,c$ have determinant $3-e$. This proves finiteness for $e\ne6$.

Finally let $e=6$ in D. An arbitrary arrow has $X_1=\alpha x$, $Y_1=\gamma x+\beta y$ by the scalar direction. In $XY^3=0$ the pure $y^5$ coefficient forces $[y^2]X=0$, since the only exceptional fourth product contributes in degree six. Hence no quadratic replacement in $X^3$ can use that fourth product. Comparing $y^6$ in $X^3$ and $y^5$ in $X^2Y$ gives
$$
 a_{\rm source}=\alpha^3\beta^{-6}a_{\rm target},\qquad
 b_{\rm source}=\alpha^2\beta^{-4}b_{\rm target}.
$$
The ratio $a^2/b^3$ on $b\ne0$ gives continuum many values. This completes the binary range with $h_2=3$.
