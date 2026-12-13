# Part G. Three generators and one or two quadratic relations

Write $H=(1,3,h_2,h_3,\ldots,h_e)$ for the dimensions of the quotients of consecutive maximal-ideal powers, and put $h_i=0$ for $i>e$. Throughout this note $e\ge3$ and $h_4\le4$. For unmarked complex algebras the conclusions are as follows.

* If $h_2=4$ and $h_3=4$ or $5$, there are continuum many classes.
* If $h_2=5$, there are continuum many classes except for $(1,3,5,7)$, which has finitely many.

The arguments use all algebra isomorphisms. Every such isomorphism induces one linear change of the three tangent generators carrying all the leading relation spaces to their counterparts. In the two constructions with higher corrections we also control the effect of arbitrary higher generator images.

## Point evaluation in a tail

By Macaulay growth, a layer of dimension at most its degree can only be followed by one of equal or smaller dimension. Thus all the layers from degree four on are nonincreasing here. In the constructions below a tail on a projective line or a smooth conic consists of nested finite subsets $D_i$ of those curves with $|D_i|=h_i$. Use fixed nonzero representatives of their points and quotient each homogeneous layer by the space of forms vanishing at $D_i$. Multiplication respects these kernels because the sets are nested. Evaluation is onto in the stated degrees and the common projective zero set is precisely $D_i$. Indeed on a line a form of degree at least $|D_i|$ can separate a point outside this set from the whole set by multiplying linear factors. A form of degree at least $|D_i|-1$ interpolates all values. On the conic $q=xz-y^2=0$, substitution of $(u^2,uv,v^2)$ identifies the degree $i$ component of
$$
R=\mathbb C[x,y,z]/(q)
$$
with all binary forms of degree $2i$. All their monomials occur and both dimensions are $2i+1$. This gives the same two assertions on the conic. If the prescribed set is empty the entire layer is killed.

The projective stabilizer of the smooth conic is $\mathrm{PGL}_2$. Restriction to the conic is faithful since four distinct points form a projective frame. The action on its parameter line must have degree one by invertibility, and every such action extends by the symmetric square. In particular, requiring that a fixed set of $d\le3$ distinct points be preserved leaves dimension $3-d$, including finite choices of permutations.

## Two quadratic relations

Keep all binary words in $x,y$ through degree three, then use a binary evaluation tail from degree four. Adjoin $z,z^2$ and also $z^3$ exactly when $h_3=5$. Use the ordinary truncated products of this $z$ chain. The two leading quadratic relations will be $xz=yz=0$, so the common factor recovers the line of $z$ and division by it recovers the plane of $x,y$.

If $h_4=4$, use zero mixed products. The four points of $D_4$ can vary and their cross-ratio up to permutation survives by the recovered binary plane.

For $d=h_4\le3$ take an arbitrary binary quartic $F$ with four distinct roots, choosing $D_4$ among its roots. Let $\gamma$ be the product of the corresponding $d$ linear factors, including $\gamma=1$ for $d=0$. Write
$$
F=y f-x g,\qquad f,g\in\gamma\,\mathbb C[x,y]_{3-d}.
$$
This is possible by expressing $F/\gamma$ in the ideal $(x,y)$. Set $xz=f$, $yz=g$ and all other products between positive binary words and positive $z$ powers equal to zero. The binary cubics $f,g$ are killed by both $x,y$ by construction and by $z$ by the mixed rules. Thus every mixed triple of positive elements is zero in either association. This verifies associativity. All reductions preserve or raise degree and all retained elements of degree $i$ are spanned by $i$-fold products, giving precisely the required actual powers.

Consider any isomorphism from a source with subscript $s$ to a target with subscript $t$. Its tangent part sends $(x,y)^T$ to $(L,M)^T=A(x,y)^T$ and $z$ to $\alpha z$ with $\alpha\det A\ne0$. Modulo the fourth power, project the two mixed relation comparisons to the four-dimensional binary cubic space. If $B$ is the binary quadratic part of the higher image of $z$, the equations are
$$
\binom{f_s(L,M)}{g_s(L,M)}
=\alpha A\binom{f_t}{g_t}+\binom{L B}{M B}.
$$
Indeed a quadratic lift of $x$ or $y$ multiplied by $z$ gives no binary cubic. A $z^2$ term in the lift of $z$ gives none either. All other higher contributions enter the fourth power. Taking $M$ times the first row minus $L$ times the second gives the polynomial identity
$$
F_s(L,M)=\alpha\det(A)F_t(x,y).
$$
The operation is performed on the binary cubic coefficients before passing to any quartic quotient. Consequently the cross-ratio of the four roots up to permutation gives continuum many classes, even if no fourth layer survives.

## One quadratic relation at the full cubic endpoint

The unique quadratic relation has three independent linear multiples, whence $h_3\le7$. At $(1,3,5,7)$ take a lift $Q+F_3$ of the leading quadric in the truncation by all fourth-degree words. Its three multiples account for the entire cubic kernel, so this one lift generates the full truncated kernel. Write $Q$ as a sum of squares of $r$ variables. Quadratic changes of these variables remove each cubic term divisible by any of them, since the derivative image is exactly the degree-three part of their ideal. All other terms form a cubic in $3-r\le2$ variables. In at most two variables there are only finitely many cubic types, by root multiplicity, transitivity on ordered triples of distinct points of a projective line, and scalar changes. Include the zero cubic. The quadratic rank has only three choices, proving finiteness.

## One quadratic relation with further relations

For all remaining cases with $h_2=5$ take the smooth quadric $q$ above. If $h_4=4$, choose four arbitrary distinct points of the conic for $D_4$ and use a nested evaluation tail thereafter. In $R_3$ choose any $(7-h_3)$-plane vanishing on $D_4$. It fits since $h_3\ge4$ by growth. This is a homogeneous ideal together with the tail kernels. The degree-four base points again give a cross-ratio up to permutation.

Suppose $h_4\le3$. Put $j=3$ if $h_3<7$ and $j=4$ otherwise. Then
$$
b=h_j>0,\qquad d=h_{j+1}\le\min(b,3),\qquad k=2j+1-b>0.
$$
For $j=4$ this uses the exclusion of the full cubic endpoint. Start with $R$ through degree $j-1$.

**When $d<b$**, choose the evaluation tail from degree $j+1$, beginning with a fixed set of $d$ points. In $R_j$ use any $k$-dimensional relation space inside the forms vanishing at those points. This again gives a homogeneous ideal. The Grassmannian of choices has dimension
$$
k(b-d)>3-d.
$$
For $b\ge4$ the inequality follows from $k\ge1$. For $b\le3$ it follows from $k\ge4$ and $b-d\ge1$. Any isomorphism preserves the conic and its $d$ marked points as a set. Therefore its possible actions on the Grassmannian have dimension at most $3-d$, which proves infinitude.

**When $d=b$**, use the same set $D$ of $b\le3$ distinct conic points in degrees $j$ and $j+1$, and nested subsets later. Let $K\subset S_j=\mathbb C[x,y,z]_j$ be the full space vanishing at $D$ and let $\bar K=K/qS_{j-2}$. It has dimension $k$. Fix one point $p$ of the nonempty last subset $D_e$, and let $\omega$ be a degree $e$ polynomial evaluating to one there and zero at the other points of $D_e$. Keep $q=0$ exactly. In place of the degree $j$ kernel impose
$$
F=\mu(\bar F)\,\omega\quad(F\in K),\qquad \mu\in\bar K^*.
$$
Keep all the higher evaluation kernels and kill all words of degree $e+1$. These relations are consistent since the functional vanishes on multiples of $q$, the correction is terminal, and positive multiples of $F$ lie in the later evaluation kernels. Explicitly, in the truncation of $R$ the vector space of these graph relations and the higher kernels is already an ideal, by multiplying by $x,y,z$. Its successive leading spaces are exactly $\bar K$ and the higher kernels. Complementary words give bases and their degree tails give the actual powers because reduction never lowers degree.

To bound the identifications of these $k$ parameters, let an arbitrary isomorphism have generator images represented by polynomials $X=(X_1,X_2,X_3)$ with linear part $G(x,y,z)^T$. The projective class of $G$ preserves the conic and $D$. Set $m=e-j\ge1$ and
$$
v(T)=T^{-1}X(Tp),\qquad v_0=Gp.
$$
Here points are columns and $X$ is a column of polynomials. In the target the degree $j$ term of $F(X)$ contributes exactly $\mu_t(\overline{F\circ G})\omega$. All parts of higher degree simply evaluate in their own layers. The source right side is terminal. Comparing along $p$, which survives throughout, gives
$$
[T^a]F(v(T))=0\quad(1\le a<m),\qquad
\mu_t(\overline{F\circ G})+[T^m]F(v(T))=\lambda\mu_s(\bar F)
$$
for all $F\in K$, where $\lambda$ is the $p$ coordinate of the image of $\omega$.

For every linear form $L$ vanishing at $v_0$, choose $H$ of degree $j-1$ vanishing at the other $b-1$ points of $D$ but nonzero at $v_0$. Products of lines suffice since $j-1\ge b-1$. Apply the lower equations to $LH$, including the vanishing constant term. Since $H(v(T))$ is a unit, $L(v(T))$ is divisible by $T^m$. Thus
$$
v(T)=u(T)v_0+T^m w\bmod T^{m+1},\qquad u(0)=1.
$$
It follows that $[T^m]F(v(T))=dF_{v_0}(w)$, which depends only on the two coordinates of $w$ modulo $v_0$. This also covers $m=1$, when there are no intermediate coefficients to test.

For fixed $\mu_s$ the last equality determines $\mu_t$ from the projective linear part, one scalar and at most two derivative parameters. Indeed a scalar factor $a$ of $G$ can be removed by dividing the equation by $a^j$ and replacing $\lambda,w$ by $\lambda/a^j,w/a$. Use a basis of lifts of $\bar K$ for these equations. Any further constraints coming from the multiples of $q$ only shrink the possibilities. On ordinary matrix charts the formula is rational, since $G$ acts invertibly on $\bar K$. The dimension of the closure of the possibilities is at most
$$
(3-b)+1+2=6-b<2j+1-b=k .
$$
Hence even the full isomorphism relation leaves infinitely many classes. No grading-preservation condition was imposed on $X$.

Both dimension arguments give continuum many classes. An affine space of positive dimension over $\mathbb C$ cannot be covered by fewer than $|\mathbb C|$ proper closed subsets. For each subset take one nonzero polynomial vanishing on it. Induct on dimension, first choosing a parallel coordinate hyperplane on which none of these polynomials vanishes identically, since each polynomial rules out only finitely many such hyperplanes. Apply this to an affine Grassmann chart or to the functional space. Finite multiplication tables give the matching upper bound.
