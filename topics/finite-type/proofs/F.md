# Part F. Three generators with a binary quadratic layer

**Statement.** Every admissible sequence with $h_1=h_2=3$, $h_3=3$ or $4$, and $h_4\le3$ gives $|\mathbb C|$ unmarked complex isomorphism classes. Missing entries are zero. There is no restriction on length. The constructions below give lower bounds, and finite multiplication tables give the upper bound.

Write $V=\langle x,y,z\rangle$. We realize these ranks using the same leading quadratic kernel $zV$ throughout. Its common factor line $\mathbb C z$ is intrinsic.

## Models and arbitrary generator changes

From degree four onwards the ranks are nonincreasing by Macaulay growth, since $h_j\le j$ in that range. Let $B$ be a standard graded binary quotient with these ranks and full ranks in degrees one and two. Below we prescribe its homogeneous ideal in degrees at least three. For any $F,G\in\mathfrak m_B^3$ killed by $\mathfrak m_B$, form the algebra
$$
 A=B\oplus\mathbb C z,\qquad z^2=0,\qquad zx=F,\qquad zy=G,\qquad z\mathfrak m_B^2=0.
$$
Here $1$ acts as the unit. The socle condition gives associativity since every triple product of positive elements with a $z$ factor vanishes in either order. Thus $\mathfrak m_A^j=\mathfrak m_B^j$ for every $j\ge2$, including the cutoff. Any isomorphism takes the generators of the source to
$$
 \binom XY=P\binom xy+v z+\binom{p}{q},\qquad Z=b z+D,\qquad
 P\in\operatorname{GL}_2(\mathbb C),\ b\ne0,\quad p,q,D\in\mathfrak m_B^2.
$$
No restriction on the higher terms has been made. Set $L=P(x,y)^t$ and $T=L+(p,q)^t$. The two product equations become
$$
 \binom{F_{\rm source}(T)}{G_{\rm source}(T)}
 = bP\binom{F_{\rm target}}{G_{\rm target}}+DT. \tag{1}
$$
Indeed all terms involving $v$ vanish, and $z$ kills the higher parts. The binary relations of the source in degrees at least three likewise hold on $T$.

## Three cubic outputs

Choose representatives $P_1=(1,0)^t$, $P_2=(0,1)^t$, $P_3=(1,1)^t$ in $\mathbb C^2$. Choose lengths $\ell_i\ge3$ with $\#\{i:\ell_i\ge j\}=h_j$ for all $j\ge3$. In each degree $j\ge3$ take as binary kernel the forms vanishing at all $P_i$ with $\ell_i\ge j$. This gives an ideal by nesting, and interpolation gives the required dimensions. In particular $f=xy(x-y)=0$ exactly. In degree $\ell_i$ take a selector $w_i$ satisfying $w_i(P_j)=\delta_{ij}$ for all three points. It is a socle element. Use
$$
 \binom FG=\sum_i C_i w_i,\qquad C_i\in\mathbb C^2,\qquad
 d_i=\det(P_i,C_i).
$$
All three $d_i$ are free.

The leading binary kernels force $P P_i=\kappa_i P_{\sigma(i)}$ for a permutation preserving the lengths. Indeed the cubic relation determines the three points and the higher kernels recover exactly the surviving subsets by common zeros. Thus $P$ is a scalar times one of finitely many fixed matrices, which can be taken rational.

Project each binary equation to the ray $uP_i$ modulo $u^{\ell_i+1}$, a well-defined homomorphism on $B$. Write $T(uP_i)=u U(u)$, so $U(0)=P P_i$. Since $f(T)=0$, we have $f(U)=O(u^{\ell_i-2})$. Each $w_j$ for $j\ne \sigma(i)$ vanishes on the line of $U(0)$, and the other two factors of $f$ are units at $U(0)$. Thus $u^{\ell_j}w_j(U)$ vanishes modulo $u^{\ell_i+1}$, even if $\ell_j<\ell_i$. In (1) the source and target selector sums therefore both start at order at least $\ell_i$. Since $U(0)\ne0$, $D(uP_i)$ has order at least $\ell_i-1$. Its contribution in order $\ell_i$ is parallel to $P P_i$. Taking the determinant with this vector in that order gives
$$
 \kappa_i^{\ell_i+1} d_{\sigma(i),{\rm source}}
 = b\det(P)\,d_{i,{\rm target}} .
$$
Only two scalars and finitely many permutations can relate the three independent parameters. For example, take disjoint triples from a transcendence basis of $\mathbb C$ over $\mathbb Q$. No two such triples can be related since each related triple lies in the field of the first and two more scalars. This proves continuum cardinality.

## Four cubic outputs

Here there is no binary cubic relation. Starting in degree four use the same nested evaluation construction on $h_4$ of the three points, allowing the empty set. Let $g$ be the product of the corresponding distinct vanishing linear forms, with empty product one. Every cubic divisible by $g$ is killed by both $x$ and $y$. Choose $F,G$ from this space. Their auxiliary quartic
$$
 Q=xG-yF
$$
can be any multiple of $g$ in degree four, since $4-\deg g\ge1$. In particular take $Q=xy(x-y)(x-\lambda y)$ with $\lambda\notin\{0,1\}$.

In degree three equation (1) is an equality of actual binary cubic polynomials, since the entire cubic layer survives. Taking determinants with $L$ in the **polynomial ring** cancels $D_2 L$ and gives
$$
 Q_{\rm source}(L)=b\det(P)Q_{\rm target}.
$$
The auxiliary quartic vanishes in the algebra itself. Its four distinct roots as a coefficient polynomial are preserved up to projectivity, so at most the finitely many cross-ratios obtained by reordering the roots can occur in one isomorphism class. This finishes the proof.
