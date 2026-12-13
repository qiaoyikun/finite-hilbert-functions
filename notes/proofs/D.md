# Part D. Two quadratic outputs in higher dimension

Let $M$ be the maximal ideal of a commutative local complex algebra, with its actual power filtration. Brackets in a Hilbert function denote repetitions. For
$$
H=(1,n,2^{[k-1]},1^{[s]}),\qquad n\ge3,\quad k\ge2,\quad s\ge0,\quad e=k+s,
$$
the number of unmarked isomorphism classes is finite precisely when
$$
n=3\quad\text{and}\quad
\bigl(k=2\ \text{or}\ (s=0\text{ and }k\not\equiv2\pmod3)\bigr).
$$
Here $k$ is the last degree with value two. All remaining cases have continuum many classes. The last section treats the additional functions $(1,3,3,2^{[t]},1^{[s]})$.

Throughout, all products of degree $e+1$ vanish. In a presentation, impose the full power ideal of this degree as well as the displayed relations. Filtered lifts with an invertible map on $V=M/M^2$ generate the algebra, since they generate every associated graded layer. Thus a change giving a new multiplication table in such generators is a genuine change of presentation. For comparing two tables, arbitrary images of the generators with that invertibility and all source relations satisfied give isomorphisms by equality of dimensions. This accounts for nonlinear changes. In all infinite cases the upper bound follows from finite multiplication tables.

## 1. A single two

For $k=2,\ s=0$ the data are a pencil of symmetric forms on $V$ up to congruence and change of pencil basis. [Poonen, corrected 28 April 2025, Lemma 1.3, §1.5 and Table 1](https://math.mit.edu/~poonen/papers/dimension6.pdf) gives eight classes over $\mathbb C$ when $n=3$. At $n=4$ take a diagonal pencil whose four entries vanish at four distinct points of $\mathbb P^1$. The determinant recovers the points, whose cross ratio takes only finitely many values per class and varies continuously, as in Poonen's proof of Proposition 2.1. For $n>4$ add a common zero block. Quotienting the tangent space by the common kernel recovers the four-dimensional pencil.

Let $s\ge1$. The degree-three multiplication is a nonzero symmetric cubic with values in a line. Its derivatives lie in the two-dimensional quadratic dual, so it depends on at most two variables. If $e\ge4$, multiplication of the cubic line into the next line is given by a nonzero covector. By symmetry of the fourfold product the cubic vanishes whenever any input belongs to the kernel of this covector, hence is a pure cube. The same argument forces all later lines to be powers of the same covector.

If $n=3$ and the cubic depends on exactly two variables, then $e=3$. Its two independent derivatives span the quadratic dual. Thus on the binary quotient by the cubic radical line, multiplication pairs the tangent space perfectly with $M^2/M^3$ into $M^3$. The cubic itself has just two possibilities up to linear change and scale by factor multiplicities. In chosen lifts, changing the binary tangent generators by quadratic terms removes every binary top correction to quadratic multiplication. Indeed the perfect pairing realizes half of any desired symmetric correction and its transpose. Shifting the radical generator by a quadratic independently kills its two cross corrections. Its square has just the zero or nonzero choice up to scaling. This proves finiteness here.

For a pure cube choose $x$ with $X=x^e\ne0$ and let $E$ be the transverse tangent hyperplane cut out by the cube. The chain $x^3,\ldots,x^e$ is a basis of $M^3$. Choose $w$ in $M^2$ lifting a basis of the kernel of multiplication by $x$ from degree two to degree three. Subtract chain terms of degrees at least three to make $xw=0$. For each $v\in E$ choose a lift with $xv=a(v)w$ by subtracting powers of $x$ of degrees at least two. Since $vw\in M^3$ is killed by $x$, write $vw=p(v)X$. Then $wM^2=0$. Comparing $x(uv)$ with $(xu)v$ gives
$$
uv=Q(u,v)w+a(u)p(v)x^{e-1}+T(u,v)X\qquad(u,v\in E).
$$
Here $Q,T$ are symmetric, $(a,Q)\ne0$, and $a\otimes p$ and $Q\otimes p$ are symmetric, the latter by associativity on triples in $E$. At $e=3$ one has $p=0$ from the cubic. The coefficient $T$ is always taken **after** changing the lifts, so products of their correction terms are retained.

For $n\ge4$ take $p=a=0$, $Q=I$ and $T=\operatorname{diag}(0,1,\lambda,0,\ldots,0)$ with $\lambda\ne0,1$. These tables on $1,x,E,x^2,w,x^3,\ldots,x^e$ are associative since mixed products of three tangent generators vanish. They have the claimed powers since $w$ is a product. Under any isomorphism the hyperplane $E$ is intrinsic, as is the kernel line of the degree-two to degree-three product. The image of $w$ has the form $l w+\zeta X$ by annihilation by the image of $x$. The image of $v\in E$ is $Pv$ plus a multiple of $w$ and pure-chain terms only in degrees $e-1,e$, since $x^2v=0$ and the image of $x$ has nonzero pure linear part $\alpha x$. Thus
$$
P^t QP=l Q',\qquad P^t TP=\zeta Q'+\alpha^e T'
$$
with primes denoting source data. The three distinct eigenvalues of $Q^{-1}T$ are recovered up to a common invertible affine transformation and permutation. Each class accounts for finitely many $\lambda$.

Now $n=3$, so $\dim E=2$. When $p\ne0$, take a basis $y,z$ with $p(y)=1,\ p(z)=0$. Symmetry leaves only $a(y)=A$ and $Q(y,y)=B$, with at least one nonzero. Adding multiples of $w$ to $y,z$ kills $T(y,y),T(y,z)$. Scale $z$ to make $z^2$ equal to $0$ or $X$. The remaining products are
$$
xy=Aw,\qquad y^2=Bw+A x^{e-1},\qquad yw=X,\qquad x^2y=0.
$$
If $B=0$, scale $y$ to make $y^2=x^{e-1}$ and use $xy$ in place of $w$. If $B\ne0$, put $x'=x-(A/B)y$. Then $(x')^e=X$, and $x'y$ belongs to the span of $(x')^{e-1},(x')^e$, since $x'y=-(A^2/B)x^{e-1}$ and $(x')^j=x^j$ modulo $M^{j+1}$ for $j\ge3$. Add a combination of $(x')^{e-2},(x')^{e-1}$ to $y$ to make $x'y'=0$. This preserves $(y')^3=BX$ because $y^2(x')^2=0$ and $e\ge4$. Scale $y'$ to make its cube $X$ and use its square in place of $w$.

For $p=0$ every mixed triple vanishes. The changes $x'=\alpha x+\tau$ with $\tau\in E$, $w'=lw+\zeta X$, and $v'=Pv$ up to a multiple of $x^{e-1}$ realize
$$
lQ'=P^tQP,\qquad la'=P^t(\alpha a+Q\tau),\qquad
\alpha^e T'=P^tTP-\zeta Q'.
$$
The last lift in $v'$ kills the unwanted top component of $x'v'$ because $\alpha\ne0$. The following reductions are exhaustive.

- For nonsingular $Q$ take its hyperbolic basis and kill $a$ by $\tau$. Remove the cross entry of $T$ by $\zeta$ and scale its diagonal entries independently by diagonal $P$, adjusting $l$.
- For rank one take $Q=\operatorname{diag}(1,0)$ and $a=(0,\epsilon)^t$ with $\epsilon=0,1$. Use $P$ with columns $(1,d)^t,(0,c)^t$, $l=1,\ \alpha=1/c,\ \tau_1=-d\alpha\epsilon$. Remove the first diagonal entry by $\zeta$. The second diagonal entry $t$ and cross entry $v$ become $c^{e+2}t$ and $c^{e+1}(v+dt)$. This leaves finitely many choices.
- For $Q=0$ take $a=(1,0)^t$. Every invertible lower triangular $P$ is allowed with $\alpha=1$ and $l=P_{11}$. If $T_{22}\ne0$, kill the cross entry. If $T_{22}=0$ and $T_{12}\ne0$, kill the first diagonal entry. Independent diagonal scales normalize the surviving entries to zero or one.

## 2. At least two twos and four or more tangent generators

Let $k\ge3$, $n\ge4$. Take two independent chains $x,\ldots,x^e$ and $y,\ldots,y^k$, with $xy=0$. Add $Z$ of dimension $n-2$ in the tangent space, killing both chains, with
$$
uv=G(u,v)x^e+L(u,v)y^k,\qquad
G=I,\quad L=\operatorname{diag}(1,\lambda,1,\ldots,1)
\qquad(u,v\in Z).
$$
Every product of three positive elements involving $Z$ vanishes. This table gives the required powers. The common radical of the leading quadratic product is $Z$. Modulo $Z$ the binary relation is $xy$, hence isomorphisms preserve or exchange its factors up to scaling. If $e>k$, only preservation is possible since only one factor has nonzero $e$th power.

Allow first the preserving case. The relation $x'y'=0$ forces the pure $x$ terms of $y'$ to begin in degree $e-1$ and the pure $y$ terms of $x'$ in degree $k-1$, by comparing coefficients below the respective ends. Consequently the images of the end words scale separately. Likewise $x'Z'=y'Z'=0$ forces the corrections in $Z'$ to start in the same respective degrees. Their products vanish as $k,e\ge3$. Thus the pair $(G,L)$ transforms by simultaneous congruence and independent scales. Exchange interchanges the forms. For $\lambda\ne0,1$, the two distinct eigenvalues of $G^{-1}L$ determine their ratio up to inversion, giving continuum many classes.

## 3. Three generators and only twos after degree one

Here $k=e\ge3$. The two cubic duals contract into the two quadratic duals. Some cubic in their span depends on two variables, since any two independent pure cubes have a sum depending on two variables. Its derivatives exhaust the quadratic dual. The common radical of quadratic multiplication is therefore a line $\mathbb C z$. Modulo this line the unique quadratic relation is $xy$ or $y^2$. In each degree $j=2,\ldots,k$ the two surviving graded monomials span and hence are independent. They and their actual lifts are respectively $x^j,y^j$ or $x^j,x^{j-1}y$. In particular $M^2$ lies in the binary subalgebra.

### Split relation

Kill $xy$ successively in degrees $j\ge3$ by adding multiples of $x^{j-1}$ to $y$ and of $y^{j-1}$ to $x$. Since $y(xz)=x(yz)=0$, subtracting from $z$ the predecessors of the pure $x$ terms of $xz$ and pure $y$ terms of $yz$ gives
$$
xz=r y^k,\qquad yz=v x^k,\qquad z^2=m x^k+l y^k.
$$
Indeed $zM^2=0$ after these changes, so $z^2$ is killed by $x,y$. To remove $r$ when $l\ne0$, add $u z$ to $x$ with $u=-r/l$, subtract $um x^{k-1}$ from $z$ and subtract $uv x^{k-1}$ from $y$. This preserves $xy=0$ and the other three coefficients. The exchanged operation removes $v$ when $m\ne0$. The remaining pair of entries, at most one from each of $(l,r)$ and $(m,v)$, scales independently by $x\mapsto ax,y\mapsto by$. Their respective multipliers are $(b^{-k},ab^{-k})$ and $(a^{-k},ba^{-k})$, with two-row determinants of magnitude $k^2$ or $k^2-1$. Thus finitely many types occur.

### Double relation

Since $xM^2=M^3$, shift $z$ by a quadratic or higher element to make $xz=0$. Then $zM^2=0$. The kernel of $x$ in $M^3$ is spanned by $X=x^k$ and $R=x^{k-1}y$, so $yz,z^2$ lie in this plane. Write $y^2=A(x)y+B(x)$ with $A$ of order at least two and $B$ of order at least three. Completing the square and extracting a square root of a unit in the pure chain gives
$$
y^2=F,\quad xz=0,\quad yz=cR+dX,\quad z^2=lR+mX,
\qquad F=x^p\ (3\le p<k)\quad\text{or}\quad F=\theta X.
$$
These relations indeed give all the stated tables. Monic division in $y$ over $\mathbb C[x]/(x^{k+1})$ followed by $x^k y=0$ gives the binary basis since $x^k F=0$. Adjoining $z$ is associative since its products are terminal and $z M^2=0$. All word reductions preserve or increase degree, giving the actual powers.

Every isomorphism has
$$
x'=ax+uy+v z+U,\qquad y'=b y+h z+V_2,\qquad z'=f z+W,
\qquad abf\ne0,\quad U,V_2,W\in M^2,
$$
by the intrinsic radical and repeated factor. The condition $x'z'=0$ forces $W\in M^{k-1}$ since multiplication by $ax+uy$ is injective on each preceding graded layer from degree two. For $W=w x^{k-1}+q x^{k-2}y$ modulo $M^k$ the equations are
$$
aw=-f(ud+vm),\qquad aq+uw=-f(uc+vl).
$$
Now $X'=a^k X+k a^{k-1}uR,\ R'=a^{k-1}bR$. Substitution gives
$$
\begin{aligned}
a^k m'&=f^2m,& a^{k-1}b l'+k a^{k-1}u m'&=f^2l,\\
a^k d'&=f(bd+hm),& a^{k-1}b c'+k a^{k-1}u d'&=f(bc+hl)+bw.
\end{aligned}
$$
The term $bw$ is shared with the condition $x'z'=0$.

Within a fixed $p$ the additional condition is $b^2=a^p$. Indeed the mixed coefficients of $(y')^2=(x')^p$ force the pure part of $V_2$ below degree $p-1$ to vanish, so its square cannot change the pure degree-$p$ term. The same argument within the terminal branch gives
$$
a^k\theta'=b^2\theta+2bh d+h^2m.
$$
Conversely these conditions suffice. For $F=x^p$ the derivation
$$
D(x)=y,\qquad D(y)=(p/2)x^{p-1}
$$
of the binary quotient preserves $y^2-x^p$ and the full degree cutoff. It raises the weights $(2,p)$ by $p-2$, so its exponential is a finite automorphism. Taking $a\exp((u/a)D)x,\ b\exp((u/a)D)y$ realizes the required binary tangents and square relation. Add $v z,h z$, producing at most a terminal square error. Multiplying the new $y'$ by $1+\epsilon x^{k-p}$ changes the pure terminal coefficient of its square by $2\epsilon a^p$. Then adding $\gamma x^{k-1}$ changes the mixed one by $2b\gamma$. For $F=\theta X$ start with the tangent images and just make the mixed adjustment. None of these changes alters the computed $z'$ equations. Choose $W$ as above.

To reduce the parameters first set $a=b=f=1$.

- When $m\ne0$, use $h,u,v$ successively to kill $d,l,c$.
- When $m=0,\ d\ne0$, use $h$ to kill $\theta$ if present, then $u$ to kill $c$ with coefficient $-(k+1)d$.
- When $m=d=0,\ l\ne0$, use $h$ to kill $c$.
- When $m=d=l=0$, only $c$ and possibly $\theta$ remain.

For the terminal branch take $a=1$. The multipliers of $(m,l,d,c,\theta)$ are $(f^2,f^2/b,fb,f,b^2)$. Every remaining pair has independent weights, so has finitely many orbits by complex root extraction. For $F=x^p$ take $a=t^2,\ b=t^p$. Each single surviving parameter can be scaled, and the only possible pair $d,l$ has weights on $(t,f)$ given by
$$
(p-2k,1),\qquad (-2k+2-p,2).
$$
Their determinant is $3p-2k-2$. This proves finiteness unless $k=3j-1$, $p=2j$ with $j\ge2$.

In this exceptional case take $d=1,c=m=0,l=\lambda$. Every comparison within the family requires $b=\pm a^j,\ fb=a^k$ and $\lambda'=f^2\lambda/(a^{k-1}b)=\pm\lambda$. Both signs occur by changing signs of $y,z$ together. This gives the required continuum.

## 4. Three generators with a drop after at least two twos

For every $k\ge3,\ s\ge1$ write $X=x^e,\ R=x^{k-1}y$. Take
$$
x^k y=0,\qquad xz=0,\qquad yz=\lambda X
$$
with the following additional relations.

| Range | $y^2$ | $z^2$ |
| --- | --- | --- |
| $s\ge k-1$ | $R+X$ | $R$ |
| $1\le s\le k-2$ | $x^p$ | $R+X$ |

In the second row take $p=s+3$, except that $p=5$ for $s=1,\ k\ge4$. In particular $s+3\le p\le e$.

The basis is
$$
1,x,\ldots,x^e,\ y,xy,\ldots,x^{k-1}y,\ z.
$$
Indeed first divide by the monic square relation over $\mathbb C[x]/(x^{e+1})$. The span of $x^j y$ for $j\ge k$ is already an ideal, since the pure part of $y^2$ is killed by $x^k$. In the quotient $x^{k-2}y^2=0$, so $R,X$ annihilate all positive binary words. Adjoin $z$ with the indicated products and $zM^2=0$. Triples involving $z$ vanish, and the table proves independence and associativity. The word reductions never lower degree, hence the powers are exactly as claimed.

Write the full images as in the double case of §3. Then $X'=a^e X$ and $x'W\in\langle R,X\rangle$ by $x'z'=0$. The same graded injectivity from degree two up to the layer of degree $k-1$ forces $W\in M^{k-1}$, with no pure $x^{k-1}$ term since the pure degree-$k$ coefficient must vanish. The mixed words of degree at least $k-1$ are $x^{k-2}y,R$. Multiplying them by $x'$ yields only $aR,0$ respectively since $x^{k-2}y^2=0$. All remaining pure coefficients of $W$ below degree $e-1$ vanish successively. Thus
$$
W\in\langle x^{k-2}y,R,x^{e-1},X\rangle,\qquad
yW=M^2W=W^2=0.
$$
Consequently $(z')^2=f^2z^2$ and $y'z'=f(b\lambda X+h z^2)=\lambda'a^eX$. The $R$ component forces $h=0$, so
$$
\lambda'a^e=fb\lambda.
$$

In the first row $(x')^k$ has pure part $x^k$ times a unit and only a possible multiple of $R$ besides, since products of length at least three containing $z$ or two copies of $y$ vanish. Therefore $(x')^k y'=0$ forces the pure part of $V_2$ to start at degree $s+1\ge k$. Its square vanishes since $2s+2>e$, and it is killed by $y$. It follows that
$$
b^2(R+X)=(y')^2=R'+X'=f^2R+a^eX.
$$
Thus $\lambda'^2=\lambda^2$.

In the second row the coefficients of $x^j y$ in $(y')^2=(x')^p$, for $2\le j\le s+1\le k-1$, force the pure coefficients of $V_2$ there to vanish. Indeed these words have degree below $p$ and the mixed part on the left is twice the pure part times a unit times $y$. Since $2s+4>p$, the pure degree-$p$ coefficient gives $b^2=a^p$. Also
$$
R'=(x')^{k-1}y'=a^{k-1}bR.
$$
A second $y$ would raise the degree to at least $k+p-2>e$ after reduction. A pure term of $V_2$ likewise gives degree at least $k-1+s+2>e$, and higher mixed terms give $x^k y$ or its multiples. Comparing the two components of $(z')^2$ now gives
$$
f^2=a^{k-1}b=a^e,\qquad b=a^{s+1},\qquad a^{2s+2-p}=1.
$$
Unless $(k,s)=(3,1)$ the last exponent is nonzero, so $|a|=1$ and $|\lambda'|=|\lambda|$. For $(3,1)$ we have $p=e=4$, so $b^2=f^2=a^e$ and the same conclusion holds. Positive real values of $\lambda$ give continuum many classes in both rows.

## 5. An extra quadratic output

For every $t,s\ge0$ there are continuum many classes with $H=(1,3,3,2^{[t]},1^{[s]})$. If $t=s=0$, the space of homogeneous quadratic kernels is $\operatorname{Gr}(3,6)$ of dimension nine, and $\operatorname{PGL}_3$ of dimension eight acts on it. There are continuum many orbits, for example by considering generic points over subfields generated by any fewer than continuum many proposed representatives and their entries over $\mathbb Q$. On an affine chart one can choose nine algebraically independent coordinates over such a field, while an orbit is defined by at most eight rational parameters per chart.

Otherwise put $k=t+2,\ e=k+s\ge3$. Take
$$
xz=y^e,\qquad yz=0,\qquad x^2+z^2=\tau y^e,\qquad xy^k=0.
$$
Together with the full cutoff these give the basis
$$
1,y,\ldots,y^e,\quad x,xy,\ldots,xy^{k-1},\quad z,\ x^2.
$$
Indeed $x^2M=0$ follows by multiplying the third relation by $x,y$ and the first by $x$. Also $zM^2=0$. The converse product table on these words has the pure $y$ chain, its action on the $x$ chain by index addition, the displayed quadratic values, and all unspecified products zero. Its binary part is the monomial quotient by $y^{e+1},xy^k,x^2y,x^3$. Triples involving $z$ vanish. This proves associativity, the whole presentation and the actual powers.

The leading quadratic kernel
$$K=\langle xz,yz,x^2+z^2\rangle$$
has a unique projective zero, the covector dual to $y$. Thus $E=\langle x,z\rangle$ in $V$ is intrinsic. The projection of $K$ modulo $\operatorname{Sym}^2 E$ marks the line of $z$ in $E$. Comparing the images of $xz,x^2+z^2,yz$ in $K$ now forces the tangent form
$$
x'=b x+V_2,\quad z'=\epsilon b z+W,\quad y'=a y+u x+U,\qquad
\epsilon=\pm1,\quad ab\ne0,\quad U,V_2,W\in M^2.
$$
In detail the $z$ component of $x'$ would contribute a lone $z^2$ to $x'z'$ in degree two, and the $z$ component of $y'$ would do the same in $y'z'$. The two surviving scales on $E$ must have equal squares.

Let $v(y),w(y)$ be the pure parts of $V_2,W$. In $y'z'=0$ the pure terms below degree $e$ force $w$ to have order at least $e-1$. In $(x')^2+(z')^2=\tau'(y')^e$ the mixed coefficients of $xy^j$ with $2\le j<\min(k,e-1)$ successively force the corresponding coefficients of $v$ to vanish. The mixed part in these degrees is twice $v$ times $x$ times a unit, as $x^2M=zM^2=0$. The pure part of $x'(y')^k=0$ forces $v$ also to have order at least $s+1$. Indeed no product on the left involving $x$ or $z$ contributes a pure term. Thus $v$ has order at least $\max(\min(k,e-1),s+1)>e/2$. Thus $v^2=w^2=vw=0$. Comparing pure degree-$e$ coefficients in $x'z'=(y')^e$ and the square relation gives
$$
\epsilon b^2=a^e,\qquad b^2\tau=\tau'a^e.
$$
Hence $\tau'=\pm\tau$, and both signs occur by diagonal changes, taking $x'=x,\ z'=\epsilon z,\ y'=a y$ with $a^e=\epsilon$.

All conclusions concern complex point classes. No normalization in families or assertion about a coarse space is needed.
