# Part A. Statement, basic cases and count

Let $A$ range over finite-dimensional commutative unital local $\mathbb C$-algebras with maximal ideal $\mathfrak m$ and residue field $\mathbb C$. Set $\mathfrak m^0=A$, omit trailing zeros, and write
$$
 h_i=\dim_{\mathbb C}\mathfrak m^i/\mathfrak m^{i+1},\qquad
 H=(1,h_1,\ldots,h_e),\qquad h_e>0.
$$
Only the isomorphism class as a $\mathbb C$-algebra matters. There is no chosen grading, augmentation or basis, and no Gorenstein condition. For positive top degree write $n=h_1$, $N_i(n)=\binom{n+i-1}{i}$ and $a^{[j]}$ for $j$ consecutive copies of $a$, with an empty block for $j=0$. All exponents in brackets are nonnegative integers.

**Admissible** means realizable as such a Hilbert function. The numerical criterion appears below.

## The list

**An admissible $H$ gives finitely many classes if and only if it is $(1)$ or belongs to one of the following rows. Every other admissible $H$ gives exactly $|\mathbb C|$ classes.**

| Hilbert function | Restrictions |
|---|---|
| $(1,N_1(n),\ldots,N_e(n))$ | $n,e\ge1$ |
| $(1,n,1^{[s]})$ | $n\ge2,\ s\ge1$ |
| $(1,n,N_2(n)-1)$ | $n\ge3$ |
| $(1,2,2^{[t]},1^{[s]})$ | $t\ge1$ and either $s=0,1$ or $s\ge2t$ |
| $(1,2,3,1^{[s]})$ | $s\ge1$ |
| $(1,2,3,4,1^{[s]})$ | $s\ge2$ |
| $(1,2,3,2,1^{[s]})$ | $s=2$ or $s\ge4$ |
| $(1,2,3,3^{[u]})$ | $1\le u\le3$ |
| $(1,3,2,1^{[s]})$ | $s\ge0$ |
| $(1,3,2^{[t]})$ | $t\ge2,\ t\not\equiv1\pmod3$ |
| $(1,3,4)$ and $(1,3,5,7)$ | |
| $(1,3,6,1^{[s]})$ | $s\ge2$ |

In the fourth row $t$ counts only the twos **after** the embedding dimension. For example $(1,2,2,2,1,1)$ has $t=2,\ s=2$, hence continuum many classes. Appending two more ones gives a finite case. In particular truncating or extending a Hilbert function does not preserve finiteness in general.

For $n\ge4$ only the first three rows remain. The first gives the quotient of the polynomial ring by all words of degree $e+1$. The second is classified by one rank. In the third the quadratic kernel is a line and all cubic words vanish, so the rank of its generating quadratic form suffices.

## Proof and case division

A tangent basis lifts to generators since its words span the consecutive power quotients. Thus the field and full truncations are immediate by dimension. A missing term after $h_e$ is zero. The associated graded algebra is generated in degree one, so Macaulay growth applies. In particular if $h_i\le i$ then $h_{i+1}\le h_i$.

### Admissibility and the local presentation

For clarity, Macaulay's numerical test in degree $i\ge1$ uses the expansion
$$
v=\binom{a_i}{i}+\binom{a_{i-1}}{i-1}+\cdots+\binom{a_j}{j},
\qquad a_i>a_{i-1}>\cdots>a_j\ge j\ge1.
$$
For $v>0$, choose the top entry at each step greedily, stopping when the remainder is zero. Define $v^{\langle i\rangle}=\sum_{q=j}^i\binom{a_q+1}{q+1}$ and $0^{\langle i\rangle}=0$. A tuple of positive integers starting with one, extended by zeros, is admissible precisely when $h_{i+1}\le h_i^{\langle i\rangle}$ for every $i\ge1$. See [Brenti, Theorem 2.3](https://www.maths.tcd.ie/EMIS/journals/JACO/Volume7_2/w177317910488786.fulltext.pdf#page=4).

Necessity follows because products of tangent classes span each graded piece of $\operatorname{gr}_{\mathfrak m} A$. Conversely Macaulay's theorem gives a standard graded realization. Its positive ideal is nilpotent and all elements with nonzero constant term are invertible. It is therefore local, and the $i$th power of its positive ideal is precisely the sum of pieces of degrees at least $i$.

For $e\ge1$ a choice of tangent lifts gives a quotient of $\mathbb C[x_1,\ldots,x_n]/(x_1,\ldots,x_n)^{e+1}$. Every isomorphism lifts to an invertible substitution in that truncation, since the linear part is invertible and the degree filtration gives a triangular matrix. This permits comparison of leading homogeneous data. A converse requires control of the higher terms, supplied in the separate cases below.

**One quadratic output.** If $h_2=1$, all subsequent positive entries are one. Choose $x$ with $x^e\ne0$ by polarization. Its successive powers $x^2,\ldots,x^e$ form a basis of $\mathfrak m^2$ because each $x^j$ has nonzero image modulo $\mathfrak m^{j+1}$. Let $E$ be the kernel of multiplication by $x$ from the tangent space to the quadratic layer. It complements $\mathbb C x$. Subtract suitable linear combinations of $x^2,\ldots,x^{e-1}$ from its lifts to make $xE=0$ exactly. Then $uv=B(u,v)x^e$ for $u,v\in E$ since $x$ kills their product. The rank of this symmetric form gives a finite list. It is intrinsic, as the dimension of the socle equals $1+\dim\ker B$.

**Two generators.** With $h_2=2$ the tail is made of twos and ones. The quadratic calculation (Part B) counts the initial tangent two as well, so its block length is $t+1$ here. In its continuous range put $r=\lfloor s/2\rfloor+1$. A family separating every $c\in\mathbb C$ is
$$
 \mathbb C[x,z]\big/(x^{t+s+2},\,x^{t+1}z,\,z^2-x^r z-cx^{2r}).
$$
The mixed relation forces a change of $z$ to have no pure $x$ term of degree at most $r$. The two coefficients of weight $2r$ then recover $c$. In the long finite range those two terms cannot have matching weights, and unit substitutions reduce the coefficients to monomials. If $h_2=3$, use the binary proof with a full quadratic layer (Part C). It treats every possible first drop, including the exceptional cases of four initial full layers and of a single two at degree three. In particular $s=3$ is excluded in $(1,2,3,2,1^{[s]})$ because the two relevant scaling characters become dependent.

**At least three generators.** For $h_2=2$, the two-output proof, §§1–4 (Part D) uses $k=t+1$ for the last degree of value two. It proves the full dichotomy, including the dependence $3p=2k+2$ in one repeated-factor branch, which explains the congruence in the table. For $h_2\ge3$ the higher-dimensional proof (Part E) treats every possible first relation and last degree. Its main construction modifies homogeneous relations by elements killed by all generators, leaving the entire associated grading fixed. The restricted change of those relations is compared under **every** isomorphism by taking the logarithm of a substitution. In particular, a relation can retain an arbitrary binary form of degree at least four or a ternary cubic. The low-degree cases in that proof also use the extra quadratic output, §5 (Part D), three binary rays (Part F) and ternary quadrics (Part G). The pencil argument used there is given below as well. These cases exhaust the possible $n,h_2$.

### Why the ternary pencil case is finite

Both $(1,3,2)$ and $(1,3,4)$ reduce by duality to pencils of ternary quadratic forms. The former is included in [Poonen, corrected version, Lemma 1.3 and §1.5](https://math.mit.edu/~poonen/papers/dimension6.pdf). Here is a direct finiteness proof.

If a pencil contains a nonsingular form $B$, an independent member is $B(Tu,v)$ on inputs $u,v$ with $T$ self-adjoint. Distinct generalized eigenspaces are orthogonal by moving a power of $T-\lambda$ across $B$ and using invertibility on the other space. Each is therefore nondegenerate. On such a space put $D=T-\lambda$ of nilpotence index $k$. Pick $v$ with $B(v,D^{k-1}v)\ne0$, possible by polarization and nondegeneracy. The vectors $v,Dv,\ldots,D^{k-1}v$ have Gram matrix with nonzero constant antidiagonal and zeros beyond it. They split off orthogonally. Replace $v$ by $P(D)v$. One can set the antidiagonal to one and the other moments $B(v,D^i v)$ to zero for $i<k-1$, first scaling and then choosing the coefficient of $D^j$ to adjust the moment $k-1-j$. Its new coefficient is twice the nonzero constant coefficient of $P$ times the original last moment. This proves by induction that block lengths and eigenvalues suffice. A basis change of the pencil applies a fractional linear change to the eigenvalues, keeping the first member nonsingular if no eigenvalue goes to infinity. The block lengths are unchanged since the derivative is nonzero. At most three eigenvalues can occur, so there are finitely many possibilities.

Otherwise a maximal-rank member has rank two. Two independent rank-one symmetric forms would have a rank-two sum. Write that member as $xy$. The coefficient of $z^2$ in the other member must vanish, by the term linear in the pencil parameter in the determinant. If its $xz$ and $yz$ coefficients both vanish the pencil is binary, hence determined by the rank of the single dual quadric. Otherwise the quadratic determinant coefficient forces the product of the two coefficients to vanish. Exchange $x,y$ so $xz$ occurs. Vanishing of the determinant of this member now kills its $y^2$ coefficient. Changing $z$ gives the pencil $\langle xy,xz\rangle$.

## Scope of the result

[Loginov, Theorem 1 and §1](https://arxiv.org/pdf/1410.5654v3) treats graded quotients on two generators and formulates the wider finiteness problem. The table above is a deduction for the full local question. For instance the graded quotients with $(1,2,2,2,1,1)$ have finitely many types while the displayed filtered family has a genuine parameter. The [2024 thesis abstract of D. Chertolyas](https://www.hse.ru/en/edu/vkr/928677319) also identifies the wider problem as its aim. The abstract supplies no list used here. No priority claim is made.

This result counts the cardinality of sets of complex isomorphism classes. It makes no assertion about the existence of coarse moduli spaces, stabilizers or relative normal forms for families.

## Counting the finite Hilbert functions

Let $f(l)$ count Hilbert functions of length $l$ with a finite class set, counting each function once. The table gives
$$
 f(l)=\frac54l+O(\log l).
$$
Indeed for $l\ge3$ the functions $(1,n,1^{[l-1-n]})$, $1\le n\le l-1$, contribute $l-1$. This includes embedding dimension one and square-zero ideals. The binary row with $s\ge2t$ contributes $\lfloor(l-3)/4\rfloor$, since $l=3+2t+s$. All remaining rows contribute a bounded number for each $l$, except possibly the full truncations with $n,e\ge2$. Their lengths are $\binom{n+e}{e}\ge2^{\min(n,e)}$, and fixing the smaller index and the length determines the larger index. This proves the estimate. The proportion among all admissible functions tends to zero. Even the nonincreasing triples of positive integers summing to $l-1$ give at least $\binom{l-2}{2}/6$ admissible tails after the initial one, by Macaulay growth.
