# Optional exact checks

The general arguments are in the seven proof notes under [`../notes/proofs/`](../notes/proofs/). These computations test selected consequences and examples. The supplied counts concern distinct Hilbert functions. An isomorphism test for two arbitrary algebras is outside the scope of this code.

## Testing a Hilbert function

In this directory, use Python 3.9 or newer with only the standard library. Supply the positive entries beginning with one and omit trailing zeros. The two commands below should respectively return continuum and finite.

~~~sh
python3 -B finite_type.py 1 2 2 2 1 1
python3 -B finite_type.py 1 2 2 2 1 1 1 1
python3 -B check_table.py
~~~

The first program tests Macaulay growth and evaluates the classification. The portable version of the second test compares 1,280 Macaulay successors with lex counts. It enumerates all admissible functions through length 20 and independently generates the finite rows by length. The 3,933 admissible functions include 315 finite cases and 3,618 with a continuum of classes. The finite-row generator also tests validity, membership and absence of duplicates through length 80. Its tests beyond 20 do not enumerate all admissible functions. The output by length is in [counts.txt](counts.txt).

## Parameter families

[The 28 examples](witnesses.m2) use Macaulay2. A second implementation [uses BigInt elimination](word_check.js) over the same rational function field. Each should reproduce [the recorded results](witnesses.txt) line by line. The original runs used Macaulay2 1.26.06 and Node 26.8.1. The labels refer to proof parts and section numbers. The first index for B includes the tangent two. For D3 the indices are $(k,p)$.

~~~sh
M2 --no-threads -q --silent --no-prompts --stop --no-debug -e 'pilotOnly=false; load "witnesses.m2"; exit 0'
node word_check.js
~~~

Each line gives the name, the Hilbert function of actual powers, the rank of the infinitesimal change-of-generators map, the augmented rank and the outcome. There are 22 rank increases. The six equal-rank controls are B $(3,4)$, C5 at $e=5$, C7 at $e=5,7$ and D3 at $(4,3),(6,5)$.

In the truncated polynomial space over $K=\mathbb Q(u)$ form all monomial multiples of the relations up to the cutoff. Projecting the span to words of degrees below $j$ computes the defining subspace of $A/\mathfrak m^j$. Subtract the projected dimension from the number of words. Successive differences of the resulting lengths give $H$.

For the displayed relations $f=(f_1,\ldots,f_r)$, both implementations test whether $-\partial_u f$ lies in the image of
$$
J_f\colon\mathfrak m^{\oplus3}\longrightarrow A^r.
$$
The full cutoff is imposed. Its differentiated rows vanish because the allowed corrections have positive order. Binary presentations set the third generator to zero. Macaulay2 projects along the ideal using its annihilating linear functionals. The independent implementation includes a copy of the ideal in each target component and eliminates over $\mathbb Q(u)$ without division.

A rank increase rules out a complex isomorphism between fibers at two algebraically independent parameter values $\lambda,\mu$ over $\mathbb Q$. Indeed, extend the pair to a transcendence basis and choose a derivation of $\mathbb C$ killing $\lambda$ and taking $\mu$ to one. It acts on the coefficients in the first fiber. Transporting the derivation along a hypothetical isomorphism yields positive generator corrections in the second fiber. To see positivity, a nonzero nilpotent $a$ with index $k$ satisfies $ka^{k-1}D(a)=0$, so $D(a)$ cannot be a unit. Differentiation now solves the displayed membership problem at $\mu$, contrary to the rank increase, which persists under the field embedding. Distinct elements of one transcendence basis therefore give continuum many classes.

No conclusion about arbitrary specializations follows from these generic ranks. Solubility of a linearized system alone does not prove finiteness. Use the algebraic normal forms for finite cases.
